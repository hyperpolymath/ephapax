(* SPDX-License-Identifier: MPL-2.0 *)
(* Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * Noninterference: only answers can tell two secrets apart

    The language and its rules are those of [Secret.v]. The runs here also
    have the bytes. [noninterference] says that two finished runs of an
    accepted program, with other secrets, look the same and give the same
    result, unless the host or [Secret.eq] gave another answer.

    This file is new and separate. It says nothing about, and does not use,
    the refuted preservation statements. The Agda source is
    [experiments/promise/Noninterference.agda]. What is outside the scope is
    listed in [experiments/promise/SECRET.md]. *)

Require Import Coq.Lists.List Coq.Bool.Bool Coq.Arith.Arith.
Import ListNotations.
Require Ephapax.Secret.
Import Secret (tm(..), ty(..), entry(..), ctx, seal, ht(..), ext(..), ht_ext, ext_seal, compares).
Set Implicit Arguments.

(** ** Runs with bytes *)
Definition bytes := list nat.

(** At run time a secret and a string are the same: a buffer. Only the types
    keep them apart. *)
Inductive val : Type :=
  | VUnit | VBoo (b : bool) | VNum (k : nat) | VBuf (bs : bytes)
  | VPair (a b : val) | VInl (a : val) | VInr (a : val) | VClo (r : env) (b : tm)
with env : Type := Nil | Cons (v : val) (r : env).

Fixpoint look (r : env) (i : nat) : option val :=
  match r, i with
  | Nil, _ => None | Cons v _, 0 => Some v | Cons _ r, S j => look r j
  end.

Fixpoint same (a b : bytes) : bool :=
  match a, b with
  | [], [] => true | x :: a, y :: b => Nat.eqb x y && same a b | _, _ => false
  end.

(** What can be seen from outside, in order: the host gave a secret, the host
    answered a number, Secret.eq answered, something was erased. *)
Inductive event : Type := Gave | Wiped | Said (k : nat) | Same (b : bool).
Definition trace := list event.

(** [run r e v O]: [e] runs to [v], and [O] is what can be seen. The host can
    give any bytes, and any answer. *)
Inductive run : env -> tm -> val -> trace -> Prop :=
  | R_Unit : forall r, run r Unit VUnit []
  | R_Str : forall r, run r Str (VBuf []) []
  | R_Boo : forall r b, run r (Boo b) (VBoo b) []
  | R_Num : forall r k, run r (Num k) (VNum k) []
  | R_Var : forall r i v, look r i = Some v -> run r (Var i) v []
  | R_Host : forall r bs, run r Host (VBuf bs) [Gave]
  | R_Lend : forall r i bs k, look r i = Some (VBuf bs) -> run r (Lend i) (VNum k) [Said k]
  | R_Eq : forall r i j a b, look r i = Some (VBuf a) -> look r j = Some (VBuf b) ->
      run r (Eq i j) (VBoo (same a b)) [Same (same a b)]
  | R_Erase : forall r e bs O, run r e (VBuf bs) O -> run r (Erase e) VUnit (O ++ [Wiped])
  | R_Drop : forall r e v O, run r e v O -> run r (Drop e) VUnit (O ++ [Wiped])
  | R_Let : forall r a b v w O P, run r a v O -> run (Cons v r) b w P -> run r (Let a b) w (O ++ P)
  | R_LetB : forall r a b v w O P, run r a v O -> run (Cons v r) b w P -> run r (LetB a b) w (O ++ P)
  | R_Lam : forall r b, run r (Lam b) (VClo r b) []
  | R_App : forall r r' f a b v w O P Q, run r f (VClo r' b) O -> run r a v P -> run (Cons v r') b w Q ->
      run r (App f a) w (O ++ P ++ Q)
  | R_Pair : forall r a b v w O P, run r a v O -> run r b w P -> run r (Pair a b) (VPair v w) (O ++ P)
  | R_Split : forall r a b v1 v2 w O P, run r a (VPair v1 v2) O -> run (Cons v2 (Cons v1 r)) b w P ->
      run r (Split a b) w (O ++ P)
  | R_Fst : forall r e v w O, run r e (VPair v w) O -> run r (Fst e) v O
  | R_Snd : forall r e v w O, run r e (VPair v w) O -> run r (Snd e) w O
  | R_Inl : forall r e v O, run r e v O -> run r (Inl e) (VInl v) O
  | R_Inr : forall r e v O, run r e v O -> run r (Inr e) (VInr v) O
  | R_CaseL : forall r e a b v w O P, run r e (VInl v) O -> run (Cons v r) a w P -> run r (Case e a b) w (O ++ P)
  | R_CaseR : forall r e a b v w O P, run r e (VInr v) O -> run (Cons v r) b w P -> run r (Case e a b) w (O ++ P)
  | R_IfT : forall r c a b w O P, run r c (VBoo true) O -> run r a w P -> run r (If c a b) w (O ++ P)
  | R_IfF : forall r c a b w O P, run r c (VBoo false) O -> run r b w P -> run r (If c a b) w (O ++ P)
  (* This reads the length of any buffer, also of a secret. *)
  | R_Len : forall r e bs O, run r e (VBuf bs) O -> run r (Len e) (VNum (length bs)) O
  | R_Copy : forall r e v O, run r e v O -> run r (Copy e) (VPair v v) O.

(** ** Alike but for the secrets *)

(** Two values are the same, but for the bytes of the secrets in them. *)
Inductive alike : val -> val -> ty -> Prop :=
  | A_Unit : alike VUnit VUnit TUnit
  | A_Boo : forall b, alike (VBoo b) (VBoo b) TBool
  | A_Num : forall k, alike (VNum k) (VNum k) TNum
  | A_Str : forall bs, alike (VBuf bs) (VBuf bs) TStr
  | A_Sec : forall a b, alike (VBuf a) (VBuf b) TSec
  | A_Pair : forall v1 v2 w1 w2 A B, alike v1 v2 A -> alike w1 w2 B -> alike (VPair v1 w1) (VPair v2 w2) (TProd A B)
  | A_Inl : forall v1 v2 A B, alike v1 v2 A -> alike (VInl v1) (VInl v2) (TSum A B)
  | A_Inr : forall v1 v2 A B, alike v1 v2 B -> alike (VInr v1) (VInr v2) (TSum A B)
  | A_Clo : forall r1 r2 b G A B u, alike_e r1 r2 G -> ht (mk A false :: G) b B (mk A u :: G) ->
      alike (VClo r1 b) (VClo r2 b) (TArr A B)
with alike_e : env -> env -> ctx -> Prop :=
  | A_Nil : alike_e Nil Nil []
  | A_Cons : forall v1 v2 r1 r2 T u G, alike v1 v2 T -> alike_e r1 r2 G ->
      alike_e (Cons v1 r1) (Cons v2 r2) (mk T u :: G).

(** The first difference between two traces is an answer to the same question. *)
Inductive told : trace -> trace -> Prop :=
  | By_host : forall j k O P, j <> k -> told (Said j :: O) (Said k :: P)
  | By_eq : forall a b O P, a <> b -> told (Same a :: O) (Same b :: P)
  | Later : forall x O P, told O P -> told (x :: O) (x :: P).

Lemma told_more : forall O P, told O P -> forall X Y, told (O ++ X) (P ++ Y).
Proof. induction 1; intros; cbn; constructor; auto. Qed.
Lemma told_after : forall O X Y, told X Y -> told (O ++ X) (O ++ Y).
Proof. induction O; cbn; intros; [assumption|constructor; auto]. Qed.

Definition agree (O P : trace) (v w : val) (T : ty) := (O = P /\ alike v w T) \/ told O P.

Lemma after : forall O X Y v w T, agree X Y v w T -> agree (O ++ X) (O ++ Y) v w T.
Proof. intros O X Y v w T [[-> A]|D]; [left; auto|right; apply told_after, D]. Qed.

Lemma alike_ext : forall G G', ext G G' -> forall r1 r2, alike_e r1 r2 G -> alike_e r1 r2 G'.
Proof. induction 1; intros r1 r2 E; inversion E; subst; constructor; auto. Qed.

Lemma look_alike : forall G r1 r2, alike_e r1 r2 G -> forall i T u v w, nth_error G i = Some (mk T u) ->
  look r1 i = Some v -> look r2 i = Some w -> alike v w T.
Proof.
  induction G as [|x G IH]; intros r1 r2 E [|i] T u v w N L1 L2; inversion E; subst; cbn in *; try discriminate.
  - inversion N; inversion L1; inversion L2; subst; assumption.
  - eauto.
Qed.

Lemma says : forall (X : Type) (x y : X) (q : X -> event) (f : X -> val) (T : ty),
  (forall x y : X, {x = y} + {x <> y}) -> (forall z, alike (f z) (f z) T) ->
  (forall z w, z <> w -> told [q z] [q w]) -> agree [q x] [q y] (f x) (f y) T.
Proof. intros X x y q f T D A N. destruct (D x y) as [->|K]; [left; auto|right; auto]. Qed.

(** One part [e] of the two runs. It ended alike, or an answer told. *)
Ltac part :=
  match goal with
    IH : forall s y O2 G T G', run s ?e y O2 -> _, Q : run ?s ?e _ _, H : ht ?G ?e _ ?G1, E : alike_e _ ?s ?G |- _ =>
      let E1 := fresh "E" in let AL := fresh "AL" in let D := fresh "D" in
      pose proof (alike_ext (ht_ext H) E) as E1; destruct (IH _ _ _ _ _ _ Q E H) as [[<- AL]|D];
      [clear IH Q; try (lazymatch type of AL with alike ?a _ _ => first [is_var a; fail 1 | idtac] end; inversion AL; subst; clear AL)
      |right; solve [apply told_more, D|apply told_after, told_more, D|apply told_after, D|exact D]] end.

(** The main lemma: two runs of one accepted program, from environments that
    are alike, look the same and end alike, or an answer told them apart. *)
Theorem agreement : forall r1 e x O1, run r1 e x O1 -> forall s y O2 G T G', run s e y O2 ->
  alike_e r1 s G -> ht G e T G' -> agree O1 O2 x y T.
Proof.
  induction 1; intros s0 y0 Q0 G T G' R E H'; inversion R; subst; clear R; inversion H'; subst; clear H';
    try solve [left; split; [reflexivity|constructor]];
    try solve [left; split; [reflexivity|eapply look_alike; eauto]];
    try part; try solve [left; split; [reflexivity|first [assumption|constructor; auto]]].
  - apply says with (q := Said) (f := VNum); [apply Nat.eq_dec|constructor|intros; constructor; assumption].
  - apply says with (q := Same) (f := VBoo); [apply bool_dec|constructor|intros; constructor; assumption].
  - (* let *) apply after. eapply IHrun2; [eassumption|constructor; eassumption|eassumption].
  - (* let! *) apply after. eapply IHrun2; [eassumption|constructor; eassumption|eassumption].
  - (* lam *) left. split; [reflexivity|exact (A_Clo (alike_ext (ext_seal G') E) H0)].
  - (* app *) part. apply after, after. eapply IHrun3; [eassumption|constructor; eassumption|eassumption].
  - (* pair *) part. left. split; [reflexivity|constructor; assumption].
  - (* split *) apply after. eapply IHrun2; [eassumption|repeat constructor; eassumption|eassumption].
  - (* case, left *) apply after. eapply IHrun2; [eassumption|constructor; eassumption|eassumption].
  - (* case, right *) apply after. eapply IHrun2; [eassumption|constructor; eassumption|eassumption].
  - (* if, true *) apply after. eapply IHrun2; eassumption.
  - (* if, false *) apply after. eapply IHrun2; eassumption.
Qed.

(** ** What follows *)

(** No secret and no function in a value of this type. *)
Fixpoint plain (T : ty) : bool :=
  match T with
  | TSec | TArr _ _ => false | TProd A B | TSum A B => plain A && plain B | _ => true
  end.

Lemma plain_same : forall v w T, alike v w T -> plain T = true -> v = w.
Proof.
  intros v w T; revert v w; induction T; intros v w A P; inversion A; subst; cbn in P; try discriminate; auto;
    apply andb_prop in P as [P1 P2]; f_equal; auto.
Qed.

Lemma not_told : forall O, ~ told O O.
Proof. induction O as [|x O IH]; intros D; inversion D; subst; auto. Qed.

(** Two finished runs of an accepted closed program, where the host may give
    other secrets: they look the same and give the same plain result, or the
    first difference is an answer of the host or of [Secret.eq]. *)
Theorem noninterference : forall e T v w O P, ht [] e T [] -> plain T = true -> run Nil e v O -> run Nil e w P ->
  (O = P /\ v = w) \/ told O P.
Proof.
  intros e T v w O P H L X Y. destruct (agreement X Y A_Nil H) as [[Q A]|D]; [left|right; exact D].
  split; [exact Q|exact (plain_same A L)].
Qed.

(** So with the same answers, the result is the same. *)
Corollary same_answers_same_result : forall e T v w O, ht [] e T [] -> plain T = true ->
  run Nil e v O -> run Nil e w O -> v = w.
Proof. intros e T v w O H L X Y. destruct (noninterference H L X Y) as [[_ Q]|D]; [exact Q|destruct (not_told D)]. Qed.

(** The same for a function that gets a secret: [a] and [b] are any bytes. *)
Theorem secret_argument : forall e T u v w O P a b, ht [mk TSec false] e T [mk TSec u] -> plain T = true ->
  run (Cons (VBuf a) Nil) e v O -> run (Cons (VBuf b) Nil) e w P -> (O = P /\ v = w) \/ told O P.
Proof.
  intros e T u v w O P a b H L X Y.
  destruct (agreement X Y (A_Cons false (A_Sec a b) A_Nil) H) as [[Q A]|D]; [left|right; exact D].
  split; [exact Q|exact (plain_same A L)].
Qed.

(** No answer in the trace: then nothing at all tells the secrets apart. *)
Fixpoint quiet (t : trace) : Prop :=
  match t with [] => True | Said _ :: _ | Same _ :: _ => False | _ :: t => quiet t end.

Lemma quiet_not_told : forall O P, told O P -> ~ quiet O.
Proof. induction 1; cbn; auto. destruct x; auto. Qed.

Corollary no_answer_no_leak : forall e T v w O P, ht [] e T [] -> plain T = true -> quiet O ->
  run Nil e v O -> run Nil e w P -> O = P /\ v = w.
Proof. intros e T v w O P H L Q X Y. destruct (noninterference H L X Y) as [Z|D]; [exact Z|destruct (quiet_not_told D Q)]. Qed.

(** ** Controls *)

(** [len(key())]: the rules refuse it ([Secret.no_reading]), and for a good
    reason. Two runs look the same and give different results. *)
Theorem len_leaks_short : run Nil (Len Host) (VNum 0) [Gave].
Proof. change 0 with (length (@nil nat)). repeat constructor. Qed.
Theorem len_leaks_long : run Nil (Len Host) (VNum 1) [Gave].
Proof. change 1 with (length [7]). repeat constructor. Qed.

(** [let! (a, b) = (key(), key()) in let q = eq(&a, &b) in ...]: an accepted
    program does tell secrets apart, by the answer of [Secret.eq]. *)
Theorem two_keys : forall a b, run Nil compares (VBoo (same a b)) [Gave; Gave; Same (same a b); Wiped; Wiped].
Proof.
  intros a b. change [Gave; Gave; Same (same a b); Wiped; Wiped]
    with (([Gave] ++ [Gave]) ++ [Same (same a b)] ++ ([] ++ [Wiped]) ++ ([] ++ [Wiped]) ++ []).
  eapply R_Split; [exact (R_Pair (R_Host Nil a) (R_Host Nil b))|]. eapply R_Let; [constructor; reflexivity|].
  eapply R_Let; [eapply R_Erase; constructor; reflexivity|]. eapply R_Let; [eapply R_Drop; constructor; reflexivity|].
  constructor. reflexivity.
Qed.
Theorem eq_tells : told [Gave; Gave; Same true; Wiped; Wiped] [Gave; Gave; Same false; Wiped; Wiped].
Proof. apply Later, Later, By_eq. discriminate. Qed.
