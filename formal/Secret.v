(* SPDX-License-Identifier: MPL-2.0 *)
(* Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * Secret: no secret is lost silently, and a program cannot make one

    A small language with the type Secret. The host gives a secret; the
    program can lend it, compare it, hand it on, and erase it. [no_secret_lost]
    says that a finished run of an accepted program has erased each secret, or
    still has it in its result. [cannot_make_secret] says that without the host
    no accepted program has the type Secret.

    This file is new and separate. It says nothing about, and does not use,
    the refuted preservation statements. The Agda source is
    [experiments/promise/Secret.agda]. What is outside the scope is listed in
    [experiments/promise/SECRET.md]. *)

Require Import Coq.Lists.List Coq.Bool.Bool Coq.Arith.Arith Lia.
Import ListNotations.
Set Implicit Arguments.

Inductive tm : Type :=
  | Unit | Str | Boo (b : bool) | Num (k : nat) | Var (i : nat)
  | Host                        (* an extern function gives a secret *)
  | Lend (i : nat)              (* an extern function borrows one: sign(&k) *)
  | Eq (i j : nat)              (* Secret.eq(&a, &b) *)
  | Erase (e : tm) | Drop (e : tm)
  | Let (a b : tm) | LetB (a b : tm)
  | Split (a b : tm)            (* let! (a, b) = e in ... *)
  | Lam (b : tm) | App (f a : tm)
  | Pair (a b : tm) | Fst (e : tm) | Snd (e : tm)
  | Inl (e : tm) | Inr (e : tm) | Case (e a b : tm) | If (c a b : tm)
  | Len (e : tm) | Copy (e : tm).

Inductive val : Type :=
  | VUnit | VStr | VBoo (b : bool) | VNum (k : nat)
  | VSec (t : nat)              (* the secret with this number *)
  | VPair (a b : val) | VInl (a : val) | VInr (a : val) | VClo (r : env) (b : tm)
with env : Type := Nil | Cons (v : val) (r : env).

Fixpoint look (r : env) (i : nat) : option val :=
  match r, i with
  | Nil, _ => None | Cons v _, 0 => Some v | Cons _ r, S j => look r j
  end.

(** The secrets that a value owns. A function owns none: it cannot use one
    that it did not get as its argument (see [seal]). *)
Fixpoint secs (v : val) : list nat :=
  match v with
  | VSec t => [t] | VPair a b => secs a ++ secs b | VInl a | VInr a => secs a | _ => []
  end.

(** [ev r n e v n' D]: [e] runs to [v]. The host gave the secrets
    [n .. n'-1], and [D] lists the secrets that were erased. The answers of the
    host to [Lend], and of [Eq], are arbitrary, so what is proved holds for
    each answer. *)
Inductive ev : env -> nat -> tm -> val -> nat -> list nat -> Prop :=
  | E_Unit : forall r n, ev r n Unit VUnit n []
  | E_Str : forall r n, ev r n Str VStr n []
  | E_Boo : forall r n b, ev r n (Boo b) (VBoo b) n []
  | E_Num : forall r n k, ev r n (Num k) (VNum k) n []
  | E_Var : forall r n i v, look r i = Some v -> ev r n (Var i) v n []
  | E_Host : forall r n, ev r n Host (VSec n) (S n) []
  | E_Lend : forall r n i t k, look r i = Some (VSec t) -> ev r n (Lend i) (VNum k) n []
  | E_Eq : forall r n i j s t b, look r i = Some (VSec s) -> look r j = Some (VSec t) -> ev r n (Eq i j) (VBoo b) n []
  | E_Erase : forall r n n1 e t D, ev r n e (VSec t) n1 D -> ev r n (Erase e) VUnit n1 (t :: D)
  | E_Drop : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Drop e) VUnit n1 (secs v ++ D)
  | E_Let : forall r n n1 n2 a b v w D1 D2,
      ev r n a v n1 D1 -> ev (Cons v r) n1 b w n2 D2 -> ev r n (Let a b) w n2 (D1 ++ D2)
  | E_LetB : forall r n n1 n2 a b v w D1 D2,
      ev r n a v n1 D1 -> ev (Cons v r) n1 b w n2 D2 -> ev r n (LetB a b) w n2 (D1 ++ D2)
  | E_Lam : forall r n b, ev r n (Lam b) (VClo r b) n []
  | E_App : forall r r' n n1 n2 n3 f a b v w D1 D2 D3,
      ev r n f (VClo r' b) n1 D1 -> ev r n1 a v n2 D2 -> ev (Cons v r') n2 b w n3 D3 ->
      ev r n (App f a) w n3 (D1 ++ D2 ++ D3)
  | E_Pair : forall r n n1 n2 a b v w D1 D2,
      ev r n a v n1 D1 -> ev r n1 b w n2 D2 -> ev r n (Pair a b) (VPair v w) n2 (D1 ++ D2)
  | E_Split : forall r n n1 n2 a b v1 v2 w D1 D2,
      ev r n a (VPair v1 v2) n1 D1 -> ev (Cons v2 (Cons v1 r)) n1 b w n2 D2 -> ev r n (Split a b) w n2 (D1 ++ D2)
  | E_Fst : forall r n n1 e v w D, ev r n e (VPair v w) n1 D -> ev r n (Fst e) v n1 D
  | E_Snd : forall r n n1 e v w D, ev r n e (VPair v w) n1 D -> ev r n (Snd e) w n1 D
  | E_Inl : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Inl e) (VInl v) n1 D
  | E_Inr : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Inr e) (VInr v) n1 D
  | E_CaseL : forall r n n1 n2 e a b v w D1 D2,
      ev r n e (VInl v) n1 D1 -> ev (Cons v r) n1 a w n2 D2 -> ev r n (Case e a b) w n2 (D1 ++ D2)
  | E_CaseR : forall r n n1 n2 e a b v w D1 D2,
      ev r n e (VInr v) n1 D1 -> ev (Cons v r) n1 b w n2 D2 -> ev r n (Case e a b) w n2 (D1 ++ D2)
  | E_IfT : forall r n n1 n2 c a b w D1 D2,
      ev r n c (VBoo true) n1 D1 -> ev r n1 a w n2 D2 -> ev r n (If c a b) w n2 (D1 ++ D2)
  | E_IfF : forall r n n1 n2 c a b w D1 D2,
      ev r n c (VBoo false) n1 D1 -> ev r n1 b w n2 D2 -> ev r n (If c a b) w n2 (D1 ++ D2)
  | E_Len : forall r n n1 e D k, ev r n e VStr n1 D -> ev r n (Len e) (VNum k) n1 D
  | E_Copy : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Copy e) (VPair v v) n1 D.

(** ** The judgment *)
Inductive ty : Type := TUnit | TBool | TNum | TStr | TSec | TArr (A B : ty) | TProd (A B : ty) | TSum (A B : ty).

(** A value of this type can own a secret. *)
Fixpoint sec (T : ty) : bool :=
  match T with TSec => true | TProd A B | TSum A B => sec A || sec B | _ => false end.

Record entry := mk { e_ty : ty; e_used : bool }.
Definition ctx := list entry.

(** A binder of a function, a [case] arm or a pair has to be used if its value
    can own a secret. *)
Definition ends (A : ty) (u : bool) := u = true \/ sec A = false.

Fixpoint mark (G : ctx) (i : nat) : ctx :=
  match G, i with
  | [], _ => [] | mk T _ :: G, 0 => mk T true :: G | x :: G, S j => x :: mark G j
  end.

(** What the body of a function sees of the context: each variable counts as
    used, so it can neither take nor lend a secret from outside. *)
Definition seal (G : ctx) : ctx := map (fun x => mk (e_ty x) true) G.

(** Branches agree on an entry that can own a secret. *)
Inductive join : ctx -> ctx -> ctx -> Prop :=
  | J_nil : join [] [] []
  | J_cons : forall T u1 u2 G1 G2 G, (u1 = u2 \/ sec T = false) -> join G1 G2 G ->
      join (mk T u1 :: G1) (mk T u2 :: G2) (mk T (u1 || u2) :: G).

Inductive ht : ctx -> tm -> ty -> ctx -> Prop :=
  | T_Unit : forall G, ht G Unit TUnit G
  | T_Str : forall G, ht G Str TStr G
  | T_Boo : forall G b, ht G (Boo b) TBool G
  | T_Num : forall G k, ht G (Num k) TNum G
  | T_Once : forall G i T, nth_error G i = Some (mk T false) -> ht G (Var i) T (mark G i)
  | T_Many : forall G i T u, nth_error G i = Some (mk T u) -> sec T = false -> ht G (Var i) T G
  | T_Host : forall G, ht G Host TSec G
  | T_Lend : forall G i, nth_error G i = Some (mk TSec false) -> ht G (Lend i) TNum G
  | T_Eq : forall G i j, nth_error G i = Some (mk TSec false) -> nth_error G j = Some (mk TSec false) -> ht G (Eq i j) TBool G
  | T_Erase : forall G G1 e, ht G e TSec G1 -> ht G (Erase e) TUnit G1
  | T_Drop : forall G G1 e T, ht G e T G1 -> ht G (Drop e) TUnit G1
  (* [let] cannot bind a secret, or a value that can own one. *)
  | T_Let : forall G G1 G2 a b A B u, ht G a A G1 -> sec A = false ->
      ht (mk A false :: G1) b B (mk A u :: G2) -> ht G (Let a b) B G2
  | T_LetB : forall G G1 G2 a b A B, ht G a A G1 ->
      ht (mk A false :: G1) b B (mk A true :: G2) -> ht G (LetB a b) B G2
  | T_Lam : forall G b A B u, ht (mk A false :: seal G) b B (mk A u :: seal G) -> ends A u -> ht G (Lam b) (TArr A B) G
  | T_App : forall G G1 G2 f a A B, ht G f (TArr A B) G1 -> ht G1 a A G2 -> ht G (App f a) B G2
  | T_Pair : forall G G1 G2 a b A B, ht G a A G1 -> ht G1 b B G2 -> ht G (Pair a b) (TProd A B) G2
  | T_Split : forall G G1 G2 a b A B T ua ub, ht G a (TProd A B) G1 ->
      ht (mk B false :: mk A false :: G1) b T (mk B ub :: mk A ua :: G2) -> ends A ua -> ends B ub ->
      ht G (Split a b) T G2
  | T_Fst : forall G G1 e A B, ht G e (TProd A B) G1 -> sec B = false -> ht G (Fst e) A G1
  | T_Snd : forall G G1 e A B, ht G e (TProd A B) G1 -> sec A = false -> ht G (Snd e) B G1
  | T_Inl : forall G G1 e A B, ht G e A G1 -> ht G (Inl e) (TSum A B) G1
  | T_Inr : forall G G1 e A B, ht G e B G1 -> ht G (Inr e) (TSum A B) G1
  | T_Case : forall G G1 Ga Gb G2 e a b A B T ua ub, ht G e (TSum A B) G1 ->
      ht (mk A false :: G1) a T (mk A ua :: Ga) -> ends A ua ->
      ht (mk B false :: G1) b T (mk B ub :: Gb) -> ends B ub ->
      join Ga Gb G2 -> ht G (Case e a b) T G2
  | T_If : forall G G1 Ga Gb G2 c a b T, ht G c TBool G1 ->
      ht G1 a T Ga -> ht G1 b T Gb -> join Ga Gb G2 -> ht G (If c a b) T G2
  | T_Len : forall G G1 e, ht G e TStr G1 -> ht G (Len e) TNum G1
  | T_Copy : forall G G1 e T, ht G e T G1 -> sec T = false -> ht G (Copy e) (TProd T T) G1.

(** ** No silent loss *)
Inductive vt : val -> ty -> Prop :=
  | O_Unit : vt VUnit TUnit
  | O_Str : vt VStr TStr
  | O_Boo : forall b, vt (VBoo b) TBool
  | O_Num : forall k, vt (VNum k) TNum
  | O_Sec : forall t, vt (VSec t) TSec
  | O_Pair : forall a b A B, vt a A -> vt b B -> vt (VPair a b) (TProd A B)
  | O_Inl : forall a A B, vt a A -> vt (VInl a) (TSum A B)
  | O_Inr : forall a A B, vt a B -> vt (VInr a) (TSum A B)
  | O_Clo : forall r b G A B u, et r G -> ht (mk A false :: G) b B (mk A u :: G) -> ends A u -> vt (VClo r b) (TArr A B)
with et : env -> ctx -> Prop :=
  | O_Nil : et Nil []
  | O_Cons : forall v r T u G, vt v T -> et r G -> et (Cons v r) (mk T u :: G).

(** A value of a type that cannot own a secret owns none. *)
Lemma clean : forall v T, vt v T -> sec T = false -> forall t, ~ In t (secs v).
Proof.
  fix IH 3. intros v T H. destruct H; cbn; intros S0 s M; try discriminate; try exact M.
  - apply orb_false_elim in S0 as [X Y]. apply in_app_or in M as [M|M]; [exact (IH _ _ H X s M)|exact (IH _ _ H0 Y s M)].
  - apply orb_false_elim in S0 as [X Y]. exact (IH _ _ H X s M).
  - apply orb_false_elim in S0 as [X Y]. exact (IH _ _ H Y s M).
Qed.

(** [G'] is [G] after some uses. *)
Inductive ext : ctx -> ctx -> Prop :=
  | X_nil : ext [] []
  | X_cons : forall T u u' G G', (u = true -> u' = true) -> ext G G' -> ext (mk T u :: G) (mk T u' :: G').

(** Secret [t] is on a variable that was used up between [G] and [G']. *)
Inductive took : ctx -> ctx -> env -> nat -> Prop :=
  | K_here : forall T G G' v r t, In t (secs v) -> took (mk T false :: G) (mk T true :: G') (Cons v r) t
  | K_there : forall x y G G' v r t, took G G' r t -> took (x :: G) (y :: G') (Cons v r) t.

Lemma ext_refl : forall G, ext G G.
Proof. induction G as [|[]]; constructor; auto. Qed.
Lemma ext_trans : forall G1 G2, ext G1 G2 -> forall G3, ext G2 G3 -> ext G1 G3.
Proof. induction 1; intros G3 H'; inversion H'; subst; constructor; auto. Qed.
Lemma ext_tl : forall x y G G', ext (x :: G) (y :: G') -> ext G G'.
Proof. intros x y G G' H; inversion H; auto. Qed.
Lemma ext_mark : forall G i, ext G (mark G i).
Proof. induction G as [|[] G IH]; intros [|i]; cbn; constructor; auto using ext_refl. Qed.
Lemma ext_seal : forall G, ext G (seal G).
Proof. induction G as [|[] G IH]; cbn; constructor; auto. Qed.
Lemma ext_join : forall Ga Gb G2, join Ga Gb G2 -> ext Ga G2 /\ ext Gb G2.
Proof.
  induction 1 as [|T u1 u2 G1 G2 G H J [IH1 IH2]]; split; constructor; auto; intros ->; auto using orb_true_r.
Qed.

Lemma ht_ext : forall G e T G', ht G e T G' -> ext G G'.
Proof.
  induction 1; repeat match goal with J : join _ _ _ |- _ => apply ext_join in J as [? _] end;
    eauto 6 using ext_refl, ext_mark, ext_trans, ext_tl.
Qed.

Lemma et_ext : forall G G', ext G G' -> forall r, et r G -> et r G'.
Proof. induction 1; intros r E; inversion E; subst; constructor; auto. Qed.

Lemma took_refl : forall G r t, ~ took G G r t.
Proof. intros G r t H. remember G as G' in H at 2. induction H; [inversion HeqG'|inversion HeqG'; subst; auto]. Qed.

Lemma took_split : forall G G' r t, took G G' r t -> forall G1, ext G G1 -> ext G1 G' ->
  took G G1 r t \/ took G1 G' r t.
Proof.
  induction 1; intros G1 X Y; inversion X; subst; inversion Y; subst.
  - destruct u'; [left|right]; constructor; assumption.
  - match goal with A : ext G ?g, B : ext ?g G' |- _ => destruct (IHtook g A B) end; [left|right]; constructor; assumption.
Qed.

(** What an arm did not use, the join calls used only when it owns no secret. *)
Lemma took_join : forall Ga Gb G2, join Ga Gb G2 -> forall G r t, et r G2 -> took G G2 r t ->
  (ext G Ga -> took G Ga r t) /\ (ext G Gb -> took G Gb r t).
Proof.
  induction 1 as [|T u1 u2 G1 G2 G' H J IH]; intros G r t E K; [inversion K|].
  inversion E; subst. inversion K; subst.
  - split; intros X; inversion X; subst;
      (destruct H as [->|N]; [|exfalso; eapply clean; eauto]);
      match goal with Q : true = _ |- _ => rewrite orb_diag in Q; subst end; constructor; assumption.
  - match goal with T : took _ G' _ _, E' : et _ G' |- _ => destruct (IH _ _ _ E' T) as [L R] end.
    split; intros X; inversion X; subst; constructor; auto.
Qed.

Lemma look_ok : forall r G, et r G -> forall i T u v, nth_error G i = Some (mk T u) -> look r i = Some v -> vt v T.
Proof.
  intros r G E. induction G as [|x G IH] in r, E |- *; intros [|i] T u v N L; inversion E; subst; cbn in *; try discriminate.
  - inversion N; inversion L; subst; auto.
  - eauto.
Qed.

Lemma took_mark : forall G i r v t, took G (mark G i) r t -> look r i = Some v -> In t (secs v).
Proof.
  induction G as [|[T u] G IH]; intros [|i] r v t K L; cbn in K; inversion K; subst; cbn in L; eauto.
  - inversion L; subst; assumption.
  - exfalso. eapply took_refl; eassumption.
Qed.

Lemma ev_grows : forall r n e v n' D, ev r n e v n' D -> n <= n'.
Proof. induction 1; lia. Qed.

(** The host gave [t] during the run, or [t] came in on a variable the run used up. *)
Definition owed (n n' : nat) (G G' : ctx) (r : env) (t : nat) := (n <= t < n') \/ took G G' r t.
Definition paid (n n' : nat) (G G' : ctx) (r : env) (D : list nat) (v : val) :=
  forall t, owed n n' G G' r t -> In t D \/ In t (secs v).

Lemma nothing_owed : forall n G r D v, paid n n G G r D v.
Proof. intros n G r D v t [H|H]; [lia|destruct (took_refl H)]. Qed.

Lemma owed_split : forall n n1 n2 G G1 G2 r t, owed n n2 G G2 r t -> ext G G1 -> ext G1 G2 ->
  owed n n1 G G1 r t \/ owed n1 n2 G1 G2 r t.
Proof.
  unfold owed. intros n n1 n2 G G1 G2 r t [H|H] X Y.
  - destruct (lt_dec t n1); [left; left; lia|right; left; lia].
  - destruct (took_split H X Y); auto.
Qed.

Lemma under : forall n n' x y G G' v r t, owed n n' G G' r t -> owed n n' (x :: G) (y :: G') (Cons v r) t.
Proof. intros n n' x y G G' v r t [H|H]; [left; exact H|right; constructor; exact H]. Qed.

(** A secret on a bound value is owed by the body that ends the binding. *)
Lemma bound : forall v n n' A u G G' r t, ends A u -> vt v A -> In t (secs v) ->
  owed n n' (mk A false :: G) (mk A u :: G') (Cons v r) t.
Proof. intros v n n' A u G G' r t [->|N] V M; [right; constructor; exact M|destruct (clean V N t M)]. Qed.

(** One part of a run, then the rest. *)
Lemma chain : forall n n1 n2 G G1 G2 r D1 D2 v w, paid n n1 G G1 r D1 v ->
  (forall t, In t (secs v) \/ owed n1 n2 G1 G2 r t -> In t D2 \/ In t (secs w)) ->
  ext G G1 -> ext G1 G2 -> paid n n2 G G2 r (D1 ++ D2) w.
Proof.
  intros n n1 n2 G G1 G2 r D1 D2 v w K1 K2 X Y t O. rewrite in_app_iff.
  destruct (owed_split n1 O X Y) as [O1|O2]; [destruct (K1 t O1) as [|M]; [tauto|]|];
    [destruct (K2 t (or_introl M))|destruct (K2 t (or_intror O2))]; tauto.
Qed.

(** The main lemma: whatever is owed was erased, or is still on the result. *)
Theorem conservation : forall r n e v n' D, ev r n e v n' D ->
  forall G T G', et r G -> ht G e T G' -> vt v T /\ paid n n' G G' r D v.
Proof.
  induction 1; intros G T G' E H'; inversion H'; subst; clear H';
    try (split; [solve [constructor]|apply nothing_owed]).
  - (* once *) split; [eapply look_ok; eauto|]. intros t [K|K]; [lia|right; eapply took_mark; eauto].
  - (* many *) split; [eapply look_ok; eauto|apply nothing_owed].
  - (* host *) split; [constructor|]. intros t [K|K]; [right; left; lia|destruct (took_refl K)].
  - (* erase *) destruct (IHev _ _ _ E H2) as [_ K]. split; [constructor|].
    intros s O. destruct (K s O) as [M|[M|[]]]; left; cbn; auto.
  - (* drop *) destruct (IHev _ _ _ E H2) as [_ K]. split; [constructor|].
    intros s O. left. apply in_or_app. destruct (K s O); auto.
  - (* let *) destruct (IHev1 _ _ _ E H3) as [V K1]. pose proof (ht_ext H3) as X.
    destruct (IHev2 _ _ _ (O_Cons false V (et_ext X E)) H8) as [W K2]. split; [exact W|].
    eapply chain with (w := w); [exact K1| |exact X|exact (ext_tl (ht_ext H8))].
    intros t [M|O]; [destruct (clean V H5 t M)|apply K2, under, O].
  - (* let! *) destruct (IHev1 _ _ _ E H4) as [V K1]. pose proof (ht_ext H4) as X.
    destruct (IHev2 _ _ _ (O_Cons false V (et_ext X E)) H7) as [W K2]. split; [exact W|].
    eapply chain with (w := w); [exact K1| |exact X|exact (ext_tl (ht_ext H7))].
    intros t [M|O]; [apply K2; right; constructor; exact M|apply K2, under, O].
  - (* lam *) split; [econstructor; [apply (et_ext (ext_seal G')); exact E|eassumption|assumption]|apply nothing_owed].
  - (* app *) destruct (IHev1 _ _ _ E H5) as [F K1]. pose proof (ht_ext H5) as X. pose proof (ht_ext H8) as Y.
    destruct (IHev2 _ _ _ (et_ext X E) H8) as [V K2]. inversion F; subst.
    match goal with E0 : et r' ?G0, B0 : ht (_ :: ?G0) b _ _, N0 : ends _ _ |- _ =>
      destruct (IHev3 _ _ _ (O_Cons false V E0) B0) as [W K3]; split; [exact W|];
      assert (P : forall t, owed n n2 G G' r t -> In t (D1 ++ D2 ++ D3) \/ In t (secs w));
        [intros t O; repeat rewrite in_app_iff; destruct (owed_split n1 O X Y) as [O1|O2];
          [destruct (K1 t O1) as [|[]]; tauto|destruct (K2 t O2) as [|M]; [tauto|]];
          assert (O3 : owed n2 n3 (mk A false :: G0) (mk A u :: G0) (Cons v r') t) by (eapply bound; eassumption); destruct (K3 t O3); tauto|] end.
    intros t [O|O]; [|apply P; right; exact O].
    destruct (lt_dec t n2); [apply P; left; lia|]. repeat rewrite in_app_iff. destruct (K3 t); [left; lia|tauto|tauto].
  - (* pair *) destruct (IHev1 _ _ _ E H4) as [V K1]. pose proof (ht_ext H4) as X.
    destruct (IHev2 _ _ _ (et_ext X E) H7) as [W K2]. split; [constructor; assumption|].
    eapply chain with (w := (VPair v w)); [exact K1| |exact X|exact (ht_ext H7)].
    intros t [M|O]; cbn; rewrite in_app_iff; [tauto|destruct (K2 t O); tauto].
  - (* split *) destruct (IHev1 _ _ _ E H3) as [P K1]. pose proof (ht_ext H3) as X. inversion P; subst.
    match goal with V1 : vt v1 A, V2 : vt v2 B |- _ =>
      destruct (IHev2 _ _ _ (O_Cons false V2 (O_Cons false V1 (et_ext X E))) H4) as [W K2]; split; [exact W|];
      eapply chain with (w := w); [exact K1| |exact X|exact (ext_tl (ext_tl (ht_ext H4)))];
      intros t [M|O]; [cbn in M; apply in_app_or in M as [M|M]|];
      [apply K2, under; eapply bound; [exact H6|exact V1|exact M]|apply K2; eapply bound; [exact H9|exact V2|exact M]|apply K2, under, under, O] end.
  - (* fst *) destruct (IHev _ _ _ E H1) as [P K]. inversion P; subst. split; [assumption|].
    intros t O. destruct (K t O) as [|M]; [tauto|]. cbn in M. apply in_app_or in M as [M|M]; [tauto|].
    match goal with W : vt w B |- _ => destruct (clean W H3 t M) end.
  - (* snd *) destruct (IHev _ _ _ E H1) as [P K]. inversion P; subst. split; [assumption|].
    intros t O. destruct (K t O) as [|M]; [tauto|]. cbn in M. apply in_app_or in M as [M|M]; [|tauto].
    match goal with V : vt v A |- _ => destruct (clean V H3 t M) end.
  - (* inl *) destruct (IHev _ _ _ E H2) as [V K]. split; [constructor; exact V|exact K].
  - (* inr *) destruct (IHev _ _ _ E H2) as [V K]. split; [constructor; exact V|exact K].
  - (* case, left *) destruct (IHev1 _ _ _ E H4) as [P K1]. inversion P; subst. pose proof (ht_ext H4) as X.
    pose proof (ext_tl (ht_ext H5)) as X2. destruct (ext_join H12) as [X3 _]. pose proof (ext_trans X2 X3) as Y.
    match goal with V : vt v A |- _ => destruct (IHev2 _ _ _ (O_Cons false V (et_ext X E)) H5) as [W K2];
      split; [exact W|]; eapply chain with (w := w); [exact K1| |exact X|exact Y];
      intros t [M|[O|O]]; [apply K2; eapply bound; [exact H6|exact V|exact M]|apply K2; left; exact O|] end.
    apply K2. right. constructor. exact (proj1 (took_join H12 (et_ext (ext_trans X Y) E) O) X2).
  - (* case, right *) destruct (IHev1 _ _ _ E H4) as [P K1]. inversion P; subst. pose proof (ht_ext H4) as X.
    pose proof (ext_tl (ht_ext H8)) as X2. destruct (ext_join H12) as [_ X3]. pose proof (ext_trans X2 X3) as Y.
    match goal with V : vt v B |- _ => destruct (IHev2 _ _ _ (O_Cons false V (et_ext X E)) H8) as [W K2];
      split; [exact W|]; eapply chain with (w := w); [exact K1| |exact X|exact Y];
      intros t [M|[O|O]]; [apply K2; eapply bound; [exact H11|exact V|exact M]|apply K2; left; exact O|] end.
    apply K2. right. constructor. exact (proj2 (took_join H12 (et_ext (ext_trans X Y) E) O) X2).
  - (* if, true *) destruct (IHev1 _ _ _ E H4) as [_ K1]. pose proof (ht_ext H4) as X.
    pose proof (ht_ext H6) as X2. destruct (ext_join H10) as [X3 _]. pose proof (ext_trans X2 X3) as Y.
    destruct (IHev2 _ _ _ (et_ext X E) H6) as [W K2]. split; [exact W|]. eapply chain with (w := w); [exact K1| |exact X|exact Y].
    intros t [[]|[O|O]]; apply K2; [left; exact O|right].
    exact (proj1 (took_join H10 (et_ext (ext_trans X Y) E) O) X2).
  - (* if, false *) destruct (IHev1 _ _ _ E H4) as [_ K1]. pose proof (ht_ext H4) as X.
    pose proof (ht_ext H9) as X2. destruct (ext_join H10) as [_ X3]. pose proof (ext_trans X2 X3) as Y.
    destruct (IHev2 _ _ _ (et_ext X E) H9) as [W K2]. split; [exact W|]. eapply chain with (w := w); [exact K1| |exact X|exact Y].
    intros t [[]|[O|O]]; apply K2; [left; exact O|right].
    exact (proj2 (took_join H10 (et_ext (ext_trans X Y) E) O) X2).
  - (* len *) destruct (IHev _ _ _ E H2) as [_ K]. split; [constructor|exact K].
  - (* copy *) destruct (IHev _ _ _ E H1) as [V K]. split; [constructor; assumption|].
    intros t O. cbn. rewrite in_app_iff. destruct (K t O); tauto.
Qed.

(** In a finished run of a closed program, each secret that the host gave was
    erased, or is still on the result. *)
Theorem no_secret_lost : forall e T v n D, ht [] e T [] -> ev Nil 0 e v n D ->
  forall t, t < n -> In t D \/ In t (secs v).
Proof. intros e T v n D H E t L. destruct (conservation E O_Nil H) as [_ K]. apply K. left; lia. Qed.

(** [main] cannot give a secret. So a finished run has erased each one. *)
Corollary all_secrets_erased : forall e T v n D, ht [] e T [] -> sec T = false -> ev Nil 0 e v n D ->
  forall t, t < n -> In t D.
Proof.
  intros e T v n D H N E t L. destruct (conservation E O_Nil H) as [V K].
  destruct (K t) as [|M]; [left; lia|assumption|destruct (clean V N t M)].
Qed.

(** The same for a function that the host calls with a value, which may hold
    secrets: the function hands on or erases each one. *)
Theorem argument_not_lost : forall b A B u x v n n' D, ht [mk A false] b B [mk A u] -> ends A u -> vt x A ->
  ev (Cons x Nil) n b v n' D -> forall t, In t (secs x) -> In t D \/ In t (secs v).
Proof.
  intros b A B u x v n n' D H N X E t M. destruct (conservation E (O_Cons false X O_Nil) H) as [_ K].
  apply K. eapply bound; [exact N|exact X|exact M].
Qed.

(** ** A program cannot make a secret *)

(** The program never calls a host function that gives a secret. *)
Fixpoint hostless (e : tm) : Prop :=
  match e with
  | Host => False
  | Erase e | Drop e | Lam e | Fst e | Snd e | Inl e | Inr e | Len e | Copy e => hostless e
  | Let a b | LetB a b | App a b | Pair a b | Split a b => hostless a /\ hostless b
  | Case e a b | If e a b => hostless e /\ hostless a /\ hostless b
  | _ => True
  end.

(** Read each type as a statement, and Secret as the false one. Each typing
    rule but [T_Host] keeps to this reading. *)
Fixpoint means (T : ty) : Prop :=
  match T with
  | TSec => False
  | TArr A B => means A -> means B | TProd A B => means A /\ means B | TSum A B => means A \/ means B
  | _ => True
  end.
Fixpoint all (G : ctx) : Prop := match G with [] => True | x :: G => means (e_ty x) /\ all G end.

Lemma all_ext : forall G G', ext G G' -> all G -> all G'.
Proof. induction 1; cbn; tauto. Qed.
Lemma all_nth : forall G i x, nth_error G i = Some x -> all G -> means (e_ty x).
Proof. induction G; intros [|i] x N A; cbn in *; try discriminate; [inversion N; subst; tauto|apply (IHG i); tauto]. Qed.

Theorem meaning : forall G e T G', ht G e T G' -> hostless e -> all G -> means T.
Proof.
  induction 1; cbn; intros P A0;
    try match goal with N : nth_error _ _ = Some (mk ?T _) |- means ?T => exact (all_nth _ _ N A0) end;
    repeat match goal with H : ht ?G0 _ _ ?G1, Q : all ?G0 |- _ =>
      lazymatch goal with _ : all G1 |- _ => fail | _ => pose proof (all_ext (ht_ext H) Q) end end;
    try pose proof (all_ext (ext_seal _) A0); cbn in *; tauto.
Qed.

(** No accepted program that never calls the host has the type Secret. *)
Theorem cannot_make_secret : forall e G', ht [] e TSec G' -> ~ hostless e.
Proof. intros e G' H P. exact (meaning H P I). Qed.

(** Every secret in a value, also what a function captured. *)
Fixpoint in_v (v : val) : list nat :=
  match v with
  | VSec t => [t] | VPair a b => in_v a ++ in_v b | VInl a | VInr a => in_v a | VClo r _ => in_e r | _ => []
  end
with in_e (r : env) : list nat := match r with Nil => [] | Cons v r => in_v v ++ in_e r end.

Lemma secs_in : forall v t, In t (secs v) -> In t (in_v v).
Proof. induction v; cbn; intros x M; auto; try contradiction. apply in_app_or in M; apply in_or_app; intuition. Qed.
Lemma look_in : forall r i v t, look r i = Some v -> In t (in_v v) -> In t (in_e r).
Proof.
  induction r using env_ind; intros [|i] w t L M; cbn in *; try discriminate; apply in_or_app;
    [inversion L; subst; auto|eauto].
Qed.

(** This needs no types: it holds for each run, also of a refused program. *)
Theorem origin : forall r n e v n' D, ev r n e v n' D ->
  forall t, In t (in_v v) \/ In t D -> n <= t < n' \/ In t (in_e r).
Proof.
  induction 1; intros x M;
    repeat match goal with H : ev _ ?a _ _ ?b _ |- _ =>
      lazymatch goal with _ : a <= b |- _ => fail | _ => pose proof (ev_grows H) end end;
    repeat match goal with IH : forall t, _ -> _ \/ _ |- _ => specialize (IH x) end;
    cbn in *; repeat rewrite in_app_iff in *.
  all: try solve [intuition lia].
  - destruct M as [M|[]]. right. eapply look_in; eauto.
  - assert (Q : In x (secs v) -> In x (in_v v)) by apply secs_in. intuition lia.
Qed.

(** No function in the value calls the host for a secret. *)
Fixpoint hostless_v (v : val) : Prop :=
  match v with
  | VPair a b => hostless_v a /\ hostless_v b | VInl a | VInr a => hostless_v a
  | VClo r b => hostless_e r /\ hostless b | _ => True
  end
with hostless_e (r : env) : Prop := match r with Nil => True | Cons v r => hostless_v v /\ hostless_e r end.

Lemma look_hostless : forall r i v, look r i = Some v -> hostless_e r -> hostless_v v.
Proof. induction r using env_ind; intros [|i] w L H; cbn in *; try discriminate; [inversion L; subst; tauto|apply (IHr i); tauto]. Qed.

Theorem none_given : forall r n e v n' D, ev r n e v n' D -> hostless e -> hostless_e r -> n' = n /\ hostless_v v.
Proof.
  induction 1; cbn in *; intros P R; try tauto;
    try solve [split; [reflexivity|eapply look_hostless; eauto]];
    repeat match goal with
    | Q : _ /\ _ |- _ => destruct Q
    | IH : ?A -> _, Q : ?A |- _ => specialize (IH Q)
    | IH : _ /\ _ -> _ |- _ => specialize (IH ltac:(split; [assumption|try split; assumption]))
    end; subst; auto.
Qed.

(** If the program does not call the host for one, then each secret in its
    result, and each that it erased, was there when it started. *)
Theorem secrets_were_there : forall r n e v n' D t, ev r n e v n' D -> hostless e -> hostless_e r ->
  In t (in_v v) \/ In t D -> In t (in_e r).
Proof. intros r n e v n' D t E P R M. destruct (none_given E P R) as [-> _]. destruct (origin E t M); [lia|assumption]. Qed.

(** A closed one has none at all, anywhere in its result. *)
Corollary no_secret_appears : forall n e v n' D t, ev Nil n e v n' D -> hostless e -> ~ (In t (in_v v) \/ In t D).
Proof. intros n e v n' D t E P M. exact (secrets_were_there t E P I M). Qed.

(** ** The programs it is for *)
Ltac inv := repeat (match goal with
  | H : ht _ ?e _ _ |- _ => lazymatch e with _ _ => idtac | _ _ _ => idtac | Host => idtac | Unit => idtac | Str => idtac | _ => fail end;
      inversion H; subst; clear H
  | H : nth_error _ _ = Some _ |- _ => cbn in H; inversion H; subst; clear H
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : join (_ :: _) _ _ |- _ => inversion H; subst; clear H
  | H : ends _ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  end; cbn in *; try discriminate).

(** [let k = key() in ...] *)
Theorem flexible_refused : forall b G T G', ~ ht G (Let Host b) T G'.
Proof. intros b G T G' H. inversion H; subst. match goal with K : ht _ Host _ _ |- _ => inversion K; subst end. discriminate. Qed.
(** [let! k = key() in 0] *)
Theorem forgotten_refused : forall G T G', ~ ht G (LetB Host (Num 0)) T G'.
Proof. intros G T G' H. inv. Qed.
(** [let! k = key() in (fn x -> 0)(k)] *)
Theorem passed_refused : forall G T G', ~ ht G (LetB Host (App (Lam (Num 0)) (Var 0))) T G'.
Proof. intros G T G' H. inv. Qed.
(** [let! k = key() in fst((1, k))] *)
Theorem other_part_refused : forall G T G', ~ ht G (LetB Host (Fst (Pair (Num 1) (Var 0)))) T G'.
Proof. intros G T G' H. inv. Qed.
(** [let! k = key() in if true then erase(k) else ()] *)
Theorem one_branch_refused : forall G T G', ~ ht G (LetB Host (If (Boo true) (Erase (Var 0)) Unit)) T G'.
Proof. intros G T G' H. inv. Qed.
(** [let! k = key() in let u = erase(k) in sign(&k)] *)
Theorem late_lend_refused : forall G T G', ~ ht G (LetB Host (Let (Erase (Var 0)) (Lend 1))) T G'.
Proof. intros G T G' H. inv. Qed.
(** [let! k = key() in let f = fn x -> sign(&k) in ...] *)
Theorem captured_refused : forall b G T G', ~ ht G (LetB Host (Let (Lam (Lend 1)) b)) T G'.
Proof.
  intros b G T G' H. inversion H; subst. match goal with K : ht _ (Let _ _) _ _ |- _ => inversion K; subst end.
  match goal with K : ht _ (Lam _) _ _ |- _ => inversion K; subst end.
  match goal with K : ht _ (Lend _) _ _ |- _ => inversion K; subst end. discriminate.
Qed.
(** [let! k = key() in (erase(k), erase(k))] *)
Theorem twice_refused : forall G T G', ~ ht G (LetB Host (Pair (Erase (Var 0)) (Erase (Var 0)))) T G'.
Proof. intros G T G' H. inv. Qed.
(** [erase("text")], [len(key())], [copy(key())] *)
Theorem no_conversion : forall G T G', ~ ht G (Erase Str) T G'.
Proof. intros G T G' H. inv. Qed.
Theorem no_reading : forall G T G', ~ ht G (Len Host) T G'.
Proof. intros G T G' H. inv. Qed.
Theorem no_copy : forall G T G', ~ ht G (Copy Host) T G'.
Proof. intros G T G' H. inv. Qed.

(** [let! k = key() in let n = sign(&k) in let u = erase(k) in n] *)
Definition signs : tm := LetB Host (Let (Lend 0) (Let (Erase (Var 1)) (Var 1))).
Theorem signs_accepted : forall G, ht G signs TNum G.
Proof.
  intros G. eapply T_LetB; [constructor|]. eapply T_Let; [constructor; reflexivity|reflexivity|].
  eapply T_Let; [constructor; apply T_Once; reflexivity|reflexivity|]. eapply T_Many; reflexivity.
Qed.
Theorem signs_runs : forall k, ev Nil 0 signs (VNum k) 1 [0].
Proof.
  intros k. change [0] with (@nil nat ++ [] ++ [0] ++ []). eapply E_LetB; [constructor|].
  eapply E_Let; [econstructor; reflexivity|]. eapply E_Let; repeat constructor.
Qed.
(** [let! (a, b) = (key(), key()) in let q = eq(&a, &b) in let u = erase(a) in let w = drop(b) in q] *)
Definition compares : tm := Split (Pair Host Host) (Let (Eq 1 0) (Let (Erase (Var 2)) (Let (Drop (Var 2)) (Var 2)))).
Theorem compares_accepted : forall G, ht G compares TBool G.
Proof.
  intros G. eapply T_Split; [repeat econstructor| |left; reflexivity|left; reflexivity].
  eapply T_Let; [constructor; reflexivity|reflexivity|]. eapply T_Let; [constructor; apply T_Once; reflexivity|reflexivity|].
  eapply T_Let; [eapply T_Drop; apply T_Once; reflexivity|reflexivity|]. eapply T_Many; reflexivity.
Qed.

(** The control: the account does see the loss in a refused program. The host
    gives one secret, nothing erases it, and the result has none. *)
Theorem forgotten_loses : ev Nil 0 (LetB Host (Num 0)) (VNum 0) 1 [].
Proof. change (@nil nat) with (@nil nat ++ []). eapply E_LetB; constructor. Qed.
Theorem passed_loses : ev Nil 0 (LetB Host (App (Lam (Num 0)) (Var 0))) (VNum 0) 1 [].
Proof.
  change (@nil nat) with (@nil nat ++ ([] ++ [] ++ [])). eapply E_LetB; [constructor|].
  eapply E_App; [constructor|constructor; reflexivity|constructor].
Qed.
