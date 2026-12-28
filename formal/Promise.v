(* SPDX-License-Identifier: MPL-2.0 *)
(* Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * Promise: a judgment in which [let] is flexible and [let!] is strict

    A context entry is (type, used, promised). A judgment also says where in
    its result a promise may sit. [let] ends used OR not promised; [let!]
    ends used. An arrow is marked with the promises its argument may carry
    and the promises its result may carry.

    The judgment is stated for ANY notion of promise [P] that can answer one
    question, [Mem p l]: may there be a promise at place [l] of the value?
    Two instances: [bool] (the whole value, yes or no) and [tree] (a promise
    for each part). [no_silent_loss] is proved once, for all of them.

    This file is new and separate. It says nothing about, and does not use,
    the refuted preservation statements. Outside its scope: regions, borrows,
    effects, recursion, lists and runs that do not finish. The Agda twin is
    [experiments/promise/Promise.agda]. *)

Require Import Coq.Lists.List Coq.Bool.Bool Coq.Arith.Arith Lia.
Import ListNotations.
Set Implicit Arguments.

(** A place in a value: [false] is the left part (or [inl]), [true] the right. *)
Definition place := list bool.

Inductive tm : Type :=
  | Unit | Boo (b : bool) | Num (k : nat) | New | Var (i : nat)
  | Let (a b : tm) | LetB (a b : tm)
  | Lam (b : tm) | App (f a : tm)
  | Pair (a b : tm) | Fst (e : tm) | Snd (e : tm)
  | Inl (e : tm) | Inr (e : tm) | Case (e a b : tm) | If (c a b : tm)
  | Cat (a b : tm) | Len (e : tm) | Succ (e : tm)
  | Drop (e : tm) | Copy (e : tm).

(** ** What happens at run time: each [let!] puts a numbered token on its value *)

Inductive val : Type :=
  | VUnit (ts : list nat) | VBoo (ts : list nat) (b : bool) | VNum (ts : list nat) (k : nat)
  | VStr (ts : list nat)
  | VPair (ts : list nat) (a b : val) | VInl (ts : list nat) (a : val) | VInr (ts : list nat) (a : val)
  | VClo (ts : list nat) (r : env) (b : tm)
with env : Type := Nil | Cons (v : val) (r : env).

Fixpoint look (r : env) (i : nat) : option val :=
  match r, i with
  | Nil, _ => None | Cons v _, 0 => Some v | Cons _ r, S j => look r j
  end.

Definition root (v : val) : list nat :=
  match v with
  | VUnit ts | VBoo ts _ | VNum ts _ | VStr ts | VPair ts _ _ | VInl ts _ | VInr ts _ | VClo ts _ _ => ts
  end.

Definition tag (t : nat) (v : val) : val :=
  match v with
  | VUnit ts => VUnit (t :: ts) | VBoo ts b => VBoo (t :: ts) b | VNum ts k => VNum (t :: ts) k
  | VStr ts => VStr (t :: ts) | VPair ts a b => VPair (t :: ts) a b
  | VInl ts a => VInl (t :: ts) a | VInr ts a => VInr (t :: ts) a | VClo ts r b => VClo (t :: ts) r b
  end.

(** Every token on a value. *)
Fixpoint toks (v : val) : list nat :=
  match v with
  | VPair ts a b => ts ++ toks a ++ toks b
  | VInl ts a | VInr ts a => ts ++ toks a
  | VUnit ts | VBoo ts _ | VNum ts _ | VStr ts | VClo ts _ _ => ts
  end.

(** Token [t] sits at place [l] of [v]. *)
Fixpoint At (v : val) (l : place) (t : nat) : Prop :=
  match l with
  | [] => In t (root v)
  | d :: l' => match v, d with
      | VPair _ a _, false => At a l' t | VPair _ _ b, true => At b l' t
      | VInl _ a, false => At a l' t | VInr _ a, true => At a l' t
      | _, _ => False
      end
  end.

(** [ev r n e v n' D]: [e] runs to [v]. The tokens [n .. n'-1] were made, and
    [D] lists the tokens whose promise was met by an explicit use: [drop], an
    operation, a test, a call of the value, or taking it apart. *)
Inductive ev : env -> nat -> tm -> val -> nat -> list nat -> Prop :=
  | E_Unit : forall r n, ev r n Unit (VUnit []) n []
  | E_Boo : forall r n b, ev r n (Boo b) (VBoo [] b) n []
  | E_Num : forall r n k, ev r n (Num k) (VNum [] k) n []
  | E_New : forall r n, ev r n New (VStr []) n []
  | E_Var : forall r n i v, look r i = Some v -> ev r n (Var i) v n []
  | E_Let : forall r n n1 n2 a b v w D1 D2,
      ev r n a v n1 D1 -> ev (Cons v r) n1 b w n2 D2 -> ev r n (Let a b) w n2 (D1 ++ D2)
  | E_LetB : forall r n n1 n2 a b v w D1 D2,
      ev r n a v n1 D1 -> ev (Cons (tag n1 v) r) (S n1) b w n2 D2 ->
      ev r n (LetB a b) w n2 (D1 ++ D2)
  | E_Lam : forall r n b, ev r n (Lam b) (VClo [] r b) n []
  | E_App : forall r r' n n1 n2 n3 f a b ts v w D1 D2 D3,
      ev r n f (VClo ts r' b) n1 D1 -> ev r n1 a v n2 D2 -> ev (Cons v r') n2 b w n3 D3 ->
      ev r n (App f a) w n3 (ts ++ D1 ++ D2 ++ D3)
  | E_Pair : forall r n n1 n2 a b v w D1 D2,
      ev r n a v n1 D1 -> ev r n1 b w n2 D2 -> ev r n (Pair a b) (VPair [] v w) n2 (D1 ++ D2)
  | E_Fst : forall r n n1 e ts v w D, ev r n e (VPair ts v w) n1 D -> ev r n (Fst e) v n1 (ts ++ D)
  | E_Snd : forall r n n1 e ts v w D, ev r n e (VPair ts v w) n1 D -> ev r n (Snd e) w n1 (ts ++ D)
  | E_Inl : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Inl e) (VInl [] v) n1 D
  | E_Inr : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Inr e) (VInr [] v) n1 D
  | E_CaseL : forall r n n1 n2 e a b ts v w D1 D2,
      ev r n e (VInl ts v) n1 D1 -> ev (Cons v r) n1 a w n2 D2 -> ev r n (Case e a b) w n2 (ts ++ D1 ++ D2)
  | E_CaseR : forall r n n1 n2 e a b ts v w D1 D2,
      ev r n e (VInr ts v) n1 D1 -> ev (Cons v r) n1 b w n2 D2 -> ev r n (Case e a b) w n2 (ts ++ D1 ++ D2)
  | E_IfT : forall r n n1 n2 c a b ts w D1 D2,
      ev r n c (VBoo ts true) n1 D1 -> ev r n1 a w n2 D2 -> ev r n (If c a b) w n2 (ts ++ D1 ++ D2)
  | E_IfF : forall r n n1 n2 c a b ts w D1 D2,
      ev r n c (VBoo ts false) n1 D1 -> ev r n1 b w n2 D2 -> ev r n (If c a b) w n2 (ts ++ D1 ++ D2)
  | E_Cat : forall r n n1 n2 a b v w D1 D2,
      ev r n a v n1 D1 -> ev r n1 b w n2 D2 -> ev r n (Cat a b) (VStr []) n2 (toks v ++ toks w ++ D1 ++ D2)
  | E_Len : forall r n n1 e v D k, ev r n e v n1 D -> ev r n (Len e) (VNum [] k) n1 (toks v ++ D)
  | E_Succ : forall r n n1 e ts k D, ev r n e (VNum ts k) n1 D -> ev r n (Succ e) (VNum [] (S k)) n1 (ts ++ D)
  | E_Drop : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Drop e) (VUnit []) n1 (toks v ++ D)
  | E_Copy : forall r n n1 e v D, ev r n e v n1 D -> ev r n (Copy e) (VPair [] v v) n1 D.

(** ** The judgment *)
Inductive ty (P : Type) : Type :=
  | TUnit | TBool | TNum | TStr
  | TArr (A : ty P) (m : P) (B : ty P) (q : P)  (* m: on the argument. q: on the result. *)
  | TProd (A B : ty P) | TSum (A B : ty P).

Fixpoint lin (P : Type) (T : ty P) : bool :=
  match T with TStr _ => true | TProd A B | TSum A B => lin A || lin B | _ => false end.

Record entry (P : Type) := mk { e_ty : ty P; e_used : bool; e_prom : P }.
Definition ctx (P : Type) := list (entry P).

Definition none (P : Type) (Mem : P -> place -> Prop) (p : P) := forall l, ~ Mem p l.
Definition le (P : Type) (Mem : P -> place -> Prop) (p q : P) := forall l, Mem p l -> Mem q l.
(** [inside d p q]: a promise at [l] of the part is one at [d :: l] of the whole. *)
Definition inside (P : Type) (Mem : P -> place -> Prop) (d : bool) (p q : P) := forall l, Mem p l -> Mem q (d :: l).
Definition part (P : Type) (Mem : P -> place -> Prop) (d : bool) (p q : P) := forall l, Mem p (d :: l) -> Mem q l.
Definition no_part (P : Type) (Mem : P -> place -> Prop) (d : bool) (p : P) := forall l, ~ Mem p (d :: l).

(** [let] ends used or not promised. The binder of a function or of a [case]
    arm also has to be used when its type is linear. *)
Definition let_ends (P : Type) (Mem : P -> place -> Prop) (u : bool) (p : P) := u = true \/ none Mem p.
Definition arm_ends (P : Type) (Mem : P -> place -> Prop) (A : ty P) (u : bool) (p : P) := u = true \/ (none Mem p /\ lin A = false).

Fixpoint mark (P : Type) (G : ctx P) (i : nat) : ctx P :=
  match G, i with
  | [], _ => [] | mk T _ p :: G, 0 => mk T true p :: G | x :: G, S j => x :: mark G j
  end.

(** Branches agree on a promised entry, and may differ on any other. *)
Inductive join (P : Type) (Mem : P -> place -> Prop) : ctx P -> ctx P -> ctx P -> Prop :=
  | J_nil : join Mem [] [] []
  | J_cons : forall T u1 u2 p G1 G2 G, (u1 = u2 \/ none Mem p) -> join Mem G1 G2 G ->
      join Mem (mk T u1 p :: G1) (mk T u2 p :: G2) (mk T (u1 || u2) p :: G).

(** [ht G e T q G']: a promise can sit in the value of [e] only where [q] says. *)
Inductive ht (P : Type) (Mem : P -> place -> Prop) : ctx P -> tm -> ty P -> P -> ctx P -> Prop :=
  | T_Unit : forall G q, ht Mem G Unit (TUnit P) q G
  | T_Boo : forall G b q, ht Mem G (Boo b) (TBool P) q G
  | T_Num : forall G k q, ht Mem G (Num k) (TNum P) q G
  | T_New : forall G q, ht Mem G New (TStr P) q G
  | T_Once : forall G i T p q, nth_error G i = Some (mk T false p) -> le Mem p q -> ht Mem G (Var i) T q (mark G i)
  | T_Many : forall G i T u p q, nth_error G i = Some (mk T u p) -> none Mem p -> lin T = false -> ht Mem G (Var i) T q G
  | T_Let : forall G G1 G2 a b A B p q u, ht Mem G a A p G1 ->
      ht Mem (mk A false p :: G1) b B q (mk A u p :: G2) -> let_ends Mem u p -> ht Mem G (Let a b) B q G2
  | T_LetB : forall G G1 G2 a b A B p m q, ht Mem G a A p G1 -> le Mem p m -> Mem m [] ->
      ht Mem (mk A false m :: G1) b B q (mk A true m :: G2) -> ht Mem G (LetB a b) B q G2
  | T_Lam : forall G b A m B q u r, ht Mem (mk A false m :: G) b B q (mk A u m :: G) -> arm_ends Mem A u m ->
      ht Mem G (Lam b) (TArr A m B q) r G
  | T_App : forall G G1 G2 f a A m B q p q', ht Mem G f (TArr A m B q) p G1 -> ht Mem G1 a A m G2 -> le Mem q q' ->
      ht Mem G (App f a) B q' G2
  | T_Pair : forall G G1 G2 a b A B p1 p2 q, ht Mem G a A p1 G1 -> ht Mem G1 b B p2 G2 ->
      inside Mem false p1 q -> inside Mem true p2 q -> ht Mem G (Pair a b) (TProd A B) q G2
  | T_Fst : forall G G1 e A B p q, ht Mem G e (TProd A B) p G1 -> lin B = false -> no_part Mem true p ->
      part Mem false p q -> ht Mem G (Fst e) A q G1
  | T_Snd : forall G G1 e A B p q, ht Mem G e (TProd A B) p G1 -> lin A = false -> no_part Mem false p ->
      part Mem true p q -> ht Mem G (Snd e) B q G1
  | T_Inl : forall G G1 e A B p q, ht Mem G e A p G1 -> inside Mem false p q -> ht Mem G (Inl e) (TSum A B) q G1
  | T_Inr : forall G G1 e A B p q, ht Mem G e B p G1 -> inside Mem true p q -> ht Mem G (Inr e) (TSum A B) q G1
  | T_Case : forall G G1 Ga Gb G2 e a b A B T p pa pb q ua ub, ht Mem G e (TSum A B) p G1 ->
      part Mem false p pa -> part Mem true p pb ->
      ht Mem (mk A false pa :: G1) a T q (mk A ua pa :: Ga) -> arm_ends Mem A ua pa ->
      ht Mem (mk B false pb :: G1) b T q (mk B ub pb :: Gb) -> arm_ends Mem B ub pb ->
      join Mem Ga Gb G2 -> ht Mem G (Case e a b) T q G2
  | T_If : forall G G1 Ga Gb G2 c a b T p q, ht Mem G c (TBool P) p G1 ->
      ht Mem G1 a T q Ga -> ht Mem G1 b T q Gb -> join Mem Ga Gb G2 -> ht Mem G (If c a b) T q G2
  | T_Cat : forall G G1 G2 a b p1 p2 q, ht Mem G a (TStr P) p1 G1 -> ht Mem G1 b (TStr P) p2 G2 -> ht Mem G (Cat a b) (TStr P) q G2
  | T_Len : forall G G1 e p q, ht Mem G e (TStr P) p G1 -> ht Mem G (Len e) (TNum P) q G1
  | T_Succ : forall G G1 e p q, ht Mem G e (TNum P) p G1 -> ht Mem G (Succ e) (TNum P) q G1
  | T_Drop : forall G G1 e T p q, ht Mem G e T p G1 -> lin T = true -> ht Mem G (Drop e) (TUnit P) q G1
  | T_Copy : forall G G1 e T p q, ht Mem G e T p G1 -> lin T = false -> none Mem p -> ht Mem G (Copy e) (TProd T T) q G1.

(** ** Soundness: no silent loss *)

(** Every token on [v] is at a place that [p] admits. *)
Definition cov (P : Type) (Mem : P -> place -> Prop) (p : P) (v : val) := forall l t, At v l t -> Mem p l.

Inductive vt (P : Type) (Mem : P -> place -> Prop) : val -> ty P -> Prop :=
  | O_Unit : forall ts, vt Mem (VUnit ts) (TUnit P)
  | O_Boo : forall ts b, vt Mem (VBoo ts b) (TBool P)
  | O_Num : forall ts k, vt Mem (VNum ts k) (TNum P)
  | O_Str : forall ts, vt Mem (VStr ts) (TStr P)
  | O_Pair : forall ts a b A B, vt Mem a A -> vt Mem b B -> vt Mem (VPair ts a b) (TProd A B)
  | O_Inl : forall ts a A B, vt Mem a A -> vt Mem (VInl ts a) (TSum A B)
  | O_Inr : forall ts a A B, vt Mem a B -> vt Mem (VInr ts a) (TSum A B)
  | O_Clo : forall ts r b G A m B q u, et Mem r G -> ht Mem (mk A false m :: G) b B q (mk A u m :: G) ->
      arm_ends Mem A u m -> vt Mem (VClo ts r b) (TArr A m B q)
with et (P : Type) (Mem : P -> place -> Prop) : env -> ctx P -> Prop :=
  | O_Nil : et Mem Nil []
  | O_Cons : forall v r T u p G, vt Mem v T -> cov Mem p v -> et Mem r G -> et Mem (Cons v r) (mk T u p :: G).

(** [G'] is [G] after some uses. *)
Inductive ext (P : Type) : ctx P -> ctx P -> Prop :=
  | X_nil : ext [] []
  | X_cons : forall T u u' p G G', (u = true -> u' = true) -> ext G G' -> ext (mk T u p :: G) (mk T u' p :: G').

(** Token [t] is on a variable that was used up between [G] and [G']. *)
Inductive took (P : Type) : ctx P -> ctx P -> env -> nat -> Prop :=
  | K_here : forall T p G G' v r t, In t (toks v) -> took (mk T false p :: G) (mk T true p :: G') (Cons v r) t
  | K_there : forall x y G G' v r t, took G G' r t -> took (x :: G) (y :: G') (Cons v r) t.

Lemma toks_At : forall v t, In t (toks v) -> exists l, At v l t.
Proof. 
  fix IH 1. intros v t H.
  destruct v as [ts|ts b|ts k|ts|ts a b|ts a|ts a|ts r b]; cbn [toks] in H.
  1-4, 8: exists []; exact H.
  - apply in_app_or in H as [H|H]; [exists []; exact H|].
    apply in_app_or in H as [H|H]; apply IH in H as [l H]; [exists (false :: l)|exists (true :: l)]; exact H.
  - apply in_app_or in H as [H|H]; [exists []; exact H|]. apply IH in H as [l H]; exists (false :: l); exact H.
  - apply in_app_or in H as [H|H]; [exists []; exact H|]. apply IH in H as [l H]; exists (true :: l); exact H.
Qed.

Lemma none_toks : forall (P : Type) (Mem : P -> place -> Prop),
  forall p v t, none Mem p -> cov Mem p v -> In t (toks v) -> False.
Proof. intros P Mem p v t N C H. apply toks_At in H as [l H]. exact (N l (C l t H)). Qed.

Lemma cov_le : forall (P : Type) (Mem : P -> place -> Prop),
  forall p q v, cov Mem p v -> le Mem p q -> cov Mem q v.
Proof. intros P Mem. unfold cov, le; eauto. Qed.

Lemma cov_plain : forall (P : Type) (Mem : P -> place -> Prop),
  forall q v, (forall l t, ~ At v l t) -> cov Mem q v.
Proof. intros P Mem q v H l t A. destruct (H l t A). Qed.

Lemma cov_tag : forall (P : Type) (Mem : P -> place -> Prop),
  forall p m v t, cov Mem p v -> le Mem p m -> Mem m [] -> cov Mem m (tag t v).
Proof. intros P Mem p m v t C L R [|d l] s H; [exact R|].
  apply L, (C (d :: l) s). destruct v; destruct d; exact H.
Qed.

Lemma toks_tag : forall t s v, s = t \/ In s (toks v) -> In s (toks (tag t v)).
Proof.  intros t s v H. destruct v; cbn in *; intuition. Qed.

Lemma vt_tag : forall (P : Type) (Mem : P -> place -> Prop),
  forall v T t, vt Mem v T -> vt Mem (tag t v) T.
Proof. intros P Mem v T t H. destruct H; cbn; econstructor; eauto. Qed.

Lemma ext_refl : forall (P : Type),
  forall (G : ctx P), ext G G.
Proof. intros P. induction G as [|[]]; constructor; auto. Qed.
Lemma ext_trans : forall (P : Type),
  forall (G1 G2 : ctx P), ext G1 G2 -> forall G3, ext G2 G3 -> ext G1 G3.
Proof. intros P. induction 1; intros G3 H'; inversion H'; subst; constructor; auto. Qed.
Lemma ext_tl : forall (P : Type),
  forall x y (G G' : ctx P), ext (x :: G) (y :: G') -> ext G G'.
Proof. intros P x y G G' H; inversion H; auto. Qed.
Lemma ext_mark : forall (P : Type),
  forall (G : ctx P) i, ext G (mark G i).
Proof. intros P. induction G as [|[] G IH]; intros [|i]; cbn; constructor; auto using ext_refl. Qed.
Lemma ext_join : forall (P : Type) (Mem : P -> place -> Prop),
  forall Ga Gb G2, join Mem Ga Gb G2 -> ext Ga G2 /\ ext Gb G2.
Proof.
  intros P Mem.
  induction 1 as [|T u1 u2 p G1 G2 G H J [IH1 IH2]]; split; constructor; auto;
    intros ->; auto using orb_true_r.
Qed.

Lemma ht_ext : forall (P : Type) (Mem : P -> place -> Prop),
  forall G e T q G', ht Mem G e T q G' -> ext G G'.
Proof.
  intros P Mem.
  induction 1; eauto using ext_refl, ext_mark, ext_trans, ext_tl.
  - apply ext_join in H6 as [H6 _]. eauto using ext_trans, ext_tl.
  - apply ext_join in H2 as [H2 _]. eauto using ext_trans.
Qed.

Lemma et_ext : forall (P : Type) (Mem : P -> place -> Prop),
  forall G G', ext G G' -> forall r, et Mem r G -> et Mem r G'.
Proof. intros P Mem. induction 1; intros r E; inversion E; subst; constructor; auto. Qed.

Lemma took_refl : forall (P : Type),
  forall (G : ctx P) r t, took G G r t -> False.
Proof. intros P G r t H. remember G as G' in H at 2. induction H; [inversion HeqG'|inversion HeqG'; subst; auto]. Qed.

Lemma took_split : forall (P : Type),
  forall (G G' : ctx P) r t, took G G' r t -> forall G1, ext G G1 -> ext G1 G' ->
  took G G1 r t \/ took G1 G' r t.
Proof. intros P.
  induction 1; intros G1 X Y; inversion X; subst; inversion Y; subst.
  - destruct u'; [left|right]; constructor; assumption.
  - match goal with A : ext G ?g, B : ext ?g G' |- _ => destruct (IHtook g A B) end; [left|right]; constructor; assumption.
Qed.

(** What an arm of a branch did not use, the join can only call used when
    nothing was promised there. *)
Lemma took_join : forall (P : Type) (Mem : P -> place -> Prop),
  forall Ga Gb G2, join Mem Ga Gb G2 -> forall G r t, et Mem r G2 -> took G G2 r t ->
  (ext G Ga -> took G Ga r t) /\ (ext G Gb -> took G Gb r t).
Proof.
  intros P Mem.
  induction 1 as [|T u1 u2 p G1 G2 G' H J IH]; intros G r t E K; [inversion K|].
  inversion E; subst. inversion K; subst.
  - split; intros X; inversion X; subst;
      (destruct H as [->|N]; [|exfalso; eauto using none_toks]);
      match goal with Q : true = _ |- _ => rewrite orb_diag in Q; subst end; constructor; assumption.
  - match goal with T : took _ G' _ _, E' : et Mem _ G' |- _ => destruct (IH _ _ _ E' T) as [L R] end.
    split; intros X; inversion X; subst; constructor; auto.
Qed.

Lemma look_ok : forall (P : Type) (Mem : P -> place -> Prop),
  forall r G, et Mem r G -> forall i T u p v, nth_error G i = Some (mk T u p) -> look r i = Some v ->
  vt Mem v T /\ cov Mem p v.
Proof. intros P Mem r G E. induction G as [|x G IH] in r, E |- *; intros [|i] T u p v N L; inversion E; subst; cbn in *; try discriminate.
  - inversion N; inversion L; subst; auto.
  - eauto.
Qed.

Lemma took_mark : forall (P : Type),
  forall (G : ctx P) i r v t, took G (mark G i) r t -> look r i = Some v -> In t (toks v).
Proof. intros P.
  induction G as [|[T u p] G IH]; intros [|i] r v t K L; cbn in K; inversion K; subst; cbn in L; eauto.
  - inversion L; subst; assumption.
  - exfalso; eauto using took_refl.
Qed.

Lemma ev_grows : forall r n e v n' D, ev r n e v n' D -> n <= n'.
Proof.  induction 1; lia. Qed.

(** [t] was made during the run, or came in on a variable the run used up. *)
Definition owed (P : Type) (n n' : nat) (G G' : ctx P) (r : env) (t : nat) := (n <= t < n') \/ took G G' r t.

Lemma owed_split : forall (P : Type),
  forall n n1 n2 (G G1 G2 : ctx P) r t, owed n n2 G G2 r t -> ext G G1 -> ext G1 G2 ->
  owed n n1 G G1 r t \/ owed n1 n2 G1 G2 r t.
Proof. intros P.
  unfold owed. intros n n1 n2 G G1 G2 r t [H|H] X Y.
  - destruct (lt_dec t n1); [left; left; lia|right; left; lia].
  - destruct (took_split H X Y); auto.
Qed.

Ltac norm := repeat match goal with
  | H : In _ (_ ++ _) |- _ => apply in_app_or in H
  | |- _ => progress cbn [toks app] in *
  | |- context [In _ (_ ++ _)] => rewrite in_app_iff
  end.
Ltac fin := norm; repeat rewrite in_app_iff; tauto.

(** The main lemma: whatever is owed was met, or is still on the result. *)
Theorem conservation : forall (P : Type) (Mem : P -> place -> Prop),
  forall r n e v n' D, ev r n e v n' D ->
  forall G T q G', et Mem r G -> ht Mem G e T q G' ->
  vt Mem v T /\ cov Mem q v /\ forall t, owed n n' G G' r t -> In t D \/ In t (toks v).
Proof.
  intros P Mem.
  assert (Z : forall n (G : ctx P) r t, owed n n G G r t -> False)
    by (intros n G r t [H|H]; [lia|eauto using took_refl]).
  induction 1; intros G T q G' E H'; inversion H'; subst; clear H'.
  1-4: (split; [constructor|split; [apply cov_plain; intros [|[] l] t At0; exact At0|intros t K; destruct (Z _ _ _ _ K)]]).
  - (* once *) match goal with N : nth_error _ _ = _ |- _ => destruct (look_ok E _ N H) as [V C] end.
    split; [exact V|split; [eauto using cov_le|]]. intros t [K|K]; [lia|right; eauto using took_mark].
  - (* many *) match goal with N : nth_error _ _ = _ |- _ => destruct (look_ok E _ N H) as [V C] end.
    split; [exact V|split]; [|intros t K; destruct (Z _ _ _ _ K)].
    intros l t At0. match goal with N : none Mem _ |- _ => destruct (N l (C l t At0)) end.
  - (* let *)
    destruct (IHev1 _ _ _ _ E H3) as (V & C & K1). pose proof (ht_ext H3) as X1. pose proof (ext_tl (ht_ext H5)) as X2.
    destruct (IHev2 _ _ _ _ (O_Cons false V C (et_ext X1 E)) H5) as (W & C2 & K2).
    split; [exact W|split; [exact C2|]]. intros t O. rewrite in_app_iff.
    destruct (owed_split n1 O X1 X2) as [O1|O2].
    + destruct (K1 t O1) as [|M]; [tauto|].
      destruct H9 as [->|N]; [|exfalso; eauto using none_toks].
      destruct (K2 t) as [|]; [right; constructor; exact M|tauto|tauto].
    + destruct (K2 t) as [|]; [destruct O2; [left; assumption|right; constructor; assumption]|tauto|tauto].
  - (* let! *)
    destruct (IHev1 _ _ _ _ E H3) as (V & C & K1). pose proof (ht_ext H3) as X1. pose proof (ext_tl (ht_ext H10)) as X2.
    pose proof (cov_tag n1 C H4 H6) as C'.
    destruct (IHev2 _ _ _ _ (O_Cons false (vt_tag n1 V) C' (et_ext X1 E)) H10) as (W & C2 & K2).
    split; [exact W|split; [exact C2|]]. intros t O. rewrite in_app_iff.
    destruct (owed_split n1 O X1 X2) as [O1|O2].
    + destruct (K1 t O1) as [|M]; [tauto|].
      destruct (K2 t) as [|]; [right; constructor; apply toks_tag; tauto|tauto|tauto].
    + destruct O2 as [O2|O2].
      * destruct (Nat.eq_dec t n1) as [->|Q].
        -- destruct (K2 n1) as [|]; [right; constructor; apply toks_tag; tauto|tauto|tauto].
        -- destruct (K2 t) as [|]; [left; lia|tauto|tauto].
      * destruct (K2 t) as [|]; [right; constructor; assumption|tauto|tauto].
  - (* lam *) split; [econstructor; eassumption|split; [apply cov_plain; intros [|[] l] t At0; exact At0|intros t K; destruct (Z _ _ _ _ K)]].
  - (* app *)
    destruct (IHev1 _ _ _ _ E H4) as (V & _ & K1). pose proof (ht_ext H4) as X1. pose proof (ht_ext H6) as X2.
    destruct (IHev2 _ _ _ _ (et_ext X1 E) H6) as (V2 & C2 & K2).
    inversion V; subst.
    match goal with E0 : et Mem r' ?G0, B0 : ht Mem (_ :: ?G0) b _ _ _, N0 : arm_ends Mem _ _ _ |- _ =>
      destruct (IHev3 _ _ _ _ (O_Cons false V2 C2 E0) B0) as (W & C3 & K3); destruct N0 as [->|[N _]] end;
    (split; [exact W|split; [eauto using cov_le|]]; intros t O; repeat rewrite in_app_iff).
    + assert (Q : In t (toks v) -> In t D3 \/ In t (toks w)) by (intros M; apply K3; right; constructor; exact M).
      destruct (Nat.le_gt_cases n2 t); [destruct (lt_dec t n3); [destruct (K3 t); [left; lia|tauto|tauto]|]|].
      all: assert (O' : owed n n2 G G' r t) by (destruct O; [left; lia|right; assumption]);
        destruct (owed_split n1 O' X1 X2) as [O1|O2]; [destruct (K1 t O1); cbn in *; tauto|destruct (K2 t O2); tauto].
    + destruct (Nat.le_gt_cases n2 t); [destruct (lt_dec t n3); [destruct (K3 t); [left; lia|tauto|tauto]|]|].
      all: assert (O' : owed n n2 G G' r t) by (destruct O; [left; lia|right; assumption]);
        destruct (owed_split n1 O' X1 X2) as [O1|O2]; [destruct (K1 t O1); cbn in *; tauto|
          destruct (K2 t O2); [tauto|exfalso; eauto using none_toks]].
  - (* pair *)
    destruct (IHev1 _ _ _ _ E H3) as (V & C & K1). pose proof (ht_ext H3) as X1. pose proof (ht_ext H4) as X2.
    destruct (IHev2 _ _ _ _ (et_ext X1 E) H4) as (W & C2 & K2).
    split; [constructor; assumption|split].
    + intros [|[] l] t At0; cbn in At0; [destruct At0|apply H10; eauto|apply H6; eauto].
    + intros t O. destruct (owed_split n1 O X1 X2) as [O1|O2]; [destruct (K1 t O1)|destruct (K2 t O2)]; fin.
  - (* fst *)
    destruct (IHev _ _ _ _ E H1) as (V & C & K). inversion V; subst.
    split; [assumption|split]; [intros l t At0; apply H5, (C (false :: l) t At0)|].
    intros t O. destruct (K t O) as [|M]; [fin|]. norm. destruct M as [M|M]; [tauto|]. norm. destruct M as [M|M]; [tauto|].
    exfalso. apply toks_At in M as [l M]. exact (H3 l (C (true :: l) t M)).
  - (* snd *)
    destruct (IHev _ _ _ _ E H1) as (V & C & K). inversion V; subst.
    split; [assumption|split]; [intros l t At0; apply H5, (C (true :: l) t At0)|].
    intros t O. destruct (K t O) as [|M]; [fin|]. norm. destruct M as [M|M]; [tauto|]. norm. destruct M as [M|M]; [|tauto].
    exfalso. apply toks_At in M as [l M]. exact (H3 l (C (false :: l) t M)).
  - (* inl *) destruct (IHev _ _ _ _ E H1) as (V & C & K). split; [constructor; assumption|split; [|exact K]].
    intros [|[] l] t At0; cbn in At0; try destruct At0; apply H3; eauto.
  - (* inr *) destruct (IHev _ _ _ _ E H1) as (V & C & K). split; [constructor; assumption|split; [|exact K]].
    intros [|[] l] t At0; cbn in At0; try destruct At0; apply H3; eauto.
  - (* case, left *)
    destruct (IHev1 _ _ _ _ E H4) as (V & C & K1). inversion V; subst.
    pose proof (ht_ext H4) as X1. pose proof (ext_tl (ht_ext H7)) as X2. destruct (ext_join H15) as [X3 _].
    assert (C' : cov Mem pa v) by (intros l t At0; apply H5, (C (false :: l) t At0)).
    match goal with V0 : vt Mem v A |- _ => destruct (IHev2 _ _ _ _ (O_Cons false V0 C' (et_ext X1 E)) H7) as (W & C2 & K2) end.
    split; [exact W|split; [exact C2|]]. intros t O. repeat rewrite in_app_iff.
    destruct (owed_split n1 O X1 (ext_trans X2 X3)) as [O1|O2].
    + destruct (K1 t O1) as [|M]; [tauto|]. norm. destruct M as [|M]; [tauto|].
      destruct H8 as [->|[N _]]; [|exfalso; eauto using none_toks].
      destruct (K2 t); [right; constructor; exact M|tauto|tauto].
    + destruct (K2 t); [|tauto|tauto]. destruct O2 as [|O2]; [left; assumption|right; constructor].
      exact (proj1 (took_join H15 (et_ext (ext_trans X1 (ext_trans X2 X3)) E) O2) X2).
  - (* case, right *)
    destruct (IHev1 _ _ _ _ E H4) as (V & C & K1). inversion V; subst.
    pose proof (ht_ext H4) as X1. pose proof (ext_tl (ht_ext H10)) as X2. destruct (ext_join H15) as [_ X3].
    assert (C' : cov Mem pb v) by (intros l t At0; apply H6, (C (true :: l) t At0)).
    match goal with V0 : vt Mem v B |- _ => destruct (IHev2 _ _ _ _ (O_Cons false V0 C' (et_ext X1 E)) H10) as (W & C2 & K2) end.
    split; [exact W|split; [exact C2|]]. intros t O. repeat rewrite in_app_iff.
    destruct (owed_split n1 O X1 (ext_trans X2 X3)) as [O1|O2].
    + destruct (K1 t O1) as [|M]; [tauto|]. norm. destruct M as [|M]; [tauto|].
      destruct H14 as [->|[N _]]; [|exfalso; eauto using none_toks].
      destruct (K2 t); [right; constructor; exact M|tauto|tauto].
    + destruct (K2 t); [|tauto|tauto]. destruct O2 as [|O2]; [left; assumption|right; constructor].
      exact (proj2 (took_join H15 (et_ext (ext_trans X1 (ext_trans X2 X3)) E) O2) X2).
  - (* if, true *)
    destruct (IHev1 _ _ _ _ E H4) as (V & C & K1). pose proof (ht_ext H4) as X1. pose proof (ht_ext H6) as X2.
    destruct (ext_join H11) as [X3 _]. destruct (IHev2 _ _ _ _ (et_ext X1 E) H6) as (W & C2 & K2).
    split; [exact W|split; [exact C2|]]. intros t O. repeat rewrite in_app_iff.
    destruct (owed_split n1 O X1 (ext_trans X2 X3)) as [O1|O2]; [destruct (K1 t O1); cbn in *; tauto|].
    destruct (K2 t); [|tauto|tauto]. destruct O2 as [|O2]; [left; assumption|right].
    exact (proj1 (took_join H11 (et_ext (ext_trans X1 (ext_trans X2 X3)) E) O2) X2).
  - (* if, false *)
    destruct (IHev1 _ _ _ _ E H4) as (V & C & K1). pose proof (ht_ext H4) as X1. pose proof (ht_ext H10) as X2.
    destruct (ext_join H11) as [_ X3]. destruct (IHev2 _ _ _ _ (et_ext X1 E) H10) as (W & C2 & K2).
    split; [exact W|split; [exact C2|]]. intros t O. repeat rewrite in_app_iff.
    destruct (owed_split n1 O X1 (ext_trans X2 X3)) as [O1|O2]; [destruct (K1 t O1); cbn in *; tauto|].
    destruct (K2 t); [|tauto|tauto]. destruct O2 as [|O2]; [left; assumption|right].
    exact (proj2 (took_join H11 (et_ext (ext_trans X1 (ext_trans X2 X3)) E) O2) X2).
  - (* cat *)
    destruct (IHev1 _ _ _ _ E H4) as (V & C & K1). pose proof (ht_ext H4) as X1. pose proof (ht_ext H8) as X2.
    destruct (IHev2 _ _ _ _ (et_ext X1 E) H8) as (W & C2 & K2).
    split; [constructor|split; [apply cov_plain; intros [|[] l] t At0; exact At0|]].
    intros t O. destruct (owed_split n1 O X1 X2) as [O1|O2]; [destruct (K1 t O1)|destruct (K2 t O2)]; fin.
  - (* len *) destruct (IHev _ _ _ _ E H2) as (V & C & K).
    split; [constructor|split; [apply cov_plain; intros [|[] l] t At0; exact At0|]]. intros t O. destruct (K t O); fin.
  - (* succ *) destruct (IHev _ _ _ _ E H2) as (V & C & K).
    split; [constructor|split; [apply cov_plain; intros [|[] l] t At0; exact At0|]]. intros t O. destruct (K t O); fin.
  - (* drop *) destruct (IHev _ _ _ _ E H1) as (V & C & K).
    split; [constructor|split; [apply cov_plain; intros [|[] l] t At0; exact At0|]]. intros t O. destruct (K t O); fin.
  - (* copy *) destruct (IHev _ _ _ _ E H1) as (V & C & K).
    split; [constructor; assumption|split].
    + intros [|[] l] t At0; cbn in At0; [destruct At0| |]; match goal with N : none Mem _ |- _ => destruct (N l); eauto end.
    + intros t O. destruct (K t O); fin.
Qed.

(** No silent loss: in a finished run of a closed program, every promise that
    a [let!] made was met by an explicit use, or is still on the result. *)
Theorem no_silent_loss : forall (P : Type) (Mem : P -> place -> Prop),
  forall e T q v n D, ht Mem [] e T q [] -> ev Nil 0 e v n D ->
  forall t, t < n -> In t D \/ In t (toks v).
Proof. intros P Mem e T q v n D H E t L. destruct (conservation E (O_Nil Mem) H) as (_ & _ & K). apply K. left; lia. Qed.

(** If the result cannot carry a promise, every promise was met. *)
Corollary all_promises_met : forall (P : Type) (Mem : P -> place -> Prop),
  forall e T q v n D, ht Mem [] e T q [] -> none Mem q -> ev Nil 0 e v n D ->
  forall t, t < n -> In t D.
Proof. intros P Mem e T q v n D H N E t L. destruct (conservation E (O_Nil Mem) H) as (_ & C & K).
  destruct (K t) as [|M]; [left; lia|assumption|exfalso; eauto using none_toks].
Qed.

(** ** The programs the rule was made for, at every notion of promise *)

(** [let! s = v in let t = s in 0] *)
Definition rename (v : tm) : tm := LetB v (Let (Var 0) (Num 0)).
(** [let! x = 5 in (fn y -> 0)(x)] *)
Definition forget : tm := LetB (Num 5) (App (Lam (Num 0)) (Var 0)).
(** [let t = (fn n -> let! s = new in s)(1) in 0] *)
Definition returned : tm := Let (App (Lam (LetB New (Var 0))) (Num 1)) (Num 0).
(** [let! x = 5 in fst((1, x))] *)
Definition other_part : tm := LetB (Num 5) (Fst (Pair (Num 1) (Var 0))).

Ltac inv_tm := repeat match goal with
  | H : ht _ _ (Num _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ New _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (Var _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (Let _ _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (LetB _ _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (Lam _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (App _ _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (Pair _ _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (Fst _) _ _ _ |- _ => inversion H; subst; clear H
  | H : ht _ _ (Succ _) _ _ _ |- _ => inversion H; subst; clear H
  | H : nth_error _ _ = Some _ |- _ => cbn in H; inversion H; subst; clear H
  | H : let_ends _ _ _ |- _ => destruct H; try discriminate
  | H : arm_ends _ _ _ _ |- _ => destruct H as [H|[H _]]; try discriminate
  end.
Ltac lost := unfold none, no_part, le, inside, part in *;
  match goal with N : forall l, ~ _ |- _ => solve [eapply (N []); eauto] end.

Theorem rename_untypable : forall (P : Type) (Mem : P -> place -> Prop),
  forall v G T q G', ~ ht Mem G (rename v) T q G'.
Proof. intros P Mem. unfold rename. intros v G T q G' H. inv_tm; lost. Qed.
Theorem forget_untypable : forall (P : Type) (Mem : P -> place -> Prop),
  forall G T q G', ~ ht Mem G forget T q G'.
Proof. intros P Mem. unfold forget. intros G T q G' H. inv_tm; lost. Qed.
Theorem returned_untypable : forall (P : Type) (Mem : P -> place -> Prop),
  forall G T q G', ~ ht Mem G returned T q G'.
Proof. intros P Mem. unfold returned. intros G T q G' H. inv_tm; lost. Qed.
Theorem other_part_untypable : forall (P : Type) (Mem : P -> place -> Prop),
  forall G T q G', ~ ht Mem G other_part T q G'.
Proof. intros P Mem. unfold other_part. intros G T q G' H. inv_tm; lost. Qed.

(** [let s = new in 0]: a [let] that holds no promise can still be dropped. *)
Theorem unpromised_let_drops : forall (P : Type) (Mem : P -> place -> Prop),
  forall G p q, none Mem p -> ht Mem G (Let New (Num 0)) (TNum P) q G.
Proof. intros P Mem G p q N. apply T_Let with (G1 := G) (A := TStr P) (p := p) (u := false); [constructor|constructor|right; exact N]. Qed.
(** [let! s = new in let t = s in drop(t)]: a promise that is met. *)
Theorem rename_then_drop : forall (P : Type) (Mem : P -> place -> Prop),
  forall G m q, Mem m [] -> ht Mem G (LetB New (Let (Var 0) (Drop (Var 0)))) (TUnit P) q G.
Proof.
  intros P Mem G m q M. apply T_LetB with (G1 := G) (A := TStr P) (p := m) (m := m); [constructor|intros l H; exact H|exact M|].
  apply T_Let with (G1 := mk (TStr P) true m :: G) (A := TStr P) (p := m) (u := true); [|eapply T_Drop with (T := TStr P) (p := m)|left; reflexivity].
  - exact (@T_Once P Mem (mk (TStr P) false m :: G) 0 (TStr P) m m eq_refl (fun _ H => H)).
  - exact (@T_Once P Mem (mk (TStr P) false m :: mk (TStr P) true m :: G) 0 (TStr P) m m eq_refl (fun _ H => H)).
  - reflexivity.
Qed.

(** The control: the run-time account does see the loss in the rejected
    programs. One promise is made, nothing meets it, the result has none. *)
Theorem rename_loses : ev Nil 0 (rename New) (VNum [] 0) 1 [].
Proof.
  unfold rename. change (@nil nat) with (@nil nat ++ (@nil nat ++ [])).
  eapply E_LetB; [constructor|]. eapply E_Let; constructor; reflexivity.
Qed.
Theorem forget_loses : ev Nil 0 forget (VNum [] 0) 1 [].
Proof.
  unfold forget. change (@nil nat) with (@nil nat ++ (@nil nat ++ @nil nat ++ @nil nat ++ [])).
  eapply E_LetB; [constructor|]. eapply E_App; econstructor; reflexivity.
Qed.

(** ** Two notions of promise *)

(** Yes or no, for the whole value. *)
Definition mb (p : bool) (_ : place) : Prop := p = true.

(** One for each part. *)
Inductive tree : Type := N | Y (here : bool) (l r : tree).
Fixpoint mt (p : tree) (l : place) : Prop :=
  match p, l with
  | N, _ => False | Y h _ _, [] => h = true
  | Y _ a _, false :: l => mt a l | Y _ _ b, true :: l => mt b l
  end.

(** *** Whatever the simple rule accepts, the finer rule accepts *)

Fixpoint full (T : ty bool) : tree :=
  match T with TProd A B | TSum A B => Y true (full A) (full B) | _ => Y true N N end.
Definition at_ty (p : bool) (T : ty bool) : tree := if p then full T else N.
Fixpoint tr (T : ty bool) : ty tree :=
  match T with
  | TUnit _ => TUnit _ | TBool _ => TBool _ | TNum _ => TNum _ | TStr _ => TStr _
  | TArr A m B q => TArr (tr A) (at_ty m A) (tr B) (at_ty q B)
  | TProd A B => TProd (tr A) (tr B) | TSum A B => TSum (tr A) (tr B)
  end.
Definition tre (x : entry bool) : entry tree := let (T, u, p) := x in mk (tr T) u (at_ty p T).
Definition trc (G : ctx bool) : ctx tree := map tre G.

Lemma lin_tr : forall T, lin (tr T) = lin T.
Proof. induction T; cbn; congruence. Qed.
Lemma mt_N : forall l, ~ mt N l.
Proof. intros [|[]] H; exact H. Qed.
Lemma none_tr : forall p T, none mb p -> none mt (at_ty p T).
Proof. intros [] T H; [destruct (H [] eq_refl)|exact @mt_N]. Qed.
Lemma le_tr : forall p q T, le mb p q -> le mt (at_ty p T) (at_ty q T).
Proof. intros [] q T H l M; [rewrite (H [] eq_refl); exact M|destruct (@mt_N _ M)]. Qed.
Lemma mark_tr : forall G i, trc (mark G i) = mark (trc G) i.
Proof. induction G as [|[] G IH]; intros [|i]; cbn; try reflexivity. f_equal. apply IH. Qed.
Lemma nth_tr : forall G i x, nth_error G i = Some x -> nth_error (trc G) i = Some (tre x).
Proof. intros. apply map_nth_error. assumption. Qed.
Lemma join_tr : forall Ga Gb G, join mb Ga Gb G -> join mt (trc Ga) (trc Gb) (trc G).
Proof. induction 1; cbn; constructor; auto. destruct H; auto using none_tr. Qed.
Lemma let_ends_tr : forall u p A, let_ends mb u p -> let_ends mt u (at_ty p A).
Proof. intros u p A [H|H]; [left|right]; auto using none_tr. Qed.
Lemma arm_ends_tr : forall u p A, arm_ends mb A u p -> arm_ends mt (tr A) u (at_ty p A).
Proof. intros u p A [H|[H L]]; [left; exact H|right]; rewrite lin_tr; auto using none_tr. Qed.
Lemma full_root : forall T, mt (full T) [].
Proof. destruct T; reflexivity. Qed.
Lemma no_part_tr : forall d p, no_part mb d p -> p = false.
Proof. intros d [] H; [destruct (H [] eq_refl)|reflexivity]. Qed.

Theorem simple_in_finer : forall G e T q G', ht mb G e T q G' -> ht mt (trc G) e (tr T) (at_ty q T) (trc G').
Proof.
  induction 1; cbn [trc map tre tr] in *; fold trc in *; try (constructor; fail).
  - rewrite mark_tr. eapply T_Once; [exact (nth_tr _ _ H)|apply le_tr; assumption].
  - eapply T_Many; [exact (nth_tr _ _ H)|apply none_tr; assumption|rewrite lin_tr; assumption].
  - eapply T_Let; eauto using let_ends_tr.
  - eapply T_LetB; [eassumption|apply le_tr; eassumption| |eassumption].
    unfold mb in *. subst m. apply full_root.
  - eapply T_Lam; eauto using arm_ends_tr.
  - eapply T_App; eauto using le_tr.
  - eapply T_Pair; [eassumption|eassumption| |]; intros l M;
      [destruct p1|destruct p2]; try (destruct (@mt_N _ M));
      [rewrite (H1 [] eq_refl)|rewrite (H2 [] eq_refl)]; exact M.
  - rewrite (no_part_tr H1) in *. eapply T_Fst; [eassumption|rewrite lin_tr; assumption|exact (fun l => @mt_N l)|intros l []].
  - rewrite (no_part_tr H1) in *. eapply T_Snd; [eassumption|rewrite lin_tr; assumption|exact (fun l => @mt_N l)|intros l []].
  - eapply T_Inl; [eassumption|]. intros l M. destruct p; [rewrite (H0 [] eq_refl); exact M|destruct (@mt_N _ M)].
  - eapply T_Inr; [eassumption|]. intros l M. destruct p; [rewrite (H0 [] eq_refl); exact M|destruct (@mt_N _ M)].
  - eapply T_Case with (pa := at_ty pa A) (pb := at_ty pb B); try eassumption; auto using arm_ends_tr, join_tr;
      intros l M; destruct p; try destruct M; [rewrite (H0 [] eq_refl)|rewrite (H1 [] eq_refl)]; exact M.
  - eapply T_If; eauto using join_tr.
  - eapply T_Cat; eassumption.
  - eapply T_Len; eassumption.
  - eapply T_Succ; eassumption.
  - eapply T_Drop; [eassumption|rewrite lin_tr; assumption].
  - eapply T_Copy; [eassumption|rewrite lin_tr; assumption|apply none_tr; assumption].
Qed.

(** [let! x = 5 in let t = fst((x, 1)) in t + 1]: the finer rule sees that
    [fst] keeps the promised part; the simple one cannot. *)
Definition kept_part : tm := LetB (Num 5) (Let (Fst (Pair (Var 0) (Num 1))) (Succ (Var 0))).
Theorem finer_accepts_kept_part : ht mt [] kept_part (TNum _) N [].
Proof.
  eapply T_LetB with (A := TNum _) (p := N) (m := Y true N N); [constructor|intros l H; destruct (@mt_N _ H)|reflexivity|].
  eapply T_Let with (A := TNum _) (p := Y true N N) (u := true) (G1 := [mk (TNum _) true (Y true N N)]); [| |left; reflexivity].
  - eapply T_Fst with (B := TNum _) (p := Y false (Y true N N) N).
    + eapply T_Pair with (p1 := Y true N N) (p2 := N) (G1 := [mk (TNum _) true (Y true N N)]).
      * exact (@T_Once _ mt [mk (TNum _) false (Y true N N)] 0 _ _ _ eq_refl (fun _ H => H)).
      * constructor.
      * intros l H; exact H.
      * intros l H; destruct (@mt_N _ H).
    + reflexivity.
    + intros l H; exact (@mt_N l H).
    + intros l H; exact H.
  - eapply T_Succ with (p := Y true N N).
    exact (@T_Once _ mt [mk (TNum _) false (Y true N N); mk (TNum _) true (Y true N N)] 0 _ _ _ eq_refl (fun _ H => H)).
Qed.
Theorem simple_rejects_kept_part : forall G T q G', ~ ht mb G kept_part T q G'.
Proof.
  unfold kept_part. intros G T q G' H. inversion H; subst. inversion H9; subst.
  match goal with X : ht _ _ (Fst _) _ _ _ |- _ => inversion X; subst end.
  match goal with X : ht _ _ (Pair _ _) _ _ _ |- _ => inversion X; subst end.
  match goal with X : ht _ _ (Var 0) _ _ (_ :: _) |- _ => idtac | _ => idtac end.
  repeat match goal with
  | X : ht _ _ (Num _) _ _ _ |- _ => inversion X; subst; clear X
  | X : ht _ _ (Var _) _ _ _ |- _ => inversion X; subst; clear X
  | X : nth_error _ _ = Some _ |- _ => cbn in X; inversion X; subst; clear X end;
  unfold none, no_part, le, inside, mb in *;
  repeat match goal with Q : list bool -> _ |- _ => specialize (Q []) | Q : place -> _ |- _ => specialize (Q []) end; tauto.
Qed.
