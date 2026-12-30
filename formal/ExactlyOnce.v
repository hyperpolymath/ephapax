(* SPDX-License-Identifier: MPL-2.0 *)
(* Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * Exactly once: a secret is erased once, and not used after that

    The language, its rules and its runs are those of [Secret.v].
    [exactly_once] says that a finished run of an accepted program erased each
    secret exactly once, or gives it as its result. [never_after] says that
    each erase and each use found a secret that was not erased before.

    This file is new and separate. It says nothing about, and does not use,
    the refuted preservation statements. The Agda source is
    [experiments/promise/ExactlyOnce.agda]. What is outside the scope is
    listed in [experiments/promise/SECRET.md]. *)

Require Import Coq.Lists.List Coq.Bool.Bool Coq.Arith.Arith Lia.
Import ListNotations.
Require Import Ephapax.Secret.
Set Implicit Arguments.

(** ** Counting *)

(** How many times [t] is in the list. *)
Fixpoint cnt (l : list nat) (t : nat) : nat :=
  match l with [] => 0 | s :: l => (if Nat.eqb s t then 1 else 0) + cnt l t end.

(** [t] is one of the [n] secrets that the host gave so far: 1, else 0. *)
Fixpoint born (n t : nat) : nat :=
  match n with 0 => 0 | S n => (if Nat.eqb n t then 1 else 0) + born n t end.

(** How many times [t] is on a variable: a used variable holds nothing. *)
Definition own (u : bool) (v : val) (t : nat) : nat := if u then 0 else cnt (secs v) t.
Fixpoint live (G : ctx) (r : env) (t : nat) : nat :=
  match G, r with mk _ u :: G, Cons v r => own u v t + live G r t | _, _ => 0 end.

Lemma cnt_app : forall l m t, cnt (l ++ m) t = cnt l t + cnt m t.
Proof. induction l; cbn; intros; [|rewrite IHl]; lia. Qed.
Lemma cnt_in : forall l t, In t l -> 1 <= cnt l t.
Proof. induction l; cbn; intros t H; [contradiction|]. destruct H as [->|H]; [rewrite Nat.eqb_refl|apply IHl in H]; lia. Qed.
Lemma born_late : forall n t, n <= t -> born n t = 0.
Proof. induction n; cbn; intros t L; [reflexivity|]. rewrite IHn by lia. destruct (Nat.eqb_spec n t); lia. Qed.
Lemma born_early : forall n t, t < n -> born n t = 1.
Proof.
  induction n; cbn; intros t L; [lia|]. destruct (Nat.eqb_spec n t) as [->|K]; [rewrite born_late; lia|rewrite IHn; lia].
Qed.
Lemma born_most : forall n t, born n t <= 1.
Proof. intros n t. destruct (le_lt_dec n t); [rewrite born_late|rewrite born_early]; lia. Qed.

(** ** Values

    As [Secret.vt], but a function was accepted with each outer variable
    counted as used ([seal]). *)
Inductive gv : val -> ty -> Prop :=
  | G_Unit : gv VUnit TUnit
  | G_Str : gv VStr TStr
  | G_Boo : forall b, gv (VBoo b) TBool
  | G_Num : forall k, gv (VNum k) TNum
  | G_Sec : forall t, gv (VSec t) TSec
  | G_Pair : forall a b A B, gv a A -> gv b B -> gv (VPair a b) (TProd A B)
  | G_Inl : forall a A B, gv a A -> gv (VInl a) (TSum A B)
  | G_Inr : forall a A B, gv a B -> gv (VInr a) (TSum A B)
  | G_Clo : forall r b G A B u, ge r G -> ht (mk A false :: seal G) b B (mk A u :: seal G) -> ends A u ->
      gv (VClo r b) (TArr A B)
with ge : env -> ctx -> Prop :=
  | G_Nil : ge Nil []
  | G_Cons : forall v r T u G, gv v T -> ge r G -> ge (Cons v r) (mk T u :: G).

Lemma none : forall v T, gv v T -> sec T = false -> forall t, cnt (secs v) t = 0.
Proof.
  intros v T; revert v; induction T; intros v V N t; inversion V; subst; cbn in *; try reflexivity; try discriminate;
    apply orb_false_elim in N as [N1 N2]; rewrite ?cnt_app, ?IHT1, ?IHT2 by assumption; auto.
Qed.

Lemma ge_ext : forall G G', ext G G' -> forall r, ge r G -> ge r G'.
Proof. induction 1; intros r E; inversion E; subst; constructor; auto. Qed.
Lemma look_good : forall r G, ge r G -> forall i T u v, nth_error G i = Some (mk T u) -> look r i = Some v -> gv v T.
Proof.
  intros r G; revert r; induction G as [|x G IH]; intros r E [|i] T u v N L; inversion E; subst; cbn in *; try discriminate.
  - inversion N; inversion L; subst; assumption.
  - eauto.
Qed.
Lemma live_seal : forall G r t, live (seal G) r t = 0.
Proof. induction G as [|[T u] G IH]; intros [|v r] t; cbn; auto. Qed.
Lemma live_mark : forall G i r T v t, nth_error G i = Some (mk T false) -> look r i = Some v ->
  cnt (secs v) t + live (mark G i) r t = live G r t.
Proof.
  induction G as [|[T u] G IH]; intros [|i] [|w r] T' v t N L; cbn in *; try discriminate.
  - inversion N; inversion L; subst; reflexivity.
  - rewrite <- (IH i r T' v t N L). lia.
Qed.
Lemma live_look : forall G i r T v t, nth_error G i = Some (mk T false) -> look r i = Some v ->
  cnt (secs v) t <= live G r t.
Proof. intros. erewrite <- live_mark by eassumption. lia. Qed.
Lemma live_join : forall Ga Gb G2, join Ga Gb G2 -> forall r t, ge r G2 ->
  live Ga r t = live G2 r t /\ live Gb r t = live G2 r t.
Proof.
  induction 1 as [|T u1 u2 G1 G2 G D J IH]; intros r t E; inversion E; subst; cbn; [auto|].
  destruct (IH _ t H4) as [-> ->]. destruct D as [->|N]; [rewrite orb_diag; auto|].
  unfold own. rewrite (none H2 N). destruct u1, u2; auto.
Qed.
Lemma own_ends : forall A u v t, ends A u -> gv v A -> own u v t = 0.
Proof. intros A u v t [->|N] V; unfold own; [|rewrite (none V N); destruct u]; reflexivity. Qed.

(** ** The main lemma

    What was erased, what the result owns and what the variables still hold
    is together what the variables held and what the host gave. *)
Definition balance (n n' : nat) (G G' : ctx) (r : env) (D : list nat) (v : val) :=
  forall t, cnt D t + cnt (secs v) t + live G' r t + born n t = live G r t + born n' t.

(** Take the equations of the parts at one secret, and add them up. *)
Ltac count :=
  let t := fresh "t" in intros t;
  repeat match goal with K : forall t : nat, _ = _ |- _ => specialize (K t) end;
  cbn [cnt secs live] in *; rewrite ?cnt_app, ?live_seal in *; lia.
(** The next part of the run, with the lemma for it. *)
Ltac part IH V K := match goal with
  | E : ge ?r ?G, H : ht ?G ?e _ _ |- _ =>
      destruct (IH _ _ _ E H) as [V K]; clear IH; pose proof (ge_ext (ht_ext H) E); clear E H end.
Ltac flip IH V K := destruct (IH _ _ _ ltac:(repeat constructor; eassumption) ltac:(eassumption)) as [V K]; clear IH.

(** A binder that ended holds nothing. *)
Ltac over := repeat match goal with
  | N : ends ?A ?u, X : gv ?v ?A, M : context [own ?u ?v ?t] |- _ => rewrite (own_ends t N X) in M end.
Ltac add t := intros t;
  repeat match goal with K : forall t : nat, _ = _ |- _ => specialize (K t) end;
  cbn [cnt secs live] in *; over; unfold own in *; rewrite ?cnt_app, ?live_seal in *; lia.

(** An arm holds what the join holds. *)
Ltac arms Ga := match goal with J : join _ _ ?G2, E1 : ge ?r _ |- _ =>
  let Q := fresh "Q" in let j := fresh "j" in
  assert (Q : ge r G2) by (assert (ge r Ga) by
    first [eassumption|eapply ge_ext; [eapply ext_tl, ht_ext; eassumption|eassumption]];
    destruct (ext_join J); apply (@ge_ext Ga); assumption);
  assert (forall t, live Ga r t = live G2 r t) by (intros j; apply (live_join J j Q)) end.

Theorem balanced : forall r n e v n' D, ev r n e v n' D ->
  forall G T G', ge r G -> ht G e T G' -> gv v T /\ balance n n' G G' r D v.
Proof.
  unfold balance.
  induction 1; intros G T G' E H'; inversion H'; subst; clear H';
    try solve [split; [constructor|count]].
  - (* once *) split; [eapply look_good; eauto|]. intros t. erewrite <- (live_mark G) by eassumption. cbn. lia.
  - (* many *) assert (V : gv v T) by (eapply look_good; eauto). split; [exact V|]. intros t. rewrite (none V) by assumption. reflexivity.
  - (* host *) split; [constructor|]. intros t. cbn. lia.
  - (* erase *) part IHev V K. split; [constructor|count].
  - (* drop *) part IHev V K. split; [constructor|count].
  - (* let *) part IHev1 V K. flip IHev2 W M. split; [exact W|].
    match goal with N : sec A = false |- _ => pose proof (or_intror N : ends A u) end. add t.
  - (* let! *) part IHev1 V K. flip IHev2 W M. split; [exact W|]. add t.
  - (* lam *) split; [econstructor; eassumption|count].
  - (* app *) part IHev1 V K. part IHev2 W M. inversion V; subst.
    match goal with E0 : ge r' ?G0, B : ht (_ :: seal ?G0) _ _ _ |- _ =>
      destruct (IHev3 _ _ _ (G_Cons false W (ge_ext (ext_seal G0) E0)) B) as [X L]; clear IHev3 end.
    split; [exact X|]. add t.
  - (* pair *) part IHev1 V K. part IHev2 W M. split; [constructor; assumption|count].
  - (* split *) part IHev1 V K. inversion V; subst. flip IHev2 W M. split; [exact W|]. add t.
  - (* fst *) part IHev V K. inversion V; subst. split; [assumption|].
    match goal with N : sec ?B = false, X : gv w ?B |- _ => pose proof (none X N) end. add t.
  - (* snd *) part IHev V K. inversion V; subst. split; [assumption|].
    match goal with N : sec ?B = false, X : gv v ?B |- _ => pose proof (none X N) end. add t.
  - (* inl *) part IHev V K. split; [constructor; assumption|count].
  - (* inr *) part IHev V K. split; [constructor; assumption|count].
  - (* case, left *) part IHev1 V K. inversion V; subst. flip IHev2 W M. split; [exact W|]. arms Ga. add t.
  - (* case, right *) part IHev1 V K. inversion V; subst. flip IHev2 W M. split; [exact W|]. arms Gb. add t.
  - (* if, true *) part IHev1 V K. part IHev2 W M. split; [exact W|]. arms Ga. add t.
  - (* if, false *) part IHev1 V K. part IHev2 W M. split; [exact W|]. arms Gb. add t.
  - (* len *) part IHev V K. split; [constructor|count].
  - (* copy *) part IHev V K. split; [constructor; assumption|].
    match goal with N : sec _ = false |- _ => pose proof (none V N) end. count.
Qed.

(** ** Exactly once *)

(** A finished run of an accepted program: each secret that the host gave was
    erased exactly once and is not in the result, or it was not erased and is
    in the result exactly once. Nothing else was erased. *)
Theorem exactly_once : forall e T v n D, ht [] e T [] -> ev Nil 0 e v n D ->
  forall t, cnt D t + cnt (secs v) t = born n t.
Proof. intros e T v n D H R t. destruct (balanced R G_Nil H) as [_ K]. specialize (K t). cbn in K. lia. Qed.

(** [main] cannot give a secret. So a finished run erased each one once. *)
Corollary erased_exactly_once : forall e T v n D, ht [] e T [] -> sec T = false -> ev Nil 0 e v n D ->
  forall t, t < n -> cnt D t = 1.
Proof.
  intros e T v n D H N R t L. destruct (balanced R G_Nil H) as [V _]. pose proof (exactly_once H R t) as K.
  rewrite (none V N), (born_early L) in K. lia.
Qed.

(** The same for a function that the host calls with a secret of its own. *)
Theorem argument_exactly_once : forall b B s v n n' D, s < n -> ht [mk TSec false] b B [mk TSec true] ->
  sec B = false -> ev (Cons (VSec s) Nil) n b v n' D -> cnt D s = 1.
Proof.
  intros b B s v n n' D L H N R.
  destruct (balanced R (G_Cons false (G_Sec s) G_Nil) H) as [V K]. specialize (K s). cbn in K.
  rewrite (none V N), Nat.eqb_refl, (born_early L), born_early in K; [lia|]. pose proof (ev_grows R). lia.
Qed.

(** ** No use after

    A careful run. [X] lists what is erased when the run starts. To erase a
    secret, and to lend or compare it, it must not be erased yet. *)
Inductive ready (X : list nat) : list nat -> Prop :=
  | Ready_nil : ready X []
  | Ready_cons : forall t l, ~ In t (l ++ X) -> ready X l -> ready X (t :: l).

Inductive careful : list nat -> env -> nat -> tm -> val -> nat -> list nat -> Prop :=
  | C_Unit : forall X r n, careful X r n Unit VUnit n []
  | C_Str : forall X r n, careful X r n Str VStr n []
  | C_Boo : forall X r n b, careful X r n (Boo b) (VBoo b) n []
  | C_Num : forall X r n k, careful X r n (Num k) (VNum k) n []
  | C_Var : forall X r n i v, look r i = Some v -> careful X r n (Var i) v n []
  | C_Host : forall X r n, careful X r n Host (VSec n) (S n) []
  | C_Lend : forall X r n i t k, look r i = Some (VSec t) -> ~ In t X -> careful X r n (Lend i) (VNum k) n []
  | C_Eq : forall X r n i j s t b, look r i = Some (VSec s) -> look r j = Some (VSec t) -> ~ In s X -> ~ In t X -> careful X r n (Eq i j) (VBoo b) n []
  | C_Erase : forall X r n n1 e t D, careful X r n e (VSec t) n1 D -> ~ In t (D ++ X) -> careful X r n (Erase e) VUnit n1 (t :: D)
  | C_Drop : forall X r n n1 e v D, careful X r n e v n1 D -> ready (D ++ X) (secs v) -> careful X r n (Drop e) VUnit n1 (secs v ++ D)
  | C_Let : forall X r n n1 n2 a b v w D1 D2,
      careful X r n a v n1 D1 -> careful (D1 ++ X) (Cons v r) n1 b w n2 D2 -> careful X r n (Let a b) w n2 (D1 ++ D2)
  | C_LetB : forall X r n n1 n2 a b v w D1 D2,
      careful X r n a v n1 D1 -> careful (D1 ++ X) (Cons v r) n1 b w n2 D2 -> careful X r n (LetB a b) w n2 (D1 ++ D2)
  | C_Lam : forall X r n b, careful X r n (Lam b) (VClo r b) n []
  | C_App : forall X r r' n n1 n2 n3 f a b v w D1 D2 D3,
      careful X r n f (VClo r' b) n1 D1 -> careful (D1 ++ X) r n1 a v n2 D2 -> careful (D2 ++ D1 ++ X) (Cons v r') n2 b w n3 D3 ->
      careful X r n (App f a) w n3 (D1 ++ D2 ++ D3)
  | C_Pair : forall X r n n1 n2 a b v w D1 D2,
      careful X r n a v n1 D1 -> careful (D1 ++ X) r n1 b w n2 D2 -> careful X r n (Pair a b) (VPair v w) n2 (D1 ++ D2)
  | C_Split : forall X r n n1 n2 a b v1 v2 w D1 D2,
      careful X r n a (VPair v1 v2) n1 D1 -> careful (D1 ++ X) (Cons v2 (Cons v1 r)) n1 b w n2 D2 -> careful X r n (Split a b) w n2 (D1 ++ D2)
  | C_Fst : forall X r n n1 e v w D, careful X r n e (VPair v w) n1 D -> careful X r n (Fst e) v n1 D
  | C_Snd : forall X r n n1 e v w D, careful X r n e (VPair v w) n1 D -> careful X r n (Snd e) w n1 D
  | C_Inl : forall X r n n1 e v D, careful X r n e v n1 D -> careful X r n (Inl e) (VInl v) n1 D
  | C_Inr : forall X r n n1 e v D, careful X r n e v n1 D -> careful X r n (Inr e) (VInr v) n1 D
  | C_CaseL : forall X r n n1 n2 e a b v w D1 D2,
      careful X r n e (VInl v) n1 D1 -> careful (D1 ++ X) (Cons v r) n1 a w n2 D2 -> careful X r n (Case e a b) w n2 (D1 ++ D2)
  | C_CaseR : forall X r n n1 n2 e a b v w D1 D2,
      careful X r n e (VInr v) n1 D1 -> careful (D1 ++ X) (Cons v r) n1 b w n2 D2 -> careful X r n (Case e a b) w n2 (D1 ++ D2)
  | C_IfT : forall X r n n1 n2 c a b w D1 D2,
      careful X r n c (VBoo true) n1 D1 -> careful (D1 ++ X) r n1 a w n2 D2 -> careful X r n (If c a b) w n2 (D1 ++ D2)
  | C_IfF : forall X r n n1 n2 c a b w D1 D2,
      careful X r n c (VBoo false) n1 D1 -> careful (D1 ++ X) r n1 b w n2 D2 -> careful X r n (If c a b) w n2 (D1 ++ D2)
  | C_Len : forall X r n n1 e D k, careful X r n e VStr n1 D -> careful X r n (Len e) (VNum k) n1 D
  | C_Copy : forall X r n n1 e v D, careful X r n e v n1 D -> careful X r n (Copy e) (VPair v v) n1 D.

(** A careful run is a run. *)
Theorem careful_is_run : forall X r n e v n' D, careful X r n e v n' D -> ev r n e v n' D.
Proof. induction 1; econstructor; eassumption. Qed.

Lemma ready_all : forall X l, (forall t, cnt l t + cnt X t <= 1) -> ready X l.
Proof.
  induction l as [|s l IH]; intros K; constructor.
  - intros M%cnt_in. specialize (K s). rewrite cnt_app in M. cbn in K. rewrite Nat.eqb_refl in K. lia.
  - apply IH. intros t. specialize (K t). cbn in K. lia.
Qed.

(** What is erased already is not on a variable, and the host gave it. *)
Definition apart (X : list nat) (n : nat) (G : ctx) (r : env) := forall t, cnt X t + live G r t <= born n t.

Lemma not_erased : forall X n G r i T s, apart X n G r -> nth_error G i = Some (mk T false) ->
  look r i = Some (VSec s) -> ~ In s X.
Proof.
  intros X n G r i T s P N L M%cnt_in. specialize (P s). pose proof (live_look G i r s N L) as Q.
  cbn in Q. rewrite Nat.eqb_refl in Q. pose proof (born_most n s). lia.
Qed.

Ltac known V K := match goal with E : ge ?r ?G, H : ht ?G ?e _ _, R : ev ?r _ ?e _ _ _ |- _ =>
  destruct (balanced R E H) as [V K]; pose proof (ge_ext (ht_ext H) E); clear R end.

Ltac still t := intros t; match goal with P : apart _ _ _ _ |- _ => specialize (P t) end;
  repeat match goal with K : balance _ _ _ _ _ _ _ |- _ => specialize (K t) end;
  cbn [cnt secs live] in *; unfold own in *; rewrite ?cnt_app, ?live_seal in *; lia.

Theorem run_is_careful : forall r n e v n' D, ev r n e v n' D ->
  forall G T G' X, ge r G -> ht G e T G' -> apart X n G r -> careful X r n e v n' D.
Proof.
  induction 1; intros G T G' X E H' P; inversion H'; subst; clear H'.
  all: try solve [econstructor; eauto using not_erased].
  - (* erase *) known V K. econstructor; [eauto|]. intros M%cnt_in. specialize (P t). specialize (K t).
    cbn in K. rewrite Nat.eqb_refl in K. rewrite cnt_app in M. pose proof (born_most n1 t). lia.
  - (* drop *) known V K. econstructor; [eauto|]. apply ready_all. intros t. pose proof (born_most n1 t). revert t H. still t.
  - (* let *) known V K. econstructor; [eauto|]. eapply IHev2; [|eassumption|]; [constructor; eassumption|]. still t.
  - (* let! *) known V K. econstructor; [eauto|]. eapply IHev2; [|eassumption|]; [constructor; eassumption|]. still t.
  - (* app *) known V K. known W M. inversion V; subst. econstructor; [eauto| |].
    + eapply IHev2; [|eassumption|]; [eassumption|]. still t.
    + match goal with E0 : ge r' ?G0, B : ht (_ :: seal ?G0) _ _ _ |- _ =>
        apply (IHev3 _ _ _ _ (G_Cons false W (ge_ext (ext_seal G0) E0)) B) end. still t.
  - (* pair *) known V K. econstructor; [eauto|]. eapply IHev2; [|eassumption|]; [eassumption|]. still t.
  - (* split *) known V K. inversion V; subst. econstructor; [eauto|].
    eapply IHev2; [|eassumption|]; [repeat constructor; eassumption|]. still t.
  - (* case, left *) known V K. inversion V; subst. eapply C_CaseL; [eauto|].
    eapply IHev2; [|eassumption|]; [constructor; eassumption|]. still t.
  - (* case, right *) known V K. inversion V; subst. eapply C_CaseR; [eauto|].
    eapply IHev2; [|eassumption|]; [constructor; eassumption|]. still t.
  - (* if, true *) known V K. eapply C_IfT; [eauto|]. eapply IHev2; [|eassumption|]; [eassumption|]. still t.
  - (* if, false *) known V K. eapply C_IfF; [eauto|]. eapply IHev2; [|eassumption|]; [eassumption|]. still t.
Qed.

(** A finished run of an accepted program is a careful run: each secret that
    it erases, lends or compares was not erased before. *)
Theorem never_after : forall e T v n D, ht [] e T [] -> ev Nil 0 e v n D -> careful [] Nil 0 e v n D.
Proof. intros e T v n D H R. apply (run_is_careful R G_Nil H). intros t. cbn. lia. Qed.

(** ** Controls

    The runs do allow the mistakes. Only the rules, and a careful run, do
    not. Both programs are refused: [Secret.twice_refused] and
    [Secret.late_lend_refused]. *)

(** [let! k = key() in (erase(k), erase(k))] *)
Definition twice : tm := LetB Host (Pair (Erase (Var 0)) (Erase (Var 0))).
Theorem twice_runs : ev Nil 0 twice (VPair VUnit VUnit) 1 [0; 0].
Proof.
  change [0; 0] with ([] ++ [0] ++ [0]). eapply E_LetB; [constructor|].
  eapply E_Pair; eapply E_Erase; constructor; reflexivity.
Qed.
Theorem twice_not_careful : forall v n D, ~ careful [] Nil 0 twice v n D.
Proof. intros v n D C. repeat (match goal with C : careful _ _ _ ?e _ _ _ |- _ => inversion C; subst; clear C end; cbn in *); congruence || intuition congruence. Qed.

(** [let! k = key() in let u = erase(k) in sign(&k)] *)
Definition late : tm := LetB Host (Let (Erase (Var 0)) (Lend 1)).
Theorem late_runs : forall k, ev Nil 0 late (VNum k) 1 [0].
Proof.
  intros k. change [0] with ([] ++ [0] ++ []). eapply E_LetB; [constructor|].
  eapply E_Let; [eapply E_Erase; constructor; reflexivity|]. eapply E_Lend. reflexivity.
Qed.
Theorem late_not_careful : forall v n D, ~ careful [] Nil 0 late v n D.
Proof. intros v n D C. repeat (match goal with C : careful _ _ _ ?e _ _ _ |- _ => inversion C; subst; clear C end; cbn in *); congruence || intuition congruence. Qed.
