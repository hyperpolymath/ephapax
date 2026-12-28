(* SPDX-License-Identifier: MPL-2.0 *)
(* Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * PromiseOld: how [T_Let] and [T_LetLin] of Typing.v relate to Promise.v

    On programs built from bindings, variables, strings, branches and [drop]
    every old derivation is a new one, with each linear entry promised. Beyond
    that, neither judgment contains the other. Typing.v is only read here. *)

From Ephapax Require Import Syntax Typing Promise.
Require Import Coq.Lists.List Coq.Bool.Bool Coq.Strings.String.
Import ListNotations.

(** The same program in the two syntaxes, on the shared fragment. *)
Inductive same : tm -> expr -> Prop :=
  | S_Unit : same Unit EUnit
  | S_Bool : forall b, same (Boo b) (EBool b)
  | S_Num : forall n, same (Num n) (EI32 n)
  | S_New : forall r s, same New (EStringNew r s)
  | S_Var : forall i, same (Var i) (EVar i)
  | S_Let : forall a b a' b', same a a' -> same b b' -> same (Let a b) (ELet a' b')
  | S_LetB : forall a b a' b', same a a' -> same b b' -> same (LetB a b) (ELetLin a' b')
  | S_If : forall c a b c' a' b', same c c' -> same a a' -> same b b' -> same (If c a b) (EIf c' a' b')
  | S_Cat : forall a b a' b', same a a' -> same b b' -> same (Cat a b) (EStringConcat a' b')
  | S_Drop : forall a a', same a a' -> same (Drop a) (EDrop a').

Inductive simple : Syntax.ty -> Prop :=
  | M_Unit : simple (TBase Syntax.TUnit) | M_Bool : simple (TBase Syntax.TBool)
  | M_I32 : simple (TBase TI32) | M_Str : forall r, simple (TString r).

Definition ofty (T : Syntax.ty) : Promise.ty bool :=
  match T with
  | TBase Syntax.TUnit => Promise.TUnit _ | TBase Syntax.TBool => Promise.TBool _
  | TString _ => TStr _ | _ => TNum _
  end.
Definition ofentry (x : Syntax.ty * bool) := mk (ofty (fst x)) (snd x) (is_linear_ty (fst x)).
Definition ofctx (G : Syntax.ctx) : Promise.ctx bool := map ofentry G.
Definition simple_ctx (G : Syntax.ctx) := Forall (fun x => simple (fst x)) G.

Lemma lin_ofty : forall T, simple T -> lin (ofty T) = is_linear_ty T.
Proof. intros T []; reflexivity. Qed.
Lemma mark_ofctx : forall G i, ofctx (ctx_mark_used G i) = mark (ofctx G) i.
Proof. induction G as [|[T u] G IH]; intros [|i]; cbn; try reflexivity. f_equal. apply IH. Qed.
Lemma simple_mark : forall G i, simple_ctx G -> simple_ctx (ctx_mark_used G i).
Proof.
  unfold simple_ctx. induction G as [|[T u] G IH]; intros [|i] H; cbn; auto; inversion H; subst; constructor; auto.
Qed.
Lemma join_refl : forall G : Promise.ctx bool, join mb G G G.
Proof. induction G as [|[T u p] G IH]; [constructor|]. rewrite <- (orb_diag u) at 3. constructor; auto. Qed.

Ltac use_ih := match goal with
  | IH : forall e, same e ?a -> simple_ctx ?G -> _, S : same _ ?a, C : simple_ctx ?G |- _ =>
      let M := fresh "M" in let C' := fresh "C" in let D := fresh "D" in
      destruct (IH _ S C) as (M & C' & D); clear IH
  | IH : forall e, same e ?a -> simple_ctx (ctx_extend ?G ?T) -> _, S : same _ ?a, C : simple_ctx ?G, M : simple ?T |- _ =>
      let M' := fresh "M" in let C' := fresh "C" in let D := fresh "D" in
      destruct (IH _ S (Forall_cons (T, false) M C)) as (M' & C' & D); clear IH; inversion C'; subst
  end.

Theorem old_in_new : forall R G e' T G', has_type R G e' T G' -> forall e, same e e' -> simple_ctx G ->
  simple T /\ simple_ctx G' /\ ht mb (ofctx G) e (ofty T) (is_linear_ty T) (ofctx G').
Proof.
  induction 1; intros e0 S C; inversion S; subst;
    try solve [repeat split; auto; constructor]; repeat use_ih.
  - (* once *) pose proof (proj1 (Forall_forall _ _) C _ (nth_error_In _ _ H)) as M; cbn in M.
    split; [exact M|split; [apply simple_mark; exact C|]]. rewrite mark_ofctx.
    eapply T_Once; [unfold ofctx; erewrite map_nth_error by exact H; reflexivity|intros l Q; exact Q].
  - (* many *) pose proof (proj1 (Forall_forall _ _) C _ (nth_error_In _ _ H)) as M; cbn in M.
    split; [exact M|split; [exact C|]].
    eapply T_Many; [unfold ofctx; erewrite map_nth_error by exact H; reflexivity| |rewrite lin_ofty; assumption].
    cbn. rewrite H0. intros l Q; discriminate Q.
  - (* concat *) split; [constructor|split; [assumption|]]. eapply T_Cat; eassumption.
  - (* let *) split; [assumption|split; [assumption|]]. eapply T_Let; [eassumption|eassumption|left; reflexivity].
  - (* let! *) split; [assumption|split; [assumption|]].
    eapply T_LetB; [eassumption|intros l Q; exact Q| |eassumption]. exact H.
  - (* if *) split; [assumption|split; [assumption|]]. eapply T_If; [eassumption|eassumption|eassumption|apply join_refl].
  - (* drop *) split; [constructor|split; [assumption|]]. eapply T_Drop; [eassumption|rewrite lin_ofty; assumption].
Qed.

Local Open Scope string_scope.

(** New, not old: [let x = () in ()], and a string that nobody promised to use. *)
Theorem new_not_old_unit : ht mb [] (Let Unit Unit) (Promise.TUnit _) false [] /\
  forall R T G', ~ has_type R [] (ELet EUnit EUnit) T G'.
Proof.
  split.
  - eapply T_Let with (p := false) (u := false); [constructor|constructor|right; intros l Q; discriminate Q].
  - intros R T G' H. inversion H; subst.
    match goal with X : has_type _ (ctx_extend _ _) _ _ _ |- _ => inversion X end.
Qed.
Theorem new_not_old_drop : ht mb [] (Let New (Num 0)) (TNum _) false [] /\
  forall R T G', ~ has_type R [] (ELet (EStringNew "r" "hi") (EI32 0)) T G'.
Proof.
  split.
  - apply unpromised_let_drops with (p := false). intros l Q; discriminate Q.
  - intros R T G' H. inversion H; subst.
    match goal with X : has_type _ (ctx_extend _ _) _ _ _ |- _ => inversion X end.
Qed.

(** Old, not new: a pair that holds a string, used twice. The old judgment
    does not count a pair as linear (the known PairDup hole). *)
Definition S_and_num : Syntax.ty := Syntax.TProd (TString "r") (TBase TI32).
Theorem old_not_new : has_type ["r"] [(S_and_num, false)] (EPair (EVar 0) (EVar 0))
    (Syntax.TProd S_and_num S_and_num) [(S_and_num, false)] /\
  forall (P : Type) (Mem : P -> place -> Prop) u p T q G',
    ~ ht Mem [mk (TProd (TStr P) (TNum P)) u p] (Pair (Var 0) (Var 0)) T q G'.
Proof.
  split.
  - eapply Typing.T_Pair; eapply T_Var_Unr; reflexivity.
  - intros P Mem u p T q G' H. inversion H; subst.
    repeat match goal with
    | X : ht _ _ (Var _) _ _ _ |- _ => inversion X; subst; clear X
    | X : nth_error _ _ = Some _ |- _ => cbn in X; inversion X; subst; clear X end; discriminate.
Qed.
