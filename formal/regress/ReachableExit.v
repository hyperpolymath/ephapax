(* SPDX-License-Identifier: MPL-2.0 *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** M0.04b. Reachability in the historical core, using only the ordinary
    path through [step]. No location, echo or active frame in the input.
    The callback is typed in the empty world. Calling it under a binder
    with the same spelling lets a previously fresh region look active. *)
From Ephapax Require Import Syntax Typing TypingL1 Semantics Modality.
From Ephapax.regress Require Import SurveyFamilies PopulatedStoreCex.
Require Import Coq.Lists.List Coq.Strings.String.
Import ListNotations.
Open Scope string_scope.

Definition callback_ty := TFun (TBase TUnit) (TBase TI32).
Definition callback (name : region_name) :=
  ELam (TBase TUnit) (ERegion name (EI32 0)).
Definition outer (e : expr) := ERegion rv (EDrop e).
Definition operands (a b : string) (f : expr) :=
  EStringConcat (EStringNew rv a)
    (EFst (EPair (EStringNew rv b) (EApp f EUnit))).
Definition source (a b : string) (name : region_name) :=
  EApp (ELam callback_ty (outer (operands a b (EVar 0)))) (callback name).

Lemma source_typed a b name :
  has_type_l1 Affine [] [] (source a b name) (TBase TUnit) [] [].
Proof.
  unfold source, outer, operands, callback, callback_ty.
  eapply T_App_L1 with (T1 := TFun (TBase TUnit) (TBase TI32))
    (R1 := []) (G' := []).
  - apply T_Lam_L1_Affine with (u := false).
    apply T_Region_L1 with (R_body := [rv]); [simpl; auto | simpl; auto | simpl; auto |].
    apply T_Drop_L1 with (T := TString rv); [reflexivity |].
    eapply T_StringConcat_L1.
    + apply T_StringNew_L1. simpl; auto.
    + apply T_Fst_L1 with (T2 := TBase TI32); [|reflexivity].
      eapply T_Pair_L1.
      * apply T_StringNew_L1. simpl; auto.
      * eapply T_App_L1 with (T1 := TBase TUnit).
        -- apply T_Var_Unr_L1 with (u := false); reflexivity.
        -- apply T_Unit_L1.
  - apply T_Lam_L1_Affine with (u := false).
    replace (@nil region_name) with (remove_first_L1 name [name]) at 2 by (simpl; rewrite String.eqb_refl; reflexivity).
    apply T_Region_L1 with (R_body := [name]); [simpl; auto | simpl; auto | simpl; auto |].
    apply T_I32_L1.
Qed.

Definition live (a b : string) : mem := CString rv a :: CString rv b :: nil.
Definition focus (e : expr) :=
  EStringConcat (ELoc 0 rv) (EFst (EPair (ELoc 1 rv) e)).
Definition running (a b : string) (name : region_name) : config :=
  (live a b, [rv], outer (focus (ERegion name (EI32 0)))).

Lemma outer_step mu R e mu' R' e' :
  In rv R -> step (mu, R, e) (mu', R', e') ->
  step (mu, R, outer e) (mu', R', outer e').
Proof. intros H S. apply S_Region_Step; [exact H | now apply S_Drop_Step]. Qed.

Lemma focus_step mu R e mu' R' e' :
  step (mu, R, e) (mu', R', e') ->
  step (mu, R, focus e) (mu', R', focus e').
Proof.
  intro S. apply S_StringConcat_Step2; [constructor |].
  apply S_Fst_Step. apply S_Pair_Step2; [constructor | exact S].
Qed.

(** Beta, entry, two allocations, callback beta. *)
Lemma reach_focus a b name :
  multi_step ([], [], source a b name) (running a b name).
Proof.
  eapply MS_Step with (c2 := ([], [], outer (operands a b (callback name)))).
  - apply (S_App_Fun [] [] callback_ty (outer (operands a b (EVar 0))) (callback name)).
    constructor.
  - eapply MS_Step; [apply S_Region_Enter; simpl; auto |].
    eapply MS_Step with (c2 := ([CString rv a], [rv], outer
      (EStringConcat (ELoc 0 rv) (EFst (EPair (EStringNew rv b)
        (EApp (callback name) EUnit)))))).
    + apply outer_step; [simpl; auto |]. apply S_StringConcat_Step1.
      apply S_StringNew; [simpl; auto | reflexivity].
    + eapply MS_Step with (c2 := (live a b, [rv], outer (focus (EApp (callback name) EUnit)))).
      * apply outer_step; [simpl; auto |]. apply S_StringConcat_Step2; [constructor |].
        apply S_Fst_Step. apply S_Pair_Step1.
        apply S_StringNew; [simpl; auto | reflexivity].
      * unfold running. eapply MS_Step; [| apply MS_Refl].
        apply outer_step; [simpl; auto |]. apply focus_step.
        apply (S_App_Fun (live a b) [rv] (TBase TUnit) (ERegion name (EI32 0)) EUnit).
        constructor.
Qed.

Definition popped : config := (populated_post_store, [], outer closed_post).
Definition pending := EStringConcat (ELoc 0 rv) (ELoc 1 rv).
Definition blocked : config := (populated_post_store, [rv], outer pending).

Lemma lose_siblings a b :
  expr_locs_valid (live a b) (outer closed_pre) /\
  step (running a b rv) popped /\
  ~ expr_locs_valid populated_post_store (outer closed_post).
Proof.
  destruct (populated_location_loss a b nil) as [Hpre [S Hpost]].
  split; [exact Hpre |]. split; [|exact Hpost].
  apply outer_step; [simpl; auto | exact S].
Qed.

(** The outer binder can enter again. Re-entry cannot recover the heap. *)
Lemma reenter_and_project : multi_step popped blocked.
Proof.
  unfold popped, blocked.
  eapply MS_Step; [apply S_Region_Enter; simpl; auto |].
  eapply MS_Step; [| apply MS_Refl].
  apply outer_step; [simpl; auto |].
  apply S_StringConcat_Step2; [constructor |].
  apply S_Fst; constructor.
Qed.

Lemma blocked_final : ~ is_value (outer pending) /\ forall c, ~ step blocked c.
Proof.
  split; [intro H; inversion H |].
  intros c S. unfold blocked, outer, pending in S.
  inversion S; subst; try solve [simpl in *; intuition | match goal with
    | V : is_value (EDrop _) |- _ => inversion V end].
  match goal with H : step (_, _, EDrop _) _ |- _ => inversion H; subst end.
  match goal with H : step (_, _, EStringConcat _ _) _ |- _ => inversion H; subst end.
  all: try discriminate.
  all: match goal with H : step (_, _, ELoc _ _) _ |- _ => inversion H end.
Qed.

Lemma chain x y z : multi_step x y -> multi_step y z -> multi_step x z.
Proof. intros P Q. induction P; [exact Q | eapply MS_Step; eauto]. Qed.

Theorem reachable_stuck a b :
  expr_closed_below 0 (source a b rv) = true /\
  has_type_l1 Affine [] [] (source a b rv) (TBase TUnit) [] [] /\
  multi_step ([], [], source a b rv) blocked /\
  ~ is_value (outer pending) /\ forall c, ~ step blocked c.
Proof.
  split; [reflexivity |]. split; [apply source_typed |].
  split; [|exact blocked_final].
  pose proof (reach_focus a b rv) as H.
  eapply chain; [exact H |]. eapply MS_Step; [exact (proj1 (proj2 (lose_siblings a b))) |].
  exact reenter_and_project.
Qed.

(** Change only the callback's binder. The same allocation sites now
    survive its exit and normal evaluation reaches unit. *)
Definition other : region_name := "other".

Lemma fresh_control a b :
  multi_step (running a b other) (CFree :: CFree :: CFree :: nil, [], EUnit).
Proof.
  unfold running.
  eapply MS_Step with (c2 := (live a b, other :: rv :: nil,
    outer (focus (ERegion other (EI32 0))))).
  - apply outer_step; [simpl; auto |]. apply focus_step.
    apply S_Region_Enter. simpl. intros [E|[]]. discriminate.
  - eapply MS_Step with (c2 := (live a b, [rv], outer closed_post)).
    + apply outer_step; [simpl; auto |]. apply focus_step.
      change (step (live a b, other :: rv :: nil, ERegion other (EI32 0))
                   (mem_free_region (live a b) other, remove_first other (other :: rv :: nil), EI32 0)).
      apply S_Region_Exit; [constructor | simpl; auto | simpl; auto].
    + eapply MS_Step with (c2 := (live a b, [rv], outer pending)).
      * apply outer_step; [simpl; auto |]. apply S_StringConcat_Step2; [constructor |].
        apply S_Fst; constructor.
      * eapply MS_Step with (c2 := (CFree :: CFree :: CString rv (String.append a b) :: nil,
                                   [rv], outer (ELoc 2 rv))).
        -- apply outer_step; [simpl; auto |].
           apply S_StringConcat with (s1 := a) (s2 := b); reflexivity.
        -- eapply MS_Step; [apply S_Region_Step; [simpl; auto | apply S_Drop] |].
           eapply MS_Step; [apply S_Region_Exit; [constructor | simpl; auto | simpl; auto] |].
           apply MS_Refl.
Qed.

Theorem renamed_returns a b :
  has_type_l1 Affine [] [] (source a b other) (TBase TUnit) [] [] /\
  multi_step ([], [], source a b other) (CFree :: CFree :: CFree :: nil, [], EUnit).
Proof.
  split; [apply source_typed |].
  eapply chain; [apply reach_focus | apply fresh_control].
Qed.
