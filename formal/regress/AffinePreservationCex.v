(* SPDX-License-Identifier: MPL-2.0 *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * L1 preservation fails in each modality separately (Affine included).

    [Counterexample_PreservationL1.v] refutes the modality-polymorphic
    [preservation_l1_stmt] through its Linear instance and says that it
    "does not by itself refute an Affine-only theorem". This file closes
    that gap for the same historical L1 judgment and legacy step:

    - [preservation_l1_at m] is the statement fixed at one modality;
    - [preservation_l1_at_false] refutes it for every [m], so in
      particular [preservation_l1_affine_false];
    - [preservation_l1_stmt_iff_all] shows that the retired statement is
      exactly the conjunction of its instances.

    The post-state is rejected because the retained location needs a live
    region ([wit2_post_untypable_any], for every modality, context, type
    and output). The controls show that the rejection comes from the pop
    and not from the term's shape: the same post-state term types when
    [rv] is still live ([control_post_types_when_live]), and the step that
    leaves [rv] live preserves typing ([control_no_pop_preserved]).

    This is a regression against the historical calculus. It is not a v2
    soundness claim and it states no replacement preservation theorem. *)

From Ephapax Require Import Syntax Typing TypingL1 Semantics Semantics_L1 Modality.
From Ephapax Require Import Counterexample_PreservationL1.
Require Import Coq.Lists.List Coq.Strings.String.
Import ListNotations.
Open Scope string_scope.

Definition preservation_l1_at (m : Modality) : Prop :=
  forall mu R e mu' R' e',
    step (mu, R, e) (mu', R', e') ->
    forall G T R_final G',
      has_type_l1 m R G e T R_final G' ->
      has_type_l1 m R' G e' T R_final G'.

Lemma preservation_l1_stmt_iff_all :
  Semantics_L1.preservation_l1_stmt <-> forall m, preservation_l1_at m.
Proof.
  unfold Semantics_L1.preservation_l1_stmt, preservation_l1_at.
  split.
  - intros H m mu R e mu' R' e' Hs G T Rf G' Ht.
    exact (H m mu R e mu' R' e' Hs G T Rf G' Ht).
  - intros H m mu R e mu' R' e' Hs G T Rf G' Ht.
    exact (H m mu R e mu' R' e' Hs G T Rf G' Ht).
Qed.

Definition wit2_post : expr :=
  EStringConcat (ELoc 0 rv) (ESnd (EPair (EI32 0) (EVar 0))).

(** No modality, context, type or output types a concat whose left
    operand is a location once the region environment is empty. *)
Lemma wit2_post_untypable_any :
  forall m G e2 T R_final G',
    ~ has_type_l1 m [] G (EStringConcat (ELoc 0 rv) e2) T R_final G'.
Proof.
  intros m G e2 T R_final G' H.
  inversion H; subst.
  match goal with
  | Ha : has_type_l1 _ [] _ (ELoc _ _) _ _ _ |- _ => inversion Ha; subst
  end.
  match goal with
  | Hin : In _ [] |- _ => destruct Hin
  end.
Qed.

Theorem preservation_l1_at_false : forall m, ~ preservation_l1_at m.
Proof.
  intros m H.
  apply (wit2_post_untypable_any m wit2_G
           (ESnd (EPair (EI32 0) (EVar 0))) (TString rv) []
           (ctx_mark_used wit2_G 0)).
  eapply (H [] [rv] wit2).
  - apply wit2_steps.
  - apply wit2_types.
Qed.

Corollary preservation_l1_affine_false : ~ preservation_l1_at Affine.
Proof. exact (preservation_l1_at_false Affine). Qed.

(** ** Controls *)

(** The post-state term is typable in every modality while [rv] is live. *)
Lemma control_post_types_when_live : forall m,
  has_type_l1 m [rv] wit2_G wit2_post (TString rv) [rv]
    (ctx_mark_used wit2_G 0).
Proof.
  intro m.
  unfold wit2_post.
  eapply T_StringConcat_L1 with (R1 := [rv]).
  - apply T_Loc_L1. simpl; auto.
  - eapply T_Snd_L1 with (T1 := TBase TI32).
    + eapply T_Pair_L1 with (R1 := [rv]).
      * apply T_I32_L1.
      * eapply T_Var_Lin_L1; reflexivity.
    + reflexivity.
Qed.

(** A step of the same shape that pops a different region ([rw]) keeps
    [rv] live, and its post-state types at the pre-state indices. *)
Definition rw : region_name := "rw".

Definition wit_keep : expr :=
  EStringConcat (ELoc 0 rv) (ESnd (EPair (ERegion rw (EI32 0)) (EVar 0))).

Lemma control_no_pop_types : forall m,
  has_type_l1 m (rw :: rv :: nil) wit2_G wit_keep (TString rv) [rv]
    (ctx_mark_used wit2_G 0).
Proof.
  intro m.
  unfold wit_keep.
  eapply T_StringConcat_L1 with (R1 := (rw :: rv :: nil)).
  - apply T_Loc_L1. simpl; auto.
  - eapply T_Snd_L1 with (T1 := TBase TI32).
    + eapply T_Pair_L1 with (R1 := remove_first_L1 rw (rw :: rv :: nil)).
      * eapply T_Region_Active_L1.
        -- simpl; auto.
        -- simpl. intro Hin. exact Hin.
        -- simpl; auto.
        -- apply T_I32_L1.
      * simpl. eapply T_Var_Lin_L1; reflexivity.
    + reflexivity.
Qed.

Lemma control_no_pop_steps : forall mu,
  step (mu, (rw :: rv :: nil), wit_keep) (mem_free_region mu rw, [rv], wit2_post).
Proof.
  intro mu.
  unfold wit_keep, wit2_post.
  replace ([rv] : region_env) with (remove_first rw (rw :: rv :: nil)).
  2: { simpl. destruct (string_dec rw rw); [reflexivity | congruence]. }
  apply S_StringConcat_Step2; [constructor|].
  apply S_Snd_Step.
  apply S_Pair_Step1.
  apply S_Region_Exit.
  - constructor.
  - simpl. left. reflexivity.
  - simpl. exact I.
Qed.

Lemma control_no_pop_preserved : forall m mu,
  step (mu, (rw :: rv :: nil), wit_keep) (mem_free_region mu rw, [rv], wit2_post) /\
  has_type_l1 m (rw :: rv :: nil) wit2_G wit_keep (TString rv) [rv]
    (ctx_mark_used wit2_G 0) /\
  has_type_l1 m [rv] wit2_G wit2_post (TString rv) [rv]
    (ctx_mark_used wit2_G 0).
Proof.
  intros m mu.
  split; [apply control_no_pop_steps |].
  split; [apply control_no_pop_types | apply control_post_types_when_live].
Qed.

Print Assumptions preservation_l1_at_false.
Print Assumptions preservation_l1_affine_false.
Print Assumptions control_no_pop_preserved.
