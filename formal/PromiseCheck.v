(* SPDX-License-Identifier: MPL-2.0 *)
(* Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * PromiseCheck: the finer judgment of Promise.v as a program

    [check] decides, and [check_sound] proves that what it accepts has a type.
    [run] evaluates, and [run_sound] proves that it follows [ev]. [verdict]
    puts both together for the differential test against the Rust checker.

    [check] is not proved complete. A function that is not called on the spot
    is tried with two marks for its argument, no promise and a promise
    everywhere, so a program that needs another mark is refused. *)

From Ephapax Require Import Promise.
Require Import Coq.Lists.List Coq.Bool.Bool Coq.Arith.Arith Lia.
Import ListNotations.
Set Implicit Arguments.

Notation Ty := (ty tree).
Notation Ctx := (ctx tree).

(** ** Programs with the types a checker cannot guess *)

Inductive atm : Type :=
  | Unit | Boo (b : bool) | Num (k : nat) | New | Var (i : nat)
  | Let (a b : atm) | LetB (a b : atm)
  | Fn (A : Ty) (b : atm) | App (f a : atm)
  | Pair (a b : atm) | Fst (e : atm) | Snd (e : atm)
  | Inl (B : Ty) (e : atm) | Inr (A : Ty) (e : atm) | Case (e a b : atm) | If (c a b : atm)
  | Cat (a b : atm) | Len (e : atm) | Succ (e : atm)
  | Drop (e : atm) | Copy (e : atm).

Fixpoint erase (e : atm) : tm :=
  match e with
  | Unit => Promise.Unit | Boo b => Promise.Boo b | Num k => Promise.Num k | New => Promise.New
  | Var i => Promise.Var i | Let a b => Promise.Let (erase a) (erase b)
  | LetB a b => Promise.LetB (erase a) (erase b) | Fn _ b => Promise.Lam (erase b)
  | App f a => Promise.App (erase f) (erase a) | Pair a b => Promise.Pair (erase a) (erase b)
  | Fst e => Promise.Fst (erase e) | Snd e => Promise.Snd (erase e)
  | Inl _ e => Promise.Inl (erase e) | Inr _ e => Promise.Inr (erase e)
  | Case e a b => Promise.Case (erase e) (erase a) (erase b)
  | If c a b => Promise.If (erase c) (erase a) (erase b)
  | Cat a b => Promise.Cat (erase a) (erase b) | Len e => Promise.Len (erase e)
  | Succ e => Promise.Succ (erase e) | Drop e => Promise.Drop (erase e) | Copy e => Promise.Copy (erase e)
  end.

(** ** Decisions about trees, types and contexts *)

Fixpoint noneb (p : tree) : bool :=
  match p with N => true | Y h a b => negb h && noneb a && noneb b end.
Fixpoint leb (p q : tree) : bool :=
  match p, q with
  | N, _ => true | _, N => noneb p
  | Y h a b, Y k c d => implb h k && leb a c && leb b d
  end.
Definition child (d : bool) (p : tree) : tree := match p with N => N | Y _ a b => if d then b else a end.
Definition rooted (p : tree) : tree := Y true (child false p) (child true p).
Fixpoint union (p q : tree) : tree :=
  match p, q with N, _ => q | _, N => p | Y h a b, Y k c d => Y (h || k) (union a c) (union b d) end.

Lemma noneb_ok : forall p, noneb p = true -> none mt p.
Proof.
  induction p as [|h a IHa b IHb]; intros H l M; [destruct l; exact M|].
  cbn in H. apply andb_prop in H as [H Hb]. apply andb_prop in H as [Hh Ha].
  destruct l as [|[] l]; cbn in M; [subst; discriminate|exact (IHb Hb l M)|exact (IHa Ha l M)].
Qed.
Lemma leb_ok : forall p q, leb p q = true -> le mt p q.
Proof.
  induction p as [|h a IHa b IHb]; intros q H l M; [destruct (@mt_N l M)|].
  destruct q as [|k c d]; [destruct (noneb_ok _ H l M)|].
  cbn in H. apply andb_prop in H as [H Hb]. apply andb_prop in H as [Hh Ha].
  destruct l as [|[] l]; cbn in *; [subst; exact Hh|exact (IHb _ Hb l M)|exact (IHa _ Ha l M)].
Qed.
Lemma child_ok : forall d p, part mt d p (child d p).
Proof. intros [] [|h a b] l M; exact M. Qed.
Lemma child_none : forall d p, noneb (child d p) = true -> no_part mt d p.
Proof. intros d p H l M. exact (noneb_ok _ H l (@child_ok d p l M)). Qed.
Lemma rooted_ok : forall p, le mt p (rooted p).
Proof. intros [|h a b] [|[] l] M; cbn in *; auto; contradiction. Qed.
Lemma union_l : forall p q, le mt p (union p q).
Proof.
  induction p as [|h a IHa b IHb]; intros [|k c d] l M; cbn; auto; try solve [destruct (@mt_N l M)].
  destruct l as [|[] l]; cbn in *; [subst; reflexivity|apply IHb; exact M|apply IHa; exact M].
Qed.
Lemma union_r : forall p q, le mt q (union p q).
Proof.
  induction p as [|h a IHa b IHb]; intros [|k c d] l M; cbn; auto; try solve [destruct (@mt_N l M)].
  destruct l as [|[] l]; cbn in *; [subst; apply orb_true_r|apply IHb; exact M|apply IHa; exact M].
Qed.

Definition tree_dec : forall p q : tree, {p = q} + {p <> q}.
Proof. decide equality; apply bool_dec. Defined.
Definition ty_dec : forall A B : Ty, {A = B} + {A <> B}.
Proof. decide equality; apply tree_dec. Defined.
Definition entry_dec : forall x y : entry tree, {x = y} + {x <> y}.
Proof. decide equality; [apply tree_dec|apply bool_dec|apply ty_dec]. Defined.
Definition ctx_dec : forall G H : Ctx, {G = H} + {G <> H} := list_eq_dec entry_dec.

Fixpoint joinb (G H : Ctx) : option Ctx :=
  match G, H with
  | [], [] => Some []
  | mk A u p :: G, mk B v q :: H =>
      if ty_dec A B then if tree_dec p q then
        if eqb u v || noneb p then option_map (cons (mk A (u || v) p)) (joinb G H) else None
      else None else None
  | _, _ => None
  end.
Lemma joinb_ok : forall G H K, joinb G H = Some K -> join mt G H K.
Proof.
  induction G as [|[A u p] G IH]; intros [|[B v q] H] K E; cbn in E; try discriminate; [inversion E; constructor|].
  destruct (ty_dec A B); [subst|discriminate]. destruct (tree_dec p q); [subst|discriminate].
  destruct (eqb u v || noneb q) eqn:Q; [|discriminate].
  destruct (joinb G H) eqn:J; [|discriminate]. inversion E; subst. constructor; [|apply IH; exact J].
  apply orb_prop in Q as [Q|Q]; [left; apply eqb_prop; exact Q|right; apply noneb_ok; exact Q].
Qed.

(** ** A judgment that holds for a result holds for a wider one *)
Lemma widen : forall P (Mem : P -> place -> Prop) G e T p G', ht Mem G e T p G' ->
  forall q, le Mem p q -> ht Mem G e T q G'.
Proof.
  induction 1; intros q0 L; unfold le, inside, part in *;
    try solve [econstructor; unfold le, inside, part in *; eauto].
Qed.

(** ** The checker *)

Fixpoint everywhere (T : Ty) : tree :=
  match T with TProd A B | TSum A B => Y true (everywhere A) (everywhere B) | _ => Y true N N end.
Definition res := (Ty * tree * Ctx)%type.
Definition armb (A : Ty) (u : bool) (p : tree) : bool := u || (noneb p && negb (lin A)).
(** Ends the newest binding. *)
Definition pop (ok : bool -> bool) (r : res) : list res :=
  match r with (B, q, mk _ u _ :: G) => if ok u then [(B, q, G)] else [] | _ => [] end.

Fixpoint check (G : Ctx) (e : atm) : list res :=
  (* the body of a function: it must leave the context as it was *)
  let body A m b := flat_map (pop (fun u => armb A u m)) (check (mk A false m :: G) b) in
  let same r := match r with (_, _, G') => if ctx_dec G' G then true else false end in
  match e with
  | Unit => [(TUnit _, N, G)] | Boo _ => [(TBool _, N, G)]
  | Num _ => [(TNum _, N, G)] | New => [(TStr _, N, G)]
  | Var i => match nth_error G i with
      | Some (mk T u p) => if noneb p && negb (lin T) then [(T, N, G)]
                           else if u then [] else [(T, p, mark G i)]
      | None => [] end
  | Let a b => flat_map (fun '(A, p, G1) =>
      flat_map (pop (fun u => u || noneb p)) (check (mk A false p :: G1) b)) (check G a)
  | LetB a b => flat_map (fun '(A, p, G1) =>
      flat_map (pop (fun u => u)) (check (mk A false (rooted p) :: G1) b)) (check G a)
  | Fn A b => flat_map (fun m => map (fun '(B, q, _) => (TArr A m B q, N, G)) (filter same (body A m b)))
      [N; everywhere A]
  | App (Fn A b) a => flat_map (fun '(A', m, G2) => if ty_dec A' A then
      map (fun '(B, q, _) => (B, q, G2)) (filter same (body A m b)) else []) (check G a)
  | App f a => flat_map (fun '(F, _, G1) => match F with
      | TArr A m B q => flat_map (fun '(A', p, G2) =>
          if ty_dec A' A then if leb p m then [(B, q, G2)] else [] else []) (check G1 a)
      | _ => [] end) (check G f)
  | Pair a b => flat_map (fun '(A, p, G1) =>
      map (fun '(B, q, G2) => (TProd A B, Y false p q, G2)) (check G1 b)) (check G a)
  | Fst e => flat_map (fun '(T, p, G1) => match T with
      | TProd A B => if negb (lin B) && noneb (child true p) then [(A, child false p, G1)] else []
      | _ => [] end) (check G e)
  | Snd e => flat_map (fun '(T, p, G1) => match T with
      | TProd A B => if negb (lin A) && noneb (child false p) then [(B, child true p, G1)] else []
      | _ => [] end) (check G e)
  | Inl B e => map (fun '(A, p, G1) => (TSum A B, Y false p N, G1)) (check G e)
  | Inr A e => map (fun '(B, p, G1) => (TSum A B, Y false N p, G1)) (check G e)
  | Case e a b => flat_map (fun '(T, p, G1) => match T with
      | TSum A B =>
          let l := child false p in let r := child true p in
          flat_map (fun '(T1, q1, Ga) => flat_map (fun '(T2, q2, Gb) =>
            if ty_dec T2 T1 then match joinb Ga Gb with
              | Some G2 => [(T1, union q1 q2, G2)] | None => [] end else [])
            (flat_map (pop (fun u => armb B u r)) (check (mk B false r :: G1) b)))
            (flat_map (pop (fun u => armb A u l)) (check (mk A false l :: G1) a))
      | _ => [] end) (check G e)
  | If c a b => flat_map (fun '(T, _, G1) => match T with
      | TBool _ => flat_map (fun '(T1, q1, Ga) => flat_map (fun '(T2, q2, Gb) =>
            if ty_dec T2 T1 then match joinb Ga Gb with
              | Some G2 => [(T1, union q1 q2, G2)] | None => [] end else [])
            (check G1 b)) (check G1 a)
      | _ => [] end) (check G c)
  | Cat a b => flat_map (fun '(A, _, G1) => match A with
      | TStr _ => flat_map (fun '(B, _, G2) => match B with
          | TStr _ => [(TStr _, N, G2)] | _ => [] end) (check G1 b)
      | _ => [] end) (check G a)
  | Len e => flat_map (fun '(T, _, G1) => match T with TStr _ => [(TNum _, N, G1)] | _ => [] end) (check G e)
  | Succ e => flat_map (fun '(T, _, G1) => match T with TNum _ => [(TNum _, N, G1)] | _ => [] end) (check G e)
  | Drop e => flat_map (fun '(T, _, G1) => if lin T then [(TUnit _, N, G1)] else []) (check G e)
  | Copy e => flat_map (fun '(T, p, G1) =>
      if negb (lin T) && noneb p then [(TProd T T, N, G1)] else []) (check G e)
  end.

(** Opens every hypothesis about where a result came from. *)
Ltac open := repeat (cbn beta iota in *; match goal with
  | H : In _ (flat_map _ _) |- _ => apply in_flat_map in H as (? & ? & ?)
  | H : In _ (map _ _) |- _ => apply in_map_iff in H as ([[? ?] ?] & ? & ?)
  | H : In _ (filter _ _) |- _ => apply filter_In in H as [? ?]
  | H : In _ [_] |- _ => destruct H as [H|[]]
  | H : In _ [] |- _ => destruct H
  | H : False |- _ => destruct H
  | H : In _ (pop _ ?r) |- _ => unfold pop in H
  | r : res |- _ => destruct r as [[? ?] ?]
  | H : In _ (match ?x with _ => _ end) |- _ => let Q := fresh "Q" in destruct x eqn:Q
  | H : (if ?x then true else false) = true |- _ => destruct x; [|discriminate H]
  | H : (_, _) = (_, _) |- _ => inversion H; subst; clear H
  end).

Lemma binding : forall P (Mem : P -> place -> Prop) x G e T q y G',
  ht Mem (x :: G) e T q (y :: G') -> e_ty y = e_ty x /\ e_prom y = e_prom x.
Proof. intros P Mem x G e T q y G' H. apply ht_ext in H. inversion H; subst; split; reflexivity. Qed.

(** The body of a function, and an arm of a [case]. *)
Lemma arm_ok : forall A u p, armb A u p = true -> arm_ends mt A u p.
Proof.
  unfold armb, arm_ends. intros A [] p H; [left; reflexivity|right]. cbn in H.
  apply andb_prop in H as [H L]. split; [apply noneb_ok; exact H|destruct (lin A); [discriminate|reflexivity]].
Qed.
Lemma let_ok : forall u p, u || noneb p = true -> let_ends mt u p.
Proof. intros [] p H; [left; reflexivity|right; apply noneb_ok; exact H]. Qed.

Lemma flat_l : forall p q : tree, inside mt false p (Y false p q). Proof. intros p q l M; exact M. Qed.
Lemma flat_r : forall p q : tree, inside mt true q (Y false p q). Proof. intros p q l M; exact M. Qed.
Lemma neg_ok : forall b, negb b = true -> b = false. Proof. intros []; [discriminate|reflexivity]. Qed.

(** The body of a function, read back from [check]. *)
Lemma body_ok : forall A m G b B q G',
  (forall G T p G', In (T, p, G') (check G b) -> ht mt G (erase b) T p G') ->
  In (B, q, G') (flat_map (pop (fun u => armb A u m)) (check (mk A false m :: G) b)) ->
  exists u, arm_ends mt A u m /\ ht mt (mk A false m :: G) (erase b) B q (mk A u m :: G').
Proof.
  intros A m G b B q G' IH H. open.
  match goal with X : In _ (check _ _) |- _ => apply IH in X; destruct (binding X); cbn in *; subst end.
  eexists; split; [apply arm_ok; eassumption|eassumption].
Qed.

Ltac back IH := repeat match goal with
  | H : In (_, _, _) (flat_map (pop _) _) |- _ =>
      apply body_ok in H; [destruct H as (? & ? & ?)|intros ? ? ? ?; apply IH]
  | H : In (_, _, _) (check _ _) |- _ => apply IH in H
  | H : andb _ _ = true |- _ => apply andb_prop in H as [? ?]
  end.
Ltac side := first [eassumption
  | apply neg_ok; assumption | apply child_ok | apply child_none; assumption | apply noneb_ok; assumption
  | apply leb_ok; assumption | apply joinb_ok; assumption | apply flat_l | apply flat_r
  | apply let_ok; assumption | intros ? M; exact M].

Theorem check_sound : forall e G T p G', In (T, p, G') (check G e) -> ht mt G (erase e) T p G'.
Proof.
  fix IH 1. intros e G T p G' H. destruct e; cbn [check erase] in *.
  5: { (* var *) destruct (nth_error G i) as [[A u q]|] eqn:E; [|destruct H].
    destruct (noneb q && negb (lin A)) eqn:Q.
    + destruct H as [H|[]]; inversion H; subst. apply andb_prop in Q as [Q L].
      eapply T_Many; [exact E|apply noneb_ok; exact Q|apply neg_ok; exact L].
    + destruct u; [destruct H|]. destruct H as [H|[]]; inversion H; subst. eapply T_Once; [exact E|intros l M; exact M]. }
  5: { (* let *) open. back IH. match goal with X : ht _ (_ :: _) _ _ _ (_ :: _) |- _ => destruct (binding X); cbn in *; subst end.
    eapply T_Let; side. }
  5: { (* let! *) open. back IH. match goal with X : ht _ (_ :: _) _ _ _ (_ :: _) |- _ => destruct (binding X); cbn in *; subst end.
    eapply T_LetB; [eassumption|apply rooted_ok|reflexivity|eassumption]. }
  5: { (* function *) apply in_flat_map in H as (m & _ & H). apply in_map_iff in H as ([[B q] G1] & E & H).
    inversion E; subst. apply filter_In in H as [H S]. destruct (ctx_dec G1 G'); [subst|discriminate].
    back IH. eapply T_Lam; eassumption. }
  5: { (* call *)
    assert (C : In (T, p, G') (flat_map (fun '(F, _, G1) => match F with
      | TArr A m B q => flat_map (fun '(A', p, G2) =>
          if ty_dec A' A then if leb p m then [(B, q, G2)] else [] else []) (check G1 e2)
      | _ => [] end) (check G e1)) -> ht mt G (Promise.App (erase e1) (erase e2)) T p G').
    { clear H. intros C. open. back IH. eapply T_App; [eassumption|eapply widen; [eassumption|side]|side]. }
    destruct e1; try exact (C H). clear C.
    apply in_flat_map in H as ([[A' m] G2] & H1 & H). destruct (ty_dec A' A); [subst|destruct H].
    apply in_map_iff in H as ([[B q] G1] & E & H). inversion E; subst.
    apply filter_In in H as [H S]. destruct (ctx_dec G1 G); [subst|discriminate].
    apply IH in H1. apply body_ok in H; [destruct H as (u & U & H)|intros ? ? ? ?; apply IH].
    cbn [erase]. eapply T_App with (p := N); [eapply T_Lam; eassumption|eassumption|side]. }
  10: { (* case *) open. back IH.
    do 2 match goal with X : ht _ (_ :: _) _ _ _ (mk ?A ?u ?p :: _) |- _ =>
      is_var A; destruct (binding X); cbn in *; subst A p end.
    eapply T_Case with (pa := child false _) (pb := child true _);
      [eassumption|side|side|eapply widen; [eassumption|apply union_l]|apply arm_ok; eassumption
      |eapply widen; [eassumption|apply union_r]|apply arm_ok; eassumption|side]. }
  10: { (* if *) open. back IH. eapply T_If;
    [eassumption|eapply widen; [eassumption|apply union_l]|eapply widen; [eassumption|apply union_r]|side]. }
  all: solve [open; back IH; econstructor; side].
Qed.

(** ** Running a program, and what a run loses *)

Definition out := option (val * nat * list nat).
Definition bind (o : out) (k : val -> nat -> list nat -> out) : out :=
  match o with Some (v, n, D) => k v n D | None => None end.

Fixpoint run (fuel : nat) (r : env) (n : nat) (e : tm) : out :=
  match fuel with 0 => None | S fuel =>
  let go := run fuel in
  match e with
  | Promise.Unit => Some (VUnit [], n, []) | Promise.Boo b => Some (VBoo [] b, n, [])
  | Promise.Num k => Some (VNum [] k, n, []) | Promise.New => Some (VStr [], n, [])
  | Promise.Var i => match look r i with Some v => Some (v, n, []) | None => None end
  | Promise.Let a b => bind (go r n a) (fun v n1 D1 =>
      bind (go (Cons v r) n1 b) (fun w n2 D2 => Some (w, n2, D1 ++ D2)))
  | Promise.LetB a b => bind (go r n a) (fun v n1 D1 =>
      bind (go (Cons (tag n1 v) r) (S n1) b) (fun w n2 D2 => Some (w, n2, D1 ++ D2)))
  | Lam b => Some (VClo [] r b, n, [])
  | Promise.App f a => bind (go r n f) (fun c n1 D1 => bind (go r n1 a) (fun v n2 D2 =>
      match c with
      | VClo ts r' b => bind (go (Cons v r') n2 b) (fun w n3 D3 => Some (w, n3, ts ++ D1 ++ D2 ++ D3))
      | _ => None end))
  | Promise.Pair a b => bind (go r n a) (fun v n1 D1 =>
      bind (go r n1 b) (fun w n2 D2 => Some (VPair [] v w, n2, D1 ++ D2)))
  | Promise.Fst e => bind (go r n e) (fun v n1 D =>
      match v with VPair ts v _ => Some (v, n1, ts ++ D) | _ => None end)
  | Promise.Snd e => bind (go r n e) (fun v n1 D =>
      match v with VPair ts _ w => Some (w, n1, ts ++ D) | _ => None end)
  | Promise.Inl e => bind (go r n e) (fun v n1 D => Some (VInl [] v, n1, D))
  | Promise.Inr e => bind (go r n e) (fun v n1 D => Some (VInr [] v, n1, D))
  | Promise.Case e a b => bind (go r n e) (fun s n1 D1 =>
      match s with
      | VInl ts v => bind (go (Cons v r) n1 a) (fun w n2 D2 => Some (w, n2, ts ++ D1 ++ D2))
      | VInr ts v => bind (go (Cons v r) n1 b) (fun w n2 D2 => Some (w, n2, ts ++ D1 ++ D2))
      | _ => None end)
  | Promise.If c a b => bind (go r n c) (fun s n1 D1 =>
      match s with
      | VBoo ts true => bind (go r n1 a) (fun w n2 D2 => Some (w, n2, ts ++ D1 ++ D2))
      | VBoo ts false => bind (go r n1 b) (fun w n2 D2 => Some (w, n2, ts ++ D1 ++ D2))
      | _ => None end)
  | Promise.Cat a b => bind (go r n a) (fun v n1 D1 =>
      bind (go r n1 b) (fun w n2 D2 => Some (VStr [], n2, toks v ++ toks w ++ D1 ++ D2)))
  | Promise.Len e => bind (go r n e) (fun v n1 D => Some (VNum [] 0, n1, toks v ++ D))
  | Promise.Succ e => bind (go r n e) (fun v n1 D =>
      match v with VNum ts k => Some (VNum [] (S k), n1, ts ++ D) | _ => None end)
  | Promise.Drop e => bind (go r n e) (fun v n1 D => Some (VUnit [], n1, toks v ++ D))
  | Promise.Copy e => bind (go r n e) (fun v n1 D => Some (VPair [] v v, n1, D))
  end end.

Theorem run_sound : forall fuel r n e v n' D, run fuel r n e = Some (v, n', D) -> ev r n e v n' D.
Proof.
  induction fuel as [|fuel IH]; intros r n e v n' D H; [discriminate|].
  destruct e; cbn [run] in H; unfold bind in H;
    repeat match type of H with
    | match run ?f ?r ?n ?e with _ => _ end = _ =>
        let Q := fresh "Q" in destruct (run f r n e) as [[[? ?] ?]|] eqn:Q; [apply IH in Q|discriminate H]
    | match ?x with _ => _ end = _ => destruct x eqn:?; try discriminate H
    end; inversion H; subst; econstructor; eassumption.
Qed.

(** ** The verdict on one closed program *)

Inductive answer := Typed | Loses | Refused.
Definition mem (t : nat) (l : list nat) : bool := existsb (Nat.eqb t) l.
Definition loses (o : out) : bool :=
  match o with
  | Some (v, n, D) => existsb (fun t => negb (mem t D) && negb (mem t (toks v))) (seq 0 n)
  | None => false end.
(** The language has no recursion, so this much fuel is ample for the small
    programs of the test. Too little can only turn [Loses] into [Refused]. *)
Definition verdict (e : atm) : answer :=
  match filter (fun '(_, _, G) => match G with [] => true | _ => false end) (check [] e) with
  | _ :: _ => Typed
  | [] => if loses (run 40 Nil 0 (erase e)) then Loses else Refused
  end.

(** [Typed]: the finer judgment accepts the program. *)
Theorem verdict_typed : forall e, verdict e = Typed -> exists T p, ht mt [] (erase e) T p [].
Proof.
  unfold verdict. intros e H.
  destruct (filter _ _) as [|[[T p] G] l] eqn:F; [destruct (loses _); discriminate|].
  assert (I : In (T, p, G) (filter (fun '(_, _, G) => match G with [] => true | _ => false end) (check [] e)))
    by (rewrite F; left; reflexivity).
  apply filter_In in I as [I E]. destruct G; [|discriminate]. exists T, p. apply check_sound; exact I.
Qed.

(** [Loses]: a run makes a promise that nothing meets and the result does not
    hold. So no notion of promise gives the program a type. *)
Theorem verdict_loses : forall e, verdict e = Loses ->
  (exists v n D t, ev Nil 0 (erase e) v n D /\ t < n /\ ~ In t D /\ ~ In t (toks v)) /\
  forall (P : Type) (Mem : P -> place -> Prop) T q, ~ ht Mem [] (erase e) T q [].
Proof.
  unfold verdict. intros e H. destruct (filter _ _); [|discriminate].
  destruct (run 40 Nil 0 (erase e)) as [[[v n] D]|] eqn:R; [|discriminate].
  destruct (loses _) eqn:L in H; [|discriminate]. unfold loses in L.
  apply existsb_exists in L as (t & I & L). apply in_seq in I. apply andb_prop in L as [L1 L2].
  assert (M : forall l, negb (mem t l) = true -> ~ In t l).
  { intros l X I'. apply negb_true_iff in X. unfold mem in X.
    assert (Y : existsb (Nat.eqb t) l = true) by (apply existsb_exists; exists t; split; [exact I'|apply Nat.eqb_refl]).
    rewrite Y in X; discriminate. }
  apply run_sound in R. split.
  - exists v, n, D, t. repeat split; [exact R|lia|apply M; exact L1|apply M; exact L2].
  - intros P Mem T q X. destruct (no_silent_loss X R (t := t)) as [K|K]; [lia| |]; revert K; apply M; assumption.
Qed.

(** The two types a program of the test may have to name. *)
Definition num_t : Ty := TNum _.
Definition str_t : Ty := TStr _.
