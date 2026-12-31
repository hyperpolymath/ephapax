(* SPDX-License-Identifier: MPL-2.0 *)
(* Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell *)
(** * SecretCheck: the rules of Secret.v as a program

    [check] decides if a program follows the rules. [check_exact] proves that
    it gives the right answer both ways, for programs that name the types a
    checker cannot guess. [go] runs a program, and [go_sound] proves that such
    a run is one of [Noninterference.run]. [verdict] puts both together for the
    differential test against the compiler
    (src/ephapax-cli/tests/secret_model.rs). *)

Require Import Coq.Lists.List Coq.Bool.Bool Coq.Arith.Arith.
Import ListNotations.
Require Ephapax.Secret Ephapax.Noninterference.
Import Secret (tm, ty(..), entry(..), e_ty, e_used, ctx, sec, ends, mark, seal, join(..), ht(..), ext(..), ht_ext).
Import Noninterference (val(..), env(..), look, same, event(..), trace, run(..)).
Set Implicit Arguments.

(** ** Programs with the types a checker cannot guess *)
Inductive atm : Type :=
  | Unit | Str | Boo (b : bool) | Num (k : nat) | Var (i : nat)
  | Host | Lend (i : nat) | Eq (i j : nat) | Erase (e : atm) | Drop (e : atm)
  | Let (a b : atm) | LetB (a b : atm) | Split (a b : atm)
  | Fn (A : ty) (b : atm) | App (f a : atm)
  | Pair (a b : atm) | Fst (e : atm) | Snd (e : atm)
  | Inl (B : ty) (e : atm) | Inr (A : ty) (e : atm) | Case (e a b : atm) | If (c a b : atm)
  | Len (e : atm) | Copy (e : atm).

Fixpoint strip (e : atm) : tm :=
  match e with
  | Unit => Secret.Unit | Str => Secret.Str | Boo b => Secret.Boo b | Num k => Secret.Num k
  | Var i => Secret.Var i | Host => Secret.Host | Lend i => Secret.Lend i | Eq i j => Secret.Eq i j
  | Erase e => Secret.Erase (strip e) | Drop e => Secret.Drop (strip e)
  | Let a b => Secret.Let (strip a) (strip b) | LetB a b => Secret.LetB (strip a) (strip b)
  | Split a b => Secret.Split (strip a) (strip b)
  | Fn _ b => Secret.Lam (strip b) | App f a => Secret.App (strip f) (strip a)
  | Pair a b => Secret.Pair (strip a) (strip b) | Fst e => Secret.Fst (strip e) | Snd e => Secret.Snd (strip e)
  | Inl _ e => Secret.Inl (strip e) | Inr _ e => Secret.Inr (strip e)
  | Case e a b => Secret.Case (strip e) (strip a) (strip b) | If c a b => Secret.If (strip c) (strip a) (strip b)
  | Len e => Secret.Len (strip e) | Copy e => Secret.Copy (strip e)
  end.

(** [Secret.ht], but a function, [inl] and [inr] have the type they name. *)
Inductive aht : ctx -> atm -> ty -> ctx -> Prop :=
  | A_Unit : forall G, aht G Unit TUnit G
  | A_Str : forall G, aht G Str TStr G
  | A_Boo : forall G b, aht G (Boo b) TBool G
  | A_Num : forall G k, aht G (Num k) TNum G
  | A_Once : forall G i T, nth_error G i = Some (mk T false) -> aht G (Var i) T (mark G i)
  | A_Many : forall G i T u, nth_error G i = Some (mk T u) -> sec T = false -> aht G (Var i) T G
  | A_Host : forall G, aht G Host TSec G
  | A_Lend : forall G i, nth_error G i = Some (mk TSec false) -> aht G (Lend i) TNum G
  | A_Eq : forall G i j, nth_error G i = Some (mk TSec false) -> nth_error G j = Some (mk TSec false) -> aht G (Eq i j) TBool G
  | A_Erase : forall G G1 e, aht G e TSec G1 -> aht G (Erase e) TUnit G1
  | A_Drop : forall G G1 e T, aht G e T G1 -> aht G (Drop e) TUnit G1
  | A_Let : forall G G1 G2 a b A B u, aht G a A G1 -> sec A = false ->
      aht (mk A false :: G1) b B (mk A u :: G2) -> aht G (Let a b) B G2
  | A_LetB : forall G G1 G2 a b A B, aht G a A G1 ->
      aht (mk A false :: G1) b B (mk A true :: G2) -> aht G (LetB a b) B G2
  | A_Fn : forall G b A B u, aht (mk A false :: seal G) b B (mk A u :: seal G) -> ends A u -> aht G (Fn A b) (TArr A B) G
  | A_App : forall G G1 G2 f a A B, aht G f (TArr A B) G1 -> aht G1 a A G2 -> aht G (App f a) B G2
  | A_Pair : forall G G1 G2 a b A B, aht G a A G1 -> aht G1 b B G2 -> aht G (Pair a b) (TProd A B) G2
  | A_Split : forall G G1 G2 a b A B T ua ub, aht G a (TProd A B) G1 ->
      aht (mk B false :: mk A false :: G1) b T (mk B ub :: mk A ua :: G2) -> ends A ua -> ends B ub ->
      aht G (Split a b) T G2
  | A_Fst : forall G G1 e A B, aht G e (TProd A B) G1 -> sec B = false -> aht G (Fst e) A G1
  | A_Snd : forall G G1 e A B, aht G e (TProd A B) G1 -> sec A = false -> aht G (Snd e) B G1
  | A_Inl : forall G G1 e A B, aht G e A G1 -> aht G (Inl B e) (TSum A B) G1
  | A_Inr : forall G G1 e A B, aht G e B G1 -> aht G (Inr A e) (TSum A B) G1
  | A_Case : forall G G1 Ga Gb G2 e a b A B T ua ub, aht G e (TSum A B) G1 ->
      aht (mk A false :: G1) a T (mk A ua :: Ga) -> ends A ua ->
      aht (mk B false :: G1) b T (mk B ub :: Gb) -> ends B ub ->
      join Ga Gb G2 -> aht G (Case e a b) T G2
  | A_If : forall G G1 Ga Gb G2 c a b T, aht G c TBool G1 ->
      aht G1 a T Ga -> aht G1 b T Gb -> join Ga Gb G2 -> aht G (If c a b) T G2
  | A_Len : forall G G1 e, aht G e TStr G1 -> aht G (Len e) TNum G1
  | A_Copy : forall G G1 e T, aht G e T G1 -> sec T = false -> aht G (Copy e) (TProd T T) G1.

(** So all that [Secret.v] and the two files after it prove holds for it. *)
Theorem aht_ht : forall G e T G', aht G e T G' -> ht G (strip e) T G'.
Proof. induction 1; cbn; econstructor; eassumption. Qed.

(** ** The checker *)
Definition ty_dec : forall A B : ty, {A = B} + {A <> B}.
Proof. decide equality. Defined.
Definition res := option (ty * ctx).
Definition bind {X Y : Type} (o : option X) (k : X -> option Y) : option Y := match o with Some x => k x | None => None end.
Definition endsb (A : ty) (u : bool) : bool := u || negb (sec A).
(** Ends the newest variable, if [ok] of its type and use. *)
Definition pop (ok : ty -> bool -> bool) (r : ty * ctx) : res :=
  match r with (T, mk A u :: G) => if ok A u then Some (T, G) else None | _ => None end.
Fixpoint joinb (G H : ctx) : option ctx :=
  match G, H with
  | [], [] => Some []
  | mk A u :: G, mk B v :: H => if ty_dec A B then if eqb u v || negb (sec A) then
      option_map (cons (mk A (u || v))) (joinb G H) else None else None
  | _, _ => None
  end.
Definition both (x y : ty * ctx) : res :=
  match x, y with (T, Ga), (T', Gb) => if ty_dec T' T then option_map (pair T) (joinb Ga Gb) else None end.
Definition unused (G : ctx) (i : nat) : bool :=
  match nth_error G i with Some (mk TSec false) => true | _ => false end.

(** A variable is always marked. That is never worse: only [let!] asks if a
    variable that owns no secret was used, and it wants that. *)
Fixpoint check (G : ctx) (e : atm) : res :=
  match e with
  | Unit => Some (TUnit, G) | Str => Some (TStr, G) | Boo _ => Some (TBool, G) | Num _ => Some (TNum, G)
  | Host => Some (TSec, G)
  | Var i => bind (nth_error G i) (fun x => if e_used x && sec (e_ty x) then None else Some (e_ty x, mark G i))
  | Lend i => if unused G i then Some (TNum, G) else None
  | Eq i j => if unused G i && unused G j then Some (TBool, G) else None
  | Erase e => bind (check G e) (fun '(T, G1) => match T with TSec => Some (TUnit, G1) | _ => None end)
  | Drop e => bind (check G e) (fun '(_, G1) => Some (TUnit, G1))
  | Let a b => bind (check G a) (fun '(A, G1) => if sec A then None else
      bind (check (mk A false :: G1) b) (pop (fun _ _ => true)))
  | LetB a b => bind (check G a) (fun '(A, G1) => bind (check (mk A false :: G1) b) (pop (fun _ u => u)))
  | Split a b => bind (check G a) (fun '(T, G1) => match T with
      | TProd A B => bind (bind (check (mk B false :: mk A false :: G1) b) (pop endsb)) (pop endsb) | _ => None end)
  | Fn A b => bind (bind (check (mk A false :: seal G) b) (pop endsb)) (fun '(B, _) => Some (TArr A B, G))
  | App f a => bind (check G f) (fun '(F, G1) => match F with
      | TArr A B => bind (check G1 a) (fun '(A', G2) => if ty_dec A' A then Some (B, G2) else None) | _ => None end)
  | Pair a b => bind (check G a) (fun '(A, G1) => bind (check G1 b) (fun '(B, G2) => Some (TProd A B, G2)))
  | Fst e => bind (check G e) (fun '(T, G1) => match T with TProd A B => if sec B then None else Some (A, G1) | _ => None end)
  | Snd e => bind (check G e) (fun '(T, G1) => match T with TProd A B => if sec A then None else Some (B, G1) | _ => None end)
  | Inl B e => bind (check G e) (fun '(A, G1) => Some (TSum A B, G1))
  | Inr A e => bind (check G e) (fun '(B, G1) => Some (TSum A B, G1))
  | Case e a b => bind (check G e) (fun '(T, G1) => match T with
      | TSum A B => bind (bind (check (mk A false :: G1) a) (pop endsb)) (fun x =>
          bind (bind (check (mk B false :: G1) b) (pop endsb)) (both x)) | _ => None end)
  | If c a b => bind (check G c) (fun '(T, G1) => match T with
      | TBool => bind (check G1 a) (fun x => bind (check G1 b) (both x)) | _ => None end)
  | Len e => bind (check G e) (fun '(T, G1) => match T with TStr => Some (TNum, G1) | _ => None end)
  | Copy e => bind (check G e) (fun '(T, G1) => if sec T then None else Some (TProd T T, G1))
  end.

(** ** What it accepts follows the rules *)
Lemma endsb_ok : forall A u, endsb A u = true <-> ends A u.
Proof. unfold endsb, ends. intros A [|]; destruct (sec A); cbn; intuition discriminate. Qed.
Lemma unused_ok : forall G i, unused G i = true <-> nth_error G i = Some (mk TSec false).
Proof.
  unfold unused. intros G i. split; [|intros ->; reflexivity].
  destruct (nth_error G i) as [[[] []]|]; intros; try discriminate; reflexivity.
Qed.
Lemma mark_used : forall G i T, nth_error G i = Some (mk T true) -> mark G i = G.
Proof.
  induction G as [|[A u] G IH]; intros [|i] T E; cbn in *; try discriminate; [inversion E; reflexivity|].
  f_equal. eauto.
Qed.
Lemma joinb_ok : forall G H K, joinb G H = Some K -> join G H K.
Proof.
  induction G as [|[A u] G IH]; intros [|[B v] H] K E; cbn in E; try discriminate; [inversion E; constructor|].
  destruct (ty_dec A B); [subst|discriminate]. destruct (eqb u v || negb (sec B)) eqn:Q; [|discriminate].
  destruct (joinb G H) eqn:J; [|discriminate]. inversion E; subst. constructor; [|apply IH; exact J].
  apply orb_prop in Q as [Q|Q]; [left; apply eqb_prop, Q|right; apply negb_true_iff, Q].
Qed.
Lemma seal_ends : forall G G', ext (seal G) G' -> G' = seal G.
Proof.
  induction G as [|[A u] G IH]; cbn; intros G' X; inversion X as [|? ? ? ? ? U Y]; subst; [reflexivity|].
  rewrite (IH _ Y), (U eq_refl). reflexivity.
Qed.
Lemma aht_ext : forall G e T G', aht G e T G' -> ext G G'.
Proof. intros G e T G' H. exact (ht_ext (aht_ht H)). Qed.

Ltac open := repeat (cbn beta iota in *; match goal with
  | H : bind ?x _ = Some _ |- _ => let Q := fresh "Q" in destruct x eqn:Q; cbn [bind] in H; [|discriminate H]
  | p : (_ * _)%type |- _ => destruct p
  | H : pop _ (_, ?G) = Some _ |- _ => destruct G as [|[? ?] ?]; cbn [pop] in H; [discriminate H|]
  | H : both _ _ = Some _ |- _ => unfold both in H
  | H : option_map _ ?x = Some _ |- _ => let Q := fresh "Q" in destruct x eqn:Q; cbn [option_map] in H; [|discriminate H]
  | H : (if ?x then _ else _) = Some _ |- _ => let Q := fresh "Q" in destruct x eqn:Q; try discriminate H
  | H : match ?T with _ => _ end = Some _ |- _ => is_var T; destruct T; try discriminate H
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
  end).
Lemma newest : forall A u G e T B v G', aht (mk A u :: G) e T (mk B v :: G') -> B = A /\ ext G G'.
Proof. intros A u G e T B v G' H. apply aht_ext in H. inversion H; auto. Qed.
(** The variables that end are the ones that began. *)
Ltac kept := repeat match goal with
  | H : aht (mk ?A _ :: _) _ _ (mk ?B _ :: _) |- _ =>
      first [constr_eq A B; fail 1 | let X := fresh "X" in destruct (newest H) as [X _]; subst B] end.

Theorem check_sound : forall e G T G', check G e = Some (T, G') -> aht G e T G'.
Proof.
  induction e; intros G T G' H; cbn [check] in H; open;
    repeat match goal with IH : forall G T G', check G ?e = _ -> _, Q : check _ ?e = _ |- _ => apply IH in Q end;
    repeat match goal with
      | Q : endsb _ _ = true |- _ => apply endsb_ok in Q | Q : unused _ _ = true |- _ => apply unused_ok in Q
      | Q : joinb _ _ = Some _ |- _ => apply joinb_ok in Q end;
    kept; try solve [econstructor; eassumption].
  - (* a variable *) destruct e as [T u]. cbn in *. destruct u.
    + rewrite (mark_used _ _ Q). eapply A_Many; eassumption.
    + apply A_Once. exact Q.
  - (* split *) match goal with H : aht (_ :: _ :: _) _ _ _ |- _ => pose proof (aht_ext H) as X end.
    inversion X as [|? ? ? ? ? _ Y]; subst. inversion Y; subst. eapply A_Split; eassumption.
  - (* a function *) match goal with H : aht (_ :: seal _) _ _ _ |- _ => destruct (newest H) as [_ X] end.
    apply seal_ends in X. subst. eapply A_Fn; eassumption.
Qed.

(** ** What follows the rules is accepted *)

(** [H] is [G], with more marks on what owns no secret. *)
Inductive over : ctx -> ctx -> Prop :=
  | V_nil : over [] []
  | V_cons : forall T u v G H, (u = true -> v = true) -> (sec T = true -> u = v) -> over G H ->
      over (mk T u :: G) (mk T v :: H).

Lemma over_refl : forall G, over G G.
Proof. induction G as [|[]]; constructor; auto. Qed.
Lemma over_seal : forall G H, over G H -> seal H = seal G.
Proof. induction 1; cbn; [reflexivity|f_equal; exact IHover]. Qed.
Lemma over_look : forall G H, over G H -> forall i T u, nth_error G i = Some (mk T u) ->
  exists v, nth_error H i = Some (mk T v) /\ (sec T = true -> u = v).
Proof. induction 1; intros [|i] A w E; cbn in *; try discriminate; [inversion E; subst; eauto|eauto]. Qed.
Lemma over_mark : forall G H, over G H -> forall i, over (mark G i) (mark H i).
Proof. induction 1; intros [|i]; cbn; constructor; auto. Qed.
Lemma over_more : forall G H, over G H -> forall i T u, nth_error G i = Some (mk T u) -> sec T = false -> over G (mark H i).
Proof.
  induction 1; intros [|i] A w E S; cbn in *; try discriminate; [inversion E; subst|]; constructor; eauto.
  intros X. rewrite X in S. discriminate.
Qed.
Lemma over_join : forall Ga Gb G, join Ga Gb G -> forall Ha Hb, over Ga Ha -> over Gb Hb ->
  exists H, joinb Ha Hb = Some H /\ over G H.
Proof.
  induction 1 as [|T u1 u2 G1 G2 G C J IH]; intros Ha Hb X Y; inversion X as [|? ? v1 ? ? P1 E1 O1]; subst;
    inversion Y as [|? ? v2 ? ? P2 E2 O2]; subst; [exists []; split; [reflexivity|constructor]|].
  destruct (IH _ _ O1 O2) as (K & E & O). exists (mk T (v1 || v2) :: K). split.
  - cbn. destruct (ty_dec T T); [|contradiction]. replace (eqb v1 v2 || negb (sec T)) with true; [rewrite E; reflexivity|].
    symmetry. destruct (sec T); [|apply orb_true_r]. destruct C as [C|C]; [|discriminate].
    rewrite <- (E1 eq_refl), <- (E2 eq_refl), C, eqb_reflx. reflexivity.
  - constructor; [|intros S; rewrite (E1 S), (E2 S); reflexivity|exact O].
    intros Q. apply orb_prop in Q as [->| ->]; [rewrite (P1 eq_refl)|rewrite (P2 eq_refl)]; auto using orb_true_r.
Qed.
Lemma over_ends : forall A u v, ends A u -> (u = true -> v = true) -> endsb A v = true.
Proof. intros A u v [->|S] P; apply endsb_ok; [left; auto|right; exact S]. Qed.

Ltac use O := match goal with IH : forall H, over ?G H -> _ |- _ => match type of O with over G _ =>
    let E := fresh "E" in let O' := fresh "O" in let X := fresh "H" in destruct (IH _ O) as (X & E & O'); clear IH; rewrite E; cbn [bind] end end.
Ltac more := match goal with
  | O : over ?G ?H |- context [check ?H _] => use O
  | O : over ?G ?H |- context [check (mk ?A false :: ?H) _] => use (@V_cons A false false _ _ (fun x => x) (fun _ => eq_refl) O)
  | O : over (_ :: _) ?H |- _ => inversion O; subst; clear O; cbn [pop bind]
  | S : sec ?A = _ |- context [sec ?A] => rewrite S
  | E : ends ?A ?u, P : ?u = true -> ?v = true |- context [endsb ?A ?v] => rewrite (over_ends E P); cbn [bind]
  | P : true = true -> ?v = true |- context [if ?v then _ else _] => rewrite (P eq_refl)
  | |- context [ty_dec ?A ?A] => destruct (ty_dec A A); [|contradiction]
  | J : join ?Ga ?Gb _, X : over ?Ga ?Ha, Y : over ?Gb ?Hb |- context [joinb ?Ha ?Hb] =>
      let E := fresh "E" in destruct (over_join J X Y) as (? & E & ?); rewrite E; cbn [option_map]
  | |- context [both _ _] => unfold both
  end.

Theorem check_complete : forall G e T G', aht G e T G' -> forall H, over G H ->
  exists H', check H e = Some (T, H') /\ over G' H'.
Proof.
  induction 1; intros K O; cbn [check];
    try solve [repeat more; eexists; split; [reflexivity|assumption]].
  - (* once *) destruct (over_look O _ H) as (v & E & S). rewrite E. cbn. eexists. split; [|apply over_mark, O].
    destruct (sec T); [rewrite <- (S eq_refl)|rewrite andb_false_r]; reflexivity.
  - (* many *) destruct (over_look O _ H) as (v & E & S). rewrite E. cbn. rewrite H0, andb_false_r.
    eexists. split; [reflexivity|eapply over_more; eassumption].
  - (* lend *) destruct (over_look O _ H) as (v & E & S). rewrite <- (S eq_refl) in E.
    rewrite (proj2 (unused_ok _ _) E). eauto.
  - (* eq *) destruct (over_look O _ H) as (v & E & S). rewrite <- (S eq_refl) in E. rewrite (proj2 (unused_ok _ _) E).
    destruct (over_look O _ H0) as (w & E' & S'). rewrite <- (S' eq_refl) in E'. rewrite (proj2 (unused_ok _ _) E'). cbn. eauto.
  - (* fn *) rewrite (over_seal O).
    destruct (IHaht (mk A false :: seal G)) as (L & E & O'); [apply over_refl|]. rewrite E. cbn [bind].
    inversion O' as [|? ? v ? ? P _ _]; subst. cbn [pop bind]. rewrite (over_ends H0 P). cbn. eauto.
  - (* split *) use O. use (@V_cons B false false _ _ (fun x => x) (fun _ => eq_refl)
      (@V_cons A false false _ _ (fun x => x) (fun _ => eq_refl) O0)).
    repeat (more; cbn [pop bind]). eauto.
Qed.

(** The checker is right both ways, for a closed program. *)
Theorem check_exact : forall e T, (exists G, check [] e = Some (T, G)) <-> aht [] e T [].
Proof.
  intros e T. split; [intros [G E]|intros H].
  - apply check_sound in E. pose proof (aht_ext E) as X. inversion X; subst. exact E.
  - destruct (check_complete H V_nil) as (G & E & _). eauto.
Qed.

(** ** Runs *)

(** The host of the test: the first secret is [0], the second [1], then again
    [0]. Asked about a secret with the byte [b] it answers [b + 2]. *)
Definition key (n : nat) : list nat := [Nat.modulo n 2].
Definition asked (bs : list nat) : nat := match bs with b :: _ => b + 2 | [] => 0 end.

(** [n] is how many secrets the host gave before. *)
Fixpoint go (fuel : nat) (r : env) (n : nat) (e : tm) : option (val * nat * trace) :=
  match fuel with 0 => None | S fuel =>
  let go := go fuel in
  match e with
  | Secret.Unit => Some (VUnit, n, []) | Secret.Str => Some (VBuf [], n, [])
  | Secret.Boo b => Some (VBoo b, n, []) | Secret.Num k => Some (VNum k, n, [])
  | Secret.Var i => bind (look r i) (fun v => Some (v, n, []))
  | Secret.Host => Some (VBuf (key n), S n, [Gave])
  | Secret.Lend i => match look r i with Some (VBuf bs) => Some (VNum (asked bs), n, [Said (asked bs)]) | _ => None end
  | Secret.Eq i j => match look r i, look r j with
      | Some (VBuf a), Some (VBuf b) => Some (VBoo (same a b), n, [Same (same a b)]) | _, _ => None end
  | Secret.Erase e => bind (go r n e) (fun '(v, n1, X) => match v with VBuf _ => Some (VUnit, n1, X ++ [Wiped]) | _ => None end)
  | Secret.Drop e => bind (go r n e) (fun '(v, n1, X) => Some (VUnit, n1, X ++ [Wiped]))
  | Secret.Let a b | Secret.LetB a b => bind (go r n a) (fun '(v, n1, X) =>
      bind (go (Cons v r) n1 b) (fun '(w, n2, P) => Some (w, n2, X ++ P)))
  | Secret.Split a b => bind (go r n a) (fun '(v, n1, X) => match v with
      | VPair v1 v2 => bind (go (Cons v2 (Cons v1 r)) n1 b) (fun '(w, n2, P) => Some (w, n2, X ++ P)) | _ => None end)
  | Secret.Lam b => Some (VClo r b, n, [])
  | Secret.App f a => bind (go r n f) (fun '(c, n1, X) => bind (go r n1 a) (fun '(v, n2, P) => match c with
      | VClo r' b => bind (go (Cons v r') n2 b) (fun '(w, n3, Q) => Some (w, n3, X ++ P ++ Q)) | _ => None end))
  | Secret.Pair a b => bind (go r n a) (fun '(v, n1, X) => bind (go r n1 b) (fun '(w, n2, P) => Some (VPair v w, n2, X ++ P)))
  | Secret.Fst e => bind (go r n e) (fun '(v, n1, X) => match v with VPair v _ => Some (v, n1, X) | _ => None end)
  | Secret.Snd e => bind (go r n e) (fun '(v, n1, X) => match v with VPair _ w => Some (w, n1, X) | _ => None end)
  | Secret.Inl e => bind (go r n e) (fun '(v, n1, X) => Some (VInl v, n1, X))
  | Secret.Inr e => bind (go r n e) (fun '(v, n1, X) => Some (VInr v, n1, X))
  | Secret.Case e a b => bind (go r n e) (fun '(s, n1, X) => match s with
      | VInl v => bind (go (Cons v r) n1 a) (fun '(w, n2, P) => Some (w, n2, X ++ P))
      | VInr v => bind (go (Cons v r) n1 b) (fun '(w, n2, P) => Some (w, n2, X ++ P)) | _ => None end)
  | Secret.If c a b => bind (go r n c) (fun '(s, n1, X) => match s with
      | VBoo t => bind (go r n1 (if t then a else b)) (fun '(w, n2, P) => Some (w, n2, X ++ P)) | _ => None end)
  | Secret.Len e => bind (go r n e) (fun '(v, n1, X) => match v with VBuf bs => Some (VNum (length bs), n1, X) | _ => None end)
  | Secret.Copy e => bind (go r n e) (fun '(v, n1, X) => Some (VPair v v, n1, X))
  end end.

Theorem go_sound : forall fuel r n e v n' O, go fuel r n e = Some (v, n', O) -> run r e v O.
Proof.
  induction fuel as [|fuel IH]; intros r n e v n' O H; [discriminate|].
  destruct e; cbn [go] in H; unfold bind in H;
    repeat match type of H with
    | match go ?f ?r ?n ?e with _ => _ end = _ =>
        let Q := fresh "Q" in destruct (go f r n e) as [[[? ?] ?]|] eqn:Q; [apply IH in Q|discriminate H]
    | match ?x with _ => _ end = _ => destruct x eqn:?; try discriminate H
    end; inversion H; subst; try solve [econstructor; eassumption].
  (* if *) destruct b; [eapply R_IfT|eapply R_IfF]; eassumption.
Qed.

(** ** The verdict on one closed program *)
Inductive answer := Refused | Stuck | Gives (k : nat) (O : trace).
(** A result of the test programs as the number that it is in the wasm. *)
Definition number (v : val) : option nat :=
  match v with VUnit => Some 0 | VBoo b => Some (if b then 1 else 0) | VNum k => Some k | _ => None end.
(** The language has no recursion, so this much fuel is ample for the small
    programs of the test. Too little gives [Stuck], which the test refuses. *)
Definition verdict (e : atm) : answer :=
  match check [] e with
  | None => Refused
  | Some _ => match go 40 Nil 0 (strip e) with
      | Some (v, _, X) => match number v with Some k => Gives k X | None => Stuck end | None => Stuck end
  end.

(** [Refused]: no type at all, so the program breaks a rule. *)
Theorem verdict_refused : forall e, verdict e = Refused <-> forall T, ~ aht [] e T [].
Proof.
  unfold verdict. intros e. split.
  - destruct (check [] e) as [p|] eqn:E.
    + destruct (go _ _ _ _) as [[[v n] X]|]; [destruct (number v)|]; discriminate.
    + intros _ T H. apply check_exact in H as [G X]. rewrite X in E. discriminate.
  - intros N. destruct (check [] e) as [[T G]|] eqn:E; [|reflexivity].
    destruct (N T). apply check_exact. exists G. exact E.
Qed.

(** [Gives]: it follows the rules, and has this run. *)
Theorem verdict_gives : forall e k O, verdict e = Gives k O ->
  exists T v, ht [] (strip e) T [] /\ run Nil (strip e) v O /\ number v = Some k.
Proof.
  unfold verdict. intros e k O H. destruct (check [] e) as [[T G]|] eqn:E; [|discriminate].
  destruct (go 40 Nil 0 (strip e)) as [[[v n] P]|] eqn:R; [|discriminate].
  destruct (number v) eqn:N; [|discriminate]. inversion H; subst. exists T, v. repeat split; [|exact (go_sound _ _ _ _ R)|exact N].
  apply aht_ht, check_exact. exists G. exact E.
Qed.

(** The verdict as one word, for the verdict file: the result, and then what
    can be seen, in order. *)
Require Import Coq.Strings.String Coq.Strings.Ascii.
Local Open Scope string_scope.
Definition digit (k : nat) : string := if Nat.ltb k 10 then String (ascii_of_nat (48 + k)) "" else "?".
Definition sign (x : event) : string :=
  match x with Gave => "g" | Wiped => "w" | Said k => "s" ++ digit k | Same b => if b then "e1" else "e0" end.
Definition show (a : answer) : string :=
  match a with
  | Refused => "Refused" | Stuck => "Stuck" | Gives k X => "Gives:" ++ digit k ++ ":" ++ concat "" (map sign X)
  end.
