-- SPDX-License-Identifier: MPL-2.0
-- Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
{-# OPTIONS --safe --without-K #-}

-- A judgment in which `let` is flexible and `let!` is strict. The Rocq twin
-- is formal/Promise.v: the same names, rules and statements. The README
-- lists the correspondence and what is outside its scope.
module Promise where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- ---------------------------------------------------------------- logic

data ⊥ : Set where

absurd : {A : Set} → ⊥ → A
absurd ()

infixr 4 _⊎_
data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

either : {A B C : Set} → (A → C) → (B → C) → A ⊎ B → C
either f g (inl a) = f a
either f g (inr b) = g b

infixr 4 _,_
infixr 5 _×_
record _×_ (A B : Set) : Set where
  constructor _,_
  field fst : A
        snd : B
open _×_

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field one : A
        two : B one

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : {A : Set} (B : A → Set) {x y : A} → x ≡ y → B x → B y
subst B refl b = b

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 6 _∨_
_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

infix 4 _≤_ _<_ _∈_
data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤
≤-refl (suc n) = s≤ (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤ _ = z≤
≤-trans (s≤ p) (s≤ q) = s≤ (≤-trans p q)

≤-suc : ∀ n → n ≤ suc n
≤-suc zero = z≤
≤-suc (suc n) = s≤ (≤-suc n)

irrefl : ∀ {n} → n < n → ⊥
irrefl (s≤ p) = irrefl p

below : ∀ t n → (t < n) ⊎ (n ≤ t)
below t zero = inr z≤
below zero (suc n) = inl (s≤ z≤)
below (suc t) (suc n) = either (λ p → inl (s≤ p)) (λ p → inr (s≤ p)) (below t n)

first : ∀ {n t} → n ≤ t → (n ≡ t) ⊎ (n < t)
first {t = zero} z≤ = inl refl
first {t = suc t} z≤ = inr (s≤ z≤)
first (s≤ p) = either (λ e → inl (cong suc e)) (λ q → inr (s≤ q)) (first p)

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

data _∈_ (t : Nat) : List Nat → Set where
  here : ∀ {xs} → t ∈ (t ∷ xs)
  there : ∀ {x xs} → t ∈ xs → t ∈ (x ∷ xs)

onL : ∀ {t xs} ys → t ∈ xs → t ∈ (xs ++ ys)
onL ys here = here
onL ys (there m) = there (onL ys m)

onR : ∀ {t} xs {ys} → t ∈ ys → t ∈ (xs ++ ys)
onR [] m = m
onR (x ∷ xs) m = there (onR xs m)

split : ∀ {t} xs {ys} → t ∈ (xs ++ ys) → (t ∈ xs) ⊎ (t ∈ ys)
split [] m = inr m
split (x ∷ xs) here = inl here
split (x ∷ xs) (there m) = either (λ p → inl (there p)) inr (split xs m)

nth : {A : Set} → List A → Nat → Maybe A
nth [] _ = nothing
nth (x ∷ _) zero = just x
nth (_ ∷ xs) (suc i) = nth xs i

-- ------------------------------------------------- terms and run time

-- A place in a value: `false` is the left part (or `inl`), `true` the right.
Place : Set
Place = List Bool

data Tm : Set where
  Unit New : Tm
  Boo : Bool → Tm
  Num Var : Nat → Tm
  Let LetB App Pair Cat : Tm → Tm → Tm
  Lam Fst Snd Inl Inr Len Succ Drop Copy : Tm → Tm
  Case If : Tm → Tm → Tm → Tm

data Val : Set
data Env : Set
data Val where
  vunit vstr : List Nat → Val
  vboo : List Nat → Bool → Val
  vnum : List Nat → Nat → Val
  vpair : List Nat → Val → Val → Val
  vinl vinr : List Nat → Val → Val
  vclo : List Nat → Env → Tm → Val
data Env where
  nil : Env
  cons : Val → Env → Env

look : Env → Nat → Maybe Val
look nil _ = nothing
look (cons v _) zero = just v
look (cons _ r) (suc i) = look r i

root : Val → List Nat
root (vunit ts) = ts
root (vstr ts) = ts
root (vboo ts _) = ts
root (vnum ts _) = ts
root (vpair ts _ _) = ts
root (vinl ts _) = ts
root (vinr ts _) = ts
root (vclo ts _ _) = ts

tag : Nat → Val → Val
tag t (vunit ts) = vunit (t ∷ ts)
tag t (vstr ts) = vstr (t ∷ ts)
tag t (vboo ts b) = vboo (t ∷ ts) b
tag t (vnum ts k) = vnum (t ∷ ts) k
tag t (vpair ts a b) = vpair (t ∷ ts) a b
tag t (vinl ts a) = vinl (t ∷ ts) a
tag t (vinr ts a) = vinr (t ∷ ts) a
tag t (vclo ts r b) = vclo (t ∷ ts) r b

-- Every token on a value.
toks : Val → List Nat
toks (vunit ts) = ts
toks (vstr ts) = ts
toks (vboo ts _) = ts
toks (vnum ts _) = ts
toks (vpair ts a b) = ts ++ toks a ++ toks b
toks (vinl ts a) = ts ++ toks a
toks (vinr ts a) = ts ++ toks a
toks (vclo ts _ _) = ts

-- Token t sits at place l of v.
At : Val → Place → Nat → Set
At v [] t = t ∈ root v
At (vpair _ a _) (false ∷ l) t = At a l t
At (vpair _ _ b) (true ∷ l) t = At b l t
At (vinl _ a) (false ∷ l) t = At a l t
At (vinr _ a) (true ∷ l) t = At a l t
At _ (_ ∷ _) _ = ⊥

-- Ev r n e v n' D: e runs to v. The tokens n .. n'-1 were made, and D lists
-- the tokens whose promise was met by an explicit use.
data Ev : Env → Nat → Tm → Val → Nat → List Nat → Set where
  e-unit : ∀ {r n} → Ev r n Unit (vunit []) n []
  e-boo : ∀ {r n b} → Ev r n (Boo b) (vboo [] b) n []
  e-num : ∀ {r n k} → Ev r n (Num k) (vnum [] k) n []
  e-new : ∀ {r n} → Ev r n New (vstr []) n []
  e-var : ∀ {r n i v} → look r i ≡ just v → Ev r n (Var i) v n []
  e-let : ∀ {r n n1 n2 a b v w D1 D2} →
    Ev r n a v n1 D1 → Ev (cons v r) n1 b w n2 D2 → Ev r n (Let a b) w n2 (D1 ++ D2)
  e-letb : ∀ {r n n1 n2 a b v w D1 D2} →
    Ev r n a v n1 D1 → Ev (cons (tag n1 v) r) (suc n1) b w n2 D2 → Ev r n (LetB a b) w n2 (D1 ++ D2)
  e-lam : ∀ {r n b} → Ev r n (Lam b) (vclo [] r b) n []
  e-app : ∀ {r r' n n1 n2 n3 f a b ts v w D1 D2 D3} →
    Ev r n f (vclo ts r' b) n1 D1 → Ev r n1 a v n2 D2 → Ev (cons v r') n2 b w n3 D3 →
    Ev r n (App f a) w n3 (ts ++ D1 ++ D2 ++ D3)
  e-pair : ∀ {r n n1 n2 a b v w D1 D2} →
    Ev r n a v n1 D1 → Ev r n1 b w n2 D2 → Ev r n (Pair a b) (vpair [] v w) n2 (D1 ++ D2)
  e-fst : ∀ {r n n1 e ts v w D} → Ev r n e (vpair ts v w) n1 D → Ev r n (Fst e) v n1 (ts ++ D)
  e-snd : ∀ {r n n1 e ts v w D} → Ev r n e (vpair ts v w) n1 D → Ev r n (Snd e) w n1 (ts ++ D)
  e-inl : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Inl e) (vinl [] v) n1 D
  e-inr : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Inr e) (vinr [] v) n1 D
  e-caseL : ∀ {r n n1 n2 e a b ts v w D1 D2} →
    Ev r n e (vinl ts v) n1 D1 → Ev (cons v r) n1 a w n2 D2 → Ev r n (Case e a b) w n2 (ts ++ D1 ++ D2)
  e-caseR : ∀ {r n n1 n2 e a b ts v w D1 D2} →
    Ev r n e (vinr ts v) n1 D1 → Ev (cons v r) n1 b w n2 D2 → Ev r n (Case e a b) w n2 (ts ++ D1 ++ D2)
  e-ifT : ∀ {r n n1 n2 c a b ts w D1 D2} →
    Ev r n c (vboo ts true) n1 D1 → Ev r n1 a w n2 D2 → Ev r n (If c a b) w n2 (ts ++ D1 ++ D2)
  e-ifF : ∀ {r n n1 n2 c a b ts w D1 D2} →
    Ev r n c (vboo ts false) n1 D1 → Ev r n1 b w n2 D2 → Ev r n (If c a b) w n2 (ts ++ D1 ++ D2)
  e-cat : ∀ {r n n1 n2 a b v w D1 D2} →
    Ev r n a v n1 D1 → Ev r n1 b w n2 D2 → Ev r n (Cat a b) (vstr []) n2 (toks v ++ toks w ++ D1 ++ D2)
  e-len : ∀ {r n n1 e v D k} → Ev r n e v n1 D → Ev r n (Len e) (vnum [] k) n1 (toks v ++ D)
  e-succ : ∀ {r n n1 e ts k D} → Ev r n e (vnum ts k) n1 D → Ev r n (Succ e) (vnum [] (suc k)) n1 (ts ++ D)
  e-drop : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Drop e) (vunit []) n1 (toks v ++ D)
  e-copy : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Copy e) (vpair [] v v) n1 D

toks-At : ∀ v {t} → t ∈ toks v → Σ Place (λ l → At v l t)
toks-At (vunit ts) m = [] , m
toks-At (vstr ts) m = [] , m
toks-At (vboo ts x) m = [] , m
toks-At (vnum ts x) m = [] , m
toks-At (vclo ts x y) m = [] , m
toks-At (vpair ts a b) m with split ts m
... | inl p = [] , p
... | inr p with split (toks a) p
...   | inl q = let (l , h) = toks-At a q in (false ∷ l) , h
...   | inr q = let (l , h) = toks-At b q in (true ∷ l) , h
toks-At (vinl ts a) m with split ts m
... | inl p = [] , p
... | inr p = let (l , h) = toks-At a p in (false ∷ l) , h
toks-At (vinr ts a) m with split ts m
... | inl p = [] , p
... | inr p = let (l , h) = toks-At a p in (true ∷ l) , h

At-tag : ∀ t v {d l s} → At (tag t v) (d ∷ l) s → At v (d ∷ l) s
At-tag t (vpair ts a b) {false} h = h
At-tag t (vpair ts a b) {true} h = h
At-tag t (vinl ts a) {false} h = h
At-tag t (vinr ts a) {true} h = h

tag-new : ∀ t v → t ∈ toks (tag t v)
tag-new t (vunit _) = here
tag-new t (vstr _) = here
tag-new t (vboo _ _) = here
tag-new t (vnum _ _) = here
tag-new t (vpair _ _ _) = here
tag-new t (vinl _ _) = here
tag-new t (vinr _ _) = here
tag-new t (vclo _ _ _) = here

tag-old : ∀ t v {s} → s ∈ toks v → s ∈ toks (tag t v)
tag-old t (vunit _) = there
tag-old t (vstr _) = there
tag-old t (vboo _ _) = there
tag-old t (vnum _ _) = there
tag-old t (vpair _ _ _) = there
tag-old t (vinl _ _) = there
tag-old t (vinr _ _) = there
tag-old t (vclo _ _ _) = there

-- ------------------------------------------------------- the judgment

-- P is any notion of promise that can answer one question, Mem p l:
-- may there be a promise at place l of the value?
module Judgment (P : Set) (Mem : P → Place → Set) where

  data Ty : Set where
    TUnit TBool TNum TStr : Ty
    TArr : Ty → P → Ty → P → Ty   -- marks: on the argument, on the result
    TProd TSum : Ty → Ty → Ty

  lin : Ty → Bool
  lin TStr = true
  lin (TProd A B) = lin A ∨ lin B
  lin (TSum A B) = lin A ∨ lin B
  lin _ = false

  -- type, used, promised
  data Entry : Set where
    mk : Ty → Bool → P → Entry
  Ctx : Set
  Ctx = List Entry

  None : P → Set
  None p = ∀ l → Mem p l → ⊥
  Le : P → P → Set
  Le p q = ∀ l → Mem p l → Mem q l
  Inside Part : Bool → P → P → Set
  Inside d p q = ∀ l → Mem p l → Mem q (d ∷ l)
  Part d p q = ∀ l → Mem p (d ∷ l) → Mem q l
  NoPart : Bool → P → Set
  NoPart d p = ∀ l → Mem p (d ∷ l) → ⊥

  LetEnds : Bool → P → Set
  LetEnds u p = (u ≡ true) ⊎ None p
  ArmEnds : Ty → Bool → P → Set
  ArmEnds A u p = (u ≡ true) ⊎ (None p × (lin A ≡ false))

  mark : Ctx → Nat → Ctx
  mark [] _ = []
  mark (mk T _ p ∷ G) zero = mk T true p ∷ G
  mark (x ∷ G) (suc i) = x ∷ mark G i

  data Join : Ctx → Ctx → Ctx → Set where
    j-nil : Join [] [] []
    j-cons : ∀ {T u1 u2 p G1 G2 G} → (u1 ≡ u2) ⊎ None p → Join G1 G2 G →
      Join (mk T u1 p ∷ G1) (mk T u2 p ∷ G2) (mk T (u1 ∨ u2) p ∷ G)

  data Ht : Ctx → Tm → Ty → P → Ctx → Set where
    t-unit : ∀ {G q} → Ht G Unit TUnit q G
    t-boo : ∀ {G b q} → Ht G (Boo b) TBool q G
    t-num : ∀ {G k q} → Ht G (Num k) TNum q G
    t-new : ∀ {G q} → Ht G New TStr q G
    t-once : ∀ {G i T p q} → nth G i ≡ just (mk T false p) → Le p q → Ht G (Var i) T q (mark G i)
    t-many : ∀ {G i T u p q} → nth G i ≡ just (mk T u p) → None p → lin T ≡ false → Ht G (Var i) T q G
    t-let : ∀ {G G1 G2 a b A B p q u} → Ht G a A p G1 →
      Ht (mk A false p ∷ G1) b B q (mk A u p ∷ G2) → LetEnds u p → Ht G (Let a b) B q G2
    t-letb : ∀ {G G1 G2 a b A B p m q} → Ht G a A p G1 → Le p m → Mem m [] →
      Ht (mk A false m ∷ G1) b B q (mk A true m ∷ G2) → Ht G (LetB a b) B q G2
    t-lam : ∀ {G b A m B q u r} → Ht (mk A false m ∷ G) b B q (mk A u m ∷ G) → ArmEnds A u m →
      Ht G (Lam b) (TArr A m B q) r G
    t-app : ∀ {G G1 G2 f a A m B q p q'} → Ht G f (TArr A m B q) p G1 → Ht G1 a A m G2 → Le q q' →
      Ht G (App f a) B q' G2
    t-pair : ∀ {G G1 G2 a b A B p1 p2 q} → Ht G a A p1 G1 → Ht G1 b B p2 G2 →
      Inside false p1 q → Inside true p2 q → Ht G (Pair a b) (TProd A B) q G2
    t-fst : ∀ {G G1 e A B p q} → Ht G e (TProd A B) p G1 → lin B ≡ false → NoPart true p →
      Part false p q → Ht G (Fst e) A q G1
    t-snd : ∀ {G G1 e A B p q} → Ht G e (TProd A B) p G1 → lin A ≡ false → NoPart false p →
      Part true p q → Ht G (Snd e) B q G1
    t-inl : ∀ {G G1 e A B p q} → Ht G e A p G1 → Inside false p q → Ht G (Inl e) (TSum A B) q G1
    t-inr : ∀ {G G1 e A B p q} → Ht G e B p G1 → Inside true p q → Ht G (Inr e) (TSum A B) q G1
    t-case : ∀ {G G1 Ga Gb G2 e a b A B T p pa pb q ua ub} → Ht G e (TSum A B) p G1 →
      Part false p pa → Part true p pb →
      Ht (mk A false pa ∷ G1) a T q (mk A ua pa ∷ Ga) → ArmEnds A ua pa →
      Ht (mk B false pb ∷ G1) b T q (mk B ub pb ∷ Gb) → ArmEnds B ub pb →
      Join Ga Gb G2 → Ht G (Case e a b) T q G2
    t-if : ∀ {G G1 Ga Gb G2 c a b T p q} → Ht G c TBool p G1 →
      Ht G1 a T q Ga → Ht G1 b T q Gb → Join Ga Gb G2 → Ht G (If c a b) T q G2
    t-cat : ∀ {G G1 G2 a b p1 p2 q} → Ht G a TStr p1 G1 → Ht G1 b TStr p2 G2 → Ht G (Cat a b) TStr q G2
    t-len : ∀ {G G1 e p q} → Ht G e TStr p G1 → Ht G (Len e) TNum q G1
    t-succ : ∀ {G G1 e p q} → Ht G e TNum p G1 → Ht G (Succ e) TNum q G1
    t-drop : ∀ {G G1 e T p q} → Ht G e T p G1 → lin T ≡ true → Ht G (Drop e) TUnit q G1
    t-copy : ∀ {G G1 e T p q} → Ht G e T p G1 → lin T ≡ false → None p → Ht G (Copy e) (TProd T T) q G1

  -- ------------------------------------------------------- soundness

  Cov : P → Val → Set
  Cov p v = ∀ l {t} → At v l t → Mem p l

  data Vt : Val → Ty → Set
  data Et : Env → Ctx → Set
  data Vt where
    o-unit : ∀ {ts} → Vt (vunit ts) TUnit
    o-boo : ∀ {ts b} → Vt (vboo ts b) TBool
    o-num : ∀ {ts k} → Vt (vnum ts k) TNum
    o-str : ∀ {ts} → Vt (vstr ts) TStr
    o-pair : ∀ {ts a b A B} → Vt a A → Vt b B → Vt (vpair ts a b) (TProd A B)
    o-inl : ∀ {ts a A B} → Vt a A → Vt (vinl ts a) (TSum A B)
    o-inr : ∀ {ts a A B} → Vt a B → Vt (vinr ts a) (TSum A B)
    o-clo : ∀ {ts r b G A m B q u} → Et r G → Ht (mk A false m ∷ G) b B q (mk A u m ∷ G) →
      ArmEnds A u m → Vt (vclo ts r b) (TArr A m B q)
  data Et where
    o-nil : Et nil []
    o-cons : ∀ {v r T u p G} → Vt v T → Cov p v → Et r G → Et (cons v r) (mk T u p ∷ G)

  data Ext : Ctx → Ctx → Set where
    x-nil : Ext [] []
    x-cons : ∀ {T u u' p G G'} → (u ≡ true → u' ≡ true) → Ext G G' → Ext (mk T u p ∷ G) (mk T u' p ∷ G')

  -- Token t is on a variable that was used up between G and G'.
  data Took : Ctx → Ctx → Env → Nat → Set where
    k-here : ∀ {T T' p p' G G' v r t} → t ∈ toks v → Took (mk T false p ∷ G) (mk T' true p' ∷ G') (cons v r) t
    k-there : ∀ {x y G G' v r t} → Took G G' r t → Took (x ∷ G) (y ∷ G') (cons v r) t

  none-toks : ∀ {p v t} → None p → Cov p v → t ∈ toks v → ⊥
  none-toks {v = v} N C m = let (l , h) = toks-At v m in N l (C l h)

  cov-tag : ∀ {p m} t v → Cov p v → Le p m → Mem m [] → Cov m (tag t v)
  cov-tag t v C L R [] h = R
  cov-tag t v C L R (d ∷ l) h = L (d ∷ l) (C (d ∷ l) (At-tag t v h))

  vt-tag : ∀ {v T} t → Vt v T → Vt (tag t v) T
  vt-tag t o-unit = o-unit
  vt-tag t o-boo = o-boo
  vt-tag t o-num = o-num
  vt-tag t o-str = o-str
  vt-tag t (o-pair a b) = o-pair a b
  vt-tag t (o-inl a) = o-inl a
  vt-tag t (o-inr a) = o-inr a
  vt-tag t (o-clo E h N) = o-clo E h N

  ext-refl : ∀ G → Ext G G
  ext-refl [] = x-nil
  ext-refl (mk T u p ∷ G) = x-cons (λ e → e) (ext-refl G)

  ext-trans : ∀ {G1 G2 G3} → Ext G1 G2 → Ext G2 G3 → Ext G1 G3
  ext-trans x-nil x-nil = x-nil
  ext-trans (x-cons f X) (x-cons g Y) = x-cons (λ e → g (f e)) (ext-trans X Y)

  tail : Ctx → Ctx
  tail [] = []
  tail (_ ∷ G) = G

  ext-tail : ∀ {G G'} → Ext G G' → Ext (tail G) (tail G')
  ext-tail x-nil = x-nil
  ext-tail (x-cons _ X) = X

  ext-mark : ∀ G i → Ext G (mark G i)
  ext-mark [] i = x-nil
  ext-mark (mk T u p ∷ G) zero = x-cons (λ _ → refl) (ext-refl G)
  ext-mark (mk T u p ∷ G) (suc i) = x-cons (λ e → e) (ext-mark G i)

  or-left : ∀ {a} b → a ≡ true → (a ∨ b) ≡ true
  or-left b refl = refl
  or-right : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
  or-right true e = refl
  or-right false e = e

  ext-joinL : ∀ {Ga Gb G} → Join Ga Gb G → Ext Ga G
  ext-joinL j-nil = x-nil
  ext-joinL (j-cons {u2 = u2} _ J) = x-cons (or-left u2) (ext-joinL J)
  ext-joinR : ∀ {Ga Gb G} → Join Ga Gb G → Ext Gb G
  ext-joinR j-nil = x-nil
  ext-joinR (j-cons {u1 = u1} _ J) = x-cons (or-right u1) (ext-joinR J)

  ht-ext : ∀ {G e T q G'} → Ht G e T q G' → Ext G G'
  ht-ext {G = G} t-unit = ext-refl G
  ht-ext {G = G} t-boo = ext-refl G
  ht-ext {G = G} t-num = ext-refl G
  ht-ext {G = G} t-new = ext-refl G
  ht-ext {G = G} (t-once {i = i} _ _) = ext-mark G i
  ht-ext {G = G} (t-many _ _ _) = ext-refl G
  ht-ext (t-let a b _) = ext-trans (ht-ext a) (ext-tail (ht-ext b))
  ht-ext (t-letb a _ _ b) = ext-trans (ht-ext a) (ext-tail (ht-ext b))
  ht-ext {G = G} (t-lam _ _) = ext-refl G
  ht-ext (t-app f a _) = ext-trans (ht-ext f) (ht-ext a)
  ht-ext (t-pair a b _ _) = ext-trans (ht-ext a) (ht-ext b)
  ht-ext (t-fst e _ _ _) = ht-ext e
  ht-ext (t-snd e _ _ _) = ht-ext e
  ht-ext (t-inl e _) = ht-ext e
  ht-ext (t-inr e _) = ht-ext e
  ht-ext (t-case e _ _ a _ _ _ J) = ext-trans (ht-ext e) (ext-trans (ext-tail (ht-ext a)) (ext-joinL J))
  ht-ext (t-if c a _ J) = ext-trans (ht-ext c) (ext-trans (ht-ext a) (ext-joinL J))
  ht-ext (t-cat a b) = ext-trans (ht-ext a) (ht-ext b)
  ht-ext (t-len e) = ht-ext e
  ht-ext (t-succ e) = ht-ext e
  ht-ext (t-drop e _) = ht-ext e
  ht-ext (t-copy e _ _) = ht-ext e

  et-ext : ∀ {G G' r} → Ext G G' → Et r G → Et r G'
  et-ext x-nil o-nil = o-nil
  et-ext (x-cons _ X) (o-cons V C E) = o-cons V C (et-ext X E)

  took-refl : ∀ G {r t} → Took G G r t → ⊥
  took-refl (x ∷ G) (k-there k) = took-refl G k

  took-split : ∀ {G G1 G' r t} → Took G G' r t → Ext G G1 → Ext G1 G' → Took G G1 r t ⊎ Took G1 G' r t
  took-split (k-here m) (x-cons {u' = true} _ X) (x-cons _ Y) = inl (k-here m)
  took-split (k-here m) (x-cons {u' = false} _ X) (x-cons _ Y) = inr (k-here m)
  took-split (k-there k) (x-cons _ X) (x-cons _ Y) = either (λ q → inl (k-there q)) (λ q → inr (k-there q)) (took-split k X Y)

  -- What an arm did not use, the join calls used only when nothing was promised.
  took-joinL : ∀ {Ga Gb G2 G r t} → Join Ga Gb G2 → Et r G2 → Ext G Ga → Took G G2 r t → Took G Ga r t
  took-joinL (j-cons {u1 = true} _ J) (o-cons V C E) (x-cons _ X) (k-here m) = k-here m
  took-joinL (j-cons {u1 = false} {true} (inr N) J) (o-cons V C E) (x-cons _ X) (k-here m) = absurd (none-toks N C m)
  took-joinL (j-cons _ J) (o-cons V C E) (x-cons _ X) (k-there k) = k-there (took-joinL J E X k)
  took-joinR : ∀ {Ga Gb G2 G r t} → Join Ga Gb G2 → Et r G2 → Ext G Gb → Took G G2 r t → Took G Gb r t
  took-joinR (j-cons {u1 = true} {true} _ J) (o-cons V C E) (x-cons _ X) (k-here m) = k-here m
  took-joinR (j-cons {u1 = false} {true} _ J) (o-cons V C E) (x-cons _ X) (k-here m) = k-here m
  took-joinR (j-cons {u1 = true} {false} (inr N) J) (o-cons V C E) (x-cons _ X) (k-here m) = absurd (none-toks N C m)
  took-joinR (j-cons _ J) (o-cons V C E) (x-cons _ X) (k-there k) = k-there (took-joinR J E X k)

  look-ok : ∀ {r G} → Et r G → ∀ i {T u p v} → nth G i ≡ just (mk T u p) → look r i ≡ just v → Vt v T × Cov p v
  look-ok (o-cons V C E) zero refl refl = V , C
  look-ok (o-cons V C E) (suc i) a b = look-ok E i a b

  took-mark : ∀ G i {r v t} → Took G (mark G i) r t → look r i ≡ just v → t ∈ toks v
  took-mark (mk T u p ∷ G) zero (k-here m) refl = m
  took-mark (mk T u p ∷ G) zero (k-there k) _ = absurd (took-refl G k)
  took-mark (mk T u p ∷ G) (suc i) (k-there k) e = took-mark G i k e

  Owed : Nat → Nat → Ctx → Ctx → Env → Nat → Set
  Owed n n' G G' r t = ((n ≤ t) × (t < n')) ⊎ Took G G' r t

  nothing-owed : ∀ {n G r t} → Owed n n G G r t → ⊥
  nothing-owed (inl (a , b)) = irrefl (≤-trans b a)
  nothing-owed {G = G} (inr k) = took-refl G k

  owed-split : ∀ {n n2 G G1 G2 r t} n1 → Owed n n2 G G2 r t → Ext G G1 → Ext G1 G2 →
    Owed n n1 G G1 r t ⊎ Owed n1 n2 G1 G2 r t
  owed-split {t = t} n1 (inl (a , b)) X Y = either (λ c → inl (inl (a , c))) (λ c → inr (inl (c , b))) (below t n1)
  owed-split n1 (inr k) X Y = either (λ c → inl (inr c)) (λ c → inr (inr c)) (took-split k X Y)

  under : ∀ {n n' x y G G' v r t} → Owed n n' G G' r t → Owed n n' (x ∷ G) (y ∷ G') (cons v r) t
  under (inl a) = inl a
  under (inr k) = inr (k-there k)

  arm-let : ∀ A {u p} → ArmEnds A u p → LetEnds u p
  arm-let _ (inl e) = inl e
  arm-let _ (inr (N , _)) = inr N

  -- A token on a bound value is owed by the body that ends the binding.
  bound : ∀ v {n n' A u p G G' r t} → LetEnds u p → Cov p v → t ∈ toks v →
    Owed n n' (mk A false p ∷ G) (mk A u p ∷ G') (cons v r) t
  bound v (inl refl) C m = inr (k-here m)
  bound v (inr N) C m = absurd (none-toks N C m)

  Paid : Nat → Nat → Ctx → Ctx → Env → List Nat → Val → Set
  Paid n n' G G' r D v = ∀ t → Owed n n' G G' r t → (t ∈ D) ⊎ (t ∈ toks v)

  record Ok (n n' : Nat) (G G' : Ctx) (r : Env) (D : List Nat) (v : Val) (T : Ty) (q : P) : Set where
    constructor ok
    field typed : Vt v T
          covered : Cov q v
          paid : Paid n n' G G' r D v

  met : {A B : Set} → A → A ⊎ B
  met = inl

  -- The same account, over a longer list of meetings.
  later : ∀ v {n n' G G' r D D'} → (∀ {t} → t ∈ D → t ∈ D') → Paid n n' G G' r D v → Paid n n' G G' r D' v
  later v f K t o = either (λ m → inl (f m)) inr (K t o)

  -- Whatever is owed was met, or is still on the result.
  conservation : ∀ {r n e v n' D G T q G'} → Ev r n e v n' D → Et r G → Ht G e T q G' → Ok n n' G G' r D v T q
  conservation e-unit E t-unit = ok o-unit (λ { [] () ; (_ ∷ _) () }) (λ t o → absurd (nothing-owed o))
  conservation e-boo E t-boo = ok o-boo (λ { [] () ; (_ ∷ _) () }) (λ t o → absurd (nothing-owed o))
  conservation e-num E t-num = ok o-num (λ { [] () ; (_ ∷ _) () }) (λ t o → absurd (nothing-owed o))
  conservation e-new E t-new = ok o-str (λ { [] () ; (_ ∷ _) () }) (λ t o → absurd (nothing-owed o))
  conservation {G = G} (e-var {i = i} e) E (t-once x L) =
    let (V , C) = look-ok E i x e in
    ok V (λ l h → L l (C l h)) (λ t → λ { (inl (a , b)) → absurd (irrefl (≤-trans b a)) ; (inr k) → inr (took-mark G i k e) })
  conservation (e-var {i = i} e) E (t-many x N _) =
    let (V , C) = look-ok E i x e in
    ok V (λ l h → absurd (N l (C l h))) (λ t o → absurd (nothing-owed o))
  conservation (e-let {n1 = n1} {v = v} {w} {D1 = D1} {D2} ea eb) E (t-let ha hb N) =
    let ok V C K1 = conservation ea E ha
        X1 = ht-ext ha
        ok W C2 K2 = conservation eb (o-cons V C (et-ext X1 E)) hb
        after = later w (onR D1) K2
    in ok W C2 (λ t o → either
         (λ o1 → either (λ m → met (onL D2 m)) (λ m → after t (bound v N C m)) (K1 t o1))
         (λ o2 → after t (under o2))
         (owed-split n1 o X1 (ext-tail (ht-ext hb))))
  conservation (e-letb {n1 = n1} {v = v} {w} {D1 = D1} {D2} ea eb) E (t-letb {m = pm} ha L R hb) =
    let ok V C K1 = conservation ea E ha
        X1 = ht-ext ha
        C' = cov-tag n1 v C L R
        ok W C2 K2 = conservation eb (o-cons (vt-tag n1 V) C' (et-ext X1 E)) hb
        after = later w (onR D1) K2
        made = λ (t : Nat) → λ { (inl (a , b)) → either (λ { refl → after t (inr (k-here (tag-new n1 v))) }) (λ c → after t (inl (c , b))) (first a)
                 ; (inr k) → after t (inr (k-there k)) }
    in ok W C2 (λ t o → either
         (λ o1 → either (λ m → met (onL D2 m)) (λ m → after t (inr (k-here (tag-old n1 v m)))) (K1 t o1))
         (made t)
         (owed-split n1 o X1 (ext-tail (ht-ext hb))))
  conservation e-lam E (t-lam h N) = ok (o-clo E h N) (λ { [] () ; (_ ∷ _) () }) (λ t o → absurd (nothing-owed o))
  conservation {n = n} {G = G} {G' = G'} (e-app {r = r} {n1 = n1} {n2} {n3} {ts = ts} {v} {w} {D1 = D1} {D2} {D3} ef ea eb) E (t-app {A = A} hf ha L)
    with conservation ef E hf
  ... | ok (o-clo E0 hb N) _ K1 =
    let X1 = ht-ext hf
        ok V C K2 = conservation ea (et-ext X1 E) ha
        ok W C3 K3 = conservation eb (o-cons V C E0) hb
        inD3 = later w (λ m → onR ts (onR D1 (onR D2 m))) K3
        early : ∀ t → Owed n n2 G G' r t → (t ∈ (ts ++ D1 ++ D2 ++ D3)) ⊎ (t ∈ toks w)
        early = λ t o → either
          (λ o1 → either (λ m → met (onR ts (onL (D2 ++ D3) m))) (λ m → met (onL (D1 ++ D2 ++ D3) m)) (K1 t o1))
          (λ o2 → either (λ m → met (onR ts (onR D1 (onL D3 m)))) (λ m → inD3 t (bound v (arm-let A N) C m)) (K2 t o2))
          (owed-split n1 o X1 (ht-ext ha))
    in ok W (λ l h → L l (C3 l h))
         (λ t → λ { (inl (a , b)) → either (λ c → early t (inl (a , c))) (λ c → inD3 t (inl (c , b))) (below t n2)
            ; (inr k) → early t (inr k) })
  conservation (e-pair {n1 = n1} {v = v} {D1 = D1} {D2} ea eb) E (t-pair ha hb I J) =
    let ok V C K1 = conservation ea E ha
        X1 = ht-ext ha
        ok W C2 K2 = conservation eb (et-ext X1 E) hb
    in ok (o-pair V W) (λ { [] () ; (false ∷ l) h → I l (C l h) ; (true ∷ l) h → J l (C2 l h) })
         (λ t o → either
           (λ o1 → either (λ m → met (onL D2 m)) (λ m → inr (onL _ m)) (K1 t o1))
           (λ o2 → either (λ m → met (onR D1 m)) (λ m → inr (onR (toks v) m)) (K2 t o2))
           (owed-split n1 o X1 (ht-ext hb)))
  conservation (e-fst {ts = ts} {v} {w} {D} e) E (t-fst h _ N L) with conservation e E h
  ... | ok (o-pair V W) C K = ok V (λ l h' → L l (C (false ∷ l) h')) (λ t o → either
      (λ m → met (onR ts m))
      (λ m → either (λ q → met (onL D q))
        (λ q → either inr (λ z → absurd (let (l , y) = toks-At w z in N l (C (true ∷ l) y))) (split (toks v) q))
        (split ts m))
      (K t o))
  conservation (e-snd {ts = ts} {v} {w} {D} e) E (t-snd h _ N L) with conservation e E h
  ... | ok (o-pair V W) C K = ok W (λ l h' → L l (C (true ∷ l) h')) (λ t o → either
      (λ m → met (onR ts m))
      (λ m → either (λ q → met (onL D q))
        (λ q → either (λ z → absurd (let (l , y) = toks-At v z in N l (C (false ∷ l) y))) inr (split (toks v) q))
        (split ts m))
      (K t o))
  conservation (e-inl e) E (t-inl h I) =
    let ok V C K = conservation e E h in ok (o-inl V) (λ { [] () ; (false ∷ l) h' → I l (C l h') ; (true ∷ _) () }) K
  conservation (e-inr e) E (t-inr h I) =
    let ok V C K = conservation e E h in ok (o-inr V) (λ { [] () ; (true ∷ l) h' → I l (C l h') ; (false ∷ _) () }) K
  conservation (e-caseL {n1 = n1} {ts = ts} {v} {w} {D1 = D1} {D2} e ea) E (t-case {A = A} h L _ ha N hb _ J) with conservation e E h
  ... | ok (o-inl V) C K1 =
    let X1 = ht-ext h
        X2 = ext-tail (ht-ext ha)
        X3 = ext-joinL J
        C' : Cov _ _
        C' = λ l {t} y → L l (C (false ∷ l) y)
        ok W C2 K2 = conservation ea (o-cons V C' (et-ext X1 E)) ha
        after = later w (λ m → onR ts (onR D1 m)) K2
    in ok W C2 (λ t o → either
         (λ o1 → either (λ m → met (onR ts (onL D2 m)))
           (λ m → either (λ q → met (onL (D1 ++ D2) q)) (λ q → after t (bound v (arm-let A N) C' q)) (split ts m)) (K1 t o1))
         (λ { (inl a) → after t (inl a)
            ; (inr k) → after t (inr (k-there (took-joinL J (et-ext (ext-trans X1 (ext-trans X2 X3)) E) X2 k))) })
         (owed-split n1 o X1 (ext-trans X2 X3)))
  conservation (e-caseR {n1 = n1} {ts = ts} {v} {w} {D1 = D1} {D2} e eb) E (t-case {B = A} h _ L ha _ hb N J) with conservation e E h
  ... | ok (o-inr V) C K1 =
    let X1 = ht-ext h
        X2 = ext-tail (ht-ext hb)
        X3 = ext-joinR J
        C' : Cov _ _
        C' = λ l {t} y → L l (C (true ∷ l) y)
        ok W C2 K2 = conservation eb (o-cons V C' (et-ext X1 E)) hb
        after = later w (λ m → onR ts (onR D1 m)) K2
    in ok W C2 (λ t o → either
         (λ o1 → either (λ m → met (onR ts (onL D2 m)))
           (λ m → either (λ q → met (onL (D1 ++ D2) q)) (λ q → after t (bound v (arm-let A N) C' q)) (split ts m)) (K1 t o1))
         (λ { (inl a) → after t (inl a)
            ; (inr k) → after t (inr (k-there (took-joinR J (et-ext (ext-trans X1 (ext-trans X2 X3)) E) X2 k))) })
         (owed-split n1 o X1 (ext-trans X2 X3)))
  conservation (e-ifT {n1 = n1} {ts = ts} {w} {D1 = D1} {D2} ec ea) E (t-if hc ha hb J) =
    let ok _ _ K1 = conservation ec E hc
        X1 = ht-ext hc
        X2 = ht-ext ha
        X3 = ext-joinL J
        ok W C2 K2 = conservation ea (et-ext X1 E) ha
        after = later w (λ m → onR ts (onR D1 m)) K2
    in ok W C2 (λ t o → either
         (λ o1 → either (λ m → met (onR ts (onL D2 m))) (λ m → met (onL (D1 ++ D2) m)) (K1 t o1))
         (λ { (inl a) → after t (inl a)
            ; (inr k) → after t (inr (took-joinL J (et-ext (ext-trans X1 (ext-trans X2 X3)) E) X2 k)) })
         (owed-split n1 o X1 (ext-trans X2 X3)))
  conservation (e-ifF {n1 = n1} {ts = ts} {w} {D1 = D1} {D2} ec eb) E (t-if hc ha hb J) =
    let ok _ _ K1 = conservation ec E hc
        X1 = ht-ext hc
        X2 = ht-ext hb
        X3 = ext-joinR J
        ok W C2 K2 = conservation eb (et-ext X1 E) hb
        after = later w (λ m → onR ts (onR D1 m)) K2
    in ok W C2 (λ t o → either
         (λ o1 → either (λ m → met (onR ts (onL D2 m))) (λ m → met (onL (D1 ++ D2) m)) (K1 t o1))
         (λ { (inl a) → after t (inl a)
            ; (inr k) → after t (inr (took-joinR J (et-ext (ext-trans X1 (ext-trans X2 X3)) E) X2 k)) })
         (owed-split n1 o X1 (ext-trans X2 X3)))
  conservation (e-cat {n1 = n1} {v = v} {w} {D1} {D2} ea eb) E (t-cat ha hb) =
    let ok _ _ K1 = conservation ea E ha
        X1 = ht-ext ha
        ok _ _ K2 = conservation eb (et-ext X1 E) hb
    in ok o-str (λ { [] () ; (_ ∷ _) () }) (λ t o → met (either
         (λ o1 → either (λ m → onR (toks v) (onR (toks w) (onL D2 m))) (λ m → onL (toks w ++ D1 ++ D2) m) (K1 t o1))
         (λ o2 → either (λ m → onR (toks v) (onR (toks w) (onR D1 m))) (λ m → onR (toks v) (onL (D1 ++ D2) m)) (K2 t o2))
         (owed-split n1 o X1 (ht-ext hb))))
  conservation (e-len {v = v} {D} e) E (t-len h) =
    let ok _ _ K = conservation e E h in
    ok o-num (λ { [] () ; (_ ∷ _) () }) (λ t o → met (either (onR (toks v)) (onL D) (K t o)))
  conservation (e-succ {ts = ts} {D = D} e) E (t-succ h) =
    let ok _ _ K = conservation e E h in
    ok o-num (λ { [] () ; (_ ∷ _) () }) (λ t o → met (either (onR ts) (onL D) (K t o)))
  conservation (e-drop {v = v} {D} e) E (t-drop h _) =
    let ok _ _ K = conservation e E h in
    ok o-unit (λ { [] () ; (_ ∷ _) () }) (λ t o → met (either (onR (toks v)) (onL D) (K t o)))
  conservation (e-copy {v = v} e) E (t-copy h _ N) =
    let ok V C K = conservation e E h in
    ok (o-pair V V) (λ { [] () ; (false ∷ l) y → absurd (N l (C l y)) ; (true ∷ l) y → absurd (N l (C l y)) })
      (λ t o → either met (λ m → inr (onL (toks v) m)) (K t o))

  -- In a finished run of a closed program, every promise that a `let!` made
  -- was met by an explicit use, or is still on the result.
  no-silent-loss : ∀ {e T q v n D} → Ht [] e T q [] → Ev nil 0 e v n D → ∀ t → t < n → (t ∈ D) ⊎ (t ∈ toks v)
  no-silent-loss h e t b = Ok.paid (conservation e o-nil h) t (inl (z≤ , b))

  -- If the result cannot carry a promise, every promise was met.
  all-promises-met : ∀ {e T q v n D} → Ht [] e T q [] → None q → Ev nil 0 e v n D → ∀ t → t < n → t ∈ D
  all-promises-met h N e t b =
    let ok _ C K = conservation e o-nil h in either (λ m → m) (λ m → absurd (none-toks N C m)) (K t (inl (z≤ , b)))

  -- --------------------------------------------- the programs it is for

  -- let! s = v in let t = s in 0
  rename : Tm → Tm
  rename v = LetB v (Let (Var 0) (Num 0))
  -- let! x = 5 in (fn y -> 0)(x)
  forget : Tm
  forget = LetB (Num 5) (App (Lam (Num 0)) (Var 0))
  -- let t = (fn n -> let! s = new in s)(1) in 0
  returned : Tm
  returned = Let (App (Lam (LetB New (Var 0))) (Num 1)) (Num 0)
  -- let! x = 5 in fst((1, x))
  other-part : Tm
  other-part = LetB (Num 5) (Fst (Pair (Num 1) (Var 0)))

  used : Ctx → Bool
  used [] = false
  used (mk _ u _ ∷ _) = u

  num-inv : ∀ {G k T q G'} → Ht G (Num k) T q G' → G ≡ G'
  num-inv t-num = refl

  var-inv : ∀ {A u p G T q G'} → Ht (mk A u p ∷ G) (Var 0) T q G' → Mem p [] → Mem q []
  var-inv (t-once refl L) R = L [] R
  var-inv (t-many refl N _) R = absurd (N [] R)

  no-use : ∀ {u p} → false ≡ u → LetEnds u p → Mem p [] → ⊥
  no-use refl (inr N) R = N [] R

  rename-untypable : ∀ {v G T q G'} → Ht G (rename v) T q G' → ⊥
  rename-untypable (t-letb _ _ R (t-let x b N)) = no-use (cong used (num-inv b)) N (var-inv x R)

  forget-untypable : ∀ {G T q G'} → Ht G forget T q G' → ⊥
  forget-untypable (t-letb _ _ R (t-app (t-lam {A = A} b N) x _)) = no-use (cong used (num-inv b)) (arm-let A N) (var-inv x R)

  returned-untypable : ∀ {G T q G'} → Ht G returned T q G' → ⊥
  returned-untypable (t-let (t-app (t-lam (t-letb _ _ R x) _) _ L) b N) =
    no-use (cong used (num-inv b)) N (L [] (var-inv x R))

  other-part-untypable : ∀ {G T q G'} → Ht G other-part T q G' → ⊥
  other-part-untypable (t-letb _ _ R (t-fst (t-pair a x _ I) _ N _)) with num-inv a
  ... | refl = N [] (I [] (var-inv x R))

  -- let s = new in 0: a `let` that holds no promise can still be dropped.
  unpromised-let-drops : ∀ {G p q} → None p → Ht G (Let New (Num 0)) TNum q G
  unpromised-let-drops {p = p} N = t-let {p = p} t-new t-num (inr N)

  -- let! s = new in let t = s in drop(t): a promise that is met.
  rename-then-drop : ∀ {G m q} → Mem m [] → Ht G (LetB New (Let (Var 0) (Drop (Var 0)))) TUnit q G
  rename-then-drop {m = m} R = t-letb {p = m} {m = m} t-new (λ _ h → h) R
    (t-let {p = m} (t-once refl (λ _ h → h)) (t-drop {p = m} (t-once refl (λ _ h → h)) refl) (inl refl))

-- The control: the run-time account does see the loss in the rejected
-- programs. One promise is made, nothing meets it, the result has none.
rename-loses : Ev nil 0 (LetB New (Let (Var 0) (Num 0))) (vnum [] 0) 1 []
rename-loses = e-letb e-new (e-let (e-var refl) e-num)

forget-loses : Ev nil 0 (LetB (Num 5) (App (Lam (Num 0)) (Var 0))) (vnum [] 0) 1 []
forget-loses = e-letb e-num (e-app e-lam (e-var refl) e-num)

-- ----------------------------------------------- two notions of promise

-- Yes or no, for the whole value.
Mb : Bool → Place → Set
Mb p _ = p ≡ true

-- One for each part.
data Tree : Set where
  N : Tree
  Y : Bool → Tree → Tree → Tree

Mt : Tree → Place → Set
Mt N _ = ⊥
Mt (Y h _ _) [] = h ≡ true
Mt (Y _ a _) (false ∷ l) = Mt a l
Mt (Y _ _ b) (true ∷ l) = Mt b l

module S = Judgment Bool Mb
module F = Judgment Tree Mt

full : S.Ty → Tree
full (S.TProd A B) = Y true (full A) (full B)
full (S.TSum A B) = Y true (full A) (full B)
full _ = Y true N N

at-ty : Bool → S.Ty → Tree
at-ty true T = full T
at-ty false _ = N

tr : S.Ty → F.Ty
tr S.TUnit = F.TUnit
tr S.TBool = F.TBool
tr S.TNum = F.TNum
tr S.TStr = F.TStr
tr (S.TArr A m B q) = F.TArr (tr A) (at-ty m A) (tr B) (at-ty q B)
tr (S.TProd A B) = F.TProd (tr A) (tr B)
tr (S.TSum A B) = F.TSum (tr A) (tr B)

trc : S.Ctx → F.Ctx
trc [] = []
trc (S.mk T u p ∷ G) = F.mk (tr T) u (at-ty p T) ∷ trc G

lin-tr : ∀ T → F.lin (tr T) ≡ S.lin T
lin-tr S.TUnit = refl
lin-tr S.TBool = refl
lin-tr S.TNum = refl
lin-tr S.TStr = refl
lin-tr (S.TArr _ _ _ _) = refl
lin-tr (S.TProd A B) rewrite lin-tr A | lin-tr B = refl
lin-tr (S.TSum A B) rewrite lin-tr A | lin-tr B = refl

none-tr : ∀ p T → S.None p → F.None (at-ty p T)
none-tr true T n = absurd (n [] refl)
none-tr false T n l h = h

le-tr : ∀ p q T → S.Le p q → F.Le (at-ty p T) (at-ty q T)
le-tr true true T L l h = h
le-tr true false T L l h with L [] refl
... | ()
le-tr false q T L l ()

mark-tr : ∀ G i → trc (S.mark G i) ≡ F.mark (trc G) i
mark-tr [] i = refl
mark-tr (S.mk T u p ∷ G) zero = refl
mark-tr (S.mk T u p ∷ G) (suc i) = cong (F.mk (tr T) u (at-ty p T) ∷_) (mark-tr G i)

nth-tr : ∀ G i {T u p} → nth G i ≡ just (S.mk T u p) → nth (trc G) i ≡ just (F.mk (tr T) u (at-ty p T))
nth-tr (x ∷ G) zero refl = refl
nth-tr (S.mk _ _ _ ∷ G) (suc i) e = nth-tr G i e

join-tr : ∀ {Ga Gb G} → S.Join Ga Gb G → F.Join (trc Ga) (trc Gb) (trc G)
join-tr S.j-nil = F.j-nil
join-tr (S.j-cons {T = T} {p = p} a J) = F.j-cons (either inl (λ n → inr (none-tr p T n)) a) (join-tr J)

let-tr : ∀ {u} p A → S.LetEnds u p → F.LetEnds u (at-ty p A)
let-tr p A = either inl (λ n → inr (none-tr p A n))

arm-tr : ∀ {u} p A → S.ArmEnds A u p → F.ArmEnds (tr A) u (at-ty p A)
arm-tr p A = either inl (λ { (n , l) → inr (none-tr p A n , trans (lin-tr A) l) })

full-root : ∀ T → Mt (full T) []
full-root S.TUnit = refl
full-root S.TBool = refl
full-root S.TNum = refl
full-root S.TStr = refl
full-root (S.TArr _ _ _ _) = refl
full-root (S.TProd _ _) = refl
full-root (S.TSum _ _) = refl

root-tr : ∀ p T → Mb p [] → Mt (at-ty p T) []
root-tr true T _ = full-root T

pairL : ∀ p q A B → S.Inside false p q → F.Inside false (at-ty p A) (at-ty q (S.TProd A B))
pairL true true A B I l h = h
pairL true false A B I l h with I [] refl
... | ()
pairL false q A B I l ()
pairR : ∀ p q A B → S.Inside true p q → F.Inside true (at-ty p B) (at-ty q (S.TProd A B))
pairR true true A B I l h = h
pairR true false A B I l h with I [] refl
... | ()
pairR false q A B I l ()

sumL : ∀ p q A B → S.Inside false p q → F.Inside false (at-ty p A) (at-ty q (S.TSum A B))
sumL true true A B I l h = h
sumL true false A B I l h with I [] refl
... | ()
sumL false q A B I l ()
sumR : ∀ p q A B → S.Inside true p q → F.Inside true (at-ty p B) (at-ty q (S.TSum A B))
sumR true true A B I l h = h
sumR true false A B I l h with I [] refl
... | ()
sumR false q A B I l ()

partL : ∀ p q A B → S.Part false p q → F.Part false (at-ty p (S.TSum A B)) (at-ty q A)
partL true true A B I l h = h
partL true false A B I l h with I [] refl
... | ()
partL false q A B I l ()
partR : ∀ p q A B → S.Part true p q → F.Part true (at-ty p (S.TSum A B)) (at-ty q B)
partR true true A B I l h = h
partR true false A B I l h with I [] refl
... | ()
partR false q A B I l ()

noL : ∀ d p T → S.NoPart d p → F.NoPart d (at-ty p T)
noL d true T n = absurd (n [] refl)
noL d false T n l h = h
noP : ∀ d d' p T {q} → S.NoPart d p → F.Part d' (at-ty p T) q
noP d d' true T n = absurd (n [] refl)
noP d d' false T n l ()

-- Whatever the simple rule accepts, the finer rule accepts.
simple-in-finer : ∀ {G e T q G'} → S.Ht G e T q G' → F.Ht (trc G) e (tr T) (at-ty q T) (trc G')
simple-in-finer S.t-unit = F.t-unit
simple-in-finer S.t-boo = F.t-boo
simple-in-finer S.t-num = F.t-num
simple-in-finer S.t-new = F.t-new
simple-in-finer {G = G} (S.t-once {i = i} {T} {p} {q} x L) =
  subst (F.Ht (trc G) (Var i) (tr T) (at-ty q T)) (sym (mark-tr G i)) (F.t-once (nth-tr G i x) (le-tr p q T L))
simple-in-finer {G = G} (S.t-many {i = i} {T} {p = p} x n l) =
  F.t-many (nth-tr G i x) (none-tr p T n) (trans (lin-tr T) l)
simple-in-finer (S.t-let {A = A} {p = p} a b n) = F.t-let (simple-in-finer a) (simple-in-finer b) (let-tr p A n)
simple-in-finer (S.t-letb {A = A} {p = p} {m} a L R b) =
  F.t-letb (simple-in-finer a) (le-tr p m A L) (root-tr m A R) (simple-in-finer b)
simple-in-finer (S.t-lam {A = A} {m = m} b n) = F.t-lam (simple-in-finer b) (arm-tr m A n)
simple-in-finer (S.t-app {B = B} {q = q} {q' = q'} f a L) = F.t-app (simple-in-finer f) (simple-in-finer a) (le-tr q q' B L)
simple-in-finer (S.t-pair {A = A} {B} {p1} {p2} {q} a b I J) =
  F.t-pair (simple-in-finer a) (simple-in-finer b) (pairL p1 q A B I) (pairR p2 q A B J)
simple-in-finer (S.t-fst {A = A} {B} {p} {q} e l n _) =
  F.t-fst (simple-in-finer e) (trans (lin-tr B) l) (noL true p (S.TProd A B) n) (noP true false p (S.TProd A B) {at-ty q A} n)
simple-in-finer (S.t-snd {A = A} {B} {p} {q} e l n _) =
  F.t-snd (simple-in-finer e) (trans (lin-tr A) l) (noL false p (S.TProd A B) n) (noP false true p (S.TProd A B) {at-ty q B} n)
simple-in-finer (S.t-inl {A = A} {B} {p} {q} e I) = F.t-inl (simple-in-finer e) (sumL p q A B I)
simple-in-finer (S.t-inr {A = A} {B} {p} {q} e I) = F.t-inr (simple-in-finer e) (sumR p q A B I)
simple-in-finer (S.t-case {A = A} {B} {p = p} {pa} {pb} e I J a na b nb K) =
  F.t-case (simple-in-finer e) (partL p pa A B I) (partR p pb A B J)
    (simple-in-finer a) (arm-tr pa A na) (simple-in-finer b) (arm-tr pb B nb) (join-tr K)
simple-in-finer (S.t-if c a b K) = F.t-if (simple-in-finer c) (simple-in-finer a) (simple-in-finer b) (join-tr K)
simple-in-finer (S.t-cat a b) = F.t-cat (simple-in-finer a) (simple-in-finer b)
simple-in-finer (S.t-len e) = F.t-len (simple-in-finer e)
simple-in-finer (S.t-succ e) = F.t-succ (simple-in-finer e)
simple-in-finer (S.t-drop {T = T} e l) = F.t-drop (simple-in-finer e) (trans (lin-tr T) l)
simple-in-finer (S.t-copy {T = T} {p} e l n) = F.t-copy (simple-in-finer e) (trans (lin-tr T) l) (none-tr p T n)

-- let! x = 5 in let t = fst((x, 1)) in t + 1: the finer rule sees that
-- `fst` keeps the promised part; the simple one cannot.
kept-part : Tm
kept-part = LetB (Num 5) (Let (Fst (Pair (Var 0) (Num 1))) (Succ (Var 0)))

finer-accepts-kept-part : F.Ht [] kept-part F.TNum N []
finer-accepts-kept-part = F.t-letb {p = N} {m = one} F.t-num (λ l ()) refl
  (F.t-let {p = one}
    (F.t-fst {p = Y false one N} (F.t-pair {p1 = one} {p2 = N} (F.t-once refl (λ _ h → h)) F.t-num (λ _ h → h) (λ l ()))
      refl (λ l h → h) (λ _ h → h))
    (F.t-succ {p = one} (F.t-once refl (λ _ h → h))) (inl refl))
  where one = Y true N N

simple-rejects-kept-part : ∀ {G T q G'} → S.Ht G kept-part T q G' → ⊥
simple-rejects-kept-part (S.t-letb _ _ R (S.t-let (S.t-fst (S.t-pair x _ I _) _ n _) _ _)) =
  n [] (I [] (S.var-inv x R))
