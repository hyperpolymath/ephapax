-- SPDX-License-Identifier: MPL-2.0
-- Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
{-# OPTIONS --safe --without-K #-}

-- The type Secret: no accepted program loses a secret silently, and no
-- program makes one itself. The Rocq twin is formal/Secret.v: the same
-- names, rules and statements. SECRET.md lists what is outside its scope.
module Secret where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Promise using
  ( ⊥; absurd; _⊎_; inl; inr; either; _×_; _,_; Σ; cong; _∨_
  ; _≤_; _<_; z≤; ≤-refl; ≤-trans; ≤-suc; irrefl; below; first
  ; sym; trans; _∈_; here; there; _++_; onL; onR; split; nth )

record ⊤ : Set where
  constructor tt

-- ------------------------------------------------- terms and run time

data Tm : Set where
  Unit Str : Tm
  Boo : Bool → Tm
  Num Var : Nat → Tm
  Host : Tm                       -- an extern function gives a secret
  Lend : Nat → Tm                 -- an extern function borrows one: sign(&k)
  Eq : Nat → Nat → Tm             -- Secret.eq(&a, &b)
  Erase Drop : Tm → Tm            -- Secret.erase(a), drop(x)
  Let LetB App Pair : Tm → Tm → Tm
  Split : Tm → Tm → Tm            -- let! (a, b) = e in ...
  Lam Fst Snd Inl Inr Len Copy : Tm → Tm
  Case If : Tm → Tm → Tm → Tm

data Val : Set
data Env : Set
data Val where
  vunit vstr : Val
  vboo : Bool → Val
  vnum : Nat → Val
  vsec : Nat → Val                -- the secret with this number
  vpair : Val → Val → Val
  vinl vinr : Val → Val
  vclo : Env → Tm → Val
data Env where
  nil : Env
  cons : Val → Env → Env

look : Env → Nat → Maybe Val
look nil _ = nothing
look (cons v _) zero = just v
look (cons _ r) (suc i) = look r i

-- The secrets that a value owns. A function owns none: it cannot use one
-- that it did not get as its argument (see `seal`).
secs : Val → List Nat
secs (vsec t) = t ∷ []
secs (vpair a b) = secs a ++ secs b
secs (vinl a) = secs a
secs (vinr a) = secs a
secs _ = []

-- Ev r n e v n' D: e runs to v. The host gave the secrets n .. n'-1, and D
-- lists the secrets that were erased. The answers of the host to `Lend`, and
-- of `Eq`, are arbitrary, so what is proved holds for each answer.
data Ev : Env → Nat → Tm → Val → Nat → List Nat → Set where
  e-unit : ∀ {r n} → Ev r n Unit vunit n []
  e-str : ∀ {r n} → Ev r n Str vstr n []
  e-boo : ∀ {r n b} → Ev r n (Boo b) (vboo b) n []
  e-num : ∀ {r n k} → Ev r n (Num k) (vnum k) n []
  e-var : ∀ {r n i v} → look r i ≡ just v → Ev r n (Var i) v n []
  e-host : ∀ {r n} → Ev r n Host (vsec n) (suc n) []
  e-lend : ∀ {r n i t k} → look r i ≡ just (vsec t) → Ev r n (Lend i) (vnum k) n []
  e-eq : ∀ {r n i j s t b} → look r i ≡ just (vsec s) → look r j ≡ just (vsec t) → Ev r n (Eq i j) (vboo b) n []
  e-erase : ∀ {r n n1 e t D} → Ev r n e (vsec t) n1 D → Ev r n (Erase e) vunit n1 (t ∷ D)
  e-drop : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Drop e) vunit n1 (secs v ++ D)
  e-let : ∀ {r n n1 n2 a b v w D1 D2} →
    Ev r n a v n1 D1 → Ev (cons v r) n1 b w n2 D2 → Ev r n (Let a b) w n2 (D1 ++ D2)
  e-letb : ∀ {r n n1 n2 a b v w D1 D2} →
    Ev r n a v n1 D1 → Ev (cons v r) n1 b w n2 D2 → Ev r n (LetB a b) w n2 (D1 ++ D2)
  e-lam : ∀ {r n b} → Ev r n (Lam b) (vclo r b) n []
  e-app : ∀ {r r' n n1 n2 n3 f a b v w D1 D2 D3} →
    Ev r n f (vclo r' b) n1 D1 → Ev r n1 a v n2 D2 → Ev (cons v r') n2 b w n3 D3 →
    Ev r n (App f a) w n3 (D1 ++ D2 ++ D3)
  e-pair : ∀ {r n n1 n2 a b v w D1 D2} →
    Ev r n a v n1 D1 → Ev r n1 b w n2 D2 → Ev r n (Pair a b) (vpair v w) n2 (D1 ++ D2)
  e-split : ∀ {r n n1 n2 a b v1 v2 w D1 D2} →
    Ev r n a (vpair v1 v2) n1 D1 → Ev (cons v2 (cons v1 r)) n1 b w n2 D2 → Ev r n (Split a b) w n2 (D1 ++ D2)
  e-fst : ∀ {r n n1 e v w D} → Ev r n e (vpair v w) n1 D → Ev r n (Fst e) v n1 D
  e-snd : ∀ {r n n1 e v w D} → Ev r n e (vpair v w) n1 D → Ev r n (Snd e) w n1 D
  e-inl : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Inl e) (vinl v) n1 D
  e-inr : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Inr e) (vinr v) n1 D
  e-caseL : ∀ {r n n1 n2 e a b v w D1 D2} →
    Ev r n e (vinl v) n1 D1 → Ev (cons v r) n1 a w n2 D2 → Ev r n (Case e a b) w n2 (D1 ++ D2)
  e-caseR : ∀ {r n n1 n2 e a b v w D1 D2} →
    Ev r n e (vinr v) n1 D1 → Ev (cons v r) n1 b w n2 D2 → Ev r n (Case e a b) w n2 (D1 ++ D2)
  e-ifT : ∀ {r n n1 n2 c a b w D1 D2} →
    Ev r n c (vboo true) n1 D1 → Ev r n1 a w n2 D2 → Ev r n (If c a b) w n2 (D1 ++ D2)
  e-ifF : ∀ {r n n1 n2 c a b w D1 D2} →
    Ev r n c (vboo false) n1 D1 → Ev r n1 b w n2 D2 → Ev r n (If c a b) w n2 (D1 ++ D2)
  e-len : ∀ {r n n1 e D k} → Ev r n e vstr n1 D → Ev r n (Len e) (vnum k) n1 D
  e-copy : ∀ {r n n1 e v D} → Ev r n e v n1 D → Ev r n (Copy e) (vpair v v) n1 D

-- ------------------------------------------------------- the judgment

data Ty : Set where
  TUnit TBool TNum TStr TSec : Ty
  TArr TProd TSum : Ty → Ty → Ty

-- A value of this type can own a secret.
sec : Ty → Bool
sec TSec = true
sec (TProd A B) = sec A ∨ sec B
sec (TSum A B) = sec A ∨ sec B
sec _ = false

-- type, used
data Entry : Set where
  mk : Ty → Bool → Entry
Ctx : Set
Ctx = List Entry

-- A binder of a function, a `case` arm or a pair has to be used if its
-- value can own a secret.
Ends : Ty → Bool → Set
Ends A u = (u ≡ true) ⊎ (sec A ≡ false)

mark : Ctx → Nat → Ctx
mark [] _ = []
mark (mk T _ ∷ G) zero = mk T true ∷ G
mark (x ∷ G) (suc i) = x ∷ mark G i

-- What the body of a function sees of the context: each variable counts as
-- used, so it can neither take nor lend a secret from outside.
seal : Ctx → Ctx
seal [] = []
seal (mk T _ ∷ G) = mk T true ∷ seal G

-- Branches agree on an entry that can own a secret.
data Join : Ctx → Ctx → Ctx → Set where
  j-nil : Join [] [] []
  j-cons : ∀ {T u1 u2 G1 G2 G} → (u1 ≡ u2) ⊎ (sec T ≡ false) → Join G1 G2 G →
    Join (mk T u1 ∷ G1) (mk T u2 ∷ G2) (mk T (u1 ∨ u2) ∷ G)

data Ht : Ctx → Tm → Ty → Ctx → Set where
  t-unit : ∀ {G} → Ht G Unit TUnit G
  t-str : ∀ {G} → Ht G Str TStr G
  t-boo : ∀ {G b} → Ht G (Boo b) TBool G
  t-num : ∀ {G k} → Ht G (Num k) TNum G
  t-once : ∀ {G i T} → nth G i ≡ just (mk T false) → Ht G (Var i) T (mark G i)
  t-many : ∀ {G i T u} → nth G i ≡ just (mk T u) → sec T ≡ false → Ht G (Var i) T G
  t-host : ∀ {G} → Ht G Host TSec G
  t-lend : ∀ {G i} → nth G i ≡ just (mk TSec false) → Ht G (Lend i) TNum G
  t-eq : ∀ {G i j} → nth G i ≡ just (mk TSec false) → nth G j ≡ just (mk TSec false) → Ht G (Eq i j) TBool G
  t-erase : ∀ {G G1 e} → Ht G e TSec G1 → Ht G (Erase e) TUnit G1
  t-drop : ∀ {G G1 e T} → Ht G e T G1 → Ht G (Drop e) TUnit G1
  -- `let` cannot bind a secret, or a value that can own one.
  t-let : ∀ {G G1 G2 a b A B u} → Ht G a A G1 → sec A ≡ false →
    Ht (mk A false ∷ G1) b B (mk A u ∷ G2) → Ht G (Let a b) B G2
  t-letb : ∀ {G G1 G2 a b A B} → Ht G a A G1 →
    Ht (mk A false ∷ G1) b B (mk A true ∷ G2) → Ht G (LetB a b) B G2
  t-lam : ∀ {G b A B u} → Ht (mk A false ∷ seal G) b B (mk A u ∷ seal G) → Ends A u → Ht G (Lam b) (TArr A B) G
  t-app : ∀ {G G1 G2 f a A B} → Ht G f (TArr A B) G1 → Ht G1 a A G2 → Ht G (App f a) B G2
  t-pair : ∀ {G G1 G2 a b A B} → Ht G a A G1 → Ht G1 b B G2 → Ht G (Pair a b) (TProd A B) G2
  t-split : ∀ {G G1 G2 a b A B T ua ub} → Ht G a (TProd A B) G1 →
    Ht (mk B false ∷ mk A false ∷ G1) b T (mk B ub ∷ mk A ua ∷ G2) → Ends A ua → Ends B ub →
    Ht G (Split a b) T G2
  t-fst : ∀ {G G1 e A B} → Ht G e (TProd A B) G1 → sec B ≡ false → Ht G (Fst e) A G1
  t-snd : ∀ {G G1 e A B} → Ht G e (TProd A B) G1 → sec A ≡ false → Ht G (Snd e) B G1
  t-inl : ∀ {G G1 e A B} → Ht G e A G1 → Ht G (Inl e) (TSum A B) G1
  t-inr : ∀ {G G1 e A B} → Ht G e B G1 → Ht G (Inr e) (TSum A B) G1
  t-case : ∀ {G G1 Ga Gb G2 e a b A B T ua ub} → Ht G e (TSum A B) G1 →
    Ht (mk A false ∷ G1) a T (mk A ua ∷ Ga) → Ends A ua →
    Ht (mk B false ∷ G1) b T (mk B ub ∷ Gb) → Ends B ub →
    Join Ga Gb G2 → Ht G (Case e a b) T G2
  t-if : ∀ {G G1 Ga Gb G2 c a b T} → Ht G c TBool G1 →
    Ht G1 a T Ga → Ht G1 b T Gb → Join Ga Gb G2 → Ht G (If c a b) T G2
  t-len : ∀ {G G1 e} → Ht G e TStr G1 → Ht G (Len e) TNum G1
  t-copy : ∀ {G G1 e T} → Ht G e T G1 → sec T ≡ false → Ht G (Copy e) (TProd T T) G1

-- ------------------------------------------------------ no silent loss

data Vt : Val → Ty → Set
data Et : Env → Ctx → Set
data Vt where
  o-unit : Vt vunit TUnit
  o-str : Vt vstr TStr
  o-boo : ∀ {b} → Vt (vboo b) TBool
  o-num : ∀ {k} → Vt (vnum k) TNum
  o-sec : ∀ {t} → Vt (vsec t) TSec
  o-pair : ∀ {a b A B} → Vt a A → Vt b B → Vt (vpair a b) (TProd A B)
  o-inl : ∀ {a A B} → Vt a A → Vt (vinl a) (TSum A B)
  o-inr : ∀ {a A B} → Vt a B → Vt (vinr a) (TSum A B)
  o-clo : ∀ {r b G A B u} → Et r G → Ht (mk A false ∷ G) b B (mk A u ∷ G) → Ends A u → Vt (vclo r b) (TArr A B)
data Et where
  o-nil : Et nil []
  o-cons : ∀ {v r T u G} → Vt v T → Et r G → Et (cons v r) (mk T u ∷ G)

orL : ∀ a b → (a ∨ b) ≡ false → a ≡ false
orL false b e = refl
orR : ∀ a b → (a ∨ b) ≡ false → b ≡ false
orR false b e = e

-- A value of a type that cannot own a secret owns none.
clean : ∀ {v T t} → Vt v T → sec T ≡ false → t ∈ secs v → ⊥
clean (o-pair {a = a} {A = A} {B} V W) e m = either (clean V (orL (sec A) (sec B) e)) (clean W (orR (sec A) (sec B) e)) (split (secs a) m)
clean (o-inl {A = A} {B} V) e m = clean V (orL (sec A) (sec B) e) m
clean (o-inr {A = A} {B} V) e m = clean V (orR (sec A) (sec B) e) m

-- G' is G after some uses.
data Ext : Ctx → Ctx → Set where
  x-nil : Ext [] []
  x-cons : ∀ {T u u' G G'} → (u ≡ true → u' ≡ true) → Ext G G' → Ext (mk T u ∷ G) (mk T u' ∷ G')

-- Secret t is on a variable that was used up between G and G'.
data Took : Ctx → Ctx → Env → Nat → Set where
  k-here : ∀ {T T' G G' v r t} → t ∈ secs v → Took (mk T false ∷ G) (mk T' true ∷ G') (cons v r) t
  k-there : ∀ {x y G G' v r t} → Took G G' r t → Took (x ∷ G) (y ∷ G') (cons v r) t

ext-refl : ∀ G → Ext G G
ext-refl [] = x-nil
ext-refl (mk T u ∷ G) = x-cons (λ e → e) (ext-refl G)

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
ext-mark (mk T u ∷ G) zero = x-cons (λ _ → refl) (ext-refl G)
ext-mark (mk T u ∷ G) (suc i) = x-cons (λ e → e) (ext-mark G i)

ext-seal : ∀ G → Ext G (seal G)
ext-seal [] = x-nil
ext-seal (mk T u ∷ G) = x-cons (λ _ → refl) (ext-seal G)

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

ht-ext : ∀ {G e T G'} → Ht G e T G' → Ext G G'
ht-ext {G = G} t-unit = ext-refl G
ht-ext {G = G} t-str = ext-refl G
ht-ext {G = G} t-boo = ext-refl G
ht-ext {G = G} t-num = ext-refl G
ht-ext {G = G} (t-once {i = i} _) = ext-mark G i
ht-ext {G = G} (t-many _ _) = ext-refl G
ht-ext {G = G} t-host = ext-refl G
ht-ext {G = G} (t-lend _) = ext-refl G
ht-ext {G = G} (t-eq _ _) = ext-refl G
ht-ext (t-erase e) = ht-ext e
ht-ext (t-drop e) = ht-ext e
ht-ext (t-let a _ b) = ext-trans (ht-ext a) (ext-tail (ht-ext b))
ht-ext (t-letb a b) = ext-trans (ht-ext a) (ext-tail (ht-ext b))
ht-ext {G = G} (t-lam _ _) = ext-refl G
ht-ext (t-app f a) = ext-trans (ht-ext f) (ht-ext a)
ht-ext (t-pair a b) = ext-trans (ht-ext a) (ht-ext b)
ht-ext (t-split a b _ _) = ext-trans (ht-ext a) (ext-tail (ext-tail (ht-ext b)))
ht-ext (t-fst e _) = ht-ext e
ht-ext (t-snd e _) = ht-ext e
ht-ext (t-inl e) = ht-ext e
ht-ext (t-inr e) = ht-ext e
ht-ext (t-case e a _ _ _ J) = ext-trans (ht-ext e) (ext-trans (ext-tail (ht-ext a)) (ext-joinL J))
ht-ext (t-if c a _ J) = ext-trans (ht-ext c) (ext-trans (ht-ext a) (ext-joinL J))
ht-ext (t-len e) = ht-ext e
ht-ext (t-copy e _) = ht-ext e

et-ext : ∀ {G G' r} → Ext G G' → Et r G → Et r G'
et-ext x-nil o-nil = o-nil
et-ext (x-cons _ X) (o-cons V E) = o-cons V (et-ext X E)

took-refl : ∀ G {r t} → Took G G r t → ⊥
took-refl (x ∷ G) (k-there k) = took-refl G k

took-split : ∀ {G G1 G' r t} → Took G G' r t → Ext G G1 → Ext G1 G' → Took G G1 r t ⊎ Took G1 G' r t
took-split (k-here m) (x-cons {u' = true} _ X) (x-cons _ Y) = inl (k-here m)
took-split (k-here m) (x-cons {u' = false} _ X) (x-cons _ Y) = inr (k-here m)
took-split (k-there k) (x-cons _ X) (x-cons _ Y) = either (λ q → inl (k-there q)) (λ q → inr (k-there q)) (took-split k X Y)

-- What an arm did not use, the join calls used only when it owns no secret.
took-joinL : ∀ {Ga Gb G2 G r t} → Join Ga Gb G2 → Et r G2 → Ext G Ga → Took G G2 r t → Took G Ga r t
took-joinL (j-cons {u1 = true} _ J) (o-cons V E) (x-cons _ X) (k-here m) = k-here m
took-joinL (j-cons {u1 = false} {true} (inr N) J) (o-cons V E) (x-cons _ X) (k-here m) = absurd (clean V N m)
took-joinL (j-cons _ J) (o-cons V E) (x-cons _ X) (k-there k) = k-there (took-joinL J E X k)
took-joinR : ∀ {Ga Gb G2 G r t} → Join Ga Gb G2 → Et r G2 → Ext G Gb → Took G G2 r t → Took G Gb r t
took-joinR (j-cons {u1 = true} {true} _ J) (o-cons V E) (x-cons _ X) (k-here m) = k-here m
took-joinR (j-cons {u1 = false} {true} _ J) (o-cons V E) (x-cons _ X) (k-here m) = k-here m
took-joinR (j-cons {u1 = true} {false} (inr N) J) (o-cons V E) (x-cons _ X) (k-here m) = absurd (clean V N m)
took-joinR (j-cons _ J) (o-cons V E) (x-cons _ X) (k-there k) = k-there (took-joinR J E X k)

look-ok : ∀ {r G} → Et r G → ∀ i {T u v} → nth G i ≡ just (mk T u) → look r i ≡ just v → Vt v T
look-ok (o-cons V E) zero refl refl = V
look-ok (o-cons V E) (suc i) a b = look-ok E i a b

took-mark : ∀ G i {r v t} → Took G (mark G i) r t → look r i ≡ just v → t ∈ secs v
took-mark (mk T u ∷ G) zero (k-here m) refl = m
took-mark (mk T u ∷ G) zero (k-there k) _ = absurd (took-refl G k)
took-mark (mk T u ∷ G) (suc i) (k-there k) e = took-mark G i k e

-- The host gave t during the run, or t came in on a variable the run used up.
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

-- A secret on a bound value is owed by the body that ends the binding.
bound : ∀ {v n n' A u G G' r t} → Ends A u → Vt v A → t ∈ secs v →
  Owed n n' (mk A false ∷ G) (mk A u ∷ G') (cons v r) t
bound (inl refl) V m = inr (k-here m)
bound (inr N) V m = absurd (clean V N m)

Paid : Nat → Nat → Ctx → Ctx → Env → List Nat → Val → Set
Paid n n' G G' r D v = ∀ t → Owed n n' G G' r t → (t ∈ D) ⊎ (t ∈ secs v)

-- One part of a run, then the rest: K1 pays for the first part. What is on
-- its value v goes to the rest.
chain : ∀ v w {n n1 n2 G G1 G2 r D1 D2} → Paid n n1 G G1 r D1 v →
  (∀ t → (t ∈ secs v) ⊎ Owed n1 n2 G1 G2 r t → (t ∈ D2) ⊎ (t ∈ secs w)) →
  Ext G G1 → Ext G1 G2 → Paid n n2 G G2 r (D1 ++ D2) w
chain v w {n1 = n1} {n2} {G1 = G1} {G2} {r} {D1} {D2} K1 K2 X Y t o = either
  (λ o1 → either (λ m → inl (onL D2 m)) (λ m → rest (inl m)) (K1 t o1))
  (λ o2 → rest (inr o2))
  (owed-split n1 o X Y)
  where
  rest : (t ∈ secs v) ⊎ Owed n1 n2 G1 G2 r t → (t ∈ (D1 ++ D2)) ⊎ (t ∈ secs w)
  rest z = either (λ m → inl (onR D1 m)) inr (K2 t z)

-- Whatever is owed was erased, or is still on the result.
conservation : ∀ {r n e v n' D G T G'} → Ev r n e v n' D → Et r G → Ht G e T G' → Vt v T × Paid n n' G G' r D v
conservation e-unit E t-unit = o-unit , λ t o → absurd (nothing-owed o)
conservation e-str E t-str = o-str , λ t o → absurd (nothing-owed o)
conservation e-boo E t-boo = o-boo , λ t o → absurd (nothing-owed o)
conservation e-num E t-num = o-num , λ t o → absurd (nothing-owed o)
conservation {G = G} (e-var {i = i} e) E (t-once x) =
  look-ok E i x e , λ t → λ { (inl (a , b)) → absurd (irrefl (≤-trans b a)) ; (inr k) → inr (took-mark G i k e) }
conservation (e-var {i = i} e) E (t-many x _) = look-ok E i x e , λ t o → absurd (nothing-owed o)
conservation {G = G} (e-host {n = n}) E t-host = o-sec , λ t → λ
  { (inl (a , b)) → either (λ { refl → inr here }) (λ c → absurd (irrefl (≤-trans b c))) (first a)
  ; (inr k) → absurd (took-refl G k) }
conservation (e-lend _) E (t-lend _) = o-num , λ t o → absurd (nothing-owed o)
conservation (e-eq _ _) E (t-eq _ _) = o-boo , λ t o → absurd (nothing-owed o)
conservation (e-erase e) E (t-erase h) =
  let (_ , K) = conservation e E h in
  o-unit , λ t o → either (λ m → inl (there m)) (λ { here → inl here }) (K t o)
conservation (e-drop {v = v} {D} e) E (t-drop h) =
  let (_ , K) = conservation e E h in
  o-unit , λ t o → inl (either (onR (secs v)) (onL D) (K t o))
conservation (e-let {v = v} {w} ea eb) E (t-let ha N hb) =
  let (V , K1) = conservation ea E ha
      X = ht-ext ha
      (W , K2) = conservation eb (o-cons V (et-ext X E)) hb
  in W , chain v w K1 (λ t → either (λ m → absurd (clean V N m)) (λ o → K2 t (under o))) X (ext-tail (ht-ext hb))
conservation (e-letb {v = v} {w} ea eb) E (t-letb ha hb) =
  let (V , K1) = conservation ea E ha
      X = ht-ext ha
      (W , K2) = conservation eb (o-cons V (et-ext X E)) hb
  in W , chain v w K1 (λ t → either (λ m → K2 t (inr (k-here m))) (λ o → K2 t (under o))) X (ext-tail (ht-ext hb))
conservation {G = G} e-lam E (t-lam h N) = o-clo (et-ext (ext-seal G) E) h N , λ t o → absurd (nothing-owed o)
conservation {n = n} {G = G} {G' = G'} (e-app {n1 = n1} {n2} {n3} {v = v} {w} {D1 = D1} {D2} {D3} ef ea eb) E (t-app hf ha)
  with conservation ef E hf
... | (o-clo E0 hb N) , K1 =
  let X1 = ht-ext hf
      (V , K2) = conservation ea (et-ext X1 E) ha
      (W , K3) = conservation eb (o-cons V E0) hb
      body : ∀ t → _ → (t ∈ (D1 ++ D2 ++ D3)) ⊎ (t ∈ secs w)
      body = λ t o → either (λ m → inl (onR D1 (onR D2 m))) inr (K3 t o)
      early : ∀ t → Owed n n2 G G' _ t → (t ∈ (D1 ++ D2 ++ D3)) ⊎ (t ∈ secs w)
      early = λ t o → either
        (λ o1 → either (λ m → inl (onL (D2 ++ D3) m)) (λ ()) (K1 t o1))
        (λ o2 → either (λ m → inl (onR D1 (onL D3 m))) (λ m → body t (bound N V m)) (K2 t o2))
        (owed-split n1 o X1 (ht-ext ha))
  in W , λ t → λ { (inl (a , b)) → either (λ c → early t (inl (a , c))) (λ c → body t (inl (c , b))) (below t n2)
                 ; (inr k) → early t (inr k) }
conservation (e-pair {v = v} {w} ea eb) E (t-pair ha hb) =
  let (V , K1) = conservation ea E ha
      X = ht-ext ha
      (W , K2) = conservation eb (et-ext X E) hb
  in o-pair V W , chain v (vpair v w) K1
       (λ t → either (λ m → inr (onL (secs w) m)) (λ o → either inl (λ m → inr (onR (secs v) m)) (K2 t o))) X (ht-ext hb)
conservation (e-split {v1 = v1} {v2} {w} ea eb) E (t-split ha hb Na Nb) with conservation ea E ha
... | (o-pair V1 V2) , K1 =
  let X = ht-ext ha
      (W , K2) = conservation eb (o-cons V2 (o-cons V1 (et-ext X E))) hb
  in W , chain (vpair v1 v2) w K1
       (λ t → either (λ m → either (λ p → K2 t (under (bound Na V1 p))) (λ p → K2 t (bound Nb V2 p)) (split (secs v1) m))
                     (λ o → K2 t (under (under o))))
       X (ext-tail (ext-tail (ht-ext hb)))
conservation (e-fst {v = v} e) E (t-fst h N) with conservation e E h
... | (o-pair V W) , K = V , λ t o → either inl (λ m → either inr (λ p → absurd (clean W N p)) (split (secs v) m)) (K t o)
conservation (e-snd {v = v} e) E (t-snd h N) with conservation e E h
... | (o-pair V W) , K = W , λ t o → either inl (λ m → either (λ p → absurd (clean V N p)) inr (split (secs v) m)) (K t o)
conservation (e-inl e) E (t-inl h) = let (V , K) = conservation e E h in o-inl V , K
conservation (e-inr e) E (t-inr h) = let (V , K) = conservation e E h in o-inr V , K
conservation (e-caseL {v = v} {w} e ea) E (t-case h ha N _ _ J) with conservation e E h
... | (o-inl V) , K1 =
  let X1 = ht-ext h
      X2 = ext-tail (ht-ext ha)
      X = ext-trans X2 (ext-joinL J)
      (W , K2) = conservation ea (o-cons V (et-ext X1 E)) ha
  in W , chain (vinl v) w K1
       (λ t → either (λ m → K2 t (bound N V m))
         (λ { (inl a) → K2 t (inl a) ; (inr k) → K2 t (inr (k-there (took-joinL J (et-ext (ext-trans X1 X) E) X2 k))) }))
       X1 X
conservation (e-caseR {v = v} {w} e eb) E (t-case h _ _ hb N J) with conservation e E h
... | (o-inr V) , K1 =
  let X1 = ht-ext h
      X2 = ext-tail (ht-ext hb)
      X = ext-trans X2 (ext-joinR J)
      (W , K2) = conservation eb (o-cons V (et-ext X1 E)) hb
  in W , chain (vinr v) w K1
       (λ t → either (λ m → K2 t (bound N V m))
         (λ { (inl a) → K2 t (inl a) ; (inr k) → K2 t (inr (k-there (took-joinR J (et-ext (ext-trans X1 X) E) X2 k))) }))
       X1 X
conservation (e-ifT {w = w} ec ea) E (t-if hc ha hb J) =
  let (_ , K1) = conservation ec E hc
      X1 = ht-ext hc
      X2 = ht-ext ha
      X = ext-trans X2 (ext-joinL J)
      (W , K2) = conservation ea (et-ext X1 E) ha
  in W , chain (vboo true) w K1
       (λ t → λ { (inl ()) ; (inr (inl a)) → K2 t (inl a) ; (inr (inr k)) → K2 t (inr (took-joinL J (et-ext (ext-trans X1 X) E) X2 k)) })
       X1 X
conservation (e-ifF {w = w} ec eb) E (t-if hc ha hb J) =
  let (_ , K1) = conservation ec E hc
      X1 = ht-ext hc
      X2 = ht-ext hb
      X = ext-trans X2 (ext-joinR J)
      (W , K2) = conservation eb (et-ext X1 E) hb
  in W , chain (vboo false) w K1
       (λ t → λ { (inl ()) ; (inr (inl a)) → K2 t (inl a) ; (inr (inr k)) → K2 t (inr (took-joinR J (et-ext (ext-trans X1 X) E) X2 k)) })
       X1 X
conservation (e-len e) E (t-len h) = let (_ , K) = conservation e E h in o-num , λ t o → either inl (λ ()) (K t o)
conservation (e-copy {v = v} e) E (t-copy h _) =
  let (V , K) = conservation e E h in o-pair V V , λ t o → either inl (λ m → inr (onL (secs v) m)) (K t o)

-- In a finished run of a closed program, each secret that the host gave was
-- erased, or is still on the result.
no-secret-lost : ∀ {e T v n D} → Ht [] e T [] → Ev nil 0 e v n D → ∀ t → t < n → (t ∈ D) ⊎ (t ∈ secs v)
no-secret-lost h e t b = let (_ , K) = conservation e o-nil h in K t (inl (z≤ , b))

-- `main` cannot give a secret. So a finished run has erased each one.
all-secrets-erased : ∀ {e T v n D} → Ht [] e T [] → sec T ≡ false → Ev nil 0 e v n D → ∀ t → t < n → t ∈ D
all-secrets-erased h N e t b =
  let (V , K) = conservation e o-nil h in either (λ m → m) (λ m → absurd (clean V N m)) (K t (inl (z≤ , b)))

-- The same for a function that the host calls with a value, which may hold
-- secrets: the function hands on or erases each one.
argument-not-lost : ∀ {b A B u x v n n' D} → Ht (mk A false ∷ []) b B (mk A u ∷ []) → Ends A u → Vt x A →
  Ev (cons x nil) n b v n' D → ∀ t → t ∈ secs x → (t ∈ D) ⊎ (t ∈ secs v)
argument-not-lost h N X e t m = let (_ , K) = conservation e (o-cons X o-nil) h in K t (bound N X m)

-- --------------------------------------- a program cannot make a secret

-- The program never calls a host function that gives a secret.
Hostless : Tm → Set
Hostless Host = ⊥
Hostless (Erase e) = Hostless e
Hostless (Drop e) = Hostless e
Hostless (Let a b) = Hostless a × Hostless b
Hostless (LetB a b) = Hostless a × Hostless b
Hostless (App a b) = Hostless a × Hostless b
Hostless (Pair a b) = Hostless a × Hostless b
Hostless (Split a b) = Hostless a × Hostless b
Hostless (Lam e) = Hostless e
Hostless (Fst e) = Hostless e
Hostless (Snd e) = Hostless e
Hostless (Inl e) = Hostless e
Hostless (Inr e) = Hostless e
Hostless (Len e) = Hostless e
Hostless (Copy e) = Hostless e
Hostless (Case e a b) = Hostless e × Hostless a × Hostless b
Hostless (If e a b) = Hostless e × Hostless a × Hostless b
Hostless _ = ⊤

-- Read each type as a statement, and Secret as the false one. Each typing
-- rule but `t-host` keeps to this reading.
⟦_⟧ : Ty → Set
⟦ TUnit ⟧ = ⊤
⟦ TBool ⟧ = ⊤
⟦ TNum ⟧ = ⊤
⟦ TStr ⟧ = ⊤
⟦ TSec ⟧ = ⊥
⟦ TArr A B ⟧ = ⟦ A ⟧ → ⟦ B ⟧
⟦ TProd A B ⟧ = ⟦ A ⟧ × ⟦ B ⟧
⟦ TSum A B ⟧ = ⟦ A ⟧ ⊎ ⟦ B ⟧

All : Ctx → Set
All [] = ⊤
All (mk T _ ∷ G) = ⟦ T ⟧ × All G

all-ext : ∀ {G G'} → Ext G G' → All G → All G'
all-ext x-nil g = g
all-ext (x-cons _ X) (x , g) = x , all-ext X g

all-nth : ∀ G i {T u} → nth G i ≡ just (mk T u) → All G → ⟦ T ⟧
all-nth (mk T u ∷ G) zero refl (x , _) = x
all-nth (mk T u ∷ G) (suc i) e (_ , g) = all-nth G i e g

meaning : ∀ {G e T G'} → Ht G e T G' → Hostless e → All G → ⟦ T ⟧
meaning t-unit _ g = tt
meaning t-str _ g = tt
meaning t-boo _ g = tt
meaning t-num _ g = tt
meaning {G = G} (t-once {i = i} x) _ g = all-nth G i x g
meaning {G = G} (t-many {i = i} x _) _ g = all-nth G i x g
meaning (t-lend _) _ g = tt
meaning (t-eq _ _) _ g = tt
meaning (t-erase _) _ g = tt
meaning (t-drop _) _ g = tt
meaning (t-let a _ b) (p , q) g = meaning b q (meaning a p g , all-ext (ht-ext a) g)
meaning (t-letb a b) (p , q) g = meaning b q (meaning a p g , all-ext (ht-ext a) g)
meaning {G = G} (t-lam b _) p g = λ x → meaning b p (x , all-ext (ext-seal G) g)
meaning (t-app f a) (p , q) g = meaning f p g (meaning a q (all-ext (ht-ext f) g))
meaning (t-pair a b) (p , q) g = meaning a p g , meaning b q (all-ext (ht-ext a) g)
meaning (t-split a b _ _) (p , q) g = let (x , y) = meaning a p g in meaning b q (y , x , all-ext (ht-ext a) g)
meaning (t-fst e _) p g = let (x , _) = meaning e p g in x
meaning (t-snd e _) p g = let (_ , y) = meaning e p g in y
meaning (t-inl e) p g = inl (meaning e p g)
meaning (t-inr e) p g = inr (meaning e p g)
meaning (t-case e a _ b _ _) (p , q , s) g =
  let g1 = all-ext (ht-ext e) g in either (λ x → meaning a q (x , g1)) (λ y → meaning b s (y , g1)) (meaning e p g)
meaning (t-if c a _ _) (_ , q , _) g = meaning a q (all-ext (ht-ext c) g)
meaning (t-len _) _ g = tt
meaning (t-copy e _) p g = let x = meaning e p g in x , x

-- No accepted program that never calls the host has the type Secret.
cannot-make-secret : ∀ {e G'} → Ht [] e TSec G' → Hostless e → ⊥
cannot-make-secret h p = meaning h p tt

-- Every secret in a value, also what a function captured.
inV : Val → List Nat
inE : Env → List Nat
inV (vsec t) = t ∷ []
inV (vpair a b) = inV a ++ inV b
inV (vinl a) = inV a
inV (vinr a) = inV a
inV (vclo r _) = inE r
inV _ = []
inE nil = []
inE (cons v r) = inV v ++ inE r

secs-in : ∀ v {t} → t ∈ secs v → t ∈ inV v
secs-in (vsec t) m = m
secs-in (vpair a b) m = either (λ p → onL (inV b) (secs-in a p)) (λ p → onR (inV a) (secs-in b p)) (split (secs a) m)
secs-in (vinl a) m = secs-in a m
secs-in (vinr a) m = secs-in a m

look-in : ∀ r i {v t} → look r i ≡ just v → t ∈ inV v → t ∈ inE r
look-in (cons v r) zero refl m = onL (inE r) m
look-in (cons v r) (suc i) e m = onR (inV v) (look-in r i e m)

grows : ∀ {r n e v n' D} → Ev r n e v n' D → n ≤ n'
grows {n = n} e-unit = ≤-refl n
grows {n = n} e-str = ≤-refl n
grows {n = n} e-boo = ≤-refl n
grows {n = n} e-num = ≤-refl n
grows {n = n} (e-var _) = ≤-refl n
grows {n = n} e-host = ≤-suc n
grows {n = n} (e-lend _) = ≤-refl n
grows {n = n} (e-eq _ _) = ≤-refl n
grows (e-erase e) = grows e
grows (e-drop e) = grows e
grows (e-let a b) = ≤-trans (grows a) (grows b)
grows (e-letb a b) = ≤-trans (grows a) (grows b)
grows {n = n} e-lam = ≤-refl n
grows (e-app a b c) = ≤-trans (grows a) (≤-trans (grows b) (grows c))
grows (e-pair a b) = ≤-trans (grows a) (grows b)
grows (e-split a b) = ≤-trans (grows a) (grows b)
grows (e-fst e) = grows e
grows (e-snd e) = grows e
grows (e-inl e) = grows e
grows (e-inr e) = grows e
grows (e-caseL a b) = ≤-trans (grows a) (grows b)
grows (e-caseR a b) = ≤-trans (grows a) (grows b)
grows (e-ifT a b) = ≤-trans (grows a) (grows b)
grows (e-ifF a b) = ≤-trans (grows a) (grows b)
grows (e-len e) = grows e
grows (e-copy e) = grows e

-- Each secret of the list came from the host during the run, or was there.
From : Nat → Nat → List Nat → List Nat → Set
From n n' old xs = ∀ {t} → t ∈ xs → ((n ≤ t) × (t < n')) ⊎ (t ∈ old)

none : ∀ {n n' old} → From n n' old []
none ()

both : ∀ {n n' old} xs {ys} → From n n' old xs → From n n' old ys → From n n' old (xs ++ ys)
both xs F H m = either F H (split xs m)

wide : ∀ {n n1 n2 old xs} → n1 ≤ n2 → From n n1 old xs → From n n2 old xs
wide L F m = either (λ { (a , b) → inl (a , ≤-trans b L) }) inr (F m)

-- What a later part found is from the host, or from what it was given.
after : ∀ {n n1 n2 old mid xs} → n ≤ n1 → From n n2 old mid → From n1 n2 mid xs → From n n2 old xs
after L F H m = either (λ { (a , b) → inl (≤-trans L a , b) }) F (H m)

-- This needs no types: it holds for each run, also of a refused program.
origin : ∀ {r n e v n' D} → Ev r n e v n' D → From n n' (inE r) (inV v) × From n n' (inE r) D
origin e-unit = none , none
origin e-str = none , none
origin e-boo = none , none
origin e-num = none , none
origin {r = r} (e-var {i = i} e) = (λ m → inr (look-in r i e m)) , none
origin (e-host {n = n}) = (λ { here → inl (≤-refl n , ≤-refl (suc n)) }) , none
origin (e-lend _) = none , none
origin (e-eq _ _) = none , none
origin (e-erase e) = let (V , D) = origin e in none , both (_ ∷ []) V D
origin (e-drop {v = v} e) = let (V , D) = origin e in none , both (secs v) (λ m → V (secs-in v m)) D
origin (e-let {v = v} {D1 = D1} a b) =
  let (V , D) = origin a ; (W , H) = origin b ; L = grows b ; in1 = both (inV v) (wide L V) inr
  in after (grows a) in1 W , both D1 (wide L D) (after (grows a) in1 H)
origin (e-letb {v = v} {D1 = D1} a b) =
  let (V , D) = origin a ; (W , H) = origin b ; L = grows b ; in1 = both (inV v) (wide L V) inr
  in after (grows a) in1 W , both D1 (wide L D) (after (grows a) in1 H)
origin e-lam = inr , none
origin (e-app {v = v} {D1 = D1} {D2} f a b) =
  let (F , D) = origin f ; (V , H) = origin a ; (W , I) = origin b
      L1 = grows f ; L2 = grows a ; L3 = grows b ; L = ≤-trans L1 L2
      in1 = both (inV v) (after L1 inr (wide L3 V)) (wide (≤-trans L2 L3) F)
  in after L in1 W , both D1 (wide (≤-trans L2 L3) D) (both D2 (after L1 inr (wide L3 H)) (after L in1 I))
origin (e-pair {v = v} {D1 = D1} a b) =
  let (V , D) = origin a ; (W , H) = origin b ; L = grows b
  in both (inV v) (wide L V) (after (grows a) inr W) , both D1 (wide L D) (after (grows a) inr H)
origin (e-split {v1 = v1} {v2} {D1 = D1} a b) =
  let (V , D) = origin a ; (W , H) = origin b ; L = grows b
      in1 = both (inV v2) (wide L (λ m → V (onR (inV v1) m))) (both (inV v1) (wide L (λ m → V (onL (inV v2) m))) inr)
  in after (grows a) in1 W , both D1 (wide L D) (after (grows a) in1 H)
origin (e-fst {w = w} e) = let (V , D) = origin e in (λ m → V (onL (inV w) m)) , D
origin (e-snd {v = v} e) = let (V , D) = origin e in (λ m → V (onR (inV v) m)) , D
origin (e-inl e) = origin e
origin (e-inr e) = origin e
origin (e-caseL {v = v} {D1 = D1} a b) =
  let (V , D) = origin a ; (W , H) = origin b ; L = grows b ; in1 = both (inV v) (wide L V) inr
  in after (grows a) in1 W , both D1 (wide L D) (after (grows a) in1 H)
origin (e-caseR {v = v} {D1 = D1} a b) =
  let (V , D) = origin a ; (W , H) = origin b ; L = grows b ; in1 = both (inV v) (wide L V) inr
  in after (grows a) in1 W , both D1 (wide L D) (after (grows a) in1 H)
origin (e-ifT {D1 = D1} a b) =
  let (_ , D) = origin a ; (W , H) = origin b in after (grows a) inr W , both D1 (wide (grows b) D) (after (grows a) inr H)
origin (e-ifF {D1 = D1} a b) =
  let (_ , D) = origin a ; (W , H) = origin b in after (grows a) inr W , both D1 (wide (grows b) D) (after (grows a) inr H)
origin (e-len e) = let (_ , D) = origin e in none , D
origin (e-copy {v = v} e) = let (V , D) = origin e in both (inV v) V V , D

-- No function in the value calls the host for a secret.
HostlessV : Val → Set
HostlessE : Env → Set
HostlessV (vpair a b) = HostlessV a × HostlessV b
HostlessV (vinl a) = HostlessV a
HostlessV (vinr a) = HostlessV a
HostlessV (vclo r b) = HostlessE r × Hostless b
HostlessV _ = ⊤
HostlessE nil = ⊤
HostlessE (cons v r) = HostlessV v × HostlessE r

look-hostless : ∀ r i {v} → look r i ≡ just v → HostlessE r → HostlessV v
look-hostless (cons v r) zero refl (p , _) = p
look-hostless (cons v r) (suc i) e (_ , q) = look-hostless r i e q

none-given : ∀ {r n e v n' D} → Ev r n e v n' D → Hostless e → HostlessE r → (n' ≡ n) × HostlessV v
none-given e-unit _ _ = refl , tt
none-given e-str _ _ = refl , tt
none-given e-boo _ _ = refl , tt
none-given e-num _ _ = refl , tt
none-given {r = r} (e-var {i = i} e) _ R = refl , look-hostless r i e R
none-given (e-lend _) _ _ = refl , tt
none-given (e-eq _ _) _ _ = refl , tt
none-given (e-erase e) p R with none-given e p R
... | refl , _ = refl , tt
none-given (e-drop e) p R with none-given e p R
... | refl , _ = refl , tt
none-given (e-let a b) (p , q) R with none-given a p R
... | refl , V = none-given b q (V , R)
none-given (e-letb a b) (p , q) R with none-given a p R
... | refl , V = none-given b q (V , R)
none-given e-lam p R = refl , R , p
none-given (e-app f a b) (p , q) R with none-given f p R
... | refl , R' , s with none-given a q R
...   | refl , V = none-given b s (V , R')
none-given (e-pair a b) (p , q) R with none-given a p R
... | refl , V with none-given b q R
...   | refl , W = refl , V , W
none-given (e-split a b) (p , q) R with none-given a p R
... | refl , V , W = none-given b q (W , V , R)
none-given (e-fst e) p R with none-given e p R
... | refl , V , _ = refl , V
none-given (e-snd e) p R with none-given e p R
... | refl , _ , W = refl , W
none-given (e-inl e) p R = none-given e p R
none-given (e-inr e) p R = none-given e p R
none-given (e-caseL a b) (p , q , _) R with none-given a p R
... | refl , V = none-given b q (V , R)
none-given (e-caseR a b) (p , _ , q) R with none-given a p R
... | refl , V = none-given b q (V , R)
none-given (e-ifT a b) (p , q , _) R with none-given a p R
... | refl , _ = none-given b q R
none-given (e-ifF a b) (p , _ , q) R with none-given a p R
... | refl , _ = none-given b q R
none-given (e-len e) p R with none-given e p R
... | refl , _ = refl , tt
none-given (e-copy e) p R with none-given e p R
... | refl , V = refl , V , V

-- If the program does not call the host for one, then each secret in its
-- result, and each that it erased, was there when it started.
secrets-were-there : ∀ {r n e v n' D t} → Ev r n e v n' D → Hostless e → HostlessE r →
  (t ∈ inV v) ⊎ (t ∈ D) → t ∈ inE r
secrets-were-there e p R m with none-given e p R | origin e
... | refl , _ | V , D = either (λ { (a , b) → absurd (irrefl (≤-trans b a)) }) (λ x → x) (either V D m)

-- A closed one has none at all, anywhere in its result.
no-secret-appears : ∀ {n e v n' D t} → Ev nil n e v n' D → Hostless e → (t ∈ inV v) ⊎ (t ∈ D) → ⊥
no-secret-appears e p m with secrets-were-there e p tt m
... | ()

-- ------------------------------------------------ the programs it is for

flag : Maybe Entry → Bool
flag (just (mk _ u)) = u
flag nothing = true
-- The first variable is used.
used : Ctx → Bool
used G = flag (nth G zero)

not-both : ∀ {b : Bool} → b ≡ true → b ≡ false → ⊥
not-both refl ()

num-inv : ∀ {G k T G'} → Ht G (Num k) T G' → G ≡ G'
num-inv t-num = refl
unit-inv : ∀ {G T G'} → Ht G Unit T G' → G ≡ G'
unit-inv t-unit = refl
host-inv : ∀ {G T G'} → Ht G Host T G' → T ≡ TSec
host-inv t-host = refl

-- Using a variable gives its type, and marks it.
var-type : ∀ {A u G T G'} → Ht (mk A u ∷ G) (Var 0) T G' → T ≡ A
var-type (t-once refl) = refl
var-type (t-many refl _) = refl
var-used : ∀ {A u G T G'} → Ht (mk A u ∷ G) (Var 0) T G' → sec A ≡ true → used G' ≡ true
var-used (t-once refl) _ = refl
var-used (t-many refl N) S = absurd (not-both S N)

secret : ∀ {A} → A ≡ TSec → sec A ≡ true
secret refl = refl

-- A binder that owns a secret and was not used does not end well.
kept : ∀ A {u} → false ≡ u → Ends A u → sec A ≡ true → ⊥
kept A refl (inr N) S = not-both S N

lend-inv : ∀ {G i T G'} → Ht G (Lend i) T G' → nth G i ≡ just (mk TSec false)
lend-inv (t-lend e) = e

-- let k = key() in ...
flexible-refused : ∀ {b G T G'} → Ht G (Let Host b) T G' → ⊥
flexible-refused (t-let h N _) = not-both (secret (host-inv h)) N

-- let! k = key() in 0
forgotten-refused : ∀ {G T G'} → Ht G (LetB Host (Num 0)) T G' → ⊥
forgotten-refused (t-letb _ b) = not-both (cong used (num-inv b)) refl

-- let! k = key() in (fn x -> 0)(k)
passed-refused : ∀ {G T G'} → Ht G (LetB Host (App (Lam (Num 0)) (Var 0))) T G' → ⊥
passed-refused (t-letb h (t-app (t-lam {A = A} b N) x)) =
  kept A (cong used (num-inv b)) N (secret (trans (var-type x) (host-inv h)))

-- let! k = key() in fst((1, k))
other-part-refused : ∀ {G T G'} → Ht G (LetB Host (Fst (Pair (Num 1) (Var 0)))) T G' → ⊥
other-part-refused (t-letb h (t-fst (t-pair a x) N)) with num-inv a
... | refl = not-both (secret (trans (var-type x) (host-inv h))) N

-- let! k = key() in if true then erase(k) else ()
one-branch-refused : ∀ {G T G'} → Ht G (LetB Host (If (Boo true) (Erase (Var 0)) Unit)) T G' → ⊥
one-branch-refused (t-letb h (t-if t-boo (t-erase x) y J)) =
  joined J (var-used x (secret (host-inv h))) (sym (cong used (unit-inv y))) (secret (host-inv h)) (ht-ext x)
  where
  joined : ∀ {A G Ga Gb G2} → Join Ga Gb G2 → used Ga ≡ true → used Gb ≡ false → sec A ≡ true →
    Ext (mk A false ∷ G) Ga → ⊥
  joined (j-cons (inl refl) _) p q _ _ = not-both p q
  joined (j-cons (inr N) _) _ _ S (x-cons _ _) = not-both S N

-- let! k = key() in let u = erase(k) in sign(&k)
late-lend-refused : ∀ {G T G'} → Ht G (LetB Host (Let (Erase (Var 0)) (Lend 1))) T G' → ⊥
late-lend-refused (t-letb h (t-let (t-erase x) _ l)) =
  not-both (var-used x (secret (host-inv h))) (cong flag (lend-inv' l))
  where
  lend-inv' : ∀ {e G T G'} → Ht (e ∷ G) (Lend 1) T G' → nth G 0 ≡ just (mk TSec false)
  lend-inv' (t-lend e) = e

-- let! k = key() in let f = fn x -> sign(&k) in ...
captured-refused : ∀ {b G T G'} → Ht G (LetB Host (Let (Lam (Lend 1)) b)) T G' → ⊥
captured-refused (t-letb _ (t-let (t-lam l _) _ _)) = not-both refl (cong flag (lend-inv l))

-- let! k = key() in (erase(k), erase(k))
spent : ∀ {G T G'} → used G ≡ true → Ht G (Var 0) T G' → sec T ≡ true → ⊥
spent u (t-once e) _ = not-both u (cong flag e)
spent _ (t-many _ N) S = not-both S N
twice-refused : ∀ {G T G'} → Ht G (LetB Host (Pair (Erase (Var 0)) (Erase (Var 0)))) T G' → ⊥
twice-refused (t-letb h (t-pair (t-erase x) (t-erase y))) = spent (var-used x (secret (host-inv h))) y refl

-- erase("text"), len(key()), copy(key())
no-conversion : ∀ {G T G'} → Ht G (Erase Str) T G' → ⊥
no-conversion (t-erase ())
no-reading : ∀ {G T G'} → Ht G (Len Host) T G' → ⊥
no-reading (t-len ())
no-copy : ∀ {G T G'} → Ht G (Copy Host) T G' → ⊥
no-copy (t-copy t-host ())

-- let! k = key() in let n = sign(&k) in let u = erase(k) in n
signs : Tm
signs = LetB Host (Let (Lend 0) (Let (Erase (Var 1)) (Var 1)))
signs-accepted : ∀ {G} → Ht G signs TNum G
signs-accepted = t-letb t-host (t-let (t-lend refl) refl (t-let (t-erase (t-once refl)) refl (t-many refl refl)))
signs-runs : ∀ k → Ev nil 0 signs (vnum k) 1 (0 ∷ [])
signs-runs k = e-letb e-host (e-let (e-lend refl) (e-let (e-erase (e-var refl)) (e-var refl)))

-- let! (a, b) = (key(), key()) in let q = eq(&a, &b) in let u = erase(a) in let w = drop(b) in q
compares : Tm
compares = Split (Pair Host Host) (Let (Eq 1 0) (Let (Erase (Var 2)) (Let (Drop (Var 2)) (Var 2))))
compares-accepted : ∀ {G} → Ht G compares TBool G
compares-accepted = t-split (t-pair t-host t-host)
  (t-let (t-eq refl refl) refl (t-let (t-erase (t-once refl)) refl (t-let (t-drop (t-once refl)) refl (t-many refl refl))))
  (inl refl) (inl refl)

-- The control: the account does see the loss in a refused program. The host
-- gives one secret, nothing erases it, and the result has none.
forgotten-loses : Ev nil 0 (LetB Host (Num 0)) (vnum 0) 1 []
forgotten-loses = e-letb e-host e-num
passed-loses : Ev nil 0 (LetB Host (App (Lam (Num 0)) (Var 0))) (vnum 0) 1 []
passed-loses = e-letb e-host (e-app e-lam (e-var refl) e-num)
