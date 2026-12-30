-- SPDX-License-Identifier: MPL-2.0
-- Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
{-# OPTIONS --safe --without-K #-}

-- A secret is erased exactly once, and not used after that. The language,
-- its rules and its runs are those of Secret.agda. The Rocq twin is
-- formal/ExactlyOnce.v: the same names and statements. SECRET.md lists what
-- is outside the scope.
module ExactlyOnce where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Promise using
  ( ⊥; absurd; _⊎_; inl; inr; either; _×_; _,_; Σ; cong; subst; sym; trans; _∨_
  ; _≤_; _<_; z≤; s≤; ≤-refl; ≤-trans; ≤-suc; below; first; _∈_; here; there; _++_; nth )
open _×_ using (fst; snd)
open import Secret using
  ( Tm; Unit; Str; Boo; Num; Var; Host; Lend; Eq; Erase; Drop; Let; LetB; App; Pair; Split
  ; Lam; Fst; Snd; Inl; Inr; Len; Copy; Case; If
  ; Val; vunit; vstr; vboo; vnum; vsec; vpair; vinl; vinr; vclo; Env; nil; cons; look; secs
  ; Ev; e-unit; e-str; e-boo; e-num; e-var; e-host; e-lend; e-eq; e-erase; e-drop; e-let; e-letb; e-lam
  ; e-app; e-pair; e-split; e-fst; e-snd; e-inl; e-inr; e-caseL; e-caseR; e-ifT; e-ifF; e-len; e-copy
  ; Ty; TUnit; TBool; TNum; TStr; TSec; TArr; TProd; TSum; sec; grows
  ; Ctx; mk; mark; seal; Ends; Join; j-nil; j-cons; Ht; Ext; x-nil; x-cons; ht-ext; ext-seal; ext-tail
  ; ext-joinL; ext-joinR; orL; orR
  ; t-unit; t-str; t-boo; t-num; t-once; t-many; t-host; t-lend; t-eq; t-erase; t-drop; t-let; t-letb
  ; t-lam; t-app; t-pair; t-split; t-fst; t-snd; t-inl; t-inr; t-case; t-if; t-len; t-copy )

-- ------------------------------------------------- sums, in any order

data Ex : Set where
  o : Ex
  v : Nat → Ex
  _⊕_ : Ex → Ex → Ex
infixl 6 _⊕_

at : List Nat → Nat → Nat
at [] _ = 0
at (x ∷ _) zero = x
at (_ ∷ l) (suc i) = at l i

⟦_⟧ : Ex → List Nat → Nat
⟦ o ⟧ l = 0
⟦ v i ⟧ l = at l i
⟦ a ⊕ b ⟧ l = ⟦ a ⟧ l + ⟦ b ⟧ l

-- How often each variable is in the sum.
bump : Nat → List Nat → List Nat
bump zero [] = 1 ∷ []
bump zero (c ∷ m) = suc c ∷ m
bump (suc i) [] = 0 ∷ bump i []
bump (suc i) (c ∷ m) = c ∷ bump i m
norm : Ex → List Nat → List Nat
norm o m = m
norm (v i) m = bump i m
norm (a ⊕ b) m = norm a (norm b m)

times : Nat → Nat → Nat → Nat
times zero x k = k
times (suc c) x k = x + times c x k
sum : List Nat → List Nat → Nat
sum [] l = 0
sum (c ∷ m) [] = 0
sum (c ∷ m) (x ∷ l) = times c x (sum m l)

+0 : ∀ a → a + 0 ≡ a
+0 zero = refl
+0 (suc a) = cong suc (+0 a)
+suc : ∀ a b → a + suc b ≡ suc (a + b)
+suc zero b = refl
+suc (suc a) b = cong suc (+suc a b)
assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c = cong suc (assoc a b c)
comm : ∀ a b → a + b ≡ b + a
comm zero b = sym (+0 b)
comm (suc a) b = trans (cong suc (comm a b)) (sym (+suc b a))
swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
swap a b c = trans (sym (assoc a b c)) (trans (cong (_+ c) (comm a b)) (assoc b a c))
cancel : ∀ c {a b} → c + a ≡ c + b → a ≡ b
cancel zero e = e
cancel (suc c) e = cancel c (cong pred e)
  where
  pred : Nat → Nat
  pred zero = zero
  pred (suc n) = n
infixl 4 _⊹_
_⊹_ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
refl ⊹ refl = refl

times-out : ∀ c x y k → times c x (y + k) ≡ y + times c x k
times-out zero x y k = refl
times-out (suc c) x y k = trans (cong (x +_) (times-out c x y k)) (swap x y _)
sum-none : ∀ m → sum m [] ≡ 0
sum-none [] = refl
sum-none (_ ∷ _) = refl
bump-ok : ∀ i m l → sum (bump i m) l ≡ at l i + sum m l
bump-ok i m [] = trans (sum-none (bump i m)) (sym (sum-none m))
bump-ok zero [] (x ∷ l) = refl
bump-ok zero (c ∷ m) (x ∷ l) = refl
bump-ok (suc i) [] (x ∷ l) = bump-ok i [] l
bump-ok (suc i) (c ∷ m) (x ∷ l) = trans (cong (times c x) (bump-ok i m l)) (times-out c x (at l i) (sum m l))
norm-ok : ∀ e m l → sum (norm e m) l ≡ ⟦ e ⟧ l + sum m l
norm-ok o m l = refl
norm-ok (v i) m l = bump-ok i m l
norm-ok (a ⊕ b) m l = trans (norm-ok a (norm b m) l) (trans (cong (⟦ a ⟧ l +_) (norm-ok b m l)) (sym (assoc (⟦ a ⟧ l) _ _)))

-- The equation L = R follows from A = B, if L + B and R + A have the same terms.
lin : ∀ l L R A B → norm (B ⊕ L) [] ≡ norm (A ⊕ R) [] → ⟦ A ⟧ l ≡ ⟦ B ⟧ l → ⟦ L ⟧ l ≡ ⟦ R ⟧ l
lin l L R A B n e = cancel (⟦ B ⟧ l)
  (trans (sym (+0 _)) (trans (sym (norm-ok (B ⊕ L) [] l)) (trans (cong (λ m → sum m l) n)
    (trans (norm-ok (A ⊕ R) [] l) (trans (+0 _) (cong (_+ ⟦ R ⟧ l) e))))))

-- ------------------------------------------------------------ counting

bit : Nat → Nat → Nat
bit zero zero = 1
bit (suc s) (suc t) = bit s t
bit _ _ = 0

-- How many times t is in the list.
cnt : List Nat → Nat → Nat
cnt [] t = 0
cnt (s ∷ l) t = bit s t + cnt l t

-- t is one of the n secrets that the host gave so far: 1, else 0.
born : Nat → Nat → Nat
born zero t = 0
born (suc n) t = bit n t + born n t

-- How many times t is on a variable: a used variable holds nothing.
own : Bool → Val → Nat → Nat
own true w t = 0
own false w t = cnt (secs w) t
live : Ctx → Env → Nat → Nat
live (mk _ u ∷ G) (cons w r) t = own u w t + live G r t
live _ _ t = 0

bit-self : ∀ t → bit t t ≡ 1
bit-self zero = refl
bit-self (suc t) = bit-self t
bit-less : ∀ {s t} → s < t → bit s t ≡ 0
bit-less {zero} (s≤ _) = refl
bit-less {suc s} (s≤ p) = bit-less p

cnt-app : ∀ l m t → cnt (l ++ m) t ≡ cnt l t + cnt m t
cnt-app [] m t = refl
cnt-app (s ∷ l) m t = trans (cong (bit s t +_) (cnt-app l m t)) (sym (assoc (bit s t) _ _))

late-born : ∀ n {t} → n ≤ t → born n t ≡ 0
late-born zero p = refl
late-born (suc n) p = bit-less p ⊹ late-born n (≤-trans (≤-suc _) p)
early-born : ∀ n {t} → t < n → born n t ≡ 1
early-born (suc n) (s≤ p) = either (λ { refl → bit-self n ⊹ late-born n (≤-refl n) }) (λ q → more q ⊹ early-born n q) (first p)
  where
  more : ∀ {s t} → t < s → bit s t ≡ 0
  more {suc s} {zero} _ = refl
  more {suc s} {suc t} (s≤ q) = more q

Small : Nat → Set
Small n = (n ≡ 0) ⊎ (n ≡ 1)
born-small : ∀ n t → Small (born n t)
born-small n t = either (λ p → inr (early-born n p)) (λ p → inl (late-born n p)) (below t n)

Some : Nat → Set
Some n = Σ Nat (λ m → n ≡ suc m)
some-l : ∀ {a} b → Some a → Some (a + b)
some-l b (m , refl) = m + b , refl
some-r : ∀ a {b} → Some b → Some (a + b)
some-r a (m , refl) = a + m , +suc a m

cnt-in : ∀ {l t} → t ∈ l → Some (cnt l t)
cnt-in {t = t} here = some-l _ (0 , bit-self t)
cnt-in {s ∷ l} {t} (there m) = some-r (bit s t) (cnt-in m)

-- Two are too many.
clash : ∀ k a b → Some a → Some b → Small (k + a + b) → ⊥
clash k a b (x , refl) (y , refl) s =
  no (subst Small (lin (k ∷ x ∷ y ∷ 1 ∷ []) (v 0 ⊕ (v 3 ⊕ v 1) ⊕ (v 3 ⊕ v 2)) (v 3 ⊕ (v 3 ⊕ (v 0 ⊕ v 1 ⊕ v 2))) o o refl refl) s)
  where
  no : ∀ {n} → Small (suc (suc n)) → ⊥
  no (inl ())
  no (inr ())

-- -------------------------------------------------------------- values

-- As Vt in Secret.agda, but a function was accepted with each outer variable
-- counted as used (seal).
data Gv : Val → Ty → Set
data Ge : Env → Ctx → Set
data Gv where
  g-unit : Gv vunit TUnit
  g-str : Gv vstr TStr
  g-boo : ∀ {b} → Gv (vboo b) TBool
  g-num : ∀ {k} → Gv (vnum k) TNum
  g-sec : ∀ {t} → Gv (vsec t) TSec
  g-pair : ∀ {a b A B} → Gv a A → Gv b B → Gv (vpair a b) (TProd A B)
  g-inl : ∀ {a A B} → Gv a A → Gv (vinl a) (TSum A B)
  g-inr : ∀ {a A B} → Gv a B → Gv (vinr a) (TSum A B)
  g-clo : ∀ {r b G A B u} → Ge r G → Ht (mk A false ∷ seal G) b B (mk A u ∷ seal G) → Ends A u → Gv (vclo r b) (TArr A B)
data Ge where
  g-nil : Ge nil []
  g-cons : ∀ {w r T u G} → Gv w T → Ge r G → Ge (cons w r) (mk T u ∷ G)

none : ∀ {w T} → Gv w T → sec T ≡ false → ∀ t → cnt (secs w) t ≡ 0
none g-unit _ t = refl
none g-str _ t = refl
none g-boo _ t = refl
none g-num _ t = refl
none (g-clo _ _ _) _ t = refl
none (g-pair {a = a} {b} {A} {B} V W) e t = trans (cnt-app (secs a) (secs b) t) (none V (orL (sec A) (sec B) e) t ⊹ none W (orR (sec A) (sec B) e) t)
none (g-inl {A = A} {B} V) e t = none V (orL (sec A) (sec B) e) t
none (g-inr {A = A} {B} V) e t = none V (orR (sec A) (sec B) e) t

ge-ext : ∀ {G G' r} → Ext G G' → Ge r G → Ge r G'
ge-ext x-nil g-nil = g-nil
ge-ext (x-cons _ X) (g-cons V E) = g-cons V (ge-ext X E)
look-good : ∀ {r G} → Ge r G → ∀ i {T u w} → nth G i ≡ just (mk T u) → look r i ≡ just w → Gv w T
look-good (g-cons V E) zero refl refl = V
look-good (g-cons V E) (suc i) a b = look-good E i a b

live-seal : ∀ G r t → live (seal G) r t ≡ 0
live-seal [] nil t = refl
live-seal [] (cons _ _) t = refl
live-seal (mk _ _ ∷ G) nil t = refl
live-seal (mk _ _ ∷ G) (cons _ r) t = live-seal G r t
live-mark : ∀ G i r {T w} t → nth G i ≡ just (mk T false) → look r i ≡ just w →
  cnt (secs w) t + live (mark G i) r t ≡ live G r t
live-mark (mk _ _ ∷ G) zero (cons _ r) t refl refl = refl
live-mark (mk _ u ∷ G) (suc i) (cons x r) {w = w} t a b = trans (swap (cnt (secs w) t) (own u x t) (live (mark G i) r t)) (cong (own u x t +_) (live-mark G i r t a b))

own-ends : ∀ {A u w} t → Ends A u → Gv w A → own u w t ≡ 0
own-ends t (inl refl) V = refl
own-ends {u = true} t (inr N) V = refl
own-ends {u = false} t (inr N) V = none V N t

-- An arm holds what the join holds.
arm : ∀ {T w} u1 u2 → (u1 ≡ u2) ⊎ (sec T ≡ false) → Gv w T → ∀ t →
  (own u1 w t ≡ own (u1 ∨ u2) w t) × (own u2 w t ≡ own (u1 ∨ u2) w t)
arm true true _ V t = refl , refl
arm false false _ V t = refl , refl
arm true false (inr N) V t = refl , none V N t
arm false true (inr N) V t = none V N t , refl
joinL : ∀ {Ga Gb G r} → Join Ga Gb G → Ge r G → ∀ t → live Ga r t ≡ live G r t
joinL j-nil g-nil t = refl
joinL (j-cons {u1 = u1} {u2} D J) (g-cons V E) t = fst (arm u1 u2 D V t) ⊹ joinL J E t
joinR : ∀ {Ga Gb G r} → Join Ga Gb G → Ge r G → ∀ t → live Gb r t ≡ live G r t
joinR j-nil g-nil t = refl
joinR (j-cons {u1 = u1} {u2} D J) (g-cons V E) t = snd (arm u1 u2 D V t) ⊹ joinR J E t

-- ------------------------------------------------------- the main lemma

-- What was erased, what the result owns and what the variables still hold is
-- together what the variables held and what the host gave.
Balance : Nat → Nat → Ctx → Ctx → Env → List Nat → Val → Set
Balance n n' G G' r D w = ∀ t → cnt D t + cnt (secs w) t + live G' r t + born n t ≡ live G r t + born n' t

-- Two parts, one after the other: x is the value between them, and h is what
-- its binder holds at the end, which is nothing.
seq : ∀ d d1 d2 x w g g1 g2 h n n1 n2 → d1 + x + g1 + n ≡ g + n1 → d2 + w + (h + g2) + n1 ≡ (x + g1) + n2 → h ≡ 0 →
  d ≡ d1 + d2 → d + w + g2 + n ≡ g + n2
seq d d1 d2 x w g g1 g2 h n n1 n2 K M H C = lin (d ∷ d1 ∷ d2 ∷ x ∷ w ∷ g ∷ g1 ∷ g2 ∷ h ∷ n ∷ n1 ∷ n2 ∷ [])
  (v 0 ⊕ v 4 ⊕ v 7 ⊕ v 9) (v 5 ⊕ v 11)
  (v 1 ⊕ v 3 ⊕ v 6 ⊕ v 9 ⊕ (v 2 ⊕ v 4 ⊕ (v 8 ⊕ v 7) ⊕ v 10) ⊕ o ⊕ (v 0))
  (v 5 ⊕ v 10 ⊕ (v 3 ⊕ v 6 ⊕ v 11) ⊕ v 8 ⊕ (v 1 ⊕ v 2)) refl (K ⊹ M ⊹ sym H ⊹ C)

both : ∀ d d1 d2 x y w g g1 g2 n n1 n2 → d1 + x + g1 + n ≡ g + n1 → d2 + y + g2 + n1 ≡ g1 + n2 →
  d ≡ d1 + d2 → w ≡ x + y → d + w + g2 + n ≡ g + n2
both d d1 d2 x y w g g1 g2 n n1 n2 K M C W = lin (d ∷ d1 ∷ d2 ∷ x ∷ y ∷ w ∷ g ∷ g1 ∷ g2 ∷ n ∷ n1 ∷ n2 ∷ [])
  (v 0 ⊕ v 5 ⊕ v 8 ⊕ v 9) (v 6 ⊕ v 11)
  (v 1 ⊕ v 3 ⊕ v 7 ⊕ v 9 ⊕ (v 2 ⊕ v 4 ⊕ v 8 ⊕ v 10) ⊕ v 0 ⊕ v 5)
  (v 6 ⊕ v 10 ⊕ (v 7 ⊕ v 11) ⊕ (v 1 ⊕ v 2) ⊕ (v 3 ⊕ v 4)) refl (K ⊹ M ⊹ C ⊹ W)

-- Another value with the same secrets, or another list with the same.
same-as : ∀ d x d' x' g n k → d + x + g + n ≡ k → d' + x' ≡ d + x → d' + x' + g + n ≡ k
same-as d x d' x' g n k K e = trans (cong (λ s → s + g + n) e) K

-- A pair that is taken apart gives two variables.
halves : ∀ d2 w hb ha g2 n1 x1 x2 x g1 n2 → d2 + w + (hb + (ha + g2)) + n1 ≡ (x2 + (x1 + g1)) + n2 →
  x ≡ x1 + x2 → d2 + w + ((hb + ha) + g2) + n1 ≡ (x + g1) + n2
halves d2 w hb ha g2 n1 x1 x2 x g1 n2 M X = lin (d2 ∷ w ∷ hb ∷ ha ∷ g2 ∷ n1 ∷ x1 ∷ x2 ∷ x ∷ g1 ∷ n2 ∷ [])
  (v 0 ⊕ v 1 ⊕ (v 2 ⊕ v 3 ⊕ v 4) ⊕ v 5) (v 8 ⊕ v 9 ⊕ v 10)
  (v 0 ⊕ v 1 ⊕ (v 2 ⊕ (v 3 ⊕ v 4)) ⊕ v 5 ⊕ (v 6 ⊕ v 7)) (v 7 ⊕ (v 6 ⊕ v 9) ⊕ v 10 ⊕ v 8) refl (M ⊹ sym X)

-- A call: the function, its argument and its body.
call : ∀ d d1 d2 d3 y w g g1 g2 h z n n1 n2 n3 → d1 + 0 + g1 + n ≡ g + n1 → d2 + y + g2 + n1 ≡ g1 + n2 →
  d3 + w + (h + z) + n2 ≡ (y + z) + n3 → h ≡ 0 → d ≡ d1 + (d2 + d3) → d + w + g2 + n ≡ g + n3
call d d1 d2 d3 y w g g1 g2 h z n n1 n2 n3 K M L H C =
  lin (d ∷ d1 ∷ d2 ∷ d3 ∷ y ∷ w ∷ g ∷ g1 ∷ g2 ∷ h ∷ z ∷ n ∷ n1 ∷ n2 ∷ n3 ∷ [])
  (v 0 ⊕ v 5 ⊕ v 8 ⊕ v 11) (v 6 ⊕ v 14)
  (v 1 ⊕ o ⊕ v 7 ⊕ v 11 ⊕ (v 2 ⊕ v 4 ⊕ v 8 ⊕ v 12) ⊕ (v 3 ⊕ v 5 ⊕ (v 9 ⊕ v 10) ⊕ v 13) ⊕ o ⊕ v 0)
  (v 6 ⊕ v 12 ⊕ (v 7 ⊕ v 13) ⊕ (v 4 ⊕ v 10 ⊕ v 14) ⊕ v 9 ⊕ (v 1 ⊕ (v 2 ⊕ v 3))) refl (K ⊹ M ⊹ L ⊹ sym H ⊹ C)

balanced : ∀ {r n e w n' D G T G'} → Ev r n e w n' D → Ge r G → Ht G e T G' → Gv w T × Balance n n' G G' r D w
balanced e-unit E t-unit = g-unit , λ t → refl
balanced e-str E t-str = g-str , λ t → refl
balanced e-boo E t-boo = g-boo , λ t → refl
balanced e-num E t-num = g-num , λ t → refl
balanced {r = r} {n} {G = G} (e-var {i = i} l) E (t-once h) = look-good E i h l , λ t → cong (_+ born n t) (live-mark G i r t h l)
balanced {r = r} {n} {G = G} (e-var {i = i} l) E (t-many h N) =
  look-good E i h l , λ t → cong (λ s → s + live G r t + born n t) (none (look-good E i h l) N t)
balanced {r = r} {n} {G = G} e-host E t-host = g-sec , λ t →
  lin (bit n t ∷ live G r t ∷ born n t ∷ []) (v 0 ⊕ o ⊕ v 1 ⊕ v 2) (v 1 ⊕ (v 0 ⊕ v 2)) o o refl refl
balanced (e-lend _) E (t-lend _) = g-num , λ t → refl
balanced (e-eq _ _) E (t-eq _ _) = g-boo , λ t → refl
balanced {n = n} (e-erase {n1 = n1} {t = s} {D} R) E (t-erase h) with balanced R E h
... | V , K = g-unit , λ t → same-as (cnt D t) _ (bit s t + cnt D t) 0 _ (born n t) _ (K t)
  (lin (bit s t ∷ cnt D t ∷ []) (v 0 ⊕ v 1 ⊕ o) (v 1 ⊕ (v 0 ⊕ o)) o o refl refl)
balanced {n = n} (e-drop {v = x} {D} R) E (t-drop h) with balanced R E h
... | V , K = g-unit , λ t → same-as (cnt D t) _ (cnt (secs x ++ D) t) 0 _ (born n t) _ (K t)
  (trans (+0 _) (trans (cnt-app (secs x) D t) (comm (cnt (secs x) t) _)))
balanced {r = r} {G = G} (e-let {v = x} {D1 = D1} {D2} R S) E (t-let {G2 = G2} {u = u} h N h') with balanced R E h
... | V , K with balanced S (g-cons V (ge-ext (ht-ext h) E)) h'
...   | W , M = W , λ t → seq _ (cnt D1 t) (cnt D2 t) _ _ (live G r t) _ (live G2 r t) (own u x t) _ _ _ (K t) (M t) (own-ends {u = u} t (inr N) V) (cnt-app D1 D2 t)
balanced {r = r} {G = G} (e-letb {D1 = D1} {D2} R S) E (t-letb {G2 = G2} h h') with balanced R E h
... | V , K with balanced S (g-cons V (ge-ext (ht-ext h) E)) h'
...   | W , M = W , λ t → seq _ (cnt D1 t) (cnt D2 t) _ _ (live G r t) _ (live G2 r t) 0 _ _ _ (K t) (M t) refl (cnt-app D1 D2 t)
balanced e-lam E (t-lam h N) = g-clo E h N , λ t → refl
balanced {r = r} {G = G} (e-app {r' = r'} {v = y} {D1 = D1} {D2} {D3} R S B) E (t-app {G2 = G2} h h') with balanced R E h
... | g-clo {G = G0} {u = u} E0 hb N , K with balanced S (ge-ext (ht-ext h) E) h'
...   | V , M with balanced B (g-cons V (ge-ext (ext-seal G0) E0)) hb
...     | W , L = W , λ t → call _ (cnt D1 t) (cnt D2 t) (cnt D3 t) _ _ (live G r t) _ (live G2 r t) (own u y t) (live (seal G0) r' t) _ _ _ _
  (K t) (M t) (L t) (own-ends t N V) (trans (cnt-app D1 (D2 ++ D3) t) (cong (cnt D1 t +_) (cnt-app D2 D3 t)))
balanced {r = r} {G = G} (e-pair {v = x} {y} {D1} {D2} R S) E (t-pair {G1 = G1} h h') with balanced R E h
... | V , K with balanced S (ge-ext (ht-ext h) E) h'
...   | W , M = g-pair V W , λ t →
  both _ (cnt D1 t) (cnt D2 t) _ _ _ (live G r t) (live G1 r t) _ _ _ _ (K t) (M t) (cnt-app D1 D2 t) (cnt-app (secs x) (secs y) t)
balanced {r = r} {n} {G = G} (e-split {n1 = n1} {n2} {v1 = x1} {x2} {w} {D1} {D2} R S) E
  (t-split {G1 = G1} {G2} {ua = ua} {ub} h h' Na Nb) with balanced R E h
... | g-pair Va Vb , K with balanced S (g-cons Vb (g-cons Va (ge-ext (ht-ext h) E))) h'
...   | W , M = W , λ t → seq _ (cnt D1 t) (cnt D2 t) (cnt (secs x1 ++ secs x2) t) _ (live G r t) (live G1 r t) (live G2 r t)
  (own ub x2 t + own ua x1 t) _ _ _ (K t)
  (halves (cnt D2 t) (cnt (secs w) t) (own ub x2 t) (own ua x1 t) (live G2 r t) (born n1 t) (cnt (secs x1) t) (cnt (secs x2) t) _
    (live G1 r t) (born n2 t) (M t) (cnt-app (secs x1) (secs x2) t))
  (own-ends t Nb Vb ⊹ own-ends t Na Va) (cnt-app D1 D2 t)
balanced {r = r} {n} (e-fst {v = x} {y} {D} R) E (t-fst h N) with balanced R E h
... | g-pair V W , K = V , λ t → same-as (cnt D t) _ (cnt D t) _ _ (born n t) _ (K t)
  (cong (cnt D t +_) (sym (trans (cnt-app (secs x) (secs y) t) (trans (cong (cnt (secs x) t +_) (none W N t)) (+0 _)))))
balanced {r = r} {n} (e-snd {v = x} {y} {D} R) E (t-snd h N) with balanced R E h
... | g-pair V W , K = W , λ t → same-as (cnt D t) _ (cnt D t) _ _ (born n t) _ (K t)
  (cong (cnt D t +_) (sym (trans (cnt-app (secs x) (secs y) t) (cong (_+ cnt (secs y) t) (none V N t)))))
balanced (e-inl R) E (t-inl h) with balanced R E h
... | V , K = g-inl V , K
balanced (e-inr R) E (t-inr h) with balanced R E h
... | V , K = g-inr V , K
balanced {r = r} {n} {G = G} (e-caseL {v = x} {D1 = D1} {D2} R S) E (t-case {Ga = Gx} {ua = u} h h' Na _ _ J) with balanced R E h
... | g-inl V , K with balanced S (g-cons V (ge-ext (ht-ext h) E)) h'
...   | W , M = W , λ t → trans (cong (λ q → cnt (D1 ++ D2) t + _ + q + born n t) (sym (joinL J E2 t)))
  (seq _ (cnt D1 t) (cnt D2 t) _ _ (live G r t) _ (live Gx r t) (own u x t) _ _ _ (K t) (M t) (own-ends t Na V) (cnt-app D1 D2 t))
  where E2 = ge-ext (ext-joinL J) (ge-ext (ext-tail (ht-ext h')) (ge-ext (ht-ext h) E))
balanced {r = r} {n} {G = G} (e-caseR {v = x} {D1 = D1} {D2} R S) E (t-case {Gb = Gx} {ub = u} h _ _ h' Na J) with balanced R E h
... | g-inr V , K with balanced S (g-cons V (ge-ext (ht-ext h) E)) h'
...   | W , M = W , λ t → trans (cong (λ q → cnt (D1 ++ D2) t + _ + q + born n t) (sym (joinR J E2 t)))
  (seq _ (cnt D1 t) (cnt D2 t) _ _ (live G r t) _ (live Gx r t) (own u x t) _ _ _ (K t) (M t) (own-ends t Na V) (cnt-app D1 D2 t))
  where E2 = ge-ext (ext-joinR J) (ge-ext (ext-tail (ht-ext h')) (ge-ext (ht-ext h) E))
balanced {r = r} {n} {G = G} (e-ifT {D1 = D1} {D2} R S) E (t-if {Ga = Gx} h h' _ J) with balanced R E h
... | V , K with balanced S (ge-ext (ht-ext h) E) h'
...   | W , M = W , λ t → trans (cong (λ q → cnt (D1 ++ D2) t + _ + q + born n t) (sym (joinL J E2 t)))
  (seq _ (cnt D1 t) (cnt D2 t) _ _ (live G r t) _ (live Gx r t) 0 _ _ _ (K t) (M t) refl (cnt-app D1 D2 t))
  where E2 = ge-ext (ext-joinL J) (ge-ext (ht-ext h') (ge-ext (ht-ext h) E))
balanced {r = r} {n} {G = G} (e-ifF {D1 = D1} {D2} R S) E (t-if {Gb = Gx} h _ h' J) with balanced R E h
... | V , K with balanced S (ge-ext (ht-ext h) E) h'
...   | W , M = W , λ t → trans (cong (λ q → cnt (D1 ++ D2) t + _ + q + born n t) (sym (joinR J E2 t)))
  (seq _ (cnt D1 t) (cnt D2 t) _ _ (live G r t) _ (live Gx r t) 0 _ _ _ (K t) (M t) refl (cnt-app D1 D2 t))
  where E2 = ge-ext (ext-joinR J) (ge-ext (ht-ext h') (ge-ext (ht-ext h) E))
balanced (e-len R) E (t-len h) with balanced R E h
... | V , K = g-num , K
balanced {n = n} (e-copy {v = x} {D} R) E (t-copy h N) with balanced R E h
... | V , K = g-pair V V , λ t → same-as (cnt D t) _ (cnt D t) _ _ (born n t) _ (K t)
  (cong (cnt D t +_) (trans (cnt-app (secs x) (secs x) t) (cong (_+ cnt (secs x) t) (none V N t))))

-- -------------------------------------------------------- exactly once

-- A finished run of an accepted program: each secret that the host gave was
-- erased exactly once and is not in the result, or it was not erased and is
-- in the result exactly once. Nothing else was erased.
exactly-once : ∀ {e T w n D} → Ht [] e T [] → Ev nil 0 e w n D → ∀ t → cnt D t + cnt (secs w) t ≡ born n t
exactly-once h R t = trans (sym (trans (+0 _) (+0 _))) (snd (balanced R g-nil h) t)

-- `main` cannot give a secret. So a finished run erased each one once.
erased-exactly-once : ∀ {e T w n D} → Ht [] e T [] → sec T ≡ false → Ev nil 0 e w n D → ∀ t → t < n → cnt D t ≡ 1
erased-exactly-once {n = n} {D} h N R t p =
  trans (sym (trans (cong (cnt D t +_) (none (fst (balanced R g-nil h)) N t)) (+0 _))) (trans (exactly-once h R t) (early-born n p))

-- The same for a function that the host calls with a secret of its own.
argument-exactly-once : ∀ {b B s w n n' D} → s < n → Ht (mk TSec false ∷ []) b B (mk TSec true ∷ []) → sec B ≡ false →
  Ev (cons (vsec s) nil) n b w n' D → cnt D s ≡ 1
argument-exactly-once {s = s} {w} {n} {n'} {D} p h N R with balanced R (g-cons g-sec g-nil) h
... | V , K = lin (cnt D s ∷ cnt (secs w) s ∷ born n s ∷ bit s s ∷ born n' s ∷ 1 ∷ []) (v 0) (v 5)
  (v 0 ⊕ v 1 ⊕ o ⊕ v 2 ⊕ o ⊕ v 5 ⊕ v 3 ⊕ v 4) (v 3 ⊕ o ⊕ o ⊕ v 4 ⊕ v 1 ⊕ v 2 ⊕ v 5 ⊕ v 5) refl
  (K s ⊹ sym (none V N s) ⊹ sym (early-born n p) ⊹ bit-self s ⊹ early-born n' (≤-trans p (grows R)))

-- -------------------------------------------------------- no use after

-- A careful run. X lists what is erased when the run starts. To erase a
-- secret, and to lend or compare it, it must not be erased yet.
data Ready (X : List Nat) : List Nat → Set where
  ready-nil : Ready X []
  ready-cons : ∀ {t l} → (t ∈ (l ++ X) → ⊥) → Ready X l → Ready X (t ∷ l)

data Careful : List Nat → Env → Nat → Tm → Val → Nat → List Nat → Set where
  c-unit : ∀ {X r n} → Careful X r n Unit vunit n []
  c-str : ∀ {X r n} → Careful X r n Str vstr n []
  c-boo : ∀ {X r n b} → Careful X r n (Boo b) (vboo b) n []
  c-num : ∀ {X r n k} → Careful X r n (Num k) (vnum k) n []
  c-var : ∀ {X r n i v} → look r i ≡ just v → Careful X r n (Var i) v n []
  c-host : ∀ {X r n} → Careful X r n Host (vsec n) (suc n) []
  c-lend : ∀ {X r n i t k} → look r i ≡ just (vsec t) → (t ∈ X → ⊥) → Careful X r n (Lend i) (vnum k) n []
  c-eq : ∀ {X r n i j s t b} → look r i ≡ just (vsec s) → look r j ≡ just (vsec t) → (s ∈ X → ⊥) → (t ∈ X → ⊥) → Careful X r n (Eq i j) (vboo b) n []
  c-erase : ∀ {X r n n1 e t D} → Careful X r n e (vsec t) n1 D → (t ∈ (D ++ X) → ⊥) → Careful X r n (Erase e) vunit n1 (t ∷ D)
  c-drop : ∀ {X r n n1 e v D} → Careful X r n e v n1 D → Ready (D ++ X) (secs v) → Careful X r n (Drop e) vunit n1 (secs v ++ D)
  c-let : ∀ {X r n n1 n2 a b v w D1 D2} →
    Careful X r n a v n1 D1 → Careful (D1 ++ X) (cons v r) n1 b w n2 D2 → Careful X r n (Let a b) w n2 (D1 ++ D2)
  c-letb : ∀ {X r n n1 n2 a b v w D1 D2} →
    Careful X r n a v n1 D1 → Careful (D1 ++ X) (cons v r) n1 b w n2 D2 → Careful X r n (LetB a b) w n2 (D1 ++ D2)
  c-lam : ∀ {X r n b} → Careful X r n (Lam b) (vclo r b) n []
  c-app : ∀ {X r r' n n1 n2 n3 f a b v w D1 D2 D3} →
    Careful X r n f (vclo r' b) n1 D1 → Careful (D1 ++ X) r n1 a v n2 D2 → Careful (D2 ++ D1 ++ X) (cons v r') n2 b w n3 D3 →
    Careful X r n (App f a) w n3 (D1 ++ D2 ++ D3)
  c-pair : ∀ {X r n n1 n2 a b v w D1 D2} →
    Careful X r n a v n1 D1 → Careful (D1 ++ X) r n1 b w n2 D2 → Careful X r n (Pair a b) (vpair v w) n2 (D1 ++ D2)
  c-split : ∀ {X r n n1 n2 a b v1 v2 w D1 D2} →
    Careful X r n a (vpair v1 v2) n1 D1 → Careful (D1 ++ X) (cons v2 (cons v1 r)) n1 b w n2 D2 → Careful X r n (Split a b) w n2 (D1 ++ D2)
  c-fst : ∀ {X r n n1 e v w D} → Careful X r n e (vpair v w) n1 D → Careful X r n (Fst e) v n1 D
  c-snd : ∀ {X r n n1 e v w D} → Careful X r n e (vpair v w) n1 D → Careful X r n (Snd e) w n1 D
  c-inl : ∀ {X r n n1 e v D} → Careful X r n e v n1 D → Careful X r n (Inl e) (vinl v) n1 D
  c-inr : ∀ {X r n n1 e v D} → Careful X r n e v n1 D → Careful X r n (Inr e) (vinr v) n1 D
  c-caseL : ∀ {X r n n1 n2 e a b v w D1 D2} →
    Careful X r n e (vinl v) n1 D1 → Careful (D1 ++ X) (cons v r) n1 a w n2 D2 → Careful X r n (Case e a b) w n2 (D1 ++ D2)
  c-caseR : ∀ {X r n n1 n2 e a b v w D1 D2} →
    Careful X r n e (vinr v) n1 D1 → Careful (D1 ++ X) (cons v r) n1 b w n2 D2 → Careful X r n (Case e a b) w n2 (D1 ++ D2)
  c-ifT : ∀ {X r n n1 n2 c a b w D1 D2} →
    Careful X r n c (vboo true) n1 D1 → Careful (D1 ++ X) r n1 a w n2 D2 → Careful X r n (If c a b) w n2 (D1 ++ D2)
  c-ifF : ∀ {X r n n1 n2 c a b w D1 D2} →
    Careful X r n c (vboo false) n1 D1 → Careful (D1 ++ X) r n1 b w n2 D2 → Careful X r n (If c a b) w n2 (D1 ++ D2)
  c-len : ∀ {X r n n1 e D k} → Careful X r n e vstr n1 D → Careful X r n (Len e) (vnum k) n1 D
  c-copy : ∀ {X r n n1 e v D} → Careful X r n e v n1 D → Careful X r n (Copy e) (vpair v v) n1 D

-- A careful run is a run.
careful-is-run : ∀ {X r n e w n' D} → Careful X r n e w n' D → Ev r n e w n' D
careful-is-run c-unit = e-unit
careful-is-run c-str = e-str
careful-is-run c-boo = e-boo
careful-is-run c-num = e-num
careful-is-run (c-var l) = e-var l
careful-is-run c-host = e-host
careful-is-run (c-lend l _) = e-lend l
careful-is-run (c-eq l m _ _) = e-eq l m
careful-is-run (c-erase R _) = e-erase (careful-is-run R)
careful-is-run (c-drop R _) = e-drop (careful-is-run R)
careful-is-run (c-let R S) = e-let (careful-is-run R) (careful-is-run S)
careful-is-run (c-letb R S) = e-letb (careful-is-run R) (careful-is-run S)
careful-is-run c-lam = e-lam
careful-is-run (c-app R S B) = e-app (careful-is-run R) (careful-is-run S) (careful-is-run B)
careful-is-run (c-pair R S) = e-pair (careful-is-run R) (careful-is-run S)
careful-is-run (c-split R S) = e-split (careful-is-run R) (careful-is-run S)
careful-is-run (c-fst R) = e-fst (careful-is-run R)
careful-is-run (c-snd R) = e-snd (careful-is-run R)
careful-is-run (c-inl R) = e-inl (careful-is-run R)
careful-is-run (c-inr R) = e-inr (careful-is-run R)
careful-is-run (c-caseL R S) = e-caseL (careful-is-run R) (careful-is-run S)
careful-is-run (c-caseR R S) = e-caseR (careful-is-run R) (careful-is-run S)
careful-is-run (c-ifT R S) = e-ifT (careful-is-run R) (careful-is-run S)
careful-is-run (c-ifF R S) = e-ifF (careful-is-run R) (careful-is-run S)
careful-is-run (c-len R) = e-len (careful-is-run R)
careful-is-run (c-copy R) = e-copy (careful-is-run R)

ready-all : ∀ X l → (∀ t → Σ Nat (λ k → Small (k + cnt l t + cnt X t))) → Ready X l
ready-all X [] f = ready-nil
ready-all X (s ∷ l) f = ready-cons (λ m → twice (f s) (cnt-in m)) (ready-all X l (λ t → less t (f t)))
  where
  twice : Σ Nat (λ k → Small (k + cnt (s ∷ l) s + cnt X s)) → Some (cnt (l ++ X) s) → ⊥
  twice (k , q) c = clash k _ _ (0 , bit-self s) c (subst Small
    (lin (k ∷ bit s s ∷ cnt l s ∷ cnt X s ∷ cnt (l ++ X) s ∷ []) (v 0 ⊕ (v 1 ⊕ v 2) ⊕ v 3) (v 0 ⊕ v 1 ⊕ v 4) (v 2 ⊕ v 3) (v 4) refl (sym (cnt-app l X s))) q)
  less : ∀ t → Σ Nat (λ k → Small (k + cnt (s ∷ l) t + cnt X t)) → Σ Nat (λ k → Small (k + cnt l t + cnt X t))
  less t (k , q) = k + bit s t , subst Small
    (lin (k ∷ bit s t ∷ cnt l t ∷ cnt X t ∷ []) (v 0 ⊕ (v 1 ⊕ v 2) ⊕ v 3) (v 0 ⊕ v 1 ⊕ v 2 ⊕ v 3) o o refl refl) q

-- What is erased already is not on a variable, and the host gave it.
Apart : List Nat → Nat → Ctx → Env → Set
Apart X n G r = ∀ t → Σ Nat (λ k → k + cnt X t + live G r t ≡ born n t)

not-erased : ∀ X n G r i {T s} → Apart X n G r → nth G i ≡ just (mk T false) → look r i ≡ just (vsec s) → s ∈ X → ⊥
not-erased X n G r i {s = s} P h l m with P s
... | k , e = clash k (cnt X s) (live G r s) (cnt-in m) (subst Some (live-mark G i r s h l) (some-l (live (mark G i) r s) (some-l 0 (0 , bit-self s)))) (subst Small (sym e) (born-small n s))

-- After a part, with its value x still there.
step : ∀ k x xx d y g g1 n n1 → k + x + g ≡ n → d + y + g1 + n ≡ g + n1 → xx ≡ d + x → k + xx + (y + g1) ≡ n1
step k x xx d y g g1 n n1 P K C = lin (k ∷ x ∷ xx ∷ d ∷ y ∷ g ∷ g1 ∷ n ∷ n1 ∷ []) (v 0 ⊕ v 2 ⊕ (v 4 ⊕ v 6)) (v 8)
  (v 0 ⊕ v 1 ⊕ v 5 ⊕ (v 3 ⊕ v 4 ⊕ v 6 ⊕ v 7) ⊕ v 2) (v 7 ⊕ (v 5 ⊕ v 8) ⊕ (v 3 ⊕ v 1)) refl (P ⊹ K ⊹ C)

-- The value goes on a variable, or it stays aside.
on : ∀ X {r e T n n1 G G1 D x} → Ev r n e x n1 D → Ht G e T G1 → Apart X n G r → Balance n n1 G G1 r D x → ∀ t →
  Σ Nat (λ k → k + cnt (D ++ X) t + (cnt (secs x) t + live G1 r t) ≡ born n1 t)
on X {r} {G = G} {G1} {D} {x} _ _ P K t with P t
... | k , e = k , step k (cnt X t) _ (cnt D t) (cnt (secs x) t) (live G r t) (live G1 r t) _ _ e (K t) (cnt-app D X t)
aside : ∀ X {r e T n n1 G G1 D x} → Ev r n e x n1 D → Ht G e T G1 → Apart X n G r → Balance n n1 G G1 r D x → Apart (D ++ X) n1 G1 r
aside X {r} {G1 = G1} {D} {x} R h P K t with on X R h P K t
... | k , e = k + cnt (secs x) t ,
  trans (lin (k ∷ cnt (D ++ X) t ∷ cnt (secs x) t ∷ live G1 r t ∷ []) (v 0 ⊕ v 2 ⊕ v 1 ⊕ v 3) (v 0 ⊕ v 1 ⊕ (v 2 ⊕ v 3)) o o refl refl) e

run-is-careful : ∀ {r n e w n' D G T G' X} → Ev r n e w n' D → Ge r G → Ht G e T G' → Apart X n G r → Careful X r n e w n' D
run-is-careful e-unit E t-unit P = c-unit
run-is-careful e-str E t-str P = c-str
run-is-careful e-boo E t-boo P = c-boo
run-is-careful e-num E t-num P = c-num
run-is-careful (e-var l) E _ P = c-var l
run-is-careful e-host E t-host P = c-host
run-is-careful {r = r} {n} {G = G} {X = X} (e-lend {i = i} l) E (t-lend h) P = c-lend l (not-erased X n G r i P h l)
run-is-careful {r = r} {n} {G = G} {X = X} (e-eq {i = i} {j} l m) E (t-eq h h') P = c-eq l m (not-erased X n G r i P h l) (not-erased X n G r j P h' m)
run-is-careful {r = r} {X = X} (e-erase {n1 = n1} {t = s} {D} R) E (t-erase {G1 = G1} h) P with balanced R E h
... | V , K with on X R h P K s
...   | k , e = c-erase (run-is-careful R E h P) (λ m → clash (k + live G1 r s) (cnt (D ++ X) s) (bit s s + 0) (cnt-in m) (some-l 0 (0 , bit-self s))
  (subst Small (trans (sym e) (lin (k ∷ cnt (D ++ X) s ∷ bit s s ∷ live G1 r s ∷ []) (v 0 ⊕ v 1 ⊕ (v 2 ⊕ o ⊕ v 3)) (v 0 ⊕ v 3 ⊕ v 1 ⊕ (v 2 ⊕ o)) o o refl refl)) (born-small n1 s)))
run-is-careful {r = r} {X = X} (e-drop {n1 = n1} {v = x} {D} R) E (t-drop {G1 = G1} h) P with balanced R E h
... | V , K = c-drop (run-is-careful R E h P) (ready-all (D ++ X) (secs x) f)
  where
  f : ∀ t → Σ Nat (λ k → Small (k + cnt (secs x) t + cnt (D ++ X) t))
  f t with on X R h P K t
  ... | k , e = k + live G1 r t , subst Small (trans (sym e)
    (lin (k ∷ cnt (D ++ X) t ∷ cnt (secs x) t ∷ live G1 r t ∷ []) (v 0 ⊕ v 1 ⊕ (v 2 ⊕ v 3)) (v 0 ⊕ v 3 ⊕ v 2 ⊕ v 1) o o refl refl)) (born-small n1 t)
run-is-careful {X = X} (e-let {v = x} R S) E (t-let h _ h') P with balanced R E h
... | V , K = c-let (run-is-careful R E h P) (run-is-careful S (g-cons V (ge-ext (ht-ext h) E)) h' (on X R h P K))
run-is-careful {X = X} (e-letb {v = x} R S) E (t-letb h h') P with balanced R E h
... | V , K = c-letb (run-is-careful R E h P) (run-is-careful S (g-cons V (ge-ext (ht-ext h) E)) h' (on X R h P K))
run-is-careful e-lam E _ P = c-lam
run-is-careful {r = r} {X = X} (e-app {r' = r'} {n2 = n2} {b = b} {v = y} {D1 = D1} {D2} R S B) E (t-app {G2 = G2} h h') P with balanced R E h
... | g-clo {G = G0} {A} E0 hb N , K with balanced S (ge-ext (ht-ext h) E) h' | aside X R h P K
...   | V , M | Q = c-app (run-is-careful R E h P) (run-is-careful S (ge-ext (ht-ext h) E) h' Q)
  (run-is-careful B (g-cons V (ge-ext (ext-seal G0) E0)) hb f)
  where
  f : Apart (D2 ++ D1 ++ X) n2 (mk A false ∷ seal G0) (cons y r')
  f t with on (D1 ++ X) S h' Q M t
  ... | k , e = k + live G2 r t , trans
    (lin (k ∷ live G2 r t ∷ cnt (D2 ++ D1 ++ X) t ∷ cnt (secs y) t ∷ live (seal G0) r' t ∷ []) (v 0 ⊕ v 1 ⊕ v 2 ⊕ (v 3 ⊕ v 4)) (v 0 ⊕ v 2 ⊕ (v 3 ⊕ v 1))
      (v 4) o refl (live-seal G0 r' t)) e
run-is-careful {X = X} (e-pair {v = x} R S) E (t-pair h h') P with balanced R E h
... | V , K = c-pair (run-is-careful R E h P) (run-is-careful S (ge-ext (ht-ext h) E) h' (aside X R h P K))
run-is-careful {r = r} {X = X} (e-split {n1 = n1} {v1 = x1} {x2} {D1 = D1} R S) E (t-split {G1 = G1} {A = A} {B} h h' _ _) P with balanced R E h
... | g-pair Va Vb , K = c-split (run-is-careful R E h P) (run-is-careful S (g-cons Vb (g-cons Va (ge-ext (ht-ext h) E))) h' f)
  where
  f : Apart (D1 ++ X) n1 (mk B false ∷ mk A false ∷ G1) (cons x2 (cons x1 r))
  f t with on X R h P K t
  ... | k , e = k , trans
    (lin (k ∷ cnt (D1 ++ X) t ∷ cnt (secs x1) t ∷ cnt (secs x2) t ∷ cnt (secs x1 ++ secs x2) t ∷ live G1 r t ∷ [])
      (v 0 ⊕ v 1 ⊕ (v 3 ⊕ (v 2 ⊕ v 5))) (v 0 ⊕ v 1 ⊕ (v 4 ⊕ v 5)) (v 2 ⊕ v 3) (v 4) refl (sym (cnt-app (secs x1) (secs x2) t))) e
run-is-careful (e-fst R) E (t-fst h _) P = c-fst (run-is-careful R E h P)
run-is-careful (e-snd R) E (t-snd h _) P = c-snd (run-is-careful R E h P)
run-is-careful (e-inl R) E (t-inl h) P = c-inl (run-is-careful R E h P)
run-is-careful (e-inr R) E (t-inr h) P = c-inr (run-is-careful R E h P)
run-is-careful {X = X} (e-caseL {v = x} R S) E (t-case h h' _ _ _ _) P with balanced R E h
... | g-inl V , K = c-caseL (run-is-careful R E h P) (run-is-careful S (g-cons V (ge-ext (ht-ext h) E)) h' (on X R h P K))
run-is-careful {X = X} (e-caseR {v = x} R S) E (t-case h _ _ h' _ _) P with balanced R E h
... | g-inr V , K = c-caseR (run-is-careful R E h P) (run-is-careful S (g-cons V (ge-ext (ht-ext h) E)) h' (on X R h P K))
run-is-careful {X = X} (e-ifT R S) E (t-if h h' _ _) P with balanced R E h
... | V , K = c-ifT (run-is-careful R E h P) (run-is-careful S (ge-ext (ht-ext h) E) h' (aside X R h P K))
run-is-careful {X = X} (e-ifF R S) E (t-if h _ h' _) P with balanced R E h
... | V , K = c-ifF (run-is-careful R E h P) (run-is-careful S (ge-ext (ht-ext h) E) h' (aside X R h P K))
run-is-careful (e-len R) E (t-len h) P = c-len (run-is-careful R E h P)
run-is-careful (e-copy R) E (t-copy h _) P = c-copy (run-is-careful R E h P)

-- A finished run of an accepted program is a careful run: each secret that
-- it erases, lends or compares was not erased before.
never-after : ∀ {e T w n D} → Ht [] e T [] → Ev nil 0 e w n D → Careful [] nil 0 e w n D
never-after h R = run-is-careful R g-nil h (λ t → 0 , refl)

-- ------------------------------------------------------------ controls

-- The runs do allow the mistakes. Only the rules, and a careful run, do not.
-- Both programs are refused: twice-refused and late-lend-refused in Secret.agda.

-- let! k = key() in (erase(k), erase(k))
twice : Tm
twice = LetB Host (Pair (Erase (Var 0)) (Erase (Var 0)))
twice-runs : Ev nil 0 twice (vpair vunit vunit) 1 (0 ∷ 0 ∷ [])
twice-runs = e-letb e-host (e-pair (e-erase (e-var refl)) (e-erase (e-var refl)))
twice-not-careful : ∀ {w n D} → Careful [] nil 0 twice w n D → ⊥
twice-not-careful (c-letb c-host (c-pair (c-erase (c-var refl) _) (c-erase (c-var refl) f))) = f here

-- let! k = key() in let u = erase(k) in sign(&k)
late : Tm
late = LetB Host (Let (Erase (Var 0)) (Lend 1))
late-runs : ∀ k → Ev nil 0 late (vnum k) 1 (0 ∷ [])
late-runs k = e-letb e-host (e-let (e-erase (e-var refl)) (e-lend refl))
late-not-careful : ∀ {w n D} → Careful [] nil 0 late w n D → ⊥
late-not-careful (c-letb c-host (c-let (c-erase (c-var refl) _) (c-lend refl f))) = f here
