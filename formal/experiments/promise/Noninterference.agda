-- SPDX-License-Identifier: MPL-2.0
-- Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
{-# OPTIONS --safe --without-K #-}

-- Only the answers of the host and of Secret.eq can tell two secrets apart.
-- The language and its rules are those of Secret.agda. The runs here also
-- have the bytes. The Rocq twin is formal/Noninterference.v: the same names
-- and statements. SECRET.md lists what is outside the scope.
module Noninterference where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Promise using (⊥; absurd; _⊎_; inl; inr; either; _×_; _,_; cong; _++_; nth)
open import Secret using
  ( ⊤; tt; Tm; Unit; Str; Boo; Num; Var; Host; Lend; Eq; Erase; Drop; Let; LetB; App; Pair; Split
  ; Lam; Fst; Snd; Inl; Inr; Len; Copy; Case; If
  ; Ty; TUnit; TBool; TNum; TStr; TSec; TArr; TProd; TSum
  ; Ctx; mk; seal; Ht; Ext; x-nil; x-cons; ht-ext; ext-seal
  ; t-unit; t-str; t-boo; t-num; t-once; t-many; t-host; t-lend; t-eq; t-erase; t-drop; t-let; t-letb
  ; t-lam; t-app; t-pair; t-split; t-fst; t-snd; t-inl; t-inr; t-case; t-if; t-len; t-copy )

-- ----------------------------------------------------- runs with bytes

Bytes : Set
Bytes = List Nat

-- At run time a secret and a string are the same: a buffer. Only the types
-- keep them apart.
data Val : Set
data Env : Set
data Val where
  vunit : Val
  vboo : Bool → Val
  vnum : Nat → Val
  vbuf : Bytes → Val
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

_&_ : Bool → Bool → Bool
true & b = b
false & _ = false

same : Bytes → Bytes → Bool
same [] [] = true
same (x ∷ a) (y ∷ b) = (x == y) & same a b
same _ _ = false

length : Bytes → Nat
length [] = zero
length (_ ∷ a) = suc (length a)

-- What can be seen from outside, in order: the host gave a secret, the host
-- answered a number, Secret.eq answered, something was erased.
data Event : Set where
  Gave Wiped : Event
  Said : Nat → Event
  Same : Bool → Event
Trace : Set
Trace = List Event

-- Run r e v O: e runs to v, and O is what can be seen. The host can give any
-- bytes, and any answer.
data Run : Env → Tm → Val → Trace → Set where
  r-unit : ∀ {r} → Run r Unit vunit []
  r-str : ∀ {r} → Run r Str (vbuf []) []
  r-boo : ∀ {r b} → Run r (Boo b) (vboo b) []
  r-num : ∀ {r k} → Run r (Num k) (vnum k) []
  r-var : ∀ {r i v} → look r i ≡ just v → Run r (Var i) v []
  r-host : ∀ {r bs} → Run r Host (vbuf bs) (Gave ∷ [])
  r-lend : ∀ {r i bs k} → look r i ≡ just (vbuf bs) → Run r (Lend i) (vnum k) (Said k ∷ [])
  r-eq : ∀ {r i j a b} → look r i ≡ just (vbuf a) → look r j ≡ just (vbuf b) →
    Run r (Eq i j) (vboo (same a b)) (Same (same a b) ∷ [])
  r-erase : ∀ {r e bs O} → Run r e (vbuf bs) O → Run r (Erase e) vunit (O ++ Wiped ∷ [])
  r-drop : ∀ {r e v O} → Run r e v O → Run r (Drop e) vunit (O ++ Wiped ∷ [])
  r-let : ∀ {r a b v w O P} → Run r a v O → Run (cons v r) b w P → Run r (Let a b) w (O ++ P)
  r-letb : ∀ {r a b v w O P} → Run r a v O → Run (cons v r) b w P → Run r (LetB a b) w (O ++ P)
  r-lam : ∀ {r b} → Run r (Lam b) (vclo r b) []
  r-app : ∀ {r r' f a b v w O P Q} → Run r f (vclo r' b) O → Run r a v P → Run (cons v r') b w Q →
    Run r (App f a) w (O ++ P ++ Q)
  r-pair : ∀ {r a b v w O P} → Run r a v O → Run r b w P → Run r (Pair a b) (vpair v w) (O ++ P)
  r-split : ∀ {r a b v1 v2 w O P} → Run r a (vpair v1 v2) O → Run (cons v2 (cons v1 r)) b w P →
    Run r (Split a b) w (O ++ P)
  r-fst : ∀ {r e v w O} → Run r e (vpair v w) O → Run r (Fst e) v O
  r-snd : ∀ {r e v w O} → Run r e (vpair v w) O → Run r (Snd e) w O
  r-inl : ∀ {r e v O} → Run r e v O → Run r (Inl e) (vinl v) O
  r-inr : ∀ {r e v O} → Run r e v O → Run r (Inr e) (vinr v) O
  r-caseL : ∀ {r e a b v w O P} → Run r e (vinl v) O → Run (cons v r) a w P → Run r (Case e a b) w (O ++ P)
  r-caseR : ∀ {r e a b v w O P} → Run r e (vinr v) O → Run (cons v r) b w P → Run r (Case e a b) w (O ++ P)
  r-ifT : ∀ {r c a b w O P} → Run r c (vboo true) O → Run r a w P → Run r (If c a b) w (O ++ P)
  r-ifF : ∀ {r c a b w O P} → Run r c (vboo false) O → Run r b w P → Run r (If c a b) w (O ++ P)
  -- This reads the length of any buffer, also of a secret.
  r-len : ∀ {r e bs O} → Run r e (vbuf bs) O → Run r (Len e) (vnum (length bs)) O
  r-copy : ∀ {r e v O} → Run r e v O → Run r (Copy e) (vpair v v) O

-- -------------------------------------------- alike but for the secrets

-- Two values are the same, but for the bytes of the secrets in them.
data Alike : Val → Val → Ty → Set
data AlikeE : Env → Env → Ctx → Set
data Alike where
  a-unit : Alike vunit vunit TUnit
  a-boo : ∀ {b} → Alike (vboo b) (vboo b) TBool
  a-num : ∀ {k} → Alike (vnum k) (vnum k) TNum
  a-str : ∀ {bs} → Alike (vbuf bs) (vbuf bs) TStr
  a-sec : ∀ {a b} → Alike (vbuf a) (vbuf b) TSec
  a-pair : ∀ {v1 v2 w1 w2 A B} → Alike v1 v2 A → Alike w1 w2 B → Alike (vpair v1 w1) (vpair v2 w2) (TProd A B)
  a-inl : ∀ {v1 v2 A B} → Alike v1 v2 A → Alike (vinl v1) (vinl v2) (TSum A B)
  a-inr : ∀ {v1 v2 A B} → Alike v1 v2 B → Alike (vinr v1) (vinr v2) (TSum A B)
  a-clo : ∀ {r1 r2 b G A B u} → AlikeE r1 r2 G → Ht (mk A false ∷ G) b B (mk A u ∷ G) →
    Alike (vclo r1 b) (vclo r2 b) (TArr A B)
data AlikeE where
  a-nil : AlikeE nil nil []
  a-cons : ∀ {v1 v2 r1 r2 T u G} → Alike v1 v2 T → AlikeE r1 r2 G → AlikeE (cons v1 r1) (cons v2 r2) (mk T u ∷ G)

-- The first difference between two traces is an answer to the same question.
data Told : Trace → Trace → Set where
  by-host : ∀ {j k O P} → (j ≡ k → ⊥) → Told (Said j ∷ O) (Said k ∷ P)
  by-eq : ∀ {a b O P} → (a ≡ b → ⊥) → Told (Same a ∷ O) (Same b ∷ P)
  later : ∀ {x O P} → Told O P → Told (x ∷ O) (x ∷ P)

told-more : ∀ {O P X Y} → Told O P → Told (O ++ X) (P ++ Y)
told-more (by-host n) = by-host n
told-more (by-eq n) = by-eq n
told-more (later t) = later (told-more t)

told-after : ∀ O {X Y} → Told X Y → Told (O ++ X) (O ++ Y)
told-after [] t = t
told-after (x ∷ O) t = later (told-after O t)

Agree : Trace → Trace → Val → Val → Ty → Set
Agree O P v w T = ((O ≡ P) × Alike v w T) ⊎ Told O P

after : ∀ O {X Y v w T} → Agree X Y v w T → Agree (O ++ X) (O ++ Y) v w T
after O (inl (refl , a)) = inl (refl , a)
after O (inr t) = inr (told-after O t)

alike-ext : ∀ {G G' r1 r2} → Ext G G' → AlikeE r1 r2 G → AlikeE r1 r2 G'
alike-ext x-nil a-nil = a-nil
alike-ext (x-cons _ X) (a-cons a E) = a-cons a (alike-ext X E)

alike-tail : ∀ {G G' r1 r2 e e'} → Ext (e ∷ G) (e' ∷ G') → AlikeE r1 r2 G → AlikeE r1 r2 G'
alike-tail (x-cons _ X) E = alike-ext X E

look-alike : ∀ {r1 r2 G} → AlikeE r1 r2 G → ∀ i {T u v w} → nth G i ≡ just (mk T u) →
  look r1 i ≡ just v → look r2 i ≡ just w → Alike v w T
look-alike (a-cons a E) zero refl refl refl = a
look-alike (a-cons a E) (suc i) x y z = look-alike E i x y z

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl
nat-dec : (m n : Nat) → (m ≡ n) ⊎ (m ≡ n → ⊥)
nat-dec zero zero = inl refl
nat-dec zero (suc n) = inr (λ ())
nat-dec (suc m) zero = inr (λ ())
nat-dec (suc m) (suc n) = either (λ e → inl (cong suc e)) (λ f → inr (λ e → f (suc-inj e))) (nat-dec m n)
bool-dec : (a b : Bool) → (a ≡ b) ⊎ (a ≡ b → ⊥)
bool-dec true true = inl refl
bool-dec true false = inr (λ ())
bool-dec false true = inr (λ ())
bool-dec false false = inl refl

host-says : ∀ j k → Agree (Said j ∷ []) (Said k ∷ []) (vnum j) (vnum k) TNum
host-says j k with nat-dec j k
... | inl refl = inl (refl , a-num)
... | inr n = inr (by-host n)
eq-says : ∀ a b → Agree (Same a ∷ []) (Same b ∷ []) (vboo a) (vboo b) TBool
eq-says a b with bool-dec a b
... | inl refl = inl (refl , a-boo)
... | inr n = inr (by-eq n)

-- The main lemma: two runs of one accepted program, from environments that
-- are alike, look the same and end alike, or an answer told them apart.
agreement : ∀ {G e T G' r1 r2 v1 v2 O1 O2} → Run r1 e v1 O1 → Run r2 e v2 O2 → AlikeE r1 r2 G → Ht G e T G' →
  Agree O1 O2 v1 v2 T
agreement r-unit r-unit E t-unit = inl (refl , a-unit)
agreement r-str r-str E t-str = inl (refl , a-str)
agreement r-boo r-boo E t-boo = inl (refl , a-boo)
agreement r-num r-num E t-num = inl (refl , a-num)
agreement (r-var {i = i} x) (r-var y) E (t-once h) = inl (refl , look-alike E i h x y)
agreement (r-var {i = i} x) (r-var y) E (t-many h _) = inl (refl , look-alike E i h x y)
agreement r-host r-host E t-host = inl (refl , a-sec)
agreement (r-lend {k = j} _) (r-lend {k = k} _) E (t-lend _) = host-says j k
agreement (r-eq {a = a} {b} _ _) (r-eq {a = a'} {b'} _ _) E (t-eq _ _) = eq-says (same a b) (same a' b')
agreement (r-erase x) (r-erase y) E (t-erase h) with agreement x y E h
... | inl (refl , _) = inl (refl , a-unit)
... | inr t = inr (told-more t)
agreement (r-drop x) (r-drop y) E (t-drop h) with agreement x y E h
... | inl (refl , _) = inl (refl , a-unit)
... | inr t = inr (told-more t)
agreement (r-let {O = O} x x') (r-let y y') E (t-let h _ h') with agreement x y E h
... | inl (refl , a) = after O (agreement x' y' (a-cons a (alike-ext (ht-ext h) E)) h')
... | inr t = inr (told-more t)
agreement (r-letb {O = O} x x') (r-letb y y') E (t-letb h h') with agreement x y E h
... | inl (refl , a) = after O (agreement x' y' (a-cons a (alike-ext (ht-ext h) E)) h')
... | inr t = inr (told-more t)
agreement {G = G} r-lam r-lam E (t-lam h _) = inl (refl , a-clo (alike-ext (ext-seal G) E) h)
agreement (r-app {O = O} {P} x x' x'') (r-app y y' y'') E (t-app h h') with agreement x y E h
... | inr t = inr (told-more t)
... | inl (refl , a-clo E0 hb) with agreement x' y' (alike-ext (ht-ext h) E) h'
...   | inr t = inr (told-after O (told-more t))
...   | inl (refl , a) = after O (after P (agreement x'' y'' (a-cons a E0) hb))
agreement (r-pair {O = O} x x') (r-pair y y') E (t-pair h h') with agreement x y E h
... | inr t = inr (told-more t)
... | inl (refl , a) with agreement x' y' (alike-ext (ht-ext h) E) h'
...   | inr t = inr (told-after O t)
...   | inl (refl , a') = inl (refl , a-pair a a')
agreement (r-split {O = O} x x') (r-split y y') E (t-split h h' _ _) with agreement x y E h
... | inl (refl , a-pair a a') = after O (agreement x' y' (a-cons a' (a-cons a (alike-ext (ht-ext h) E))) h')
... | inr t = inr (told-more t)
agreement (r-fst x) (r-fst y) E (t-fst h _) with agreement x y E h
... | inl (refl , a-pair a _) = inl (refl , a)
... | inr t = inr t
agreement (r-snd x) (r-snd y) E (t-snd h _) with agreement x y E h
... | inl (refl , a-pair _ a) = inl (refl , a)
... | inr t = inr t
agreement (r-inl x) (r-inl y) E (t-inl h) with agreement x y E h
... | inl (refl , a) = inl (refl , a-inl a)
... | inr t = inr t
agreement (r-inr x) (r-inr y) E (t-inr h) with agreement x y E h
... | inl (refl , a) = inl (refl , a-inr a)
... | inr t = inr t
agreement (r-caseL {O = O} x x') (r-caseL y y') E (t-case h h' _ _ _ _) with agreement x y E h
... | inl (refl , a-inl a) = after O (agreement x' y' (a-cons a (alike-ext (ht-ext h) E)) h')
... | inr t = inr (told-more t)
agreement (r-caseR {O = O} x x') (r-caseR y y') E (t-case h _ _ h' _ _) with agreement x y E h
... | inl (refl , a-inr a) = after O (agreement x' y' (a-cons a (alike-ext (ht-ext h) E)) h')
... | inr t = inr (told-more t)
agreement (r-caseL x _) (r-caseR y _) E (t-case h _ _ _ _ _) with agreement x y E h
... | inl (_ , ())
... | inr t = inr (told-more t)
agreement (r-caseR x _) (r-caseL y _) E (t-case h _ _ _ _ _) with agreement x y E h
... | inl (_ , ())
... | inr t = inr (told-more t)
agreement (r-ifT {O = O} x x') (r-ifT y y') E (t-if h h' _ _) with agreement x y E h
... | inl (refl , _) = after O (agreement x' y' (alike-ext (ht-ext h) E) h')
... | inr t = inr (told-more t)
agreement (r-ifF {O = O} x x') (r-ifF y y') E (t-if h _ h' _) with agreement x y E h
... | inl (refl , _) = after O (agreement x' y' (alike-ext (ht-ext h) E) h')
... | inr t = inr (told-more t)
agreement (r-ifT x _) (r-ifF y _) E (t-if h _ _ _) with agreement x y E h
... | inl (_ , ())
... | inr t = inr (told-more t)
agreement (r-ifF x _) (r-ifT y _) E (t-if h _ _ _) with agreement x y E h
... | inl (_ , ())
... | inr t = inr (told-more t)
agreement (r-len x) (r-len y) E (t-len h) with agreement x y E h
... | inl (refl , a-str) = inl (refl , a-num)
... | inr t = inr t
agreement (r-copy x) (r-copy y) E (t-copy h _) with agreement x y E h
... | inl (refl , a) = inl (refl , a-pair a a)
... | inr t = inr t

-- ------------------------------------------------------- what follows

-- No secret and no function in a value of this type.
plain : Ty → Bool
plain TSec = false
plain (TArr _ _) = false
plain (TProd A B) = plain A & plain B
plain (TSum A B) = plain A & plain B
plain _ = true

andL : ∀ a b → (a & b) ≡ true → a ≡ true
andL true b e = refl
andR : ∀ a b → (a & b) ≡ true → b ≡ true
andR true b e = e

cong2 : {A B C : Set} (f : A → B → C) {x y : A} {z w : B} → x ≡ y → z ≡ w → f x z ≡ f y w
cong2 f refl refl = refl

plain-same : ∀ {v w T} → Alike v w T → plain T ≡ true → v ≡ w
plain-same a-unit _ = refl
plain-same a-boo _ = refl
plain-same a-num _ = refl
plain-same a-str _ = refl
plain-same (a-pair {A = A} {B} a b) p =
  cong2 vpair (plain-same a (andL (plain A) (plain B) p)) (plain-same b (andR (plain A) (plain B) p))
plain-same (a-inl {A = A} {B} a) p = cong vinl (plain-same a (andL (plain A) (plain B) p))
plain-same (a-inr {A = A} {B} a) p = cong vinr (plain-same a (andR (plain A) (plain B) p))

said : Trace → Nat
said (Said k ∷ _) = k
said _ = zero
answered : Trace → Bool
answered (Same b ∷ _) = b
answered _ = true
rest : Trace → Trace
rest [] = []
rest (_ ∷ O) = O

not-told : ∀ {O P} → Told O P → O ≡ P → ⊥
not-told (by-host n) e = n (cong said e)
not-told (by-eq n) e = n (cong answered e)
not-told (later t) e = not-told t (cong rest e)

-- Two finished runs of an accepted closed program, where the host may give
-- other secrets: they look the same and give the same plain result, or the
-- first difference is an answer of the host or of Secret.eq.
noninterference : ∀ {e T v w O P} → Ht [] e T [] → plain T ≡ true → Run nil e v O → Run nil e w P →
  ((O ≡ P) × (v ≡ w)) ⊎ Told O P
noninterference h p x y = either (λ { (e , a) → inl (e , plain-same a p) }) inr (agreement x y a-nil h)

-- So with the same answers, the result is the same.
same-answers-same-result : ∀ {e T v w O} → Ht [] e T [] → plain T ≡ true → Run nil e v O → Run nil e w O → v ≡ w
same-answers-same-result h p x y = either (λ { (_ , e) → e }) (λ t → absurd (not-told t refl)) (noninterference h p x y)

-- The same for a function that gets a secret: a and b are any bytes.
secret-argument : ∀ {e T u v w O P a b} → Ht (mk TSec false ∷ []) e T (mk TSec u ∷ []) → plain T ≡ true →
  Run (cons (vbuf a) nil) e v O → Run (cons (vbuf b) nil) e w P → ((O ≡ P) × (v ≡ w)) ⊎ Told O P
secret-argument h p x y =
  either (λ { (e , a) → inl (e , plain-same a p) }) inr (agreement x y (a-cons a-sec a-nil) h)

-- No answer in the trace: then nothing at all tells the secrets apart.
Quiet : Trace → Set
Quiet [] = ⊤
Quiet (Said _ ∷ _) = ⊥
Quiet (Same _ ∷ _) = ⊥
Quiet (_ ∷ O) = Quiet O

quiet-not-told : ∀ {O P} → Quiet O → Told O P → ⊥
quiet-not-told {Gave ∷ O} q (later t) = quiet-not-told q t
quiet-not-told {Wiped ∷ O} q (later t) = quiet-not-told q t

no-answer-no-leak : ∀ {e T v w O P} → Ht [] e T [] → plain T ≡ true → Quiet O → Run nil e v O → Run nil e w P →
  (O ≡ P) × (v ≡ w)
no-answer-no-leak h p q x y = either (λ z → z) (λ t → absurd (quiet-not-told q t)) (noninterference h p x y)

-- ------------------------------------------------------------ controls

-- len(key()): the rules refuse it (no-reading in Secret.agda), and for a
-- good reason. Two runs look the same and give different results.
len-leaks-short : Run nil (Len Host) (vnum 0) (Gave ∷ [])
len-leaks-short = r-len (r-host {bs = []})
len-leaks-long : Run nil (Len Host) (vnum 1) (Gave ∷ [])
len-leaks-long = r-len (r-host {bs = 7 ∷ []})

-- let! (a, b) = (key(), key()) in let q = eq(&a, &b) in ...: an accepted
-- program does tell secrets apart, by the answer of Secret.eq.
open Secret using (compares)
two-keys : ∀ a b → Run nil compares (vboo (same a b)) (Gave ∷ Gave ∷ Same (same a b) ∷ Wiped ∷ Wiped ∷ [])
two-keys a b = r-split (r-pair (r-host {bs = a}) (r-host {bs = b}))
  (r-let (r-eq refl refl) (r-let (r-erase (r-var refl)) (r-let (r-drop (r-var refl)) (r-var refl))))
eq-tells : Told (Gave ∷ Gave ∷ Same true ∷ Wiped ∷ Wiped ∷ []) (Gave ∷ Gave ∷ Same false ∷ Wiped ∷ Wiped ∷ [])
eq-tells = later (later (by-eq (λ ())))
