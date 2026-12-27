-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
{-# OPTIONS --safe --without-K #-}
module FreshFrames where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.Maybe

-- A local effect language for X3. A lexical name is diagnostic only.
-- Programs cannot manufacture return tickets or return a local address.
-- Each frame owns an append-only string segment with zero-based offsets.
data Code : Set where
  finish : Code
  put : String → Code → Code
  scope : String → Code → Code → Code

Cells = List String

snoc : Cells → String → Cells
snoc [] y = y ∷ []
snoc (x ∷ xs) y = x ∷ snoc xs y

data Frame : Set where
  frame : Nat → Cells → Frame

data Kont : Set where
  stop : Kont
  back : Nat → Code → Kont → Kont

-- Next unused identity, current identity, local heap, older frames,
-- remaining code, and private continuation.
data State : Set where
  run : Nat → Nat → Cells → List Frame → Code → Kont → State

infix 4 _⇒_ _⇒*_ _≤_
data _⇒_ : State → State → Set where
  alloc : ∀ {n i xs fs x p k} →
    run n i xs fs (put x p) k ⇒ run n i (snoc xs x) fs p k
  enter : ∀ {n i xs fs name p q k} →
    run n i xs fs (scope name p q) k ⇒
    run (suc n) n [] (frame i xs ∷ fs) p (back n q k)
  leave : ∀ {n i xs j ys fs q k ticket} → ticket ≡ i →
    run n i xs (frame j ys ∷ fs) finish (back ticket q k) ⇒ run n j ys fs q k

data _⇒*_ : State → State → Set where
  done : ∀ {s} → s ⇒* s
  more : ∀ {s t u} → s ⇒ t → t ⇒* u → s ⇒* u

chain : ∀ {s t u} → s ⇒* t → t ⇒* u → s ⇒* u
chain done ys = ys
chain (more x xs) ys = more x (chain xs ys)

data _≤_ : Nat → Nat → Set where
  same : ∀ {n} → n ≤ n
  grow : ∀ {i n} → i ≤ n → i ≤ suc n

trans : ∀ {i j n} → i ≤ j → j ≤ n → i ≤ n
trans x same = x
trans x (grow y) = grow (trans x y)

-- Every parent predates its child. A ticket must match the current
-- identity, and exactly one continuation exists per suspended frame.
data Stack : Nat → List Frame → Kont → Set where
  root : ∀ {i} → Stack i [] stop
  child : ∀ {i j ys fs q k} → suc j ≤ i → Stack j fs k →
          Stack i (frame j ys ∷ fs) (back i q k)

data Safe : State → Set where
  safe : ∀ {n i xs fs p k} → suc i ≤ n → Stack i fs k → Safe (run n i xs fs p k)

data Progress (s : State) : Set where
  final : ∀ {n i xs} → s ≡ run n i xs [] finish stop → Progress s
  move : ∀ {t} → s ⇒ t → Progress s

progress : ∀ {s} → Safe s → Progress s
progress (safe {p = finish} h root) = final refl
progress (safe {p = finish} h (child b st)) = move (leave refl)
progress (safe {p = put x p} h st) = move alloc
progress (safe {p = scope name p q} h st) = move enter

preserve : ∀ {s t} → Safe s → s ⇒ t → Safe t
preserve (safe h st) alloc = safe h st
preserve (safe h st) enter = safe same (child h st)
preserve (safe h (child b st)) (leave _) = safe (trans (grow b) h) st

safety : ∀ {s t} → Safe s → s ⇒* t → Safe t
safety ok done = ok
safety ok (more x xs) = safety (preserve ok x) xs

deterministic : ∀ {s t u} → s ⇒ t → s ⇒ u → t ≡ u
deterministic alloc alloc = refl
deterministic enter enter = refl
deterministic (leave _) (leave _) = refl

-- Compute a trace to the local return point. Even arbitrarily nested
-- calls restore the entire caller heap, code and remaining tickets.
data Returns (s : State) (i : Nat) (fs : List Frame) (k : Kont) : Set where
  returns : ∀ {n xs} → s ⇒* run n i xs fs finish k → Returns s i fs k

execute : ∀ p n i xs fs k → Returns (run n i xs fs p k) i fs k
execute finish n i xs fs k = returns done
execute (put x p) n i xs fs k with execute p n i (snoc xs x) fs k
... | returns steps = returns (more alloc steps)
execute (scope name p q) n i xs fs k
  with execute p (suc n) n [] (frame i xs ∷ fs) (back n q k)
... | returns {n = m} inner with execute q m i xs fs k
...   | returns rest = returns (more enter (chain inner (more (leave refl) rest)))

data Resumes (s : State) (i : Nat) (xs : Cells) (fs : List Frame)
             (q : Code) (k : Kont) : Set where
  resumes : ∀ {m} → s ⇒* run m i xs fs q k → Resumes s i xs fs q k

restore : ∀ name body q n i xs fs k →
  Resumes (run n i xs fs (scope name body q) k) i xs fs q k
restore name body q n i xs fs k
  with execute body (suc n) n [] (frame i xs ∷ fs) (back n q k)
... | returns inner = resumes (more enter (chain inner (more (leave refl) done)))

-- Observable projection of the F2 continuation. It reads the two
-- retained slots, ignoring any suffix, and reports a missing read.
concat₂ : Cells → Maybe String
concat₂ (a ∷ b ∷ _) = just (primStringAppend a b)
concat₂ _ = nothing

data Completes (s : State) (result : String) : Set where
  completes : ∀ {n xs} → s ⇒* run n 0 xs [] finish stop →
              concat₂ xs ≡ just result → Completes s result

example : String → String → String → Code → State
example a b name body = run 1 0 [] [] (put a (put b (scope name body finish))) stop

initial : ∀ a b name body → Safe (example a b name body)
initial a b name body = safe same root

siblings : ∀ a b name body →
  Completes (example a b name body) (primStringAppend a b)
siblings a b name body with restore name body finish 1 0 (a ∷ b ∷ []) [] stop
... | resumes steps = completes (more alloc (more alloc steps)) refl

-- Invalid raw states are representable. A ticket for the parent cannot
-- close its child. Arbitrary child contents are permitted.
data Empty : Set where

wrong-ticket : ∀ {xs ys t} →
  run 2 1 xs (frame 0 ys ∷ []) finish (back 0 finish stop) ⇒ t → Empty
wrong-ticket (leave ())

wrong-ticket-unsafe : ∀ {xs ys} →
  Safe (run 2 1 xs (frame 0 ys ∷ []) finish (back 0 finish stop)) → Empty
wrong-ticket-unsafe (safe _ ())

no-early-pop : ∀ {n i xs fs name p q k ys} →
  run n i xs fs (scope name p q) k ⇒ run n i ys fs q k → Empty
no-early-pop ()
