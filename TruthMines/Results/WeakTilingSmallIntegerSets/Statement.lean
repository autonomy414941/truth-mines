module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

set_option autoImplicit false

/-!
# Statements for Weak Tiles of at Most Seven Elements and Anchored Divisors in Cyclic Groups

Declares weak tiling, proper tiling, mask polynomials, cyclotomic divisors, Coven–Meyerowitz
condition `(T1)`, and the formally settled claims (`Claim.*`).
-/

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-- A function `y : ZMod N → ℝ` is a weak tiling of `ZMod N` by `A` if `y ≥ 0`, `y 0 = 1`,
and `1_A * y = 1` everywhere on `ZMod N`. -/
def IsWeakTiling {N : ℕ} (A : Finset (ZMod N)) (y : ZMod N → ℝ) : Prop :=
  (∀ x : ZMod N, 0 ≤ y x) ∧
  y 0 = 1 ∧
  ∀ x : ZMod N, ∑ a ∈ A, y (x - a) = 1

/-- `A ⊆ ZMod N` weakly tiles `ZMod N`. -/
def WeaklyTiles (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ y : ZMod N → ℝ, IsWeakTiling A y

/-- `A` and `C` form a proper tiling `A ⊕ C = ZMod N` if every element of `ZMod N` has a unique
representation `a + c` with `(a, c) ∈ A ×ˢ C`. -/
def IsTiling {N : ℕ} (A C : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! p : ZMod N × ZMod N, p ∈ A ×ˢ C ∧ p.1 + p.2 = x

/-- `A ⊆ ZMod N` properly tiles `ZMod N`. -/
def Tiles (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ C : Finset (ZMod N), IsTiling A C

/-- Mask polynomial `A(X) = ∑_{a ∈ A} X^{a.val} ∈ ℤ[X]` using canonical representatives in `[0, N)`. -/
noncomputable def maskPoly {N : ℕ} (A : Finset (ZMod N)) : ℤ[X] :=
  ∑ a ∈ A, X ^ a.val

/-- Cyclotomic divisor set `S_N(A) = {s ∣ N : s > 1, Φ_s(X) ∣ A(X)}`. -/
noncomputable def cyclotomicDivisors (N : ℕ) (A : Finset (ZMod N)) : Finset ℕ :=
  (Nat.divisors N).filter (fun s => 1 < s ∧ Polynomial.cyclotomic s ℤ ∣ maskPoly A)

/-- Prime-power cyclotomic divisor subset `S_pp(A) = {s ∈ S_N(A) : IsPrimePow s}`. -/
noncomputable def primePowerDivisors (N : ℕ) (A : Finset (ZMod N)) : Finset ℕ :=
  (cyclotomicDivisors N A).filter IsPrimePow

/-- Coven–Meyerowitz condition `(T1)`: `|A| = ∏_{p^e ∈ S_pp} p`. -/
def SatisfiesT1 (N : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = ∏ s ∈ primePowerDivisors N A, s.minFac

/-- Every nonempty subset of `ZMod N` of size at most `7` that weakly tiles `ZMod N`
also tiles `ZMod N` properly. -/
def Claim.cyclicWeakTilesAtMostSeven : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    A.Nonempty → A.card ≤ 7 → WeaklyTiles N A → Tiles N A

/-- Every weak tile of `ZMod N` whose nontrivial cyclotomic divisors are all anchored at a
prime-power divisor satisfies the Coven–Meyerowitz condition `(T1)`, and tiles `ZMod N`
properly whenever its cardinality is a prime power. -/
def Claim.anchoredWeakTilesCovenMeyerowitz : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    WeaklyTiles N A →
    (∀ s ∈ cyclotomicDivisors N A,
      ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ^ (s.factorization p) ∈ cyclotomicDivisors N A) →
    SatisfiesT1 N A ∧ (IsPrimePow A.card → Tiles N A)

/-- Every weak tile of a prime-power cyclic group `ZMod (p ^ m)` tiles `ZMod (p ^ m)` properly,
without assuming positive definiteness. -/
def Claim.primePowerModulusWeakTiles : Prop :=
  ∀ (p m : ℕ), p.Prime → ∀ A : Finset (ZMod (p ^ m)),
    WeaklyTiles (p ^ m) A → Tiles (p ^ m) A

end TruthMines.Results.WeakTilingSmallIntegerSets
