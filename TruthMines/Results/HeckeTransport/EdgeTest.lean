module

public import TruthMines.Results.SubWeyl.Fundamental
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # An angular trace at prime edges, allowing independent endpoint functions -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HeckeTransport

open Filter Topology Set
open scoped ComplexConjugate

open SubWeyl.DiscEight

/-- The two embeddings specify the real quadratic angle. Conjugating
the prime generator does not change the cosine. -/
def primeTrace (j : ℤ) (p : ℕ) (z : R) : ℝ :=
  2 * Real.sqrt p * Real.cos ((Real.pi * j / Real.log u₀) *
      (Real.log |x₁ z| - Real.log |x₂ z|))

abbrev Ray (m : ℕ) := (ZMod (3^m))ˣ
abbrev Endpoints (m w r : ℕ) := Ray m → Fin r → ZMod (3^w)

def isHit {m w r : ℕ} (j : ℤ) (b : ℝ) (C D : Endpoints m w r)
    (p : ℕ) (g : Ray m) : Prop :=
  ∃ (h : Ray m) (z : R) (a : ℤ),
    (h : ZMod (3^m)) = g.val * p ∧
    z.re ^ 2 - 2 * z.im ^ 2 = (p : ℤ) ∧
    (a : ZMod (3^w)) = ∑ i, C g i * D h i ∧
    |(a : ℝ) - primeTrace j p z| ≤ b

/-- Count errors only on split primes 1 mod 8, with equal weight on
all possible source labels at each of these primes. -/
def failures {m w r : ℕ} (j : ℤ) (X : ℕ) (b : ℝ) (C D : Endpoints m w r) : ℕ := by
  classical
  exact (((Finset.Ico X (2*X)) ×ˢ (Finset.univ : Finset (Ray m))).filter
    (fun e ↦ e.1.Prime ∧ e.1 % 8 = 1 ∧ ¬ isHit j b C D e.1 e.2)).card

/-- The word may be longer than required. The rank and the growth
exponent of the auxiliary level are fixed before choosing the maps.
The estimate allows exceptional edges and branch-dependent rounding. -/
def EdgeObstruction : Prop :=
  ∀ j : ℤ, j ≠ 0 → ∀ (r A : ℕ) (δ : ℝ), 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ m w : ℕ, 3^m ≤ X^A → (X : ℝ)^((1:ℝ)/2 + δ) ≤ (3:ℝ)^w →
        ∀ C D : Endpoints m w r,
          ε * Fintype.card (Ray m) * X ≤
            Real.log X * failures j X ((X : ℝ)^ε) C D

end TruthMines.Results.HeckeTransport
