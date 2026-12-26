module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for the Quantitative Relative Height Bound over the Maximal CM Field
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Finset IntermediateField Real
open scoped Classical
open scoped ComplexConjugate

/-- Every embedding into the complex numbers takes values in the reals. -/
def totallyReal : Subfield A :=
  ⨅ σ : A →+* ℂ, ((starRingEnd ℂ).comp σ).eqLocusField σ

/-- The maximal CM field, in its description as the maximal totally
real field with `i` adjoined. -/
def cm : Subfield A := totallyReal ⊔ Subfield.closure {z : A | z ^ 2 = -1}

scoped instance generatedNF (x : A) : NumberField ℚ⟮x⟯ := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  exact NumberField.of_module_finite ℚ _

def generator (x : A) : ℚ⟮x⟯ := ⟨x, mem_adjoin_simple_self _ _⟩

/-- Proportion of the complex embeddings of `ℚ(x)` for which `x` lies off
the unit circle. Each embedding is counted once. -/
def offFraction (x : A) : ℝ :=
  (#{σ : ℚ⟮x⟯ →+* ℂ | ‖σ (generator x)‖ ≠ 1} : ℝ) / Fintype.card (ℚ⟮x⟯ →+* ℂ)

/-- A relative Lehmer bound over the maximal CM field. Here `n` is the
relative degree and `ρ` the proportion of absolute conjugates off the
unit circle. The loss is at most logarithmic beyond `(n/ρ)²`. The
first estimate gives a quadratic denominator when `ρ = 1`. -/
def Claim.totally_real_relative_lehmer : Prop :=
  ∀ {x : A}, x ≠ 0 → (∃ σ : A →+* ℂ, ‖σ x‖ ≠ 1) →
    let n : ℝ := degreeOver cm x
    let ρ := offFraction x
    let T := 4 * n / ρ
    max (1 / (6 * (4 * n + 1) * (exp 2 * (4 * n + 1)) ^ (1 / ρ)))
      (1 / (400 * T ^ 2 * (1 + log T))) ≤ height x

end TruthMines.Results.CMLehmer
