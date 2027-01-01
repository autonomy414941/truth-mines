module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TruthMines.Core.Geometry.UnitCircleDistance.Basic
public import TruthMines.Core.NumberTheory.ContinuedFractions.Basic

/-!
# Statement: Reversed-Prefix Cantor Trees and Adamczewski–Bugeaud Question 2

Specification for `IsBadlyApproximable`, `QuadraticLittlewoodBounded`, `gaussX`,
`gaussD`, `IsRationalHomographyOf`, `IsRecurrentSeq`, `IsEventuallyRecurrentCF`,
and the continuum-cardinality affirmative resolutions of Question 2 for all
non-quadratic eventually-recurrent badly approximable numbers.
-/

@[expose] public section

namespace TruthMines.QuadraticLittlewood

open TruthMines.Core.Geometry.UnitCircleDistance TruthMines.Core.NumberTheory.ContinuedFractions

/-- A real number `α` is badly approximable (`α ∈ Bad`) if `inf_{q ≥ 1} q · ‖q α‖ > 0`. -/
def IsBadlyApproximable (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) * distInt ((q : ℝ) * α)

/-- A pair `(α, β)` achieves the optimal quadratic simultaneous Littlewood rate:
`liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`. -/
def QuadraticLittlewoodBounded (α β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
    (q : ℝ) ^ 2 * distInt ((q : ℝ) * α) * distInt ((q : ℝ) * β) ≤ C

/-- Iterates of the Gauss map `T(x) = x⁻¹ - ⌊x⁻¹⌋` starting from `x₀`. -/
noncomputable def gaussX (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | i + 1 => (gaussX x₀ i)⁻¹ - (⌊(gaussX x₀ i)⁻¹⌋ : ℝ)

/-- Canonical partial-quotient sequence `d_i = ⌊(gaussX x₀ i)⁻¹⌋` of `x₀`. -/
noncomputable def gaussD (x₀ : ℝ) (i : ℕ) : ℤ :=
  ⌊(gaussX x₀ i)⁻¹⌋

/-- `β` lies in the `PGL₂(ℚ)` rational-homography orbit of `α`. -/
def IsRationalHomographyOf (α β : ℝ) : Prop :=
  ∃ A B C D : ℚ, A * D - B * C ≠ 0 ∧ (C : ℝ) * α + (D : ℝ) ≠ 0 ∧
    β = ((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))

/-- A sequence `w : ℕ → ℤ` is recurrent if every prefix occurs arbitrarily far out. -/
def IsRecurrentSeq (w : ℕ → ℤ) : Prop :=
  ∀ L N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ s < L, w (j + s) = w s

/-- A real number `α` has an eventually recurrent continued fraction if some suffix
`k ↦ gaussD (α - ⌊α⌋) (c + k)` of its canonical fractional-part continued fraction is recurrent. -/
def IsEventuallyRecurrentCF (α : ℝ) : Prop :=
  ∃ c : ℕ, IsRecurrentSeq (fun k => gaussD (α - (⌊α⌋ : ℝ)) (c + k))

end TruthMines.QuadraticLittlewood

namespace TruthMines.Results.QuadraticLittlewood

open Cardinal
open TruthMines.Core.Geometry.UnitCircleDistance TruthMines.Core.NumberTheory.ContinuedFractions
open TruthMines.QuadraticLittlewood

def Claim.question2_eventuallyRecurrent_continuum : Prop :=
  ∀ {α : ℝ}, IsBadlyApproximable α → Nonquadratic α →
    ∀ (c M : ℕ),
      IsRecurrentSeq (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n)) →
      Alphabet (fun n => gaussD (α - (⌊α⌋ : ℝ)) (c + n)) M →
      #{β : ℝ | 0 < β ∧ β < 1 ∧ IsBadlyApproximable β ∧
        Alphabet (gaussD (β - (⌊β⌋ : ℝ))) M ∧
        LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∧
        ¬ IsRationalHomographyOf α β ∧
        QuadraticLittlewoodBounded α β ∧
        (∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
          (q : ℝ) ^ 2 * distInt ((q : ℝ) * α) * distInt ((q : ℝ) * β) ≤
            8 * ((word (gaussD (α - (⌊α⌋ : ℝ))) 0 c 0 0 : ℝ) ^ 2))} = continuum

def Claim.question2_affirmative_of_eventuallyRecurrentCF : Prop :=
  ∀ {α : ℝ}, IsBadlyApproximable α → Nonquadratic α → IsEventuallyRecurrentCF α →
    #{β : ℝ | IsBadlyApproximable β ∧
      LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∧
      ¬ IsRationalHomographyOf α β ∧
      QuadraticLittlewoodBounded α β} = continuum

end TruthMines.Results.QuadraticLittlewood
