/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularFromSphereLower

/-! # Compatibility interfaces for the angular coercivity proof

The former polynomial estimates are now direct consequences of the
full round-product Schauder theorem and the genuine zonal operator
conjugacy. The estimates on all angular Hölder functions, including
the nonpolynomial ones, are available from the imported modules.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0}

/-- The one-order-lower estimate on the polynomial class, now obtained
from the general Schauder theorem. -/
theorem exists_angularSchauder_lower (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α<1)
    {k : ℝ} (hk : 0<k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,
      IsCosinePolynomial (u : ℝ × ℝ→ℝ) →
      ‖u‖≤C*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+
        ‖u.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le‖) := by
  obtain ⟨C,hC,h⟩ := exists_weightedAngular_schauder_lower_all (i:=i) (j:=j) m α hα hα₁ hk ν
  exact ⟨C,hC,fun u _=>h u⟩

/-- The polynomial estimate used in deriving the mean-zero coercive
bound is a special case of the compact estimate on every angular
Hölder function. -/
theorem exists_angularSchauder_polynomial (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α<1)
    {k : ℝ} (hk : 0<k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,
      IsCosinePolynomial (u : ℝ × ℝ→ℝ) →
      ‖u‖≤C*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+u.uniformNorm) := by
  obtain ⟨C,hC,h⟩ := exists_weightedAngular_schauder_allShifts (i:=i) (j:=j) m α hα hα₁ hk ν
  exact ⟨C,hC,fun u _=>h u⟩

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
