module

public import TruthMines.Results.SixthAndFifthTensor.Statement
import TruthMines.Results.SixthAndFifthTensor.Sixth
import TruthMines.Results.SixthAndFifthTensor.StandardFifth
import TruthMines.Results.SixthAndFifthTensor.AdjointFifth

/-! # Explicit logarithmic zero exclusion for sixth symmetric-power and two-form fifth-power trace systems -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SixthAndFifthTensor

/-- Explicit zero exclusion for `L(s, D(4) × (D(2) ⊗ χ))` across all three twist branches. -/
theorem sixthSymmetric : Claim.sixthSymmetric := prove_sixthSymmetric

/-- Explicit zero exclusion for `L(s, (π₀ boxtimes π₁) × (D₁(4) ⊗ χ))` on `BaseSystem`. -/
theorem standardFifth : Claim.standardFifth := prove_standardFifth

/-- Explicit zero exclusion for `L(s, (D₀(2) boxtimes π₁) × (D₁(4) ⊗ χ))` on `TakedaBase`. -/
theorem adjointFifth : Claim.adjointFifth := prove_adjointFifth

end TruthMines.Results.SixthAndFifthTensor
