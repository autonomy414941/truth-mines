module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.GaugeMeasure

/-!
# The smooth-reduction gauge measure over `ℚ_p`

Use the existing Core local field model and its canonical comparison
with Mathlib's `ℤ_[p]`. The gauge measure theorem applies to actual
p-adic curves with inverse residue cardinality `1/p`. This remains
a measure on the smooth specialization locus.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open MeasureTheory
open TruthMines.Core.NumberTheory.Arith.Local (integers card_res_qp)

variable (p : ℕ) [Fact p.Prime]

local notation "O" => integers ℚ_[p]

scoped instance : MeasurableSpace O := borel O
scoped instance : BorelSpace O := ⟨rfl⟩

/-- Smooth specialization over the native `ℚ_p` has total gauge measure
equal to the local Euler polynomial evaluated at `p⁻¹`. -/
theorem padicSmoothGauge_eq_localEuler (W : WeierstrassCurve ℚ_[p])
    [W.IsElliptic] [W.IsMinimal O] :
    nativeSmoothGaugeMeasure W valuationIntegerHaar Set.univ =
      ENNReal.ofReal (((W.localPolynomial O).eval₂ (Int.castRingHom ℚ)
        ((p : ℚ)⁻¹) : ℚ) : ℝ) := by
  have h := nativeSmoothGaugeMeasure_eq_localEuler_haar W
  rwa [card_res_qp p] at h

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
