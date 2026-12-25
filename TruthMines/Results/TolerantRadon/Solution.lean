module

public import TruthMines.Results.TolerantRadon.Statement
import TruthMines.Results.TolerantRadon.FiniteBounds

/-!
# Proofs of Finite Tolerant Radon Bounds and Refutation of the Generalized McMullen Formula
-/

namespace TruthMines.Results.TolerantRadon

public theorem finiteTolerantRadonBounds_proved : Claim.finiteTolerantRadonBounds_proved :=
  ⟨fun _ _ _ => tolerantRadonThreshold_le, fun _ r t hr hrn h =>
    ⟨le_neighborlyCapacity hr hrn t h, neighborlyCapacity_le_real r t⟩,
   fun _ => neighborlyCapacity_zero⟩

public theorem not_generalizedMcMullenFormula : Claim.not_generalizedMcMullenFormula := by
  intro h
  have hle := finite_neighborliness_bounds_aux.2
  rw [h 78 2 (by decide) (by decide)] at hle
  exact (by decide : ¬ (117 : ℕ) ≤ 78 + (78 - 1) / 2) (ENat.natCast_le_natCast.mp hle)

public theorem tolerant_radon_117 : Claim.tolerant_radon_117 :=
  tolerant_radon_117_aux

public theorem finite_radon_bounds : Claim.finite_radon_bounds :=
  finite_radon_bounds_aux

public theorem finite_neighborliness_bounds : Claim.finite_neighborliness_bounds :=
  finite_neighborliness_bounds_aux

end TruthMines.Results.TolerantRadon
