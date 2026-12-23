module

public import TruthMines.ThermalPressure.Kinetic
public import TruthMines.ThermalPressure.Wall

/-!
# The full physical Wilson transfer in factored form
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- In temporal gauge no additional Gauss projection is needed on a
physical input. -/
theorem transfer_full {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    ((transfer 2 (cube L) hβ).op v).1 =
      wilsonTransferL2 β (sliceWeight β) v.1 := by
  rw [op_eq]
  apply Lp.ext
  have hv := physical_output (Real.sqrt β) v
  unfold output at hv
  rw [Real.sq_sqrt hβ] at hv
  exact hv.trans (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ)
    (wilsonTransferContinuous β (sliceWeight β) v.1)).symm

private theorem full_with_wall {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    wilsonTransferContinuous β (sliceWeight β) v.1 =
      (wall Finset.univ β).1 * wilsonTransferContinuous β 1 ((wall Finset.univ β).M v).1 := by
  ext U : 1
  rw [wilsonTransferContinuous_eq_integral hβ, ContinuousMap.mul_apply,
    wilsonTransferContinuous_eq_integral hβ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [observable_apply (wall Finset.univ β) v] with V hV
  simp only [ContinuousMap.one_apply, star_one, one_mul]
  change ((wall Finset.univ β).M v).1 V = (wall Finset.univ β).1 V * v.1 V at hV
  rw [hV, wall_eq, sliceWeight_apply, sliceWeight_apply, ← starRingEnd_apply,
    Complex.conj_ofReal]
  ring

/-- Exact factorization of the spatially periodic, gauge-invariant
Wilson operator, including both half weights and no change of scale. -/
theorem factor_transfer (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    (transfer 2 (cube L) hβ).op =
      (wall Finset.univ β).M * layer Finset.univ (stepK_central β) * (wall Finset.univ β).M := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [transfer_full hβ]
  change sliceToLp (wilsonTransferContinuous β (sliceWeight β) v.1) =
    ((wall Finset.univ β).M
      (layer Finset.univ (stepK_central β) ((wall Finset.univ β).M v))).1
  rw [full_with_wall hβ]
  exact (physicalSliceMultiplier_toLp _ _ _ _ (kinetic_layer hβ _)).symm

end TruthMines.ThermalPressure
