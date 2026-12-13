module

public import TruthMines.PlanarSlicing.Modular

/-!
# The joint Luxemburg norm

The scale is chosen once, after averaging the optimal line costs.
The norm uses the Young function t ↦ t log(1+t) of the displacement
on the probability space of direction and quantile.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def scales : Set ℝ := {h | ∃ hh : 0 < h, slicedCost μ ν (logCharge hh) ≤ h}

lemma scales_nonempty : (scales μ ν).Nonempty := by
  have hh : (0 : ℝ) < 2 := by norm_num
  have h := integral_mono (projectionCost_int μ ν (logCharge hh))
    (integrable_const (logFee 2 2)) (projectionCost_le μ ν (logCharge hh))
  rw [integral_const, probReal_univ, one_smul, logFee, div_self hh.ne'] at h
  refine ⟨2, hh, h.trans ?_⟩
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 1+1 by norm_num)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma scales_bdd : BddBelow (scales μ ν) := ⟨0,fun _ h => h.choose.le⟩

def logTransport := sInf (scales μ ν)

/-- W₂² is controlled by a constant times the joint Luxemburg norm
of the projected displacements for t ↦ t log(1+t). -/
theorem logarithmic_endpoint :
    full μ ν ≤ (2 * modularConstant) * logTransport μ ν := by
  rw [mul_comm, ← div_le_iff₀ (by have := modularConstant_pos; positivity)]
  apply le_csInf (scales_nonempty μ ν)
  rintro h ⟨hh,hle⟩
  rw [div_le_iff₀ (by have := modularConstant_pos; positivity)]
  linarith only [modular μ ν hh, mul_le_mul_of_nonneg_left hle modularConstant_pos.le]

end TruthMines.PlanarSlicing
