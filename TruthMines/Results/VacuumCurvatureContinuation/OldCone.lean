module

public import TruthMines.Results.VacuumCurvatureContinuation.AtlasChange
public import TruthMines.VacuumShrinkingEndContinuation.ThickenedSyncPatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Strict outflow and future coordinate time on the original cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

section
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def probe (x : Y) : Y := ‖x‖⁻¹ • x

theorem probe_le (x : Y) : ‖probe x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [probe,hx]
  rw [probe,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem probe_value (x : Y) : inner ℝ (probe x) x = ‖x‖ := by
  by_cases hx : x = 0
  · simp [probe,hx]
  rw [probe,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),one_mul]

theorem probe_test (x y : Y) : inner ℝ (probe x) y ≤ ‖y‖ :=
  (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (probe_le x))

end

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {R Λ : ℝ} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

include W in
theorem future_time {p : V} (hp : p ∈ cone R) {v : Col}
    (hv : dotProduct v ((dev.pullbackMetric Φ p).mulVec v) ≤ 0)
    (ht : dev.pullbackTimePairing Φ p v < 0) : 0 < v 0 :=
  (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
    W.chart.open_target Subset.rfl W.eq_symm_on_target (W.cone_subset_target hp)
    (W.spatial_posDef _ hp) (W.t_future_increasing _ hp) hv).mp ht

theorem probe_radial (p : V) (v : Col) :
    -‖space (vec v)‖ ≤ ∑ i : Fin 3, (spatialPart4 p i / ‖spatialPart4 p‖) * v (spatialIdx4 i) := by
  have hk : inner ℝ (probe (space p)) (space (vec v)) =
      ∑ i : Fin 3, (spatialPart4 p i / ‖spatialPart4 p‖) * v (spatialIdx4 i) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply,div_eq_inv_mul]
    rfl
  rw [← hk]
  have hb := probe_test (space p) (-space (vec v))
  rw [inner_neg_right,norm_neg] at hb
  linarith

def outflow (hl : 0 < Λ) (hc : clearance (dev.pullbackMetric Φ) R Λ) :
    StrictlyOutflowingWindow4 dev R Λ Φ where
  toShrinkingVacuumEndWindow4 := W
  strict_lateral_outflow := by
    intro p hp he v hv ht
    have hv₀ := future_time W hp hv ht
    have hs : ‖space (vec v)‖ < v 0 := (hc.2 p hp he (vec v) hv₀ hv).trans_lt
      (mul_lt_of_lt_one_left hv₀ (sub_lt_self _ (inv_pos.mpr hl)))
    linarith [probe_radial p v]

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
