module

public import TruthMines.Results.VacuumCurvatureContinuation.AtlasChange
public import TruthMines.Results.VacuumShrinkingEndContinuation.ThickenedSyncPatch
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

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {R Λ : ℝ} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

include W in
theorem future_time {p : V} (hp : p ∈ cone R) {v : Col}
    (hv : dotProduct v ((dev.pullbackMetric Φ p).mulVec v) ≤ 0)
    (ht : dev.pullbackTimePairing Φ p v < 0) : 0 < v 0 :=
  (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
    W.chart.open_target Subset.rfl W.eq_symm_on_target (W.cone_subset_target hp)
    (W.spatial_posDef _ hp) (W.t_future_increasing _ hp) hv).mp ht

theorem radial_identity (p : V) (v : Col) :
    inner ℝ (probe (space p)) (space (vec v)) =
      ∑ i : Fin 3, (spatialPart4 p i / ‖spatialPart4 p‖) * v (spatialIdx4 i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply,div_eq_inv_mul]
  rfl

theorem probe_radial (p : V) (v : Col) :
    -‖space (vec v)‖ ≤ ∑ i : Fin 3, (spatialPart4 p i / ‖spatialPart4 p‖) * v (spatialIdx4 i) := by
  rw [← radial_identity]
  have hb := probe_test (space p) (-space (vec v))
  rw [inner_neg_right,norm_neg] at hb
  linarith

def outflow (hl : 0 < Λ) (hc : clearance (dev.pullbackMetric Φ) R Λ) :
    StrictlyOutflowingWindow4 dev R Λ Φ where
  toShrinkingVacuumEndWindow4 := W
  strict_lateral_outflow := by
    intro p hp he v hv ht
    have hv₀ := future_time W hp hv ht
    rw [← radial_identity]
    exact (mul_pos (inv_pos.mpr hl) hv₀).trans_le (hc.2 p hp he (vec v) hv₀ hv)

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
