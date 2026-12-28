module

public import TruthMines.Results.VacuumCumulativeContinuation.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two estimates of the adverse flux of the corrected energy -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

private theorem sqrt_factor {z s : ℝ} (hΛ : 2 ≤ Λ) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (he : z ≤ 3*Λ^5) :
    z * Real.sqrt s ≤ Real.sqrt (6*Λ^5) * Real.sqrt (z*s/2) := by
  have hl : 0 < Λ := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt (by positivity : 0 ≤ 6*Λ^5),
    Real.sq_sqrt (by positivity : 0 ≤ z*s/2)]
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hz hs)]

def zerothOut (g : Sym2Field4) := side g (baseFlux g)
def firstOut (g : Sym2Field4) := side g (corrected g)

theorem sharp_side (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (om : Sphere) :
    let g := dev.pullbackMetric Φ
    (-firstOut g t om) ≤ 1512 * Real.sqrt (6*Λ^5) *
      (Real.sqrt (zerothOut g t om) * curvNorm4 g 0 (face t om)^2) := by
  intro g
  obtain ⟨n,hn,he⟩ := face_normal W ht om
  obtain ⟨hz,hz'⟩ := factor_bounds hΛ W ht om
  have hp := adm_pt W (face_pt ht om)
  have h := window_region dev W
  have hc := null_cubic hn (h.cap_X hp) (h.polarized hp)
  have hf := sqrt_factor hΛ hz (outgoing_nonneg (modes g (face t om)) hn) hz'
  rw [← base_out g t om he] at hf
  refine (correction_only W ht om).trans ?_
  have hx := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz)
  have hy := mul_le_mul_of_nonneg_right hf (sq_nonneg (curvNorm4 g 0 (face t om)))
  unfold zerothOut
  unfold g at *
  linarith only [hx,hy]

theorem rough_side (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) (om : Sphere) :
    let g := dev.pullbackMetric Φ
    (-firstOut g t om) ≤ 648 * Λ^5 * curvNorm4 g 0 (face t om)^3 := by
  intro g
  obtain ⟨hz,hz'⟩ := factor_bounds hΛ W ht om
  have hx := (window_region dev W).cap_X (adm_pt W (face_pt ht om))
  refine (correction_only W ht om).trans ?_
  have hu := mul_le_mul hz' hx.cubic_le (abs_nonneg _) (hz.trans hz')
  unfold g
  linarith only [hu]

end TruthMines.Results.VacuumCumulativeContinuation
