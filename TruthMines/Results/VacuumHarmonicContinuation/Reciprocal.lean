module

public import TruthMines.Results.VacuumHarmonicContinuation.CoverRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regular reciprocals at the side of the cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

def reserve (g : Sym2Field4) (σ : ℝ) (j : ℝ → ℝ) (p : V) :=
  depth p * (normalTrace g p + j (p 0)) + σ⁻¹

def recip (g : Sym2Field4) (σ : ℝ) (j : ℝ → ℝ) (p : V) :=
  depth p * (reserve g σ j p)⁻¹

theorem reserve_eq (g : Sym2Field4) (σ : ℝ) (j : ℝ → ℝ) (hd : 0 < depth p) :
    reserve g σ j p = depth p * level g σ j p := by
  unfold reserve level
  rw [mul_add _ _ (σ⁻¹ / depth p),mul_div_cancel₀ _ hd.ne']

theorem recip_eq (g : Sym2Field4) (σ : ℝ) (j : ℝ → ℝ) (hd : 0 < depth p) :
    recip g σ j p = (level g σ j p)⁻¹ := by
  rw [recip,reserve_eq g σ j hd,mul_inv,mul_inv_cancel_left₀ hd.ne']

theorem reserve_lower (hp : p ∈ outer R) (hs : 0 < σ)
    (h : 0 < depth p → mag g 2 p / 4 + σ⁻¹ / depth p / 2 ≤ level g σ j p) :
    σ⁻¹ ≤ 2 * reserve g σ j p := by
  rcases (depth_nonneg hp).eq_or_lt with hd|hd
  · simp only [reserve,← hd,zero_mul,zero_add]
    linarith only [inv_pos.mpr hs]
  rw [reserve_eq g σ j hd]
  have he := mul_le_mul_of_nonneg_left (h hd) hd.le
  rw [mul_add,← mul_div_assoc _ _ 2,mul_div_cancel₀ _ hd.ne'] at he
  linarith only [he,mul_nonneg hd.le (mag_nn g 2 p)]

theorem reserve_cont (b : Patch g U R Λ) (hc : ContinuousOn j (times R)) :
    ContinuousOn (reserve g σ j) (outer R) :=
  ((depth_cont R).mul (((trace_cont b.geo).mono b.inside).add
    (hc.comp (coordCLM4 0).continuous.continuousOn (fun _ hp => outer_time hp)))).add
      continuousOn_const

theorem recip_cont (b : Patch g U R Λ) (hc : ContinuousOn j (times R))
    (hh : ∀ p ∈ strip R T', 0 < reserve g σ j p) :
    ContinuousOn (recip g σ j) (strip R T') :=
  ((depth_cont R).mono (strip_subset _ _)).mul
    (((reserve_cont (σ := σ) b hc).mono (strip_subset _ _)).inv₀ (fun _ hp => (hh _ hp).ne'))

namespace Schedule
variable (a : Schedule g R Λ T' σ j)
include a

theorem reserve_lo (hp : p ∈ strip R T') : σ⁻¹ ≤ 2 * reserve g σ j p :=
  reserve_lower hp.1 a.pos (a.lower p hp)

theorem reserve_pos (hp : p ∈ strip R T') : 0 < reserve g σ j p := by
  linarith only [a.reserve_lo hp,inv_pos.mpr a.pos]

theorem hist_reserve (hp : p ∈ strip R T') : 0 < reserve g σ (history R j) p := by
  have hm := reserve_lower hp.1 a.pos (a.hist_lower hp)
  linarith only [hm,inv_pos.mpr a.pos]

theorem recip_nn (hp : p ∈ strip R T') : 0 ≤ recip g σ j p :=
  mul_nonneg (depth_nonneg hp.1) (inv_pos.mpr (a.reserve_pos hp)).le

theorem small (hp : p ∈ strip R T') (hd : 0 < depth p) :
    recip g σ j p * mag g 2 p ≤ 4 := by
  rw [recip_eq _ _ _ hd,inv_mul_le_iff₀ (a.level_pos hp hd)]
  linarith only [a.lower p hp hd,div_pos (inv_pos.mpr a.pos) hd]

theorem small_hist (hp : p ∈ strip R T') (hd : 0 < depth p) :
    mag g 2 p ≤ 4*level g σ (history R j) p := by
  linarith only [a.hist_lower hp hd,div_pos (inv_pos.mpr a.pos) hd]

end Schedule

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
