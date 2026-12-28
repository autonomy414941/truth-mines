module

public import TruthMines.Results.VacuumHarmonicContinuation.UniformScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of clipping the one-sided control at a finite height -/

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

theorem Patch.log_axis (b : Patch g U R Λ) (hp : p ∈ outer R) (i : Idx) :
    |derivAlong g p i (logN g)| ≤ Λ*mag g 2 p := by
  rw [(along_lapse b.geo (b.mem hp) (b.lapse_pos hp) i).rate]
  exact bound_mul (by rw [abs_neg,abs_of_pos (b.lapse_pos hp)]; exact b.upper hp)
    (T_bound g 2 p _)

theorem Patch.log_lower (b : Patch g U R Λ) (hp : p ∈ outer R) (hv : causal (g p) v) :
    -(gapK Λ * mag g 2 p * v 0) ≤ slope v (logN g) p := by
  rcases eq_or_lt_of_le hv.1 with hu|hu
  · rw [b.only_zero hp hu.symm hv]
    simp [slope]
  have he := b.transfer hp (v := (v 0)⁻¹ • v) (by simp [inv_mul_cancel₀ hu.ne'])
    (normalize hu hv) (b.log_axis hp)
  rw [slope_scale] at he
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hu.le
  rw [mul_inv_cancel_left₀ hu.ne'] at hh
  unfold gapK
  linarith only [hh,mul_nonneg (sq_nonneg Λ) (mul_nonneg (mag_nn g 2 p) hu.le)]

def clipFactor (C D σ : ℝ) := C*D^4*(2*σ)^3

theorem Profile.truncate {y d D : ℝ} (h : Profile C A d y s)
    (hs : 0 < σ) (hk : 0 < D) :
    D*y ≤ clipFactor C D σ * A^4 + σ⁻¹/(2*d) := by
  have hd := h.depth
  have hc := zero_lt_one.trans_le h.big
  rcases le_total (D*y) (σ⁻¹/(2*d)) with he|he
  · exact he.trans (le_add_of_nonneg_left (by unfold clipFactor; positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have hu : 1 ≤ 2*σ*d*D*y := by
    rw [div_le_iff₀ (by positivity),inv_le_iff_one_le_mul₀ hs] at he
    linarith only [he]
  have hv := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hu)
    (mul_nonneg hk.le h.low)
  have hm := mul_le_mul_of_nonneg_left h.fourth
    (show 0 ≤ D^4*(2*σ)^3 by positivity)
  unfold clipFactor
  linarith only [hv,hm]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
