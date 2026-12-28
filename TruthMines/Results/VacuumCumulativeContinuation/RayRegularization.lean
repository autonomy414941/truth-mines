module

public import TruthMines.Results.VacuumCumulativeContinuation.IntervalComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Transfer of the tensor Kato bound across zeros of curvature -/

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
variable {a b r K B : ℝ} {f g h H : ℝ → ℝ}

structure RayStep (r K : ℝ) (H f g : ℝ → ℝ) : Prop where
  radius : 0 ≤ r
  rate : 0 ≤ K
  current : ContinuousOn f (Icc 0 r)
  next : ContinuousOn g (Icc 0 r)
  observer : ContinuousOn H (Icc 0 r)
  pos : ∀ s ∈ Icc 0 r, 0 ≤ f s ∧ 0 ≤ g s ∧ 0 ≤ H s
  differential : ∀ s ∈ Ioo 0 r, ∃ d,
    HasDerivAt (fun u => f u ^ 2) d s ∧ -2*f s*(K*(g s + H s * f s)) ≤ d

def damp (K : ℝ) (H f : ℝ → ℝ) (ε s : ℝ) :=
  rayFactor K H s * Real.sqrt (f s ^ 2 + ε)

namespace RayStep

theorem damp_cont (h : RayStep r K H f g) (ε : ℝ) :
    ContinuousOn (damp K H f ε) (Icc 0 r) :=
  (rayFactor_cont K h.radius h.observer).mul (((h.current.pow 2).add_const ε).sqrt)

theorem damp_limit (h : RayStep r K H f g) {s : ℝ} (hs : s ∈ Icc 0 r) :
    Tendsto (fun ε => damp K H f ε s) (𝓝[>] 0) (𝓝 (rayFactor K H s * f s)) := by
  have hc : Continuous (fun ε => damp K H f ε s) :=
    continuous_const.mul ((continuous_const.add continuous_id).sqrt)
  have he : damp K H f 0 s = rayFactor K H s * f s := by
    rw [damp,add_zero,Real.sqrt_sq (h.pos s hs).1]
  exact he ▸ hc.continuousWithinAt (x := 0)

private theorem smooth_loss {a b c d ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hk : 0 ≤ K) (hd : -2*a*(K*(b+c*a)) ≤ d) (hε : 0 < ε) :
    -K*b ≤ K*c*Real.sqrt (a^2+ε) + d / (2*Real.sqrt (a^2+ε)) := by
  let A := Real.sqrt (a^2+ε)
  have hp : 0 < A := by unfold A;positivity
  have hl : a ≤ A := (Real.sqrt_sq ha).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le))
  have hx := mul_le_mul_of_nonneg_left hl (mul_nonneg hk hb)
  have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hl 2) (mul_nonneg hk hc)
  change -K*b ≤ K*c*A + d / (2*A)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [hd,hx,hy]

theorem damp_derivative (h : RayStep r K H f g) {s ε : ℝ} (hs : s ∈ Ioo 0 r)
    (hε : 0 < ε) : ∃ d, HasDerivAt (damp K H f ε) d s ∧
      -(rayFactor K H s * K * g s) ≤ d := by
  obtain ⟨d,hd,hl⟩ := h.differential s hs
  obtain ⟨hf,hg,hH⟩ := h.pos s (Ioo_subset_Icc_self hs)
  have hr := (hd.add_const ε).sqrt (by positivity)
  refine ⟨_,(rayFactor_deriv K h.observer hs).mul hr,?_⟩
  have he := smooth_loss hf hg hH h.rate hl hε
  have hn : 0 ≤ rayFactor K H s := (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left he hn]

end RayStep

end TruthMines.Results.VacuumCumulativeContinuation
