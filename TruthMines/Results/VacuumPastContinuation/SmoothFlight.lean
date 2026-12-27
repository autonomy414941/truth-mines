module

public import TruthMines.Results.VacuumPastContinuation.SmoothSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A directional derivative bound from a tube of allowed velocities -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} (S : Stage O) {x y v : Space} {s t h r c : ℝ}

theorem Stage.m_flight {u δ : ℝ} (hδ : 0 < δ) (hu : u + δ ≤ S.T)
    (hx : |S.f x - u| ≤ δ/4) (hr : 0 < r) (hr' : 8*S.K*r ≤ δ)
    (hf : ∀ s : ℝ, |s-u| ≤ δ → ∀ y : Space, ‖y-x‖ ≤ δ → O.F s y v ≤ 1)
    (c : ℝ) : fderiv ℝ S.M (r,x) (c,v) ≤ 1 + 2*S.K*|c| := by
  have hk := S.kpos
  have hlim : ∀ᶠ h : ℝ in 𝓝[>] 0, h < δ / (4*(‖v‖+1)) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  apply S.m_slope hr
  filter_upwards [hlim, show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin] with h h' hh y hy
  have hhv := (lt_div_iff₀ (by positivity)).mp h'
  have hh' : 4*h ≤ δ := by linarith [mul_nonneg hh.le (norm_nonneg v)]
  have fy : |S.f y - S.f x| ≤ 2*S.K*r :=
    (S.f_abs y x).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hyu : |S.f y-u| ≤ δ/2 := by
    obtain ⟨l,j⟩ := abs_le.mp hx
    obtain ⟨m,n⟩ := abs_le.mp fy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [mul_one,sub_le_iff_le_add,add_comm h]
  obtain ⟨l,j⟩ := abs_le.mp hyu
  apply S.f_advance hh (by linarith)
  intro b hb a ha
  rcases hb with ⟨b₁,b₂⟩
  refine hf b (abs_le.mpr ⟨by linarith,by linarith⟩) _ ?_
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ha.1]
  have hn := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg v)
  have hkr := mul_le_mul_of_nonneg_right S.large hr.le
  linarith

end Travel

end TruthMines.Results.VacuumPastContinuation
