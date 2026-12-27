module

public import TruthMines.Results.VacuumPastContinuation.Regularize
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Transferring a cone of finite differences to the smoothed graph -/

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

theorem Stage.m_slope {L : ℝ} (hr : 0 < r) (c : ℝ)
    (hf : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y : Space, ‖y-x‖ ≤ r →
      S.f (y + h • v) - S.f y ≤ h*L) :
    fderiv ℝ S.M (r,x) (c,v) ≤ L + 2*S.K*|c| := by
  have hk := S.kpos
  have hm := ((S.m_smooth hr x).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (c,v)
  apply le_of_tendsto hm.tendsto_slope_zero_right
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hq : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < r+h*c := by
    have hc : ContinuousAt (fun h => r+h*c) 0 := by fun_prop
    exact (hc.eventually (lt_mem_nhds (by simpa))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hq,hf] with h hh hq hf'
  change h⁻¹ * (S.M (r+h*c,x+h • v) - S.M (r,x)) ≤ _
  rw [← div_eq_inv_mul, div_le_iff₀ hh, mul_comm _ h]
  apply S.m_compare hr hq
  intro z hz
  have hxr : ‖x - r • z - x‖ ≤ r := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  have hd : ‖x + h • v - (r+h*c) • z - (x - r • z + h • v)‖ ≤ h * |c| := by
    rw [show x + h • v - (r+h*c) • z - (x - r • z + h • v) = -((h*c) • z) by module,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    exact mul_le_of_le_one_right (by positivity) hz
  have hu := (le_abs_self _).trans ((S.f_abs _ _).trans
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*S.K)))
  linarith [hf' _ hxr]

theorem Stage.m_rate (hr : 0 < r) (c : ℝ) (v : Space) :
    |fderiv ℝ S.M (r,x) (c,v)| ≤ 2*S.K*‖v‖ + 2*S.K*|c| := by
  have h (c : ℝ) (v : Space) :
      fderiv ℝ S.M (r,x) (c,v) ≤ 2*S.K*‖v‖ + 2*S.K*|c| := by
    apply S.m_slope hr c
    filter_upwards [show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin] with h hh y _
    have hf := S.f_diff y (y + h • v)
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh.le] at hf
    linarith
  have hm := h (-c) (-v)
  rw [show (-c,-v) = -(c,v) from rfl,map_neg,norm_neg,abs_neg] at hm
  exact abs_le.mpr ⟨by linarith,h c v⟩

theorem Stage.m_gain (hr : 0 < r) (c : ℝ) (ht : S.f x + 2*S.K*r < S.T) :
    S.gain*S.f x - 4*S.K*r - 2*S.K*|c| ≤ fderiv ℝ S.M (r,x) (c,x) := by
  have hk := S.kpos
  have hs : fderiv ℝ S.M (r,x) (-c,-x) ≤ 4*S.K*r - S.gain*S.f x + 2*S.K*|-c| := by
    apply S.m_slope hr
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with h hh y hy
    have hxy := (S.f_abs y x).trans (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*S.K))
    have hty : S.f y < S.T := by linarith [le_abs_self (S.f y - S.f x)]
    rw [smul_neg,← sub_eq_add_neg]
    refine (S.f_radial hty hh x).trans (mul_le_mul_of_nonneg_left ?_ hh.1.le)
    rw [norm_sub_rev]
    have ha := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hxy) S.gain_pos.le
    have hb := mul_le_mul_of_nonneg_right (show S.gain ≤ 1 by linarith [S.gain_le])
      (show 0 ≤ 2*S.K*r by positivity)
    linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*S.K by positivity)]
  rw [show (-c,-x) = -(c,x) from rfl,map_neg,abs_neg] at hs
  linarith

end Travel

end TruthMines.Results.VacuumPastContinuation
