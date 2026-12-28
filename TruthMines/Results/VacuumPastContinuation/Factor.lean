module

public import TruthMines.Results.VacuumPastContinuation.SwitchCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interpolating between a linear map at the axis and the arrival graph at the side -/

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

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

open Real

variable {p : ℝ × Space}

namespace Margin
variable (W : Margin G)

def scale (p : ℝ × Space) :=
  S.base + S.cutoff p * (W.ratio p.2 - S.base)

theorem linear (ht : 0 < p.1) (hx : p.2 = 0) :
    W.scale =ᶠ[𝓝 p] fun _ => S.base := by
  filter_upwards [S.cutoff_empty ht hx] with z hz
  simp only [scale,hz,zero_mul,add_zero]

theorem scale_range (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) :
    W.scale p ∈ Icc S.base S.amplitude := by
  by_cases hz : p.2 = 0
  · rw [(W.linear ht hz).eq_of_nhds]
    exact left_mem_Icc.mpr S.base_upper
  have hr := W.ratio_range (near_ball hx hz)
  have hn : 0 ≤ S.cutoff p := smoothTransition.nonneg _
  have hu : S.cutoff p ≤ 1 := smoothTransition.le_one _
  unfold scale
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn (sub_nonneg.mpr hr.1)),by
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hr.1) hu,hr.2]⟩

theorem scale_pos (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) : 0 < W.scale p :=
  S.base_pos.trans_le (W.scale_range ht hx).1

theorem scale_smooth (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) :
    ContDiffAt ℝ ∞ W.scale p := by
  by_cases hz : p.2 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (W.linear ht hz)
  exact contDiffAt_const.add ((S.cutoff_smooth ht hz).mul
    (((W.ratio_smooth (near_ball hx hz)).comp p contDiffAt_snd).sub contDiffAt_const))

theorem scale_boundary (ht : 0 < p.1) (hh : p.1 < 2*S.amplitude*‖p.2‖) :
    W.scale =ᶠ[𝓝 p] W.ratio ∘ Prod.snd := by
  filter_upwards [S.cutoff_full ht hh] with z hz
  rw [scale,hz,one_mul,add_sub_cancel,Function.comp_apply]

theorem scale_rate (ht : 0 < p.1) (hx : Near S p.2) (q : ℝ × Space) :
    fderiv ℝ W.scale p q =
      S.cutoff p * fderiv ℝ W.ratio p.2 q.2 +
      (W.ratio p.2 - S.base) * fderiv ℝ S.cutoff p q := by
  have hd := ((S.cutoff_smooth ht hx.1).differentiableAt (by simp)).hasFDerivAt
  have hr := (((W.ratio_smooth hx).differentiableAt (by simp)).hasFDerivAt.comp
    (f := Prod.snd) p hasFDerivAt_snd).sub_const S.base
  exact congrArg (fun L : (ℝ × Space) →L[ℝ] ℝ => L q) ((hd.mul hr).const_add S.base).fderiv

theorem radial (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) :
    S.base ≤ W.scale p + fderiv ℝ W.scale p (0,p.2) := by
  by_cases hz : p.2 = 0
  · rw [hz,show ((0:ℝ),(0:Space)) = (0:ℝ × Space) from rfl,map_zero,add_zero]
    exact (W.scale_range ht hx).1
  have hh := near_ball hx hz
  have hn : 0 ≤ S.cutoff p := smoothTransition.nonneg _
  rw [W.scale_rate ht hh,scale]
  have h₁ := mul_le_mul_of_nonneg_left (W.ratio_radial hh) hn
  have h₂ := mul_nonneg (sub_nonneg.mpr (W.ratio_range hh).1) (S.cutoff_radial ht hz)
  dsimp only
  linarith

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
