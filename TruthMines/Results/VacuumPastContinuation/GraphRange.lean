module

public import TruthMines.Results.VacuumPastContinuation.Spacelike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided radial and gradient estimates on a punctured ball -/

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

def Stage.amplitude (S : Stage O) := 4*S.K
def Stage.base (S : Stage O) := S.gain / S.amplitude
def Stage.span (S : Stage O) := min 1 (S.T/(16*S.K))

variable (S)

theorem Stage.amp_ge : 1 ≤ S.amplitude := by unfold amplitude; linarith [S.large]

theorem Stage.amp_pos : 0 < S.amplitude := zero_lt_one.trans_le S.amp_ge

theorem Stage.span_pos : 0 < S.span := by
  have h := S.pos
  have k := S.kpos
  unfold span
  positivity

theorem Stage.base_pos : 0 < S.base := div_pos S.gain_pos S.amp_pos

theorem Stage.base_upper : S.base ≤ S.amplitude := by
  refine le_trans (div_le_self S.gain_pos.le S.amp_ge) ?_
  linarith [S.amp_ge,S.gain_le]

variable {S}

theorem near_ball (hx : ‖x‖ < S.span) (hne : x ≠ 0) : Near S x := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hx
  exact ⟨hne,ha.le,((lt_div_iff₀' (show 0 < 16*S.K by have := S.kpos; positivity)).mp hb).le⟩

namespace Margin
variable (W : Margin G)

def ratio (x : Space) := W.graph x / ‖x‖

theorem ratio_range (h : Near S x) : W.ratio x ∈ Icc S.base S.amplitude := by
  have hk := S.kpos
  have hg : S.gain ≤ 1 := by linarith [S.gain_le]
  have hp := norm_pos_iff.mpr h.1
  rw [ratio]
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr (W.height h).2⟩
  refine le_trans ?_ (W.height h).1
  unfold Stage.base Stage.amplitude
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hp.le hg) (by positivity)

theorem ratio_smooth (h : Near S x) : ContDiffAt ℝ ∞ W.ratio x :=
  (W.graph_smooth h).div (contDiffAt_id.norm ℝ h.1) (norm_ne_zero_iff.mpr h.1)

theorem ratio_radial (h : Near S x) :
    S.base ≤ W.ratio x + fderiv ℝ W.ratio x x := by
  have hx := norm_pos_iff.mpr h.1
  have hr := ((W.ratio_smooth h).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt x
  have hh := ((W.graph_smooth h).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt x
  have he : (fun t : ℝ => W.ratio (x+t • x)*((1+t)*‖x‖)) =ᶠ[𝓝 0]
      (fun t : ℝ => W.graph (x+t • x)) := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
    have hp : 0 < 1+t := by linarith
    rw [ratio,show x+t • x = (1+t) • x by rw [add_smul,one_smul],
      norm_smul,Real.norm_of_nonneg hp.le,div_mul_cancel₀ _ (mul_pos hp hx).ne']
  have hd := (hr.mul (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const ‖x‖)).congr_of_eventuallyEq he.symm
  have hq := hd.unique hh
  simp only [zero_smul,add_zero,one_mul] at hq
  apply le_of_mul_le_mul_right _ hx
  have hg : S.base*‖x‖ ≤ fderiv ℝ W.graph x x := W.outward h
  linarith

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
