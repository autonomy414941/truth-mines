module

public import TruthMines.Results.VacuumPastContinuation.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining radial and angular derivative bounds -/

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

def slopeCost (C : SwitchCost) (S : Stage O) :=
  2*S.amplitude + S.amplitude*C.A*(4*S.amplitude)

theorem slopeCost_pos (C : SwitchCost) (S : Stage O) : 0 < slopeCost C S := by
  have := S.amp_pos
  have := C.pos
  unfold slopeCost
  positivity

theorem control (C : SwitchCost) (ht : 0 < p.1) (hx : ‖p.2‖ < S.span) (q : ℝ × Space) :
    |fderiv ℝ W.scale p q| * ‖p.2‖ ≤ slopeCost C S*(‖q.2‖+|q.1|) := by
  have hp := S.amp_pos
  have hpos := slopeCost_pos C S
  by_cases hz : p.2 = 0
  · rw [hz,norm_zero,mul_zero]
    positivity
  have h := near_ball hx hz
  have h0 : 0 ≤ S.cutoff p := smoothTransition.nonneg _
  have h1 : S.cutoff p ≤ 1 := smoothTransition.le_one _
  rw [W.scale_rate ht h]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr (W.ratio_range h).1),
    add_mul,mul_assoc,mul_assoc]
  have ha := (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h1).trans
    (W.ratio_bound h q.2)
  have hb : W.ratio p.2 - S.base ≤ S.amplitude := by linarith [(W.ratio_range h).2,S.base_pos]
  have hc := mul_le_mul hb (cutoff_bound C S ht hz q)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hp.le
  refine (add_le_add ha hc).trans ?_
  unfold slopeCost
  linarith [mul_nonneg hp.le (abs_nonneg q.1)]

theorem hit (ht : 0 < p.1) (hx : ‖p.2‖ < S.span)
    (he : p.1 = W.scale p * ‖p.2‖) :
    p.2 ≠ 0 ∧ p.1 < 2*S.amplitude*‖p.2‖ ∧ p.1 = W.graph p.2 := by
  have hh := mul_le_mul_of_nonneg_right (W.scale_range ht hx).2 (norm_nonneg p.2)
  have hz : p.2 ≠ 0 := fun hz => by rw [hz,norm_zero,mul_zero] at hh he; exact ht.ne' he
  have hl : p.1 < 2*S.amplitude*‖p.2‖ := by linarith
  refine ⟨hz,hl,?_⟩
  rw [(W.scale_boundary ht hl).eq_of_nhds,Function.comp_apply,ratio,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)] at he
  exact he

theorem guard (ht : 0 < p.1) (ht' : p.1 ≤ S.T) (hx : ‖p.2‖ < S.span)
    (he : W.scale p * ‖p.2‖ ≤ p.1) : G.good p.1 p.2 := by
  by_cases hz : p.2 = 0
  · apply G.here ⟨ht,ht'⟩ (S.interior _ ht')
    rwa [hz,S.f_zero]
  apply W.enclosed (near_ball hx hz) ⟨_,ht'⟩
  rcases lt_or_ge p.1 (2*S.amplitude*‖p.2‖) with h|h
  · rw [(W.scale_boundary ht h).eq_of_nhds,Function.comp_apply,ratio,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)] at he
    exact he
  have hh : W.graph p.2 ≤ S.amplitude*‖p.2‖ := (W.height (near_ball hx hz)).2
  linarith [mul_nonneg S.amp_pos.le (norm_nonneg p.2)]

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
