module

public import TruthMines.Results.VacuumCurvatureContinuation.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coarse first derivative and the bounded scaled fourth moment -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

open Time

structure EstimatesOn (g : Tensor) (E : Tetrad) (R Λ : ℝ) extends Data g E R Λ where
  finite : finiteCurvature g E R
  r : ℝ
  pos_r : 0 < r
  sub_r : r ≤ R
  flows : ∀ j : ℕ, Evolution r (normTwo g E j) (mixing g E j)

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ}

theorem assemble (h : Context g E R Λ) (hf : finiteCurvature g E R) :
    Nonempty (EstimatesOn g E R Λ) := by
  obtain ⟨r,hr,hr',he⟩ := h.evolutions hf
  exact ⟨⟨h.toData,hf,r,hr,hr',he⟩⟩

theorem EstimatesOn.base (h : EstimatesOn g E R Λ) : Growth (normTwo g E 0) 0 := by
  obtain ⟨B,hB,hb⟩ := baseline h.pos_r (h.flows 0)
  refine ⟨B,hB,?_⟩
  filter_upwards [on_tail h.pos_r] with t ht
  simpa using hb t ht

theorem EstimatesOn.first (h : EstimatesOn g E R Λ) : Growth (normTwo g E 1) 1 := by
  obtain ⟨B,hB,hb⟩ := baseline h.pos_r (h.flows 0)
  have hi := (cost_budget h.pos h.toData.size_cont h.finite).cut h.pos_r h.sub_r
  have hc := stepCost_pos h.toData.positive 0
  refine rough_rate (h.flows 1) (normTwo_nn _ _ _) (hi.mul hc.le) hB zero_le_one ?_
  filter_upwards [on_tail h.pos_r,small_late h.toData h.finite 0] with t ht hs
  have hv := Time.restrict h.sub_r ht
  have hx := neg_pos.mpr ht.2
  have he := (scale_sobolev h.toData hv hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hb t ht) le_rfl) hc.le)
  have hh := (first_mix h.toData hv).trans
    (mul_le_mul_of_nonneg_left he (normFour_nn _ _ _ _))
  refine hh.trans_eq ?_
  rw [← start,Average.cost,power_one]
  change _ = stepCost Λ 0 * ((-t) * normFour g E 0 t) * _ +
    B * (stepCost Λ 0 * ((-t) * normFour g E 0 t) * (-t)⁻¹)
  rw [show stepCost Λ 0 * ((-t)*normFour g E 0 t) * (-t)⁻¹ =
    stepCost Λ 0 * normFour g E 0 t by
      rw [mul_assoc,mul_comm (-t),mul_assoc,mul_inv_cancel₀ hx.ne',mul_one]]
  ring

theorem EstimatesOn.fourth_growth (h : EstimatesOn g E R Λ) {j : ℕ} {d : ℝ}
    (hb : Growth (normTwo g E j) d) (hc : Growth (normTwo g E (j+1)) (d+1)) :
    Growth (fourth g E j) d := by
  have he := hc.time
  rw [add_sub_cancel_right] at he
  apply ((hb.add he).scale (stepCost_pos h.toData.positive j)).mono
  filter_upwards [on_tail h.pos,small_late h.toData h.finite j] with t ht hs
  exact scale_sobolev h.toData ht hs

theorem norm_four_growth {d : ℝ} {j : ℕ} (h : Growth (fourth g E j) d) :
    Growth (normFour g E j) (3/2+d) := by
  apply (h.shift (3/2)).mono
  filter_upwards [close_to_end] with t ht
  exact le_of_eq ((unscale g E j ht.1).trans (by norm_num [power]))

theorem EstimatesOn.low (h : EstimatesOn g E R Λ) : Growth (normFour g E 0) (3/2) := by
  have he := norm_four_growth (h.fourth_growth h.base (by simpa using h.first))
  simpa using he

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
