module

public import TruthMines.Results.CuspidalDensity.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two lengths for the full range to the right of one half -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

def xExp (p σ η : ℝ) := p / (2 * σ - 1) + η
def yExp (p e σ η δ : ℝ) := xExp p σ η + (e/2 + δ)
def finalExp (p e σ : ℝ) := (2 * p / (2 * σ - 1) + e) * (1 - σ)

/-- The lower endpoint for the pair abscissa before subtracting δ. -/
def gap (σ₀ : ℝ) := min (2 * σ₀ - 1) 1
def powerCap (A σ₀ : ℝ) := 4 * (A / gap σ₀ + A + 3)
def saving (η σ₀ : ℝ) := η * gap σ₀ / 2

structure Margin (A σ₀ ε η δ : ℝ) : Prop where
  large : 1 ≤ A
  center : 1/2 < σ₀
  largeGap : 0 < gap σ₀
  positive : 0 < η
  small : η ≤ 1
  budget : 16 * η ≤ ε
  pos : 0 < δ
  quarter : δ ≤ 1 / 4
  le : δ ≤ ε
  gap_le : 3 * δ ≤ gap σ₀
  cost : (powerCap A σ₀ + 3) * δ ≤ η * gap σ₀ / 32

variable {A σ₀ ε η δ σ p e : ℝ}

theorem make_margin (hA : 1 ≤ A) (hσ : 1/2 < σ₀) (hε : 0 < ε) :
    ∃ η δ, Margin A σ₀ ε η δ := by
  have hg : 0 < gap σ₀ := lt_min (by linarith) one_pos
  have hk : 0 < powerCap A σ₀ + 3 := by unfold powerCap; positivity
  let η := min 1 (ε / 16)
  have hη : 0 < η := by unfold η; positivity
  let δ := min (min (1/4) ε) (min (gap σ₀ / 3) ((η * gap σ₀ / 32) / (powerCap A σ₀ + 3)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hl := le_min_iff.mp (show δ ≤ min (1/4) ε from min_le_left _ _)
  have hr := le_min_iff.mp (show δ ≤ min (gap σ₀ / 3) ((η * gap σ₀ / 32) /
    (powerCap A σ₀ + 3)) from min_le_right _ _)
  refine ⟨η, δ, hA, hσ, hg, hη, min_le_left _ _, ?_, hδ, hl.1, hl.2, ?_, ?_⟩
  · linarith [show η ≤ ε / 16 from min_le_right _ _]
  · linarith [hr.1]
  · rw [mul_comm]
    exact (le_div_iff₀ hk).mp hr.2

structure Params (A σ₀ p e σ : ℝ) : Prop where
  ps : 0 ≤ p
  pb : p ≤ A
  es : 0 ≤ e
  eb : e ≤ A
  left : σ₀ ≤ σ
  right : σ ≤ 1

namespace Margin

variable (h : Margin A σ₀ ε η δ) (r : Params A σ₀ p e σ)
include h

theorem save_pos : 0 < saving η σ₀ := by
  exact div_pos (mul_pos h.positive h.largeGap) (by norm_num)

theorem save_small : saving η σ₀ ≤ η / 2 := by
  have hg : gap σ₀ ≤ 1 := min_le_right _ _
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right h.positive.le hg) (by norm_num)

theorem cost_small : (powerCap A σ₀ + 3) * δ ≤ η/32 :=
  h.cost.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right h.positive.le (min_le_right _ _)) (by norm_num))

include r

omit h in
theorem width : gap σ₀ ≤ 2 * σ - 1 :=
  (min_le_left _ _).trans (by linarith [r.left])

theorem sigma_pos : 0 < σ := by linarith [r.left, h.center]

theorem x_bounds : η ≤ xExp p σ η ∧ xExp p σ η ≤ A / gap σ₀ + 1 := by
  have hg := h.largeGap
  have hw := Margin.width r
  have hp := r.ps
  unfold xExp
  exact ⟨le_add_of_nonneg_left (div_nonneg hp (by linarith)),
    add_le_add ((div_le_div_of_nonneg_right r.pb (hg.le.trans hw)).trans
      (div_le_div_of_nonneg_left (r.ps.trans r.pb) hg hw)) h.small⟩

theorem length_bounds :
    η ≤ xExp p σ η ∧ xExp p σ η ≤ yExp p e σ η δ ∧ yExp p e σ η δ ≤ powerCap A σ₀ := by
  obtain ⟨hl, hu⟩ := h.x_bounds r
  have hA : 0 ≤ A / gap σ₀ := div_nonneg (by linarith [h.large]) h.largeGap.le
  unfold yExp powerCap
  exact ⟨hl,by linarith [r.es,h.pos],by linarith [r.eb,h.quarter,h.large]⟩

theorem e_cap : e ≤ powerCap A σ₀ := by
  have hA : 0 ≤ A / gap σ₀ := div_nonneg (by linarith [h.large]) h.largeGap.le
  unfold powerCap
  linarith [r.eb,h.large]

theorem shifted_pair_exp :
    saving η σ₀ + 2 * (yExp p e σ η δ * (1/2 - σ)) + 2 * (e / 2 * δ + δ) +
      yExp p e σ η δ * (3 * δ) + δ + (p + δ) ≤ 0 := by
  have hg := h.largeGap.trans_le (Margin.width r)
  have hx : xExp p σ η * (2 * σ - 1) = p + η * (2 * σ - 1) := by
    rw [xExp, add_mul, div_mul_cancel₀ _ hg.ne']
  obtain ⟨_,hxy,hy⟩ := h.length_bounds r
  have hc := mul_le_mul_of_nonneg_right hy h.pos.le
  have hc' := mul_le_mul_of_nonneg_right (h.e_cap r) h.pos.le
  have hl := mul_le_mul_of_nonneg_right hxy hg.le
  unfold saving
  linarith [h.cost, h.pos, mul_le_mul_of_nonneg_left (Margin.width r) h.positive.le,
    mul_pos h.positive h.largeGap]

theorem pair_exp :
    saving η σ₀ + δ + xExp p σ η * (δ - (2 * σ - 1 - δ)) + (p + δ) ≤ 0 := by
  have hg := h.largeGap.trans_le (Margin.width r)
  have hx : xExp p σ η * (2 * σ - 1) = p + η * (2 * σ - 1) := by
    rw [xExp, add_mul, div_mul_cancel₀ _ hg.ne']
  obtain ⟨_, hxy, hy⟩ := h.length_bounds r
  have hc := mul_le_mul_of_nonneg_right (hxy.trans hy) h.pos.le
  unfold saving
  linarith [h.cost,h.pos,mul_le_mul_of_nonneg_left (Margin.width r) h.positive.le,
    mul_pos h.positive h.largeGap]

theorem y_identity :
    yExp p e σ η δ * (2 - 2 * σ) ≤ finalExp p e σ + 2 * (η + δ) := by
  have hg := h.largeGap.trans_le (Margin.width r)
  have hi : yExp p e σ η δ * (2 - 2 * σ) =
      finalExp p e σ + 2 * (η+δ) * (1-σ) := by
    unfold yExp xExp finalExp
    field_simp
    ring
  rw [hi]
  exact add_le_add le_rfl (mul_le_of_le_one_right
    (by linarith [h.positive,h.pos]) (by linarith [h.sigma_pos r]))

theorem main_exp :
    saving η σ₀ + 3 * δ + yExp p e σ η δ * (1 - (2 * σ - 1 - δ)) ≤
      finalExp p e σ + ε := by
  have hc := mul_le_mul_of_nonneg_right (h.length_bounds r).2.2 h.pos.le
  have hn := mul_nonneg (r.es.trans (h.e_cap r)) h.pos.le
  linarith [h.cost_small,h.save_small,h.positive,h.pos,h.budget,h.y_identity r]

theorem shifted_main_exp :
    saving η σ₀ + 2 * (yExp p e σ η δ * (1/2 - σ)) + 2 * (e / 2 * δ + δ) +
      yExp p e σ η δ * (3 * δ) + δ + yExp p e σ η δ + 2 * δ ≤ finalExp p e σ + ε := by
  have hc := mul_le_mul_of_nonneg_right (h.length_bounds r).2.2 h.pos.le
  have hc' := mul_le_mul_of_nonneg_right (h.e_cap r) h.pos.le
  have hn := mul_nonneg (r.es.trans (h.e_cap r)) h.pos.le
  linarith [h.cost_small,h.save_small,h.positive,h.pos,h.budget,h.y_identity r]

end Margin

end TruthMines.Results.CuspidalDensity
