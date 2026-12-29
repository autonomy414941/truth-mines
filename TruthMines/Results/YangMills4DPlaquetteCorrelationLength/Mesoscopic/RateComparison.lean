module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.SlidingCost

/-!
# Choice of the common logarithmic cutoff

The exponential moment of the Wilson energy grows polynomially in β.
Taking a logarithmic cutoff makes the remaining tail smaller than
the squared comparison rate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

/-- Coefficient in the exponential moment of the Gaussian energy. -/
def tailScale (D : ℕ) : ℝ := 2 * D

theorem tailScale_pos {D : ℕ} (hD : 1 ≤ D) : 0 < tailScale D := by
  unfold tailScale
  positivity

def cutoff (D : ℕ) (β : ℝ) : ℝ := 2 * tailScale D * ((4 * (D : ℝ) + 2) * Real.log β)

theorem cutoff_nonneg {β : ℝ} (D : ℕ) (he : Real.exp 1 < β) : 0 ≤ cutoff D β := by
  have hlog := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans he)
  unfold cutoff tailScale
  positivity

private theorem tail_cancel {D : ℕ} {β : ℝ} (hd : 1 ≤ D) (hβ : 0 < β) :
    Real.exp (-cutoff D β / (2 * tailScale D)) * β ^ (4 * D) = (1 / β) ^ 2 := by
  have hR := tailScale_pos hd
  have he : Real.exp ((4 * (D : ℝ) + 2) * Real.log β) = β ^ (4 * D + 2) := by
    rw [show 4 * (D : ℝ) + 2 = ((4 * D + 2 : ℕ) : ℝ) from by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log hβ]
  rw [cutoff, neg_div, mul_div_cancel_left₀ _ (by positivity), Real.exp_neg, he, pow_add]
  field_simp

def squaredConstant (D : ℕ) (A H G : ℝ) : ℝ :=
  4 * tailScale D * (4 * (D : ℝ) + 2) * A + 16 * (tailScale D) ^ 2 * (H + G)

theorem squaredConstant_pos {D : ℕ} {A H G : ℝ} (hd : 1 ≤ D) (ha : 1 ≤ A)
    (hh : 0 < H) (hg : 0 ≤ G) : 0 < squaredConstant D A H G := by
  have hr := tailScale_pos hd
  unfold squaredConstant
  positivity

theorem cost_rate {D : ℕ} {β : ℝ} (hd : 1 ≤ D) (he : Real.exp 1 < β)
    (A : ℝ) {H G : ℝ} (hh : 0 ≤ H) (hg : 0 ≤ G) :
    2 * cutoff D β * (1 / β ^ ((1 : ℝ) / 48) * (A * rate β)) +
      16 * (tailScale D) ^ 2 * Real.exp (-cutoff D β / (2 * tailScale D)) *
        (H * β ^ (4 * D) + G) ≤ squaredConstant D A H G * rate β ^ 2 := by
  have hβ := (Real.exp_pos 1).trans he
  have hβ1 := (Real.one_lt_exp_iff.mpr zero_lt_one).trans he
  have hz : β ^ ((1 : ℝ) / 48) ≤ β := Real.rpow_le_self_of_one_le hβ1.le (by norm_num)
  have hs : 1 / β ≤ rate β :=
    (one_div_le_one_div_of_le (by positivity) hz).trans (scale_le_rate he)
  have ht : H * β ^ (4 * D) + G ≤ (H + G) * β ^ (4 * D) := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hg (one_le_pow₀ hβ1.le))
  unfold squaredConstant
  rw [add_mul]
  apply add_le_add
  · exact le_of_eq (by unfold cutoff rate; ring)
  · refine (mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ 16 * (tailScale D) ^ 2 * Real.exp (-cutoff D β / (2 * tailScale D)))).trans ?_
    rw [mul_mul_mul_comm, tail_cancel hd hβ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
