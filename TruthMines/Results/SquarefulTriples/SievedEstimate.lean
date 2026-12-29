module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.SieveFactor

/-!
# Univariate squareful asymptotic with a fifth-power error
-/

open Filter Finset Real Topology ArithmeticFunction

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {t : ℝ}

def cost := 12 * ∑' d : ℕ, 1/(d:ℝ)^((6:ℝ)/5)

lemma leading_pos : 0 < leading := mul_pos
  (lt_of_lt_of_le (by norm_num) term_three_halves.1) (multiplier_pos (by norm_num))

lemma second_neg : second < 0 := mul_neg_of_neg_of_pos
  (term_two_thirds.2.trans_lt (by norm_num)) (multiplier_pos le_rfl)

lemma cost_nonneg : 0 ≤ cost := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

def remainder (t : ℝ) (d : ℕ) :=
  (moebius d:ℝ) * count (t/(d:ℝ)^6) -
  factor 3 d * (term (3/2)*t^((1:ℝ)/2)) -
  factor 2 d * (term (2/3)*t^((1:ℝ)/3))

lemma remainder_bound (ht : 0 ≤ t) (d : ℕ) :
    ‖remainder t d‖ ≤ 1/(d:ℝ)^((6:ℝ)/5) * (12*t^((1:ℝ)/5)) := by
  let u := t/(d:ℝ)^6
  have he (r : ℝ) : u^r = t^r / (d:ℝ)^(6*r) := by
    rw [show u = t/(d:ℝ)^6 from rfl,div_rpow ht (by positivity),
      ← rpow_natCast_mul (by positivity : 0 ≤ (d:ℝ))]
    norm_num
  have hh := estimate (show 0 ≤ u by unfold u; positivity)
  have hu : remainder t d =
      (moebius d:ℝ) * (count u - term (3/2)*u^((1:ℝ)/2) - term (2/3)*u^((1:ℝ)/3)) := by
    rw [remainder,factor,factor,he,he,show (6:ℝ)*(1/2) = 3 by norm_num,
      show (6:ℝ)*(1/3) = 2 by norm_num]
    unfold u
    ring
  rw [Real.norm_eq_abs,hu,abs_mul]
  refine (mul_le_mul (mu_le d) hh (abs_nonneg _) zero_le_one).trans_eq ?_
  rw [he,show (6:ℝ)*(1/5) = 6/5 by norm_num]
  ring

theorem squareful_estimate (ht : 0 ≤ t) :
    |total (multiple 1) t - leading*t^((1:ℝ)/2) - second*t^((1:ℝ)/3)| ≤ cost*t^((1:ℝ)/5) := by
  have hs := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 6/5)
  have he := hs.mul_right (12*t^((1:ℝ)/5))
  have hr : Summable (remainder t) := Summable.of_norm_bounded he (remainder_bound ht)
  have hu : ‖∑' d, remainder t d‖ ≤ cost*t^((1:ℝ)/5) := by
    refine (norm_tsum_le_tsum_norm hr.norm).trans
      ((hr.norm.tsum_le_tsum (remainder_bound ht) he).trans_eq ?_)
    rw [tsum_mul_right,cost]
    ring
  let A (d : ℕ) := factor 3 d * (term (3/2)*t^((1:ℝ)/2))
  let B (d : ℕ) := factor 2 d * (term (2/3)*t^((1:ℝ)/3))
  have ha : Summable A :=
    (summable_factor (by norm_num : (1:ℝ) < 3)).mul_right _
  have hb : Summable B :=
    (summable_factor (by norm_num : (1:ℝ) < 2)).mul_right _
  have hv : total (multiple 1) t =
      (∑' d, remainder t d) + (∑' d, A d) + ∑' d, B d := by
    rw [grid_inversion ht,← hr.tsum_add ha,← (hr.add ha).tsum_add hb]
    apply tsum_congr
    intro d
    unfold A B remainder
    ring
  rw [hv]
  unfold A B leading second multiplier
  rw [tsum_mul_right,tsum_mul_right]
  rw [Real.norm_eq_abs] at hu
  rw [abs_le] at hu ⊢
  constructor <;> linarith

end SquarefulTriples.Hyperbola
