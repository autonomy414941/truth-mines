module

public import TruthMines.WalshGrowth.Kernel

/-!
# A first-level estimate with an additive fourth-moment error
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι : Type*} {U : Finset ι} {a : Finset ι → ℝ} {d : ℕ}

private def response (k : ℕ) :=
  8 * ((Complex.I * ((1/2:ℝ):ℂ))^k).im - ((Complex.I * ((1:ℝ):ℂ))^k).im

private theorem response_bd (k : ℕ) :
    |response k - if k = 1 then 3 else 0| ≤ if 5 ≤ k then (9:ℝ) else 0 := by
  by_cases hk : 5 ≤ k
  · rw [ite_eq_left hk, ite_eq_right (show k ≠ 1 by omega), sub_zero]
    have h (t : ℝ) (ht : |t| ≤ 1) : |((Complex.I * (t:ℂ))^k).im| ≤ 1 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact pow_le_one₀ (abs_nonneg _) ht
    unfold response
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    linarith [h (1/2) (by norm_num), h 1 (by norm_num)]
  interval_cases k <;> norm_num [response, pow_succ, Complex.mul_im, Complex.mul_re]

private theorem cancel_aux (he : Deg U a d) (hd : 0 < d) (x : ι → ℝ) :
    8 * (along U a x (Complex.I * ((1/2:ℝ):ℂ))).im -
        (along U a x (Complex.I * ((1:ℝ):ℂ))).im - 3 * part U a x 1 =
      ∑ k ∈ range (d+1), (response k - if k = 1 then 3 else 0) * part U a x k := by
  simp only [response, along_parts he, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_mul, ite_mul,
    sum_sub_distrib, sum_ite_eq', ite_eq_left (show 1 ∈ range (d+1) by simp [hd]), mul_sum]
  congr 1
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Cancel the cubic term using two bounded tests. The row maximum
is so small that fifth and higher degrees cost only a fourth moment. -/
theorem cancel_bound (hd : 0 < d) (hb : Bdd U a 1) (he : Deg U a d)
    {x : ι → ℝ} {m : ℝ} (hm : 0 ≤ m) (hx : ∀ i ∈ U, |x i| ≤ m)
    (ht : (d:ℝ)^6 * m ≤ 1) :
    |8 * (along U a x (Complex.I * ((1/2:ℝ):ℂ))).im -
        (along U a x (Complex.I * ((1:ℝ):ℂ))).im - 3 * part U a x 1| ≤
      18 * exp 2 * m^4 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : (d:ℝ)*m ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hd' (by norm_num : (6:ℕ) ≠ 0)) hm).trans ht
  rw [cancel_aux he hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range (d+1), (9 * (exp 2 * ((d:ℝ)*m)^5)) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (response_bd k) (abs_nonneg _))
      split
      · exact mul_le_mul_of_nonneg_left ((part_scaled hd hb he hm hx k).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hz ‹_›)
            (exp_pos _).le)) (by norm_num)
      · rw [zero_mul]; positivity
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ 2*(d:ℝ)*(9 * (exp 2 * ((d:ℝ)*m)^5)) := by gcongr; linarith
        _ = 18 * exp 2 * m^4 * ((d:ℝ)^6*m) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

variable [Fintype ι] [DecidableEq ι]

private theorem large_row (hb : Bdd U a 1) {x : ι → ℝ} {R : ℝ} (h : ∑ i ∈ U, (x i)^2 ≤ R)
    (P : ℝ) :
    |part U a x 1| ≤ P * mass U a + exp (-P) * (2 * exp R) := by
  let L (y : ι → Bool) := ∑ i ∈ U, x i * sign (y i)
  have he : (𝔼 y, (exp (L y) + exp (-(L y)))) ≤ 2 * exp R := by
    have hn := exp_linear U (fun i => -x i) (by simpa using h)
    simp only [neg_mul, sum_neg_distrib] at hn
    rw [expect_add_distrib, two_mul]
    exact add_le_add (exp_linear U x h) hn
  rw [linear_avg, Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [← Fintype.expect_eq_sum_div_card]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (exp_pos _).le))
  rw [mass, mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  have h1 := hb (sign ∘ y) (by simp)
  have h2 : |L y| ≤ P + exp (-P) * (exp (L y) + exp (-(L y))) := by
    have h3 := Real.add_one_le_exp (|L y| - P)
    rw [sub_eq_neg_add, exp_add] at h3
    have h4 : exp |L y| ≤ exp (L y) + exp (-(L y)) := by
      rcases le_total 0 (L y) with hh|hh
      · rw [abs_of_nonneg hh]; linarith [exp_pos (-(L y))]
      rw [abs_of_nonpos hh]; linarith [exp_pos (L y)]
    linarith [mul_le_mul_of_nonneg_left h4 (exp_pos (-P)).le]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans ?_
  rw [mul_add, mul_comm _ P]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) h1)

theorem large_row_scaled (hb : Bdd U a 1) {x : ι → ℝ} (h : ∑ i ∈ U, (x i)^2 ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) :
    |part U a x 1| ≤ 2*t * mass U a + 2 * exp (-(t^2)) := by
  have hp : 0 < t := by linarith
  have hr : ∑ i ∈ U, (t*x i)^2 ≤ t^2 := by
    simp only [mul_pow, ← mul_sum]
    exact mul_le_of_le_one_right (by positivity) h
  have hh := large_row hb hr (2*t^2)
  have he : part U a (fun i => t*x i) 1 = t * part U a x 1 := by
    rw [part_one, part_one, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he, abs_mul, abs_of_pos hp, ← mul_assoc (exp _) 2, mul_comm (exp _) 2, mul_assoc 2 (exp _),
    ← exp_add, show -(2*t^2) + t^2 = -(t^2) by ring] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right ht (exp_pos (-(t^2))).le]

def rowCost (d : ℕ) := 2 * √(24 * Real.log (d:ℝ) + 1) + 10 * exp 2

theorem rowCost_pos (hd : 0 < d) : 0 < rowCost d := by
  have := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  unfold rowCost
  positivity

theorem row_bound (hd : 0 < d) (hb : Bdd U a 1) (he : Deg U a d)
    {x : ι → ℝ} (h : ∑ i ∈ U, (x i)^2 ≤ 1) :
    |∑ i ∈ U, a {i} * x i| ≤ rowCost d * mass U a + 10 * exp 2 * ∑ i ∈ U, (x i)^4 := by
  rw [← part_one]
  have hp : (0:ℝ) < d := by positivity
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have he2 := Real.exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 2)
  have hov : 0 ≤ ∑ i ∈ U, (x i)^4 := by positivity
  have hm := mass_nn U a
  unfold rowCost
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst U
    rw [part_one, sum_empty, abs_zero]
    positivity
  obtain ⟨i,hi,hu⟩ := exists_max_image U (fun j => |x j|) hU
  have h4 : |x i|^4 ≤ ∑ i ∈ U, (x i)^4 := by
    rw [Even.pow_abs (by decide : Even 4)]
    exact single_le_sum (f := fun i => (x i)^4) (fun _ _ => by positivity) hi
  by_cases ht : (d:ℝ)^6 * |x i| ≤ 1
  · have hh := abs_le.mp (cancel_bound hd hb he (abs_nonneg _) hu ht)
    have h1 := abs_le.mp (along_bound U a x h 1 (by norm_num))
    have h2 := abs_le.mp (along_bound U a x h (1/2) (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h4 (exp_pos 2).le
    have h5 := mul_le_mul_of_nonneg_left he2 hm
    have h6 := mul_nonneg (Real.sqrt_nonneg (24 * Real.log (d:ℝ) + 1)) hm
    have h7 := mul_nonneg (exp_pos 2).le hov
    have h8 := mul_nonneg (exp_pos 2).le hm
    apply abs_le.mpr
    constructor <;> linarith
  have h9 : exp (-(24 * log (d:ℝ))) ≤ ∑ i ∈ U, (x i)^4 := by
    apply le_trans _ h4
    rw [exp_neg, show 24 * log (d:ℝ) = (24:ℕ) * log (d:ℝ) by norm_num,
      exp_nat_mul, exp_log hp, inv_le_iff_one_le_mul₀ (by positivity)]
    have hh := pow_le_pow_left₀ (by norm_num) (le_of_not_ge ht) 4
    rw [mul_pow, one_pow, ← pow_mul] at hh
    rw [mul_comm]; exact hh
  have ht1 := Real.one_le_sqrt.mpr (by linarith : 1 ≤ 24 * log (d:ℝ) + 1)
  refine (large_row_scaled hb h ht1).trans ?_
  rw [Real.sq_sqrt (by positivity)]
  apply add_le_add
  · gcongr; linarith [exp_pos 2]
  apply mul_le_mul _ ((exp_le_exp.mpr (by linarith)).trans h9) (by positivity)
    (by positivity)
  linarith [Real.add_one_le_exp 2]

end TruthMines.WalshGrowth
