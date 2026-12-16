module

public import TruthMines.WalshGrowth.Levels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Bounded complex product tests for rows of coefficients
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem independent {K : Type*} [Field K] [CharZero K] (U : Finset ι) (f : ι → Bool → K) :
    (𝔼 y : ι → Bool, ∏ i ∈ U, f i (y i)) = ∏ i ∈ U, (f i true + f i false)/2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [refresh i, prod_insert hi, ← ih, mul_expect]
    refine expect_congr rfl fun y _ => ?_
    have h (b : Bool) : ∏ j ∈ insert i U, f j (Function.update y i b j) =
        f i b * ∏ j ∈ U, f j (y j) := by
      rw [prod_insert hi, Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [bool_avg, h, h]
    ring

def test (U : Finset ι) (x : ι → ℝ) (z : ℂ) (y : ι → Bool) : ℂ :=
  ∏ i ∈ U, (1 + z * (x i : ℂ) * (sign (y i) : ℂ))

theorem test_eval (U : Finset ι) (a : Finset ι → ℝ) (x : ι → ℝ) (z : ℂ) :
    along U a x z =
    𝔼 y : ι → Bool, (poly U a (sign ∘ y) : ℂ) * test U x z y := by
  unfold along poly
  simp only [Complex.ofReal_sum, sum_mul]
  rw [expect_sum_comm]
  refine sum_congr rfl fun S hS => ?_
  let f (i : ι) (b : Bool) : ℂ :=
    (if i ∈ S then (sign b : ℂ) else 1) * (1 + z * (x i : ℂ) * (sign b : ℂ))
  have hs : ∀ i, (f i true + f i false) / 2 = if i ∈ S then z * (x i:ℂ) else 1 := by
    intro i
    by_cases h : i ∈ S <;> simp [h, f, sign] <;> ring
  have he (y : ι → Bool) :
      ((a S * ∏ i ∈ S, (sign ∘ y) i : ℝ) : ℂ) * test U x z y =
        (a S:ℂ) * ∏ i ∈ U, f i (y i) := by
    unfold f
    rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hS)]
    simp [test, mul_assoc]
  simp_rw [he]
  rw [← mul_expect, independent]
  simp_rw [hs]
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hS)]

omit [DecidableEq ι] [Fintype ι] in
theorem test_bound (U : Finset ι) (x : ι → ℝ) (h : ∑ i ∈ U, (x i)^2 ≤ 1)
    (t : ℝ) (ht : |t| ≤ 1) (y : ι → Bool) :
    ‖test U x (Complex.I * t) y‖ ≤ exp 1 := by
  rw [test, norm_prod]
  calc
    _ ≤ ∏ i ∈ U, exp ((x i)^2) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      let r := t*x i*sign (y i)
      have hr : r^2 ≤ (x i)^2 := by
        have ha : |r| ≤ |x i| := by
          simp only [r, abs_mul, abs_sign, mul_one]
          exact mul_le_of_le_one_left (abs_nonneg _) ht
        nlinarith [sq_abs r, sq_abs (x i), pow_le_pow_left₀ (abs_nonneg _) ha 2]
      have he : ‖1 + Complex.I * (r:ℂ)‖^2 = 1 + r^2 := by
        rw [Complex.sq_norm]; simp [Complex.normSq_apply, sq]
      rw [show Complex.I * (t:ℂ) * x i * sign (y i) = Complex.I * (r:ℂ) by
        unfold r; push_cast; ring]
      apply le_trans _ (Real.add_one_le_exp _)
      nlinarith [sq_nonneg ((x i)^2)]
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr h

theorem exp_linear (U : Finset ι) (x : ι → ℝ) {R : ℝ} (h : ∑ i ∈ U, (x i)^2 ≤ R) :
    (𝔼 y : ι → Bool, exp (∑ i ∈ U, x i * sign (y i))) ≤ exp R := by
  simp_rw [exp_sum]
  rw [independent U (fun i b => exp (x i * sign b))]
  calc
    _ ≤ ∏ i ∈ U, exp ((x i)^2) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      simp only [sign, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg]
      rw [← Real.cosh_eq]
      exact (Real.cosh_le_exp_half_sq _).trans (exp_le_exp.mpr (by nlinarith))
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr h

theorem poly_avg (U : Finset ι) (a : Finset ι → ℝ) :
    (𝔼 y, poly U a (sign ∘ y)) = a ∅ := by
  induction U using Finset.induction_on with
  | empty => simp [poly]
  | @insert i U hi ih =>
    rw [refresh i, ← ih]
    refine expect_congr rfl fun y _ => ?_
    rw [bool_avg, poly_sign _ _ hi, poly_sign _ _ hi]
    simp only [sign, Bool.false_eq_true, ↓reduceIte]
    ring

theorem poly_single_avg (U : Finset ι) (a : Finset ι → ℝ) {i : ι} (hi : i ∈ U) :
    (𝔼 y, poly U a (sign ∘ y) * sign (y i)) = a {i} := by
  have hn := notMem_erase i U
  have he := poly_avg (U.erase i) (fun S => a (insert i S))
  rw [refresh i]
  conv_lhs => arg 2; ext; arg 2; ext; lhs; arg 1; rw [← insert_erase hi]
  refine Eq.trans (expect_congr rfl fun y _ => ?_) he
  rw [bool_avg, poly_sign _ _ hn, poly_sign _ _ hn, Function.update_self, Function.update_self]
  simp only [sign, Bool.false_eq_true, ↓reduceIte]
  ring

theorem linear_avg (U : Finset ι) (a : Finset ι → ℝ) (x : ι → ℝ) :
    part U a x 1 = 𝔼 y, poly U a (sign ∘ y) * ∑ i ∈ U, x i * sign (y i) := by
  simp only [part_one, mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← poly_single_avg U a hi, expect_mul]
  exact expect_congr rfl fun _ _ => by ring

def mass (U : Finset ι) (a : Finset ι → ℝ) :=
  𝔼 y, |poly U a (sign ∘ y)|

theorem mass_nn (U : Finset ι) (a : Finset ι → ℝ) : 0 ≤ mass U a :=
  expect_nonneg fun _ _ => abs_nonneg _

theorem along_bound (U : Finset ι) (a : Finset ι → ℝ) (x : ι → ℝ)
    (h : ∑ i ∈ U, (x i)^2 ≤ 1) (t : ℝ) (ht : |t| ≤ 1) :
    |(along U a x (Complex.I * t)).im| ≤ mass U a * exp 1 := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [test_eval, mass, expect_mul, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))
    (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (test_bound U x h t ht y) (abs_nonneg _)

end TruthMines.WalshGrowth
