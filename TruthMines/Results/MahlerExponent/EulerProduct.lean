module

public import TruthMines.Results.MahlerExponent.Digits
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A bound for the partition generating function
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Real

theorem finite_geometric {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (N : ℕ) :
    ∑ i ∈ range N, x^i ≤ (1-x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hx'), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

private theorem shifted_geometric {u : ℝ} (hu : 0 < u) (d : ℕ) :
    ∑ i ∈ range d, exp (-u * (i+1:ℝ)) ≤ 1/u := by
  rw [le_div_iff₀ hu, sum_mul]
  calc
    _ ≤ ∑ i ∈ range d, (exp (-u * i) - exp (-u * (i+1:ℝ))) := by
      refine sum_le_sum fun i _ => ?_
      rw [le_sub_iff_add_le, ← mul_one (exp (-u * (i+1:ℝ)))]
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp u)
        (exp_pos (-u * (i+1:ℝ))).le
      rw [← exp_add, show -u*((i:ℝ)+1)+u = -u*i by ring] at h
      linarith
    _ ≤ _ := by
      have hh := sum_range_sub (fun k : ℕ => exp (-u * k)) d
      simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, mul_zero, exp_zero,
        sum_sub_distrib] at hh
      rw [sum_sub_distrib]
      linarith [exp_pos (-u * d)]

private theorem log_slice {t : ℝ} (ht : 0 < t) (d k : ℕ) :
    ∑ i ∈ range d, exp (-t * (i+1:ℝ)) ^ (k+1) / (k+1:ℝ) ≤
      2/t * (1/(k+1:ℝ) - 1/(k+2:ℝ)) := by
  rw [← sum_div]
  have h (i : ℕ) : exp (-t * (i+1:ℝ)) ^ (k+1) = exp (-(t * (k+1:ℝ)) * (i+1:ℝ)) := by
    rw [← exp_nat_mul]
    push_cast
    congr 1; ring
  simp_rw [h]
  refine (div_le_div_of_nonneg_right (shifted_geometric (by positivity) _) (by positivity)).trans ?_
  field_simp
  linarith

theorem euler_log {t : ℝ} (ht : 0 < t) (d : ℕ) :
    ∑ i ∈ range d, -log (1 - exp (-t * (i+1:ℝ))) ≤ 2/t := by
  have hh (i : ℕ) : |exp (-t * (i+1:ℝ))| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have he := hasSum_sum (s := range d) fun i _ => hasSum_pow_div_log_of_abs_lt_one (hh i)
  apply le_of_tendsto' he.tendsto_sum_nat
  intro N
  refine (sum_le_sum (s := range N) fun i _ => log_slice ht d i).trans ?_
  rw [← mul_sum]
  have h := sum_range_sub (fun k : ℕ => 1/(k+1:ℝ)) N
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, show ∀ y : ℝ, y+1+1 = y+2 by
    intro y; ring, zero_add, div_one, sum_sub_distrib] at h
  apply mul_le_of_le_one_right (by positivity)
  rw [sum_sub_distrib]
  linarith [show 0 ≤ 1/(N+1:ℝ) by positivity]

theorem euler_bound {t : ℝ} (ht : 0 < t) (d : ℕ) :
    ∏ i : Fin d, (1 - exp (-t * (i.val+1:ℝ)))⁻¹ ≤ exp (2/t) := by
  have h (i : Fin d) : 0 < 1 - exp (-t * (i.val+1:ℝ)) := by
    rw [sub_pos, exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  rw [← log_le_log_iff (prod_pos fun i _ => inv_pos.mpr (h i)) (exp_pos _),
    log_prod (fun i _ => (inv_pos.mpr (h i)).ne'), log_exp]
  simp only [log_inv]
  rw [Fin.sum_univ_eq_sum_range (fun i => -log (1 - exp (-t * (i+1:ℝ))))]
  exact euler_log ht d

end TruthMines.Results.MahlerExponent
