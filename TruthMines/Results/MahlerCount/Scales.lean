module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter

/-!
# Choosing an economical radial threshold by summing over scales
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def scale (N j : ℕ) := N^(2^j)

variable {N d J : ℕ}

theorem scale_lower (N j : ℕ) : N ≤ scale N j :=
  Nat.le_self_pow (pow_ne_zero _ (by decide)) _

theorem scale_upper (hN : 0 < N) (hd : N^(9*2^J) ≤ d) {j : ℕ} (hj : j < J) :
    (scale N j)^9 ≤ d := by
  rw [scale, ← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_right hN (Nat.mul_le_mul_left 9
    (Nat.pow_le_pow_right (by decide) hj.le))).trans hd

private theorem threshold_sum (hN : 1 ≤ N) (J : ℕ) :
    ∑ j ∈ range J, Real.log (scale N j) ≤ Real.log (scale N J) := by
  induction J with
  | zero =>
    simp only [sum_range_zero]
    exact Real.log_nonneg (by exact_mod_cast hN.trans (scale_lower N 0))
  | succ J ih =>
    rw [sum_range_succ, show scale N (J+1) = scale N J ^ 2 by simp [scale, pow_succ, pow_mul],
      Nat.cast_pow, Real.log_pow]
    push_cast
    linarith

private theorem threshold_budget (hN : 1 ≤ N) (x : ℂ) (d J : ℕ) :
    (∑ j ∈ range J, if (scale N j:ℝ) < ‖x‖^d then Real.log (scale N j) else 0)
      ≤ 2 * d * Real.log (max 1 ‖x‖) := by
  induction J with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (le_max_left ..))
  | succ J ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have hpos : (1:ℝ) ≤ scale N J := by exact_mod_cast hN.trans (scale_lower N J)
      have hh := Real.log_le_log (zero_lt_one.trans_le hpos)
        (h.le.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) d))
      rw [Real.log_pow] at hh
      have ha : (∑ j ∈ range J, if (scale N j:ℝ) < ‖x‖^d then Real.log (scale N j) else 0)
          ≤ Real.log (scale N J) := by
        apply le_trans _ (threshold_sum hN J)
        refine sum_le_sum fun i _ => ?_
        split_ifs
        · exact le_rfl
        exact Real.log_nonneg (by exact_mod_cast hN.trans (scale_lower N i))
      linarith
    · simpa only [add_zero] using ih

theorem economy {T : ℝ} (hN : 1 ≤ N) (hJ : 0 < J)
    {z : Fin d → ℂ} (ht : ∏ i, max 1 ‖z i‖ ≤ T) :
    ∃ j < J, ((large z (scale N j)).card:ℝ) * Real.log (scale N j) ≤
      2 * d * Real.log T / J := by
  have he (j : ℕ) : ((large z (scale N j)).card:ℝ) * Real.log (scale N j) =
      ∑ i, if (scale N j:ℝ) < ‖z i‖^d then Real.log (scale N j) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have hp : ∀ i ∈ (univ : Finset (Fin d)), 0 < max 1 ‖z i‖ :=
    fun i _ => zero_lt_one.trans_le (le_max_left ..)
  have hl := Real.log_le_log (prod_pos hp) ht
  rw [Real.log_prod (fun i hi => (hp i hi).ne')] at hl
  have h : (∑ j ∈ range J,
      ((large z (scale N j)).card:ℝ) * Real.log (scale N j)) ≤ 2*d*Real.log T := by
    simp_rw [he]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(d:ℝ)))
    rw [mul_sum]
    exact sum_le_sum fun i _ => threshold_budget hN _ _ _
  have hj : (J:ℝ) ≠ 0 := by positivity
  obtain ⟨j, hmem, hj'⟩ := exists_le_of_sum_le (s := range J)
    (f := fun j => ((large z (scale N j)).card:ℝ) * Real.log (scale N j))
    (g := fun _ => 2 * d * Real.log T / J) (nonempty_range_iff.mpr hJ.ne')
    (by simpa [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hj] using h)
  exact ⟨j, mem_range.mp hmem, hj'⟩

end TruthMines.Results.MahlerCount
