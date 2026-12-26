module

public import TruthMines.Results.HybridDensity.WeightSeries
public import TruthMines.Results.HybridDensity.ZetaScale
import Mathlib.Analysis.Complex.Basic

/-! # The mass of the multiplicative weight -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open Complex DirichletCharacter Finset

private theorem weight_series_bound {u h : ℝ} (hu : 0 < u) (hh : 0 < h) (N : ℕ) :
    ∑ n ∈ Icc 1 N, weight h n / (n:ℝ) ^ (1+u) ≤
      ‖riemannZeta (1 + (u:ℂ))‖ * ‖(riemannZeta (1 + ((u+h:ℝ):ℂ)))⁻¹‖ := by
  let χ : DirichletCharacter ℂ 1 := 1
  let f := LSeries.term (rows χ h) (1 + (u:ℂ))
  have hsum : HasSum f (riemannZeta (1 + (u:ℂ)) * (riemannZeta (1 + ((u+h:ℝ):ℂ)))⁻¹) := by
    have ht := rows_series χ hh (s := 1 + (u:ℂ)) (by simp [hu])
    rw [LFunction_modOne_eq, div_eq_mul_inv, add_assoc, ← ofReal_add] at ht
    exact ht
  have he (n : ℕ) : (f n).re = weight h n / (n:ℝ) ^ (1+u) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f,Real.zero_rpow (by positivity : (1+u) ≠ 0)]
    unfold f
    rw [LSeries.term_of_ne_zero hn,rows_apply χ h hn, show χ n = 1 from
      MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ← ofReal_natCast,← ofReal_one,
      ← ofReal_add,← ofReal_cpow (Nat.cast_nonneg _), ← ofReal_div,ofReal_re]
  have hr := Complex.hasSum_re hsum
  simp_rw [he] at hr
  rw [← norm_mul]
  refine (hr.summable.sum_le_tsum (Icc 1 N) (fun n _ =>
    div_nonneg (weight_pos hh n).le (by positivity))).trans ?_
  rw [hr.tsum_eq]
  exact re_le_norm _

theorem log_power_bound {N n : ℕ} {B L : ℝ} (hn : n ∈ Icc 1 N)
    (hL : 0 < L) (hN : Real.log N ≤ B * L) : (n:ℝ) ^ (1/L) ≤ Real.exp B := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hl
  have h : Real.log n ≤ B * L := (Real.log_le_log hp (by exact_mod_cast hu)).trans hN
  rw [Real.rpow_def_of_pos hp,Real.exp_le_exp,← mul_div_assoc, mul_one,div_le_iff₀ hL]
  exact h

theorem weight_mass (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U L h : ℝ, 1 ≤ U → 1 ≤ L → 0 < h → h * L ≤ U →
      ∀ N : ℕ, Real.log N ≤ B * L → ∑ n ∈ Icc 1 N, weight h n / n ≤ C * U := by
  obtain ⟨C,hC,hz⟩ := zeta_inv_bound
  have hc : 0 < C := by linarith
  refine ⟨max 1 (Real.exp B * 162 * C * 2),le_max_left _ _,fun U L h hU hL hh hhl N hN => ?_⟩
  have hL0 : 0 < L := by linarith
  have hu : 0 < 1/L := by positivity
  have hu' : 1/L ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hL
  have hratio : 1/L + h ≤ 1/L * (2 * U) := by
    field_simp
    linarith
  have hs : 1/L * ‖riemannZeta (1 + ((1/L:ℝ):ℂ))‖ ≤ 162 := zeta_upper hu hu'
  have hup := (hz _ (add_pos hu hh)).trans (mul_le_mul_of_nonneg_left hratio hc.le)
  calc
    _ ≤ Real.exp B * ∑ n ∈ Icc 1 N, weight h n / (n:ℝ) ^ (1+1/L) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      have hw := weight_pos hh n
      rw [Real.rpow_add hn',Real.rpow_one]
      field_simp
      exact log_power_bound hn hL0 hN
    _ ≤ Real.exp B * (‖riemannZeta (1 + ((1/L:ℝ):ℂ))‖ * (C * (1/L * (2*U)))) := by
      exact mul_le_mul_of_nonneg_left ((weight_series_bound hu hh N).trans
        (mul_le_mul_of_nonneg_left hup (norm_nonneg _))) (Real.exp_pos _).le
    _ = Real.exp B * (1/L * ‖riemannZeta (1 + ((1/L:ℝ):ℂ))‖) * C * 2 * U := by ring
    _ ≤ Real.exp B * 162 * C * 2 * U := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end TruthMines.Results.HybridDensity.LogFree
