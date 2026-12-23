module

public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.SingularIntegral

/-!
# The singular integral of the binary Goldbach problem

With `T(β) = ∑_{m ≤ N} e(β m)`, the integral of `T(β)² e(-n β)` over `|β| ≤ δ` is
`n + O(1 / δ + 1)` uniformly for `1 ≤ n ≤ N` (`norm_integral_linearExpSum_sq_sub_le`).

## References

* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.2.
-/

@[expose] public section

open Finset MeasureTheory
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The full integral of `T(β)² e(-n β)` counts the ordered pairs of positive integers with sum
`n ≤ N`. -/
theorem integral_linearExpSum_sq {N n : ℕ} (hn0 : 0 < n) (hn : n ≤ N) :
    ∫ β in (0 : ℝ)..1, linearExpSum N β ^ 2 * (𝐞 (-(β * n)) : ℂ) = (n : ℂ) - 1 := by
  have h1 : ∀ β, linearExpSum N β =
      ∑ m ∈ Ioc 0 N, (if m = 0 then (0 : ℂ) else 1) * (𝐞 (β * m) : ℂ) := fun β ↦ by
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_Ioc] at hm
    rw [ite_eq_right (by omega), one_mul]
  simp only [h1]
  rw [integral_sum_mul_fourierChar_pow (c := fun m ↦ if m = 0 then 0 else 1) (by simp) 2 hn]
  have h2 : ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 2)) n,
      ∏ i, (if x i = 0 then (0 : ℂ) else 1) =
      ∑ a ∈ range (n + 1), if a ∈ Ioo 0 n then (1 : ℂ) else 0 := by
    refine sum_nbij' (fun x ↦ x 0) (fun a ↦ ![a, n - a]) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_piAntidiag, Fin.sum_univ_two] at hx
      rw [mem_range]
      omega
    · intro a ha
      rw [mem_range] at ha
      rw [mem_piAntidiag, Fin.sum_univ_two]
      refine ⟨?_, fun i _ ↦ mem_univ i⟩
      simp only [Matrix.cons_val]
      omega
    · intro x hx
      rw [mem_piAntidiag, Fin.sum_univ_two] at hx
      ext i
      fin_cases i
      · rfl
      · change n - x 0 = x 1
        omega
    · intro a _
      rfl
    · intro x hx
      rw [mem_piAntidiag, Fin.sum_univ_two] at hx
      rw [Fin.prod_univ_two]
      by_cases h0 : x 0 = 0
      · simp [h0]
      · by_cases h3 : x 1 = 0
        · rw [ite_eq_left h3, mul_zero, ite_eq_right]
          rw [mem_Ioo]
          omega
        · rw [ite_eq_right h0, ite_eq_right h3, ite_eq_left (mem_Ioo.2 (by omega)), one_mul]
  rw [h2, sum_ite_mem, inter_eq_right.2 fun b hb ↦ by
    rw [mem_Ioo] at hb
    rw [mem_range]
    omega, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one, Nat.sub_zero, Nat.cast_sub (by omega)]
  simp

private theorem integral_sq_tail_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {g : ℝ → ℂ} (hg : ∀ β, ‖g β‖ ≤ ‖linearExpSum N β‖ ^ 2) {s : ℝ} (hs : |s| = 1) :
    ‖∫ β in δ..1 / 2, g (s * β)‖ ≤ 1 / (4 * δ) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc δ (1 / 2) := by
    rw [Set.uIcc_of_le hδ', Set.mem_Icc]
    intro h
    linarith [h.1]
  have hint : IntervalIntegrable (fun β : ℝ ↦ 1 / 4 * β ^ (-2 : ℤ)) volume δ (1 / 2) :=
    (intervalIntegral.intervalIntegrable_zpow (.inr h0)).const_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le hδ'
    (Filter.Eventually.of_forall fun β hβ ↦ ?_) hint).trans ?_
  · rw [Set.mem_Ioc] at hβ
    have hβ0 : 0 < β := hδ.trans hβ.1
    have h1 : |s * β| = β := by rw [abs_mul, hs, one_mul, abs_of_pos hβ0]
    have h2 : s * β ≠ 0 := by
      rw [← abs_pos, h1]
      exact hβ0
    refine (hg _).trans ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_linearExpSum_le_inv N h2 (by rw [h1]; exact hβ.2)) 2).trans (le_of_eq ?_))
    rw [h1, zpow_neg]
    norm_cast
    field_simp
    norm_num
  · rw [intervalIntegral.integral_const_mul, integral_zpow (.inr ⟨by norm_num, h0⟩)]
    norm_num
    have : 1 / (4 * δ) = 1 / 4 * δ⁻¹ := by field_simp
    linarith

/-- **The binary singular integral.** For every `n ≤ N`, the range `|β| ≤ δ` of the integral of
`T(β)² e(-n β)` gives the main term `n`, with an error that does not depend on `n`. -/
theorem norm_integral_linearExpSum_sq_sub_le {N n : ℕ} (hn0 : 0 < n) (hn : n ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ‖(∫ β in (-δ)..δ, linearExpSum N β ^ 2 * (𝐞 (-(β * n)) : ℂ)) - n‖ ≤ 1 / (2 * δ) + 1 := by
  set g : ℝ → ℂ := fun β ↦ linearExpSum N β ^ 2 * (𝐞 (-(β * n)) : ℂ) with hgdef
  have hgc : Continuous g := by
    have := continuous_linearExpSum N
    fun_prop
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := hgc.intervalIntegrable a b
  have hgn : ∀ β, ‖g β‖ ≤ ‖linearExpSum N β‖ ^ 2 := fun β ↦ by
    rw [hgdef]
    dsimp only
    rw [norm_mul, Circle.norm_coe, mul_one, norm_pow]
  have hper : Function.Periodic g 1 := by
    have h1 : ∀ (β : ℝ) (k : ℤ), (𝐞 ((β + 1) * k) : ℂ) = 𝐞 (β * k) := fun β k ↦ by
      rw [add_mul, one_mul, fourierChar_add_intCast]
    intro β
    simp only [hgdef, linearExpSum]
    have h3 := h1 β (-(n : ℤ))
    push_cast at h3
    rw [← mul_neg, ← mul_neg, h3]
    congr 2
    refine sum_congr rfl fun m _ ↦ ?_
    exact_mod_cast h1 β m
  have hfull : ∫ β in (-(1 / 2) : ℝ)..1 / 2, g β = (n : ℂ) - 1 := by
    have h1 := hper.intervalIntegral_add_eq (-(1 / 2)) 0
    rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at h1
    rw [h1, integral_linearExpSum_sq hn0 hn]
  have hsplit : ∫ β in (-δ)..δ, g β = (∫ β in (-(1 / 2) : ℝ)..1 / 2, g β) -
      (∫ β in δ..1 / 2, g (-1 * β)) - ∫ β in δ..1 / 2, g (1 * β) := by
    have h1 : ∫ β in δ..1 / 2, g (-1 * β) = ∫ β in (-(1 / 2) : ℝ)..(-δ), g β := by
      simp only [neg_one_mul]
      exact intervalIntegral.integral_comp_neg g
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hgi (-(1 / 2)) (-δ)) (hgi (-δ) δ)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hgi (-(1 / 2)) δ) (hgi δ (1 / 2))
    simp only [one_mul]
    rw [h1, ← h3, ← h2]
    ring
  have h1 := integral_sq_tail_le N hδ hδ' hgn (s := -1) (by simp)
  have h2 := integral_sq_tail_le N hδ hδ' hgn (s := 1) (by simp)
  have h3 : ‖(-1 : ℂ)‖ ≤ 1 := by simp
  rw [hsplit, hfull]
  calc _ = ‖(-1 : ℂ) - (∫ β in δ..1 / 2, g (-1 * β)) - ∫ β in δ..1 / 2, g (1 * β)‖ := by
        congr 1
        ring
    _ ≤ 1 + 1 / (4 * δ) + 1 / (4 * δ) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h3 h1)) h2)
    _ = _ := by
        field_simp
        ring

end TruthMines.Core.NumberTheory.Analytic
