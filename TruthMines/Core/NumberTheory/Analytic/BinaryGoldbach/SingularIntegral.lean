module

public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.SingularIntegral

/-!
# The singular integral of the binary Goldbach problem

With `T(β) = ∑_{m ≤ N} e(β m)`, for `0 < δ ≤ 1 / 2` the integral of `T(β)² e(-n β)` over `|β| ≤ δ`
is `n` up to `1 / (2 δ) + 1`, uniformly for `1 ≤ n ≤ N` (`norm_integral_linearExpSum_sq_sub_le`).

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
  simp only [linearExpSum_eq_sum_ite]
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

/-- **The binary singular integral.** For `0 < δ ≤ 1 / 2` and every `1 ≤ n ≤ N`, the range `|β| ≤ δ`
of the integral of `T(β)² e(-n β)` gives the main term `n`, with an error that does not depend on
`n`. -/
theorem norm_integral_linearExpSum_sq_sub_le {N n : ℕ} (hn0 : 0 < n) (hn : n ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ‖(∫ β in (-δ)..δ, linearExpSum N β ^ 2 * (𝐞 (-(β * n)) : ℂ)) - n‖ ≤ 1 / (2 * δ) + 1 := by
  have h1 := norm_integral_linearExpSum_pow_sub_le N n 0 hδ hδ'
  norm_num only [integral_linearExpSum_sq hn0 hn, pow_one] at h1
  have h2 : ‖((n : ℂ) - 1) - n‖ ≤ 1 := by simp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

end TruthMines.Core.NumberTheory.Analytic
