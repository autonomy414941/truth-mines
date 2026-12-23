module

public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.SingularIntegral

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
  have h2 : ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 2)) n, ∏ i, (if x i = 0 then (0 : ℂ) else 1) =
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

end TruthMines.Core.NumberTheory.Analytic
