module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A weighted first moment inequality

Dualising against phases keeps an absolute first moment on the sample
side. This will also let us reflect that moment under a contour integral.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Finset Complex
open scoped ComplexConjugate

variable {ι κ : Type*}

private theorem weighted_schwarz (S : Finset κ) (a b : κ → ℂ) {w : κ → ℝ}
    (hw : ∀ n ∈ S, 0 ≤ w n) :
    ‖∑ n ∈ S, a n * b n * w n‖ ^ 2 ≤
      (∑ n ∈ S, ‖a n‖ ^ 2 * w n) * ∑ n ∈ S, ‖b n‖ ^ 2 * w n := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n hn => mul_nonneg (sq_nonneg _) (hw n hn))
    (fun n hn => mul_nonneg (sq_nonneg _) (hw n hn)) (fun n hn => ?_)
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n hn)]
  exact le_of_eq (by ring)

private theorem gram_energy (S : Finset κ) (J : Finset ι) (v : ι → κ → ℂ)
    {c : ι → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) {w : κ → ℝ} (hw : ∀ n ∈ S, 0 ≤ w n) :
    (∑ n ∈ S, ‖∑ j ∈ J, c j * v j n‖ ^ 2 * w n) ≤
      ∑ j ∈ J, ∑ l ∈ J, ‖∑ n ∈ S, v j n * conj (v l n) * w n‖ := by
  let b (n : κ) := ∑ j ∈ J, c j * v j n
  have hsum : 0 ≤ ∑ n ∈ S, ‖b n‖ ^ 2 * w n :=
    sum_nonneg (fun n hn => mul_nonneg (sq_nonneg _) (hw n hn))
  have he : ((∑ n ∈ S, ‖b n‖ ^ 2 * w n : ℝ) : ℂ) =
      ∑ j ∈ J, ∑ l ∈ J, c j * conj (c l) * (∑ n ∈ S, v j n * conj (v l n) * w n) := by
    simp only [ofReal_sum, ofReal_mul, ofReal_pow, ← Complex.conj_mul', b, map_sum, map_mul,
      sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro n _
    ring
  change (∑ n ∈ S, ‖b n‖ ^ 2 * w n) ≤ _
  rw [← abs_of_nonneg hsum, ← Real.norm_eq_abs, ← Complex.norm_real, he]
  refine norm_sum_le_of_le _ (fun j _ => norm_sum_le_of_le _ (fun l _ => ?_))
  rw [norm_mul, norm_mul, norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right (norm_nonneg _) (hc l)).trans (hc j))

theorem gram_firstMoment (S : Finset κ) (J : Finset ι) (a : κ → ℂ) (v : ι → κ → ℂ)
    {w : κ → ℝ} (hw : ∀ n ∈ S, 0 ≤ w n) :
    (∑ j ∈ J, ‖∑ n ∈ S, a n * v j n * w n‖) ^ 2 ≤
      (∑ n ∈ S, ‖a n‖ ^ 2 * w n) *
        ∑ j ∈ J, ∑ l ∈ J, ‖∑ n ∈ S, v j n * conj (v l n) * w n‖ := by
  let y (j : ι) := ∑ n ∈ S, a n * v j n * w n
  let c (j : ι) := (‖y j‖ : ℂ) / y j
  have hc (j : ι) : ‖c j‖ ≤ 1 := by
    unfold c
    rw [norm_div, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    rcases eq_or_ne ‖y j‖ 0 with h | h
    · simp [h]
    · exact (div_self h).le
  have he : ((∑ j ∈ J, ‖y j‖ : ℝ) : ℂ) =
      ∑ n ∈ S, a n * (∑ j ∈ J, c j * v j n) * w n := by
    have he' (j : ι) : (‖y j‖ : ℂ) = c j * y j := by
      by_cases h : y j = 0
      · simp [h]
      · exact (div_mul_cancel₀ _ h).symm
    rw [ofReal_sum]
    simp_rw [he']
    simp only [y, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun n _ => sum_congr rfl (fun j _ => by ring))
  change (∑ j ∈ J, ‖y j‖) ^ 2 ≤ _
  have hsum := sum_nonneg (s := J) (fun j _ => norm_nonneg (y j))
  rw [← abs_of_nonneg hsum, ← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact (weighted_schwarz _ _ _ hw).trans
    (mul_le_mul_of_nonneg_left (gram_energy S J v hc hw)
      (sum_nonneg (fun n hn => mul_nonneg (sq_nonneg _) (hw n hn))))

end TruthMines.Results.HybridDensity

