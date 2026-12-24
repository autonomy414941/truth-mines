module

public import Mathlib.Analysis.Complex.Norm
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.ReciprocalSums

/-!
# Type I and type II exponential sums

The two estimates that Vaughan's identity needs, for `|α - a / q| ≤ 1 / q²` with `(a, q) = 1`:

* `norm_sum_log_mul_fourierChar_le`: a linear sum with logarithmic weights is at most `log M` times
  the bound for the unweighted sum;
* `norm_bilinear_sq_le`: Vinogradov's bilinear estimate for
  `∑_{M < m ≤ 2 M} ∑_{k ≤ D, m k ≤ N} x_m y_k e(α m k)` with arbitrary complex coefficients.

## References

* H. Davenport, *Multiplicative Number Theory*, §§24–25.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, §13.5.
-/

@[expose] public section

open Finset ComplexConjugate
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

private lemma sum_Ico_log_sub (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Ico 1 M, (Real.log (j + 1 : ℕ) - Real.log j) = Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; ring

/-- Abel summation with logarithmic weights from a uniform bound on suffix sums. -/
theorem norm_sum_log_mul_le (g : ℕ → ℂ) {R : ℝ} (M : ℕ)
    (hg : ∀ A, ‖∑ m ∈ Ioc A M, g m‖ ≤ R) :
    ‖∑ m ∈ Ioc 0 M, (Real.log m : ℂ) * g m‖ ≤ Real.log M * R := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h1 : ∑ m ∈ Ioc 0 M, (Real.log m : ℂ) * g m =
      ∑ j ∈ Ico 1 M, ((Real.log (j + 1 : ℕ) - Real.log j : ℝ) : ℂ) * ∑ m ∈ Ioc j M, g m := by
    have h2 : ∀ m ∈ Ioc 0 M, (Real.log m : ℂ) * g m =
        ∑ j ∈ Ico 1 M, if j < m then ((Real.log (j + 1 : ℕ) - Real.log j : ℝ) : ℂ) * g m
          else 0 := by
      intro m hm
      rw [mem_Ioc] at hm
      rw [← sum_Ico_log_sub m hm.1, Complex.ofReal_sum, sum_mul, ← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [mem_filter, mem_Ico]
      omega
    rw [sum_congr rfl h2, sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Ico] at hj
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [mem_filter, mem_Ioc]
    omega
  rw [h1, ← sum_Ico_log_sub M hM, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  rw [mem_Ico] at hj
  have h3 : 0 ≤ Real.log (j + 1 : ℕ) - Real.log j := by
    rw [sub_nonneg]
    exact Real.log_le_log (by exact_mod_cast hj.1) (by push_cast; linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
  exact mul_le_mul_of_nonneg_left (hg j) h3

/-- A linear exponential sum of length `M` with weights `log m`. -/
theorem norm_sum_log_mul_fourierChar_le (β : ℝ) (M : ℕ) :
    ‖∑ m ∈ Ioc 0 M, (Real.log m : ℂ) * (𝐞 (β * m) : ℂ)‖ ≤ Real.log M * recipBound M β := by
  refine norm_sum_log_mul_le (fun m ↦ (𝐞 (β * m) : ℂ)) M fun A ↦
    (norm_sum_fourierChar_le β A M).trans (recipBound_mono (Nat.cast_nonneg _) ?_ β)
  exact_mod_cast Nat.sub_le M A

private lemma norm_sum_mul_sq_le (s : Finset ℕ) (x z : ℕ → ℂ) :
    ‖∑ m ∈ s, x m * z m‖ ^ 2 ≤ (∑ m ∈ s, ‖x m‖ ^ 2) * ∑ m ∈ s, ‖z m‖ ^ 2 := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq s (fun m ↦ ‖x m‖) fun m ↦ ‖z m‖)
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
  exact sum_congr rfl fun m _ ↦ norm_mul _ _

private lemma fourierChar_mul_conj (α : ℝ) (m k l : ℕ) :
    (𝐞 (α * (m * k : ℕ)) : ℂ) * conj (𝐞 (α * (m * l : ℕ)) : ℂ) =
      𝐞 (α * ((k : ℝ) - l) * m) := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul]
  congr 2
  push_cast
  ring

/-- Orthogonality step: the mean square over `m` as a double sum over `k` and `l`. -/
private lemma sum_norm_sq_le (α : ℝ) (M D N : ℕ) (y : ℕ → ℂ) :
    ∑ m ∈ Ioc M (2 * M), ‖∑ k ∈ Ioc 0 D with m * k ≤ N, y k * (𝐞 (α * (m * k : ℕ)) : ℂ)‖ ^ 2 ≤
      ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, ‖y k‖ * ‖y l‖ * recipBound M (α * ((k : ℝ) - l)) := by
  have h1 : ((∑ m ∈ Ioc M (2 * M),
      ‖∑ k ∈ Ioc 0 D with m * k ≤ N, y k * (𝐞 (α * (m * k : ℕ)) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, y k * conj (y l) *
        ∑ m ∈ Ioc M (min (2 * M) (min (N / k) (N / l))), (𝐞 (α * ((k : ℝ) - l) * m) : ℂ) := by
    push_cast
    have h2 : ∀ m ∈ Ioc M (2 * M),
        ((‖∑ k ∈ Ioc 0 D with m * k ≤ N, y k * (𝐞 (α * (m * k : ℕ)) : ℂ)‖ : ℂ)) ^ 2 =
        ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, if m * k ≤ N ∧ m * l ≤ N then
          y k * conj (y l) * (𝐞 (α * ((k : ℝ) - l) * m) : ℂ) else 0 := by
      intro m _
      rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [sum_filter]
      split_ifs with hk
      · refine sum_congr rfl fun l _ ↦ ?_
        simp only [hk, true_and]
        split_ifs
        · rw [map_mul (starRingEnd ℂ), ← fourierChar_mul_conj]
          ring
        · rfl
      · simp [hk]
    have h3 := sum_congr (rfl : Ioc M (2 * M) = _) h2
    push_cast at h3
    rw [h3, sum_comm]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [mem_Ioc] at hk hl
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [mem_filter, mem_Ioc, le_min_iff, Nat.le_div_iff_mul_le hk.1,
      Nat.le_div_iff_mul_le hl.1]
    tauto
  have h4 : ∀ r : ℝ, r ≤ ‖(r : ℂ)‖ := fun r ↦ by
    rw [Complex.norm_real]
    exact Real.le_norm_self r
  refine (h4 _).trans ?_
  rw [h1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun l _ ↦ ?_))
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  refine mul_le_mul_of_nonneg_left ((norm_sum_fourierChar_le _ _ _).trans
    (recipBound_mono (Nat.cast_nonneg _) ?_ _)) (by positivity)
  exact_mod_cast (by omega : min (2 * M) (min (N / k) (N / l)) - M ≤ M)

/-- **Vinogradov's bilinear estimate** (Davenport, §§24–25). If `|α - a / q| ≤ 1 / q²` and
`(a, q) = 1`, then for all complex coefficients the type II sum over `M < m ≤ 2 M`, `k ≤ D`,
`m k ≤ N` satisfies
`|∑ x_m y_k e(α m k)|² ≤ ‖x‖² ‖y‖² (2 D / q + 1) (2 M + 2 q (1 + log q))`. -/
theorem norm_bilinear_sq_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (M D N : ℕ) (x y : ℕ → ℂ) :
    ‖∑ m ∈ Ioc M (2 * M), x m *
        ∑ k ∈ Ioc 0 D with m * k ≤ N, y k * (𝐞 (α * (m * k : ℕ)) : ℂ)‖ ^ 2 ≤
      (∑ m ∈ Ioc M (2 * M), ‖x m‖ ^ 2) * (∑ k ∈ Ioc 0 D, ‖y k‖ ^ 2) *
        ((2 * D / q + 1) * (2 * M + 2 * q * (1 + Real.log q))) := by
  refine (norm_sum_mul_sq_le _ _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_norm_sq_le α M D N y).trans ?_)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)
  set B := (2 * D / q + 1) * (2 * M + 2 * q * (1 + Real.log q)) with hB
  have h1 : ∀ k : ℕ, ∑ l ∈ Ioc 0 D, recipBound M (α * ((k : ℝ) - l)) ≤ B := by
    intro k
    refine le_trans (le_of_eq (sum_congr rfl fun l _ ↦ ?_))
      (sum_recipBound_le hq ha hα (Nat.cast_nonneg M) (-(α * k)) D)
    rw [← recipBound_neg]
    congr 1
    ring
  have h2 : ∀ k l : ℕ, recipBound M (α * ((k : ℝ) - l)) = recipBound M (α * ((l : ℝ) - k)) := by
    intro k l
    rw [← recipBound_neg]
    congr 1
    ring
  have h3 : ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, ‖y k‖ ^ 2 * recipBound M (α * ((k : ℝ) - l)) ≤
      (∑ k ∈ Ioc 0 D, ‖y k‖ ^ 2) * B := by
    rw [sum_mul]
    refine sum_le_sum fun k _ ↦ ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h1 k) (sq_nonneg _)
  have h4 : ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, ‖y l‖ ^ 2 * recipBound M (α * ((k : ℝ) - l)) =
      ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, ‖y k‖ ^ 2 * recipBound M (α * ((k : ℝ) - l)) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by rw [h2]
  have h5 : ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, ‖y k‖ * ‖y l‖ * recipBound M (α * ((k : ℝ) - l)) ≤
      (∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, ‖y k‖ ^ 2 * recipBound M (α * ((k : ℝ) - l)) +
        ∑ k ∈ Ioc 0 D, ∑ l ∈ Ioc 0 D, ‖y l‖ ^ 2 * recipBound M (α * ((k : ℝ) - l))) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun k _ ↦ ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun l _ ↦ ?_
    have h6 := recipBound_nonneg (Nat.cast_nonneg M) (α * ((k : ℝ) - l))
    nlinarith [mul_nonneg (sq_nonneg (‖y k‖ - ‖y l‖)) h6]
  rw [h4] at h5
  linarith

end TruthMines.Core.NumberTheory.Analytic
