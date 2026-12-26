module

public import TruthMines.Results.SparseLehmer.Energy

/-!
# A weighted prime star

One distinguished layer is paired with all the prime layers. We record
the quadratic form inequality with a uniform error `U`, an additional
diagonal bound `D`, and a saving `L` on each distinguished pair.
-/

@[expose] public section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Finset

variable {ι : Type*} {s : Finset ι} {S : Finset ℕ} {f : ℕ → ι → ℂ}

private lemma star_positive (hS : 1 ∉ S)
    (hf : ∀ i ∈ insert 1 S, ∀ x ∈ s, ‖f i x‖ < 1) (w : ℝ) :
    0 ≤ w ^ 2 * energy s (f 1) (f 1) + 2 * w * (∑ p ∈ S, energy s (f p) (f 1)) +
      ∑ p ∈ S, ∑ q ∈ S, energy s (f p) (f q) := by
  let W := fun i : ℕ ↦ if i = 1 then w else 1
  have hw (i : ℕ) (hi : i ∈ S) : W i = 1 :=
    ite_eq_right (show ¬i = 1 from fun h ↦ hS (h ▸ hi))
  have h := weighted_energy_nonneg s (insert 1 S) f W hf
  rw [sum_insert hS, sum_insert hS, show W 1 = w by simp [W]] at h
  have he : ∑ j ∈ S, w * W j * energy s (f 1) (f j) =
      w * ∑ p ∈ S, energy s (f p) (f 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp ↦ by rw [hw p hp, mul_one, energy_symm]
  have he' : ∑ i ∈ S, ∑ j ∈ insert 1 S, W i * W j * energy s (f i) (f j) =
      w * (∑ p ∈ S, energy s (f p) (f 1)) + ∑ p ∈ S, ∑ q ∈ S, energy s (f p) (f q) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_insert hS, hw p hp, one_mul, show W 1 = w by simp [W]]
    congr 1
    exact sum_congr rfl fun q hq ↦ by rw [hw q hq, one_mul, one_mul]
  rw [he, he'] at h
  linarith

theorem star_bound (hS : 1 ∉ S) (hf : ∀ i ∈ insert 1 S, ∀ x ∈ s, ‖f i x‖ < 1)
    {w U D L : ℝ} (hw : 0 ≤ w)
    (hbase : energy s (f 1) (f 1) ≤ U + D)
    (hprime : ∀ p ∈ S, energy s (f p) (f 1) ≤ U - L)
    (hdiag : ∀ p ∈ S, energy s (f p) (f p) ≤ U + D)
    (hcross : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → energy s (f p) (f q) ≤ U) :
    2 * w * #S * L ≤ (w + #S) ^ 2 * U + (w ^ 2 + #S) * D := by
  have h := star_positive hS hf w
  have hrow (p : ℕ) (hp : p ∈ S) : ∑ q ∈ S, energy s (f p) (f q) ≤ #S * U + D := by
    calc
      _ ≤ ∑ q ∈ S, (U + if p = q then D else 0) := by
        refine sum_le_sum fun q hq ↦ ?_
        split_ifs with he
        · subst q; exact hdiag p hp
        · rw [add_zero]; exact hcross p hp q hq he
      _ = _ := by simp [sum_add_distrib, nsmul_eq_mul, hp]
  have ht := sum_le_sum hrow
  have hc := sum_le_sum hprime
  rw [sum_const, nsmul_eq_mul] at ht hc
  linarith [mul_le_mul_of_nonneg_left hbase (sq_nonneg w),
    mul_le_mul_of_nonneg_left hc hw]

/-- These constants leave room for the archimedean error and the integer
rounding in the prime count. -/
theorem star_contradiction {m N L : ℝ} (hm : 1 ≤ m) (hL : 0 < L)
    (hN : m ^ 2 / 16 ≤ N)
    (h : 2 * (N / m) * N * L ≤ (N / m + N) ^ 2 * (L / (20 * m)) +
      ((N / m) ^ 2 + N) * (m * L / 40)) : False := by
  have hm0 : 0 < m := by linarith
  have hN0 : 0 < N := by nlinarith
  have h₁ : (N / m + N) ^ 2 ≤ 4 * N ^ 2 := by
    have hu := div_le_self hN0.le hm
    have hv := pow_le_pow_left₀ (by positivity : 0 ≤ N / m + N)
      (by linarith : N / m + N ≤ 2 * N) 2
    linarith
  have h₂ : (N / m) ^ 2 + N ≤ 17 * (N / m) ^ 2 := by
    have hb : N * m ^ 2 ≤ 16 * N ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hN hN0.le]
    rw [div_pow]
    field_simp
    linarith
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  field_simp at h'
  linarith

end TruthMines.Results.SparseLehmer
