module

public import TruthMines.Results.ZetaMultiplicity.Frequencies
import Mathlib.Tactic.Linarith

/-! # Mean square of the short Dirichlet polynomial on the grid -/

@[expose] public noncomputable section

open Finset Real Filter
open scoped ComplexConjugate

namespace TruthMines.ZetaMultiplicity

private lemma phase_mul (x y t : ℝ) :
    phase x t * conj (phase y t) = phase (x - y) t := by
  rw [phase, phase, phase, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  congr 1
  ring

private lemma expand_poly (S : Finset ℕ) (b : ℕ → ℝ) (t : ℝ) :
    ‖poly S b t‖^2 = ∑ m ∈ S, ∑ n ∈ S,
      b m * b n * (phase (log m - log n) t).re := by
  have he := congrArg Complex.re (Complex.mul_conj' (poly S b t))
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
  rw [← he, poly, map_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.re_ofReal_mul, Complex.ofReal_mul, ← phase_mul]
  congr 1
  ring

variable {N : ℕ}

private lemma pair_le (b : ℕ → ℝ) (hN : 0 < N) (T : ℝ) (L m n : ℕ)
    (hm : m ∈ cutoff N) (hn : n ∈ cutoff N) :
    ∑ k ∈ range L, b m * b n * (phase (log m - log n) (grid N T k)).re ≤
      (if m = n then L * b m ^ 2 else 0) +
      (4 * mesh N * exp (32 * N)) * (b m ^ 2 + b n ^ 2) := by
  have h := mesh_pos hN
  by_cases hmn : m = n
  · subst n
    simp only [↓reduceIte, sub_self, phase, neg_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, Complex.one_re, mul_one, sum_const, card_range, nsmul_eq_mul, ← sq]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hmn, zero_add, ← mul_sum, ← Complex.re_sum]
  have hb : |b m * b n| ≤ b m ^ 2 + b n ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b m + b n), sq_nonneg (b m - b n)]
  apply (le_abs_self _).trans
  rw [abs_mul, mul_comm]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans
    (different_frequencies hN hm hn hmn T L)) hb (abs_nonneg _) (by positivity)

theorem mean_square (b : ℕ → ℝ) (hN : 0 < N) (T : ℝ) (L : ℕ) :
    ∑ k ∈ range L, ‖poly (cutoff N) b (grid N T k)‖ ^ 2 ≤
      (L + 8 * mesh N * exp (64 * N)) * (∑ m ∈ cutoff N, b m ^ 2) := by
  let S := cutoff N
  let B := 4 * mesh N * exp (32 * N)
  have he : ∀ m ∈ S,
      ∑ n ∈ S, ((if m = n then L * b m ^ 2 else 0) + B * (b m^2 + b n^2)) =
        L * b m ^ 2 + B * (S.card * b m ^ 2 + ∑ n ∈ S, b n ^ 2) := by
    intro m hm
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hm, ← mul_sum, sum_add_distrib, sum_const,
      nsmul_eq_mul]
  simp_rw [expand_poly]
  rw [sum_comm]
  calc
    _ ≤ ∑ m ∈ S, ∑ n ∈ S,
          ((if m = n then L * b m ^ 2 else 0) + B * (b m^2 + b n^2)) := by
      refine sum_le_sum fun m hm => ?_
      rw [sum_comm]
      exact sum_le_sum fun n hn => pair_le b hN T L m n hm hn
    _ = (L + 2 * B * S.card) * (∑ m ∈ S, b m ^ 2) := by
      rw [sum_congr rfl he, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
        ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (sum_nonneg fun _ _ => sq_nonneg _)
      have h := mesh_pos hN
      refine (mul_le_mul_of_nonneg_left (cutoff_size N) (by unfold B; positivity)).trans_eq ?_
      rw [show (64:ℝ) * N = 32 * N + 32 * N by ring, exp_add]
      unfold B
      ring

end TruthMines.ZetaMultiplicity
