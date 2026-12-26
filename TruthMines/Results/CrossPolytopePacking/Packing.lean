module

public import TruthMines.Results.CrossPolytopePacking.Translate
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-!
# An exponential upper bound for translative cross-polytope packing

The unit ℓ¹ ball in dimension `n` has volume `2^n / n!`. Placing its
centers in a box of side `L` only requires pairwise ℓ¹ distances at
least two. The box estimate is uniform over all such finite configurations.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

private lemma factorial_lb {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / exp 1)^n ≤ n.factorial := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply (log_le_log_iff (by positivity) hf).mp
  rw [log_pow, log_div hn'.ne' (exp_pos _).ne', log_exp, ← sum_log_eq_log_factorial]
  linarith only [le_sum_log_nat n]

private lemma rate_constant : 2 * 0.85173 * exp 0.10250 ≤ 0.69598 * exp 0.99762 := by
  have h : (2.4476 : ℝ) ≤ exp 0.89512 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ, Nat.factorial]
  rw [show (0.99762 : ℝ) = 0.89512 + 0.10250 by norm_num, exp_add]
  linarith only [exp_pos 0.10250, mul_le_mul_of_nonneg_right h (exp_pos 0.10250).le]

private lemma coefficient {s L : ℝ} {n : ℕ} (hs : 200000 ≤ s) (hL : s^2+1 ≤ n*L) (hl : 0 ≤ L) :
    2 * ((0.85172*s+1)*n*L + s^2+1) * exp 0.10250 ≤
      0.69598 * L * ((n : ℝ)/exp 1) * exp (log s + 1.99762) := by
  have hp : (0 : ℝ) < s := by linarith
  have hw : (0.85172*s+1)*n*L + s^2+1 ≤ 0.85173*s*n*L := by
    have h₁ : 2 ≤ 0.00001*s := by linarith
    linarith only [hL, mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n : ℝ)*L)]
  calc
    _ ≤ 2 * (0.85173*s*n*L) * exp 0.10250 := by gcongr
    _ = 2 * 0.85173 * exp 0.10250 * (s*n*L) := by ring
    _ ≤ 0.69598 * exp 0.99762 * (s*n*L) :=
      mul_le_mul_of_nonneg_right rate_constant (by positivity)
    _ = _ := by
      rw [exp_add, exp_log hp, show (1.99762 : ℝ) = 1 + 0.99762 by norm_num, exp_add]
      field_simp

private lemma pack {n : ℕ} {s L : ℝ} {X : Type} [Fintype X] {F : X → Fin n → ℕ}
    (h : Good s F) (hn : 0 < n) (hs : 200000 ≤ s) (hL : s^2+1 ≤ n*L) (hl : 0 ≤ L)
    (C : Finset (Fin n → ℝ)) (hC : ∀ p ∈ C, ∀ i, 0 ≤ p i ∧ p i ≤ L)
    (hd : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ ∑ i, |p i - q i|) :
    (#C : ℝ) * (2^n / n.factorial) ≤ (0.69598*L)^n := by
  have hp : 0 < s := by linarith
  have h' := box_count h hp (by simp [hn]) hl C hC hd
  rw [Fintype.card_fin, exp_nat_mul, mul_comm 0.10250, exp_nat_mul, ← mul_pow] at h'
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (log s + 1.99762)) n)
  calc
    _ = (#C : ℝ) * exp (log s + 1.99762)^n * 2^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (2 : ℝ)^n)
    _ = (2 * ((0.85172*s+1)*n*L + s^2+1) * exp 0.10250)^n := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ (0.69598 * L * ((n : ℝ)/exp 1) * exp (log s + 1.99762))^n :=
      pow_le_pow_left₀ (by positivity) (coefficient hs hL hl) _
    _ ≤ _ := by
      rw [mul_pow, mul_pow]
      gcongr
      exact factorial_lb hn

/-- The box estimate is uniform down to side lengths of order 1/n. -/
theorem cross_polytope_packing_proof :
    ∃ (N : ℕ) (D : ℝ), 0 < N ∧ 0 < D ∧
      ∀ n : ℕ, N ≤ n → ∀ L : ℝ, D ≤ n*L →
      ∀ C : Finset (Fin n → ℝ), (∀ p ∈ C, ∀ i, 0 ≤ p i ∧ p i ≤ L) →
        (∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ ∑ i, |p i - q i|) →
        (#C : ℝ) * (2^n / n.factorial) ≤ (0.69598*L)^n := by
  obtain ⟨S, N, _, hN, h⟩ := codes
  let s := max S 200000
  refine ⟨N, s^2+1, hN, by positivity, ?_⟩
  intro n hn L hL C hC hd
  have hl : 0 < L := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity : 0 < s^2+1) hL) (by positivity)
  obtain ⟨X, _, F, hF⟩ := h (ι := Fin n) (by simpa) s (le_max_left ..)
  exact pack hF (hN.trans_le hn) (le_max_right ..) hL hl.le C hC hd

end TruthMines.Results.CrossPolytopePacking
