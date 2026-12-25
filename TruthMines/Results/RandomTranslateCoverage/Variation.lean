module

public import TruthMines.Results.RandomTranslateCoverage.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform variation bounds for a sampled shift set

Each shift other than b meets at most J points of P + b. The excluded
shift b can only change the second sum. These estimates give both the
bounded differences constant and the mesh for a deterministic finite net.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset
open scoped Pointwise

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P S : Finset (ZMod N)) (b : ZMod N)

/-- Nonzero differences have multiplicity at most J. -/
def DifferenceBound (P : Finset (ZMod N)) (J : ℝ) : Prop :=
  ∀ b c : ZMod N, c ≠ b → ((P.filter fun a => a + b - c ∈ P).card : ℝ) ≤ J

private lemma norm_discrepancy_sub {k r s : ℝ} (hk : 0 < k) {R : Finset (ZMod N)} {z w : ℂ}
    (h₁ : ‖(∑ a ∈ P, (W (a + b) : ℂ) * z ^ hits P (S.erase b) (a + b)) -
             ∑ a ∈ P, (W (a + b) : ℂ) * w ^ hits P (R.erase b) (a + b)‖ ≤ r)
    (h₂ : ‖(∑ x, (W x : ℂ) * z ^ hits P S x) -
             ∑ x, (W x : ℂ) * w ^ hits P R x‖ ≤ s) :
    ‖discrepancy W P S b k z - discrepancy W P R b k w‖ ≤
      (r + P.card * (s / N)) / k := by
  rw [discrepancy, discrepancy, ← sub_div, sub_sub_sub_comm, ← mul_sub, ← sub_div,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  refine div_le_div_of_nonneg_right (norm_sub_le_of_le h₁ ?_) hk.le
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  gcongr

omit [NeZero N] in
lemma hits_insert_of_outside {x c : ZMod N} (hc : x - c ∉ P) :
    hits P (insert c S) x = hits P S x := by
  rw [hits_swap, hits_swap P S, hits, hits]
  simp [filter_insert, hc]

omit [NeZero N] in
private lemma norm_test_change (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (c x : ZMod N) :
    ‖(W x : ℂ) * z ^ hits P (insert c S) x - (W x : ℂ) * z ^ hits P S x‖ ≤
      if x - c ∈ P then (2 : ℝ) else 0 := by
  by_cases hc : x - c ∈ P
  · have h (n : ℕ) : ‖(W x : ℂ) * z ^ n‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW x).1, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (hW x).2).trans
        (pow_le_one₀ (norm_nonneg _) hz)
    rw [ite_eq_left hc]
    exact (norm_sub_le_of_le (h _) (h _)).trans (by norm_num)
  · simp [hc, hits_insert_of_outside P S hc]

omit [NeZero N] in
private lemma change_local (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {J : ℝ} (hj : 0 ≤ J) (hd : DifferenceBound P J)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (c : ZMod N) :
    ‖(∑ a ∈ P, (W (a + b) : ℂ) * z ^ hits P ((insert c S).erase b) (a + b)) -
      ∑ a ∈ P, (W (a + b) : ℂ) * z ^ hits P (S.erase b) (a + b)‖ ≤ 2 * J := by
  by_cases he : c = b
  · subst c
    have h : (insert b S).erase b = S.erase b := by ext; simp
    rw [h, sub_self, norm_zero]
    positivity
  rw [erase_insert_of_ne he, ← sum_sub_distrib]
  refine (norm_sum_le_of_le P (fun a _ =>
    norm_test_change W P (S.erase b) hW hz c (a + b))).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hd b c he) (by norm_num)

private lemma change_global (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (c : ZMod N) :
    ‖(∑ x, (W x : ℂ) * z ^ hits P (insert c S) x) -
      ∑ x, (W x : ℂ) * z ^ hits P S x‖ ≤ 2 * P.card := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le univ (fun x _ => norm_test_change W P S hW hz c x)).trans ?_
  rw [← Equiv.sum_comp (Equiv.addRight c)]
  simp [mul_comm]

/-- Changing the inclusion of a single shift in a sample. -/
theorem discrepancy_insert (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {k J : ℝ} (hk : 0 < k) (hj : 0 ≤ J) (hd : DifferenceBound P J)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (c : ZMod N) :
    ‖discrepancy W P (insert c S) b k z - discrepancy W P S b k z‖ ≤
      (2 * J + P.card * (2 * (P.card : ℝ) / N)) / k :=
  norm_discrepancy_sub W P (insert c S) b hk
    (change_local W P S b hW hj hd hz c) (change_global W P S hW hz c)

private lemma power_diff {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (j : ℕ) :
    ‖z ^ j - w ^ j‖ ≤ j * ‖z - w‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show z ^ (j + 1) - w ^ (j + 1) = z * (z ^ j - w ^ j) + w ^ j * (z - w) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

private lemma weighted_power_diff {ι : Type} (A : Finset ι) (f : ι → ℝ) (r : ι → ℕ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(∑ i ∈ A, (f i : ℂ) * z ^ r i) - ∑ i ∈ A, (f i : ℂ) * w ^ r i‖ ≤
      (∑ i ∈ A, (r i : ℝ)) * ‖z - w‖ := by
  rw [← sum_sub_distrib, sum_mul]
  apply norm_sum_le_of_le
  intro i _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf i).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf i).2).trans (power_diff hz hw _)

omit [NeZero N] in
lemma local_count {J : ℝ} (hj : 0 ≤ J) (hd : DifferenceBound P J) :
    (∑ a ∈ P, (hits P (S.erase b) (a + b) : ℝ)) ≤ S.card * J := by
  have hh (a : ZMod N) : (hits P (S.erase b) (a + b) : ℝ) =
      ∑ c ∈ S.erase b, if a + b - c ∈ P then (1 : ℝ) else 0 := by
    rw [sum_boole, hits_swap, hits]
  simp_rw [hh]
  rw [sum_comm]
  apply le_trans (b := ((S.erase b).card : ℝ) * J)
  · rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro c hc
    rw [sum_boole]
    exact hd b c (mem_erase.mp hc).1
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset ..))) hj

lemma global_count : (∑ x, (hits P S x : ℝ)) = (S.card : ℝ) * P.card := by
  have hh (x : ZMod N) : (hits P S x : ℝ) =
      ∑ c ∈ S, if x - c ∈ P then (1 : ℝ) else 0 := by rw [sum_boole, hits_swap, hits]
  have hc (c : ZMod N) : (∑ x, if x - c ∈ P then (1 : ℝ) else 0) = P.card := by
    rw [← Equiv.sum_comp (Equiv.addRight c)]
    simp
  simp_rw [hh]
  rw [sum_comm]
  simp [hc]

/-- Lipschitz bound in the test variable, used to recover a finite list
from the partial sample without knowing the eventual shift set. -/
theorem discrepancy_lipschitz (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {k J : ℝ} (hk : 0 < k) (hj : 0 ≤ J) (hd : DifferenceBound P J)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖discrepancy W P S b k z - discrepancy W P S b k w‖ ≤
      (S.card * J + P.card * (S.card * (P.card : ℝ) / N)) / k * ‖z - w‖ := by
  have hl := weighted_power_diff P (fun a => W (a + b))
    (fun a => hits P (S.erase b) (a + b)) (fun _ => hW _) hz hw
  have hg := weighted_power_diff univ W (hits P S) hW hz hw
  rw [global_count] at hg
  have hl' := hl.trans (mul_le_mul_of_nonneg_right (local_count P S b hj hd) (norm_nonneg _))
  apply (norm_discrepancy_sub W P S b hk hl' hg).trans
  exact le_of_eq (by ring)

end TruthMines.Results.RandomTranslateCoverage
