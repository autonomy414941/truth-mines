module

public import TruthMines.Core.Probability.Martingale.Levy
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Finite partition characteristic telescope

Exact finite telescoping of bounded characteristic phases and
uniform-grid clock sums.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

private theorem characteristic_telescope (L : ℕ → ℂ) (p e : ℕ → ℝ)
    (n : ℕ) (hp : ∀ k < n, 0 ≤ p k)
    (hstep : ∀ k < n, ‖L (k+1) - Real.exp (-p k) • L k‖ ≤ e k) :
    ‖L n - Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0‖ ≤
      ∑ k ∈ Finset.range n, e k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add, mul_comm, mul_smul]
    have he : L (n+1) - Real.exp (-p n) • Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0 =
        (L (n+1) - Real.exp (-p n) • L n) +
          Real.exp (-p n) • (L n - Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0) := by
      rw [smul_sub]; abel
    rw [he]
    have hprev := ih (fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hnorm : ‖Real.exp (-p n) • (L n - Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0)‖ ≤
        ∑ k ∈ Finset.range n, e k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hp n (Nat.lt_succ_self n))))
        (norm_nonneg _)).trans_eq (one_mul _)).trans hprev
    exact (norm_add_le _ _).trans (by linarith [hstep n (Nat.lt_succ_self n), hnorm])

private theorem sum_clock_diff (v : ℝ → ℝ) (s t : ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range k, (v (uniformGrid s t n (i+1)) - v (uniformGrid s t n i))) =
      v (uniformGrid s t n k) - v s := by
  induction k with
  | zero => simp [uniformGrid_zero]
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private theorem uniformGrid_mem_Icc {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) {n i : ℕ} (hi : i ≤ n+1) : uniformGrid s t n i ∈ Icc a b := by
  refine ⟨hs.1.trans ?_, (show uniformGrid s t n i ≤ t from ?_).trans ht.2⟩
  · calc s = uniformGrid s t n 0 := (uniformGrid_zero s t n).symm
         _ ≤ _ := uniformGrid_monotone hst n (Nat.zero_le i)
  · calc _ ≤ uniformGrid s t n (n+1) := uniformGrid_monotone hst n hi
         _ = t := uniformGrid_end s t n

end TruthMines.Core.Probability.Martingale
