module

public import TruthMines.Results.JacobiCubePartialSums.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Alternating sums with unimodal terms

Two elementary facts about alternating sums `∑ (-1)^i x_i` of positive numbers drive the
argument of `experiments/jacobi-cube-partial-sums/README.md`, Section 2:

* (ii) if `0 < x_0 < x_1 < ⋯ < x_m`, then `(-1)^m ∑_{i ≤ m} (-1)^i x_i > 0`;
* (i) if `x_0 > x_1 > ⋯ → 0`, then `∑_i (-1)^i x_i > 0`.

When the ratios `x_{k+1}/x_k` decrease strictly (encoded as
`x_{k+1} ≤ x_k → x_{k+2} < x_{k+1}`), every index `m` falls under one of the two cases, which gives
the dichotomy `alternating_partial_pos`: if `(-1)^m ∑_i (-1)^i x_i ≥ 0`, then the partial sum up to
`m` has the strict sign `(-1)^m`.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.JacobiCubePartialSums

open Finset Filter Topology

/-- Fact (ii): an alternating sum of strictly increasing positive numbers has the sign of its last
term, and is bounded by the last term. -/
lemma alternating_sum_increasing (x : ℕ → ℝ) (m : ℕ) (hpos : 0 < x 0)
    (hinc : ∀ i < m, x i < x (i + 1)) :
    0 < (-1 : ℝ) ^ m * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * x i ∧
      (-1 : ℝ) ^ m * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * x i ≤ x m := by
  induction m with
  | zero => simp [hpos]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi => hinc i (by omega)
    have hlast := hinc m (by omega)
    have key : (-1 : ℝ) ^ (m + 1) * ∑ i ∈ range (m + 1 + 1), (-1 : ℝ) ^ i * x i =
        x (m + 1) - (-1 : ℝ) ^ m * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * x i := by
      rw [sum_range_succ, mul_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp only [neg_one_sq, one_pow, one_mul, pow_succ]
      ring
    rw [key]
    constructor <;> linarith

/-- Fact (i) with explicit bounds: an alternating series of a strictly decreasing summable sequence
of nonnegative numbers lies in `[x_0 - x_1, x_0]`, so it is positive. -/
lemma alternating_tsum_bounds (x : ℕ → ℝ) (hanti : Antitone x) (hx0 : ∀ i, 0 ≤ x i)
    (hsum : Summable x) :
    x 0 - x 1 ≤ ∑' i, (-1 : ℝ) ^ i * x i ∧ ∑' i, (-1 : ℝ) ^ i * x i ≤ x 0 := by
  have hs := (summable_alternating hsum hx0).hasSum
  have ht := hs.tendsto_sum_nat
  constructor
  · have := hanti.alternating_series_le_tendsto ht 1
    simpa [sum_range_succ, ← sub_eq_add_neg] using this
  · have := hanti.tendsto_le_alternating_series ht 0
    simpa using this

lemma alternating_tsum_pos (x : ℕ → ℝ) (hanti : StrictAnti x) (hx0 : ∀ i, 0 ≤ x i)
    (hsum : Summable x) : 0 < ∑' i, (-1 : ℝ) ^ i * x i := by
  have := (alternating_tsum_bounds x hanti.antitone hx0 hsum).1
  have h01 : x 1 < x 0 := hanti (Nat.zero_lt_one)
  linarith

/-- Once the terms stop increasing, they decrease strictly forever. -/
lemma strictAnti_from (x : ℕ → ℝ) (hstep : ∀ k, x (k + 1) ≤ x k → x (k + 2) < x (k + 1))
    {k : ℕ} (hk : x (k + 1) ≤ x k) : ∀ j, x (k + 1 + j + 1) < x (k + 1 + j) := by
  intro j
  induction j with
  | zero => simpa [add_assoc] using hstep k hk
  | succ j ih =>
    have := hstep (k + 1 + j) ih.le
    simpa [add_assoc] using this

/-- The dichotomy: for positive summable terms with strictly decreasing ratios, if the full
alternating series times `(-1)^m` is nonnegative, then so is the partial sum up to `m`, strictly. -/
lemma alternating_partial_pos (x : ℕ → ℝ) (hpos : ∀ i, 0 < x i) (hsum : Summable x)
    (hstep : ∀ k, x (k + 1) ≤ x k → x (k + 2) < x (k + 1)) (m : ℕ)
    (hS : 0 ≤ (-1 : ℝ) ^ m * ∑' i, (-1 : ℝ) ^ i * x i) :
    0 < (-1 : ℝ) ^ m * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * x i := by
  by_cases hinc : ∀ i < m, x i < x (i + 1)
  · exact (alternating_sum_increasing x m (hpos 0) hinc).1
  push Not at hinc
  obtain ⟨k, hkm, hk⟩ := hinc
  have hdec := strictAnti_from x hstep hk
  -- the tail `y i = x (m + 1 + i)` decreases strictly
  set y : ℕ → ℝ := fun i => x (i + (m + 1)) with hy
  have hyanti : StrictAnti y := by
    refine strictAnti_nat_of_succ_lt fun i => ?_
    have := hdec (i + (m + 1) - (k + 1))
    have e1 : k + 1 + (i + (m + 1) - (k + 1)) = i + (m + 1) := by omega
    rw [e1] at this
    simpa [hy, add_right_comm] using this
  have hysum : Summable y := (summable_nat_add_iff (m + 1)).mpr hsum
  have hT := alternating_tsum_pos y hyanti (fun i => (hpos _).le) hysum
  have hsplit := (summable_alternating hsum fun i => (hpos i).le).sum_add_tsum_nat_add (m + 1)
  have htail : ∑' i, (-1 : ℝ) ^ (i + (m + 1)) * x (i + (m + 1)) =
      (-1 : ℝ) ^ (m + 1) * ∑' i, (-1 : ℝ) ^ i * y i := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [hy, pow_add]
    ring
  rw [htail] at hsplit
  have hsgn : (-1 : ℝ) ^ (m + (m + 1)) = -1 := by
    rw [show m + (m + 1) = 2 * m + 1 by ring, pow_succ, pow_mul]
    norm_num
  rw [← hsplit, mul_add, ← mul_assoc, ← pow_add, hsgn] at hS
  linarith

end TruthMines.Results.JacobiCubePartialSums
