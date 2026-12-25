module

public import TruthMines.Results.Witsenhausen.Problem

/-!
# Comparing a uniform input window with the tensor square of its labels

Following the wire pricing idea of OpenAI, *Euclidean geometry in the
asymptotic spectrum of tensors* (https://github.com/openai/math/blob/main/CONTENTS.md#family-379),
place the labels at the first-stage outputs uᵢ on the line. The price
of a pair is its Euclidean length |uᵢ − uⱼ|. Bound D times this price
by the squared distance plus a charge at each endpoint. The observation
noise will supply these charges.

On the tensor square of the labels, the quadratic kernel uᵢ uⱼ
contracts to a square. Orienting all pairs by source order bounds the
antisymmetric part and gives exactly the centered coordinate of a uniform
grid. This is a scalar comparison. We prove it directly, without invoking
a general spectral-point existence theorem.
-/

@[expose] public section

noncomputable section

open Finset

namespace TruthMines.Results.Witsenhausen

/-- Dual comparison on a triangular half of the label square. -/
private lemma triangle (D : ℝ) (u w : ℕ → ℝ) (n : ℕ)
    (hp : ∀ i < n, ∀ j < n, D * (u i - u j) + 2 * u i * u j ≤ w i + w j) :
    D * (∑ i ∈ range n, (2 * (i : ℝ) - n + 1) * u i) + (∑ i ∈ range n, u i)^2 ≤
      n * ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih fun i hi j hj => hp i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
    have hrow := sum_le_sum (s := range n)
      (fun j hj => hp n (Nat.lt_succ_self n) j (Nat.lt_succ_of_lt (mem_range.mp hj)))
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hrow
    have hdiag : (u n)^2 ≤ w n := by
      nlinarith [hp n (Nat.lt_succ_self n) n (Nat.lt_succ_self n)]
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    push_cast
    have hs :
        (∑ i ∈ range n, (2 * (i : ℝ) - (n + 1 : ℝ) + 1) * u i) =
        (∑ i ∈ range n, (2 * (i : ℝ) - n + 1) * u i) - ∑ i ∈ range n, u i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hs]
    linarith only [ih, hrow, hdiag]

private lemma grid_squares (h a : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a + i * h)^2) =
      n * (a + (n - 1 : ℝ) * h / 2)^2 + n * ((n : ℝ)^2 - 1) * h^2 / 12 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- If each pair pays for the deficit in squared separation, the total
cost is bounded below by the variance of the grid, up to 10 per label. -/
lemma grid_lower {h D : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) (hd : 0 ≤ D) (hD : D = n * h)
    (x : ℝ) (f r : ℕ → ℝ)
    (hp : ∀ i < n, ∀ j < n, D * |f i - f j| ≤ (f i - f j)^2 + r i + r j + 20) :
    n * ((D^2 - h^2) / 12 - 10) ≤
      ∑ i ∈ range n, ((f i - (x + i * h))^2 + r i) := by
  let c := x + (n - 1 : ℝ) * h / 2
  let u := fun i => f i - c
  let w := fun i => (u i)^2 + r i + 10
  have ht := triangle D u w n (by
    intro i hi j hj
    unfold w u
    linarith only [hp i hi j hj, mul_le_mul_of_nonneg_left (le_abs_self (f i - f j)) hd])
  have hc : h * (∑ i ∈ range n, (2 * (i : ℝ) - n + 1) * u i) ≤ ∑ i ∈ range n, w i := by
    apply le_of_mul_le_mul_left _ hn
    rw [← mul_assoc, ← hD]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans ht
  have hs : (∑ i ∈ range n, ((f i - (x + i * h))^2 + r i)) =
      (∑ i ∈ range n, w i) - h * (∑ i ∈ range n, (2 * (i : ℝ) - n + 1) * u i) +
        (∑ i ∈ range n, (x - c + i * h)^2) - ∑ _i ∈ range n, (10 : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold w u c
    ring
  rw [hs, grid_squares, sum_const, card_range, nsmul_eq_mul, hD]
  have h0 : x - c + (n - 1 : ℝ) * h / 2 = 0 := by unfold c; ring
  rw [h0]
  linarith only [hc]

end TruthMines.Results.Witsenhausen
