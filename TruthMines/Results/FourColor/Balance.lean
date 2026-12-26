module

public import TruthMines.Results.FourColor.Pairs

/-!
# Alternating words must balance

Suppose the first imbalance φ(U Dᵐ) occurs at m, among all labelings.
In φ(U Tᵐ T Tᵐ U) replace each of the m outer T's on each side by −D.
The discarded terms factor through a shorter imbalance. Anticommuting U
past D leaves just the central T, producing a square of the imbalance
and a pure D-power. The same calculation with the two pairs exchanged
cancels the pure powers and makes the sum of two squares vanish.
-/

@[expose] public section


namespace TruthMines.Results.FourColor.OneDependent
variable {p : List Color → ℝ} (h : OneDependent p)

private theorem sign_commute (q : Labeling) (n : ℕ) (X : Op p) :
    h.val (pair p q ^ n * diff p q * X) =
      (-1 : ℝ) ^ n * h.val (diff p q * (pair p q ^ n * X)) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc (pair p q ^ n), pair_diff, mul_neg,
      neg_mul, map_neg, ← mul_assoc, mul_assoc _ (pair p q) X, ih,
      pow_succ (-1 : ℝ), mul_assoc (pair p q ^ n)]
    ring

private theorem outer_left (q : Labeling) (m : ℕ)
    (hz : ∀ k < m, h.val (diff p q * pair p q ^ k) = 0) (X : Op p) :
    h.val (diff p q * pair p (other q) ^ m * X) =
      h.val (pair p q ^ m * diff p q * X) := by
  induction m generalizing X with
  | zero => simp
  | succ m ih =>
    have zero := h.sign_commute q m 1
    simp only [mul_one, hz m (by omega), mul_zero] at zero
    have e : pair p (other q) = total p - pair p q :=
      by rw [← pair_total q, add_sub_cancel_left]
    rw [pow_succ, ← mul_assoc, mul_assoc _ (pair p (other q)) X, ih
      (fun k hk => hz k (by omega)), ← mul_assoc, e, mul_sub, sub_mul, map_sub,
      h.split, zero, mul_zero, zero_mul, zero_sub, pow_succ,
      mul_assoc (pair p q ^ m) (pair p q), pair_diff, mul_neg, neg_mul, map_neg,
      ← mul_assoc]

private theorem outer_right (q : Labeling) (m : ℕ)
    (hz : ∀ k < m, h.val (diff p q * pair p q ^ k) = 0) (X : Op p) :
    h.val (X * (pair p (other q) ^ m * diff p q)) =
      h.val (X * (diff p q * pair p q ^ m)) := by
  induction m generalizing X with
  | zero => simp
  | succ m ih =>
    have e : pair p (other q) = total p - pair p q :=
      by rw [← pair_total q, add_sub_cancel_left]
    rw [pow_succ', mul_assoc (pair p (other q)), ← mul_assoc, ih
      (fun k hk => hz k (by omega)), e, mul_sub, sub_mul, map_sub,
      h.split, hz m (by omega), mul_zero, zero_sub, mul_assoc, ← mul_assoc (pair p q),
      pair_diff, neg_mul, mul_neg, map_neg, neg_neg, mul_assoc (diff p q), pow_succ']

private theorem middle (q : Labeling) (m : ℕ)
    (hz : ∀ k < m, h.val (diff p q * pair p q ^ k) = 0) :
    h.val (pair p q ^ (m+1+m+2)) - h.val (pair p (other q) ^ (m+1+m+2)) =
      2 * (-1 : ℝ) ^ m * h.val (diff p q * pair p q ^ m) ^ 2 := by
  have s := h.pair_boundary q (m+1+m)
  rw [pow_add _ (m+1) m, pow_succ, ← mul_assoc, ← mul_assoc,
    mul_assoc _ (pair p (other q) ^ m), mul_assoc _ (pair p (other q)),
    h.outer_left q m hz, ← mul_assoc, h.outer_right q m hz] at s
  have e : pair p (other q) = total p - pair p q :=
    by rw [← pair_total q, add_sub_cancel_left]
  have f : pair p q ^ m * diff p q * pair p q * (diff p q * pair p q ^ m) =
      pair p q ^ (m+1+m+2) := by
    rw [mul_assoc (pair p q ^ m * diff p q), ← mul_assoc (pair p q), pair_diff,
      neg_mul, mul_neg, ← mul_assoc (pair p q ^ m * diff p q),
      mul_assoc (pair p q ^ m), ← mul_assoc (diff p q), diff_diff, neg_mul, mul_neg,
      neg_mul, neg_neg]
    simp only [← mul_assoc, ← pow_succ, ← pow_add]
    congr 1
    omega
  have sc := h.sign_commute q m 1
  simp only [mul_one] at sc
  rw [e, mul_sub, sub_mul, map_sub, h.split, f, sc, ← e] at s
  linarith

/-- For every ordered pair of distinct colors the two orientations
of the alternating word have the same weight at every length. -/
theorem balanced (q : Labeling) (m : ℕ) : h.val (diff p q * pair p q ^ m) = 0 := by
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
    have a := h.middle q m (fun k hk => ih k hk q)
    have b := h.middle (other q) m (fun k hk => ih k hk (other q))
    rw [pair_other_other] at b
    have e : 2 * (-1 : ℝ) ^ m * (h.val (diff p q * pair p q ^ m) ^ 2 +
        h.val (diff p (other q) * pair p (other q) ^ m) ^ 2) = 0 := by
      rw [mul_add, ← a, ← b]
      ring
    have hn : 2 * (-1 : ℝ) ^ m ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    have z := (mul_eq_zero.mp e).resolve_left hn
    have pos := sq_nonneg (h.val (diff p (other q) * pair p (other q) ^ m))
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

end TruthMines.Results.FourColor.OneDependent
