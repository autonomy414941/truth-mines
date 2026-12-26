module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coercivity of the negative determinant on nearly trace-free forms

The matrix of angular derivatives after localization need not be symmetric.
Its skew part and trace are treated as errors. No derivative estimates are
made on any error. Constants here are chosen for convenience.
-/

public section

namespace TruthMines.Results.WeakNullPatchEnergy

private lemma entry {a x r : ℝ} (h : |a - x| ≤ r) :
    x ^ 2 ≤ 2 * a ^ 2 + 2 * r ^ 2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  nlinarith only [hs, sq_nonneg (2 * a - x)]

private lemma pair_square {a d p r t : ℝ}
    (ha : |a - p| ≤ r) (hd : |d + p| ≤ t) :
    (a + d) ^ 2 ≤ 2 * r ^ 2 + 2 * t ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h1 h2
  nlinarith only [h1, h2, sq_nonneg (a - d - 2 * p)]

private lemma coercivity {a b c d p q z r t : ℝ}
    (ha : |a - p| ≤ r) (hb : |b - q| ≤ r)
    (hc : |c - q| ≤ r) (hd : |d - z| ≤ r)
    (ht : |p + z| ≤ t) :
    (|p| + |q| + |z|) ^ 2 ≤
      12 * (b * c - a * d) + 78 * r ^ 2 + 24 * t ^ 2 := by
  have hd' : |d + p| ≤ r + t := by
    rw [show d + p = d - z + (p + z) by ring]
    exact (abs_add_le _ _).trans (add_le_add hd ht)
  have ht' : (a + d) ^ 2 ≤ 6 * r ^ 2 + 4 * t ^ 2 := by
    nlinarith only [pair_square ha hd', sq_nonneg (r - t)]
  have hs : (b - c) ^ 2 ≤ 4 * r ^ 2 := by
    have h : |-c + q| ≤ r := by
      rw [show -c + q = -(c - q) by ring, abs_neg]
      exact hc
    nlinarith only [pair_square hb h]
  have hm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤
      2 * (b * c - a * d) + 10 * r ^ 2 + 4 * t ^ 2 := by
    nlinarith only [ht', hs]
  have hn : (|p| + |q| + |z|) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + z ^ 2) := by
    nlinarith only [sq_nonneg (|p| - |q|), sq_nonneg (|q| - |z|), sq_nonneg (|z| - |p|),
      sq_abs p, sq_abs q, sq_abs z]
  nlinarith only [hn, entry ha, entry hb, entry hd, hm, sq_nonneg c]

/-- The leading multiple `m` is the angular cutoff times a positive
longitudinal average of the time derivative. The size of that average can
depend on the longitudinal interval. No lower bound enters absorption here. -/
lemma negative_det {a b c d p q z m s r t : ℝ}
    (hm : 0 ≤ m) (hs : s = |p| + |q| + |z|)
    (ha : |a - m * p| ≤ m * s / 100 + r)
    (hb : |b - m * q| ≤ m * s / 100 + r)
    (hc : |c - m * q| ≤ m * s / 100 + r)
    (hd : |d - m * z| ≤ m * s / 100 + r)
    (ht : |p + z| ≤ s / 100 + t) :
    (m * s) ^ 2 ≤ 24 * (b * c - a * d) + 312 * r ^ 2 + 96 * (m * t) ^ 2 := by
  have h : |m * p + m * z| ≤ m * s / 100 + m * t := by
    rw [← mul_add, abs_mul, abs_of_nonneg hm]
    nlinarith only [mul_le_mul_of_nonneg_left ht hm]
  have hco := coercivity ha hb hc hd h
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm, ← mul_add, ← mul_add, ← hs] at hco
  nlinarith only [hco, sq_nonneg (m * s / 100 - r),
    sq_nonneg (m * s / 100 - m * t), sq_nonneg (m * s)]

end TruthMines.Results.WeakNullPatchEnergy
