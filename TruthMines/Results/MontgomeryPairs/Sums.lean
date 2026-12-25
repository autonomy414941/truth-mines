module

public import TruthMines.Results.MontgomeryPairs.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the smoothed estimates

The main term in the lower bound is the full equal-index diagonal.
Different indices at identical ordinates are counted as close pairs.
-/

@[expose] public section

noncomputable section

open Finset

namespace TruthMines.Results.MontgomeryPairs.Spectrum

variable (z : Spectrum) {T δ : ℝ}

private theorem weight_bounds (i j : ℕ) : z.weight i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold weight; positivity, (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg _))⟩

private theorem near_total (hd : 0 < δ) (T : ℝ) :
    ∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), near δ (z.freq T i j) =
      z.closePairs T δ + z.n T := by
  simp only [near, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact z.near_card T hd

theorem upper_sum (hT : 1 < T) (hd : 0 < δ) (b : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    z.primitiveSum T (b+L) - z.primitiveSum T b ≤
      (z.closePairs T δ + z.n T) * (L+2) +
      (∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), far δ (z.freq T i j)) * 2 := by
  apply (z.upper_smoothing hT zero_lt_one b (b+L)).trans
  rw [← z.near_total hd T]
  unfold damped
  simp only [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← mul_sub]
  have ht := smooth_upper (x := z.freq T i j) zero_lt_one hd (z.weight_bounds i j)
    (show b-1 ≤ b+L+1 by linarith)
  rwa [show b+L+1-(b-1) = L+2 by ring, div_one] at ht

private theorem lower_term (hd : 0 < δ) (T : ℝ) {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    (if j = i then 1.218*t else 0) +
      near δ (z.freq T i j) * (-0.218*t) - far δ (z.freq T i j) ≤
      z.weight i j * smooth (z.freq T i j) 1 t := by
  by_cases h : j = i
  · subst j
    simp [weight, freq, near, far, hd.le, not_lt.mpr hd.le, smooth, wave]
    linarith
  · simpa only [h,↓reduceIte,zero_add,div_one,mul_one] using
      smooth_lower (x := z.freq T i j) zero_lt_one hd (z.weight_bounds i j) ht

theorem lower_sum (hT : 1 < T) (hd : 0 < δ) {L : ℝ} (hL : 1 ≤ L) :
    (z.n T - 0.218 * z.closePairs T δ) * (L-1) -
      (∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), far δ (z.freq T i j)) ≤ z.primitiveSum T L := by
  let s := range (z.n T)
  have ht := sum_le_sum (s := s) (fun i _ =>
    sum_le_sum (s := s) (fun j _ => z.lower_term hd T (sub_nonneg.mpr hL) i j))
  have he : (∑ i ∈ s, ∑ j ∈ s, if j = i then 1.218*(L-1) else 0) = z.n T * (1.218*(L-1)) := by
    have hh (i : ℕ) (hi : i ∈ s) :
        (∑ j ∈ s, if j = i then 1.218*(L-1) else 0) = 1.218*(L-1) := by simp [hi]
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
    simp [s]
  simp only [sum_add_distrib,sum_sub_distrib, ← sum_mul] at ht
  rw [he,z.near_total hd T] at ht
  apply le_trans _ (z.lower_smoothing hT zero_lt_one L)
  unfold damped
  unfold s at ht
  linarith only [ht]

end TruthMines.Results.MontgomeryPairs.Spectrum
