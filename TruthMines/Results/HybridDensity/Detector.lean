module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Series
public import TruthMines.Results.HybridDensity.Smoothing
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Isolating the unit coefficient

Below X, convolution with the truncated inverse is exact. Above X,
the band equals the original cutoff. There is no loss near the lower
end of the band, where its weight is small.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff band cutoff_vanish poly)

open Complex Finset

theorem cutoff_first {Y : ℝ} {k : ℕ} (hY : 1 ≤ Y) (hk : 2 * (k : ℝ) ≤ Y) :
    1 / 2 ≤ cutoff k Y 1 := by
  have hy : 0 < Y := by linarith
  have hl := (one_div_le_one_div_of_le one_pos hY)
  have hm : (k : ℝ) * (1 / Y) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hy (by norm_num)]
    linarith
  rw [cutoff, Nat.cast_one, max_eq_left (by linarith), sub_eq_add_neg]
  exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -(1 / Y)) k)

theorem band_one {k : ℕ} (hk : 1 ≤ k) (Y : ℝ) (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    poly a N (band k 1 Y) s = poly a N (cutoff k Y) s := by
  refine sum_congr rfl fun n hn => ?_
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [band, cutoff_vanish hk one_pos h, sub_zero]

theorem detector_identity {a b : ArithmeticFunction ℂ} (hab : a * b = 1)
    (x : Twist) {k N : ℕ} (hk : 1 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hN : 1 ≤ N) (s : ℂ) :
    poly (twist x ⇑(a * trunc b X)) N (cutoff k Y) s =
      (cutoff k Y 1 : ℂ) + poly (twist x (remainderCoeff a b X)) N (band k X Y) s := by
  have he : (cutoff k Y 1 : ℂ) =
      ∑ n ∈ Icc 1 N, if n = 1 then (cutoff k Y 1 : ℂ) else 0 := by simp [hN]
  rw [he, poly, poly, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rcases eq_or_ne n 1 with rfl | hn
  · have h1 := trunc_product_small hab (n := 1) (X := X) (by simpa)
    simp [twist, h1, remainderCoeff]
  · by_cases h : (n : ℝ) ≤ X
    · simp [twist, trunc_product_small hab h, remainder_small hab h,
        ArithmeticFunction.one_apply_ne hn, hn]
    · simp [twist, remainderCoeff, hn, band,
        cutoff_vanish hk (by linarith : 0 < X) (not_le.mp h).le]

theorem stripPolynomial.moll {f : ℂ → ℂ} {m : ℕ} (hf : stripPolynomial f m)
    {b : ArithmeticFunction ℂ} (hb : finiteMean (absolute b)) {X : ℝ} (hX : 0 ≤ X) (x : Twist) :
    stripPolynomial (fun s => f s * moll b x X s) m := by
  obtain ⟨C, hc, h⟩ := hf
  have hw := weightTwo_nonneg b
  refine ⟨C * (weightTwo b * X ^ 2), by positivity, ?_⟩
  intro w hl hu
  rw [norm_mul, mul_right_comm C]
  exact mul_le_mul (h w hl hu) (norm_moll_le hb x hX (by linarith : 0 ≤ w.re))
    (norm_nonneg _) (by positivity)

end TruthMines.Results.HybridDensity
