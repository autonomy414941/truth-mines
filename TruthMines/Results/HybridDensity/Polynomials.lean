module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Riesz

/-!
# Riesz polynomials and their Mellin representation

A common upper index for both cutoffs avoids moving index sets in a Gram matrix.
The normalisation is the one in Core's Riesz inversion formula.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Complex Finset MeasureTheory Filter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Nat

def cutoff (k : ℕ) (Y : ℝ) (n : ℕ) : ℝ := max (1 - (n : ℝ) / Y) 0 ^ k

def band (k : ℕ) (X Y : ℝ) (n : ℕ) : ℝ := cutoff k Y n - cutoff k X n

theorem cutoff_nonneg (k : ℕ) (Y : ℝ) (n : ℕ) : 0 ≤ cutoff k Y n :=
  pow_nonneg (le_max_right _ _) _

theorem cutoff_le_one (k : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) : cutoff k Y n ≤ 1 :=
  pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ (by positivity)) zero_le_one)

theorem cutoff_vanish {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : 0 < Y) {n : ℕ}
    (hn : Y ≤ n) : cutoff k Y n = 0 := by
  rw [cutoff, max_eq_right (sub_nonpos.mpr ((one_le_div hY).mpr hn)), zero_pow (by omega)]

theorem band_nonneg (k : ℕ) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (n : ℕ) :
    0 ≤ band k X Y n := by
  rw [band, sub_nonneg, cutoff, cutoff]
  gcongr

theorem band_le_one (k : ℕ) (X : ℝ) {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) : band k X Y n ≤ 1 :=
  (sub_le_self _ (cutoff_nonneg k X n)).trans (cutoff_le_one _ hY n)

def poly (a : ℕ → ℂ) (N : ℕ) (w : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-s) * w n

theorem poly_band (a : ℕ → ℂ) (N k : ℕ) (X Y : ℝ) (s : ℂ) :
    poly a N (band k X Y) s = poly a N (cutoff k Y) s - poly a N (cutoff k X) s := by
  simp only [poly, band, ofReal_sub, mul_sub, sum_sub_distrib]

theorem shift_series {a : ℕ → ℂ} {s w f : ℂ} (h : LSeriesHasSum a (s + w) f) :
    LSeriesHasSum (fun n => a n * (n : ℂ) ^ (-s)) w f := by
  have he (n : ℕ) :
      LSeries.term (fun m => a m * (m : ℂ) ^ (-s)) w n = LSeries.term a (s + w) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
    rw [neg_add, cpow_add _ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0)]
    ring
  change HasSum (LSeries.term (fun n => a n * (n : ℂ) ^ (-s)) w) _
  rw [funext he]
  exact h

def smoothIntegrand (F : ℂ → ℂ) (k : ℕ) (s : ℂ) (Y : ℝ) (z : ℂ) : ℂ :=
  (Y : ℂ) ^ z * F (s + z) * rieszMellinKernel k z

theorem smooth_right {a : ℕ → ℂ} {F : ℂ → ℂ} (ha : a 0 = 0)
    (hf : ∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (F z))
    {N k : ℕ} (hk : 2 ≤ k) {Y : ℝ} (hY : 0 < Y) (hN : Y ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    Integrable (fun t : ℝ => smoothIntegrand F k s Y (2 + (t : ℂ) * I)) ∧
    verticalIntegral (smoothIntegrand F k s Y) 2 = poly a N (cutoff k Y) s := by
  have hz : a 0 * ((0 : ℕ) : ℂ) ^ (-s) = 0 := by rw [ha, zero_mul]
  have hsum := shift_series (s := s) (w := 2) (hf _ (by simp; linarith))
  obtain ⟨hi, hr⟩ := hasSum_rieszMellinKernel (a := fun n => a n * (n : ℂ) ^ (-s))
    hz hsum.summable k hk hY
  have hL (t : ℝ) : LSeries (fun n => a n * (n : ℂ) ^ (-s)) (2 + (t : ℂ) * I) =
      F (s + (2 + (t : ℂ) * I)) :=
    (shift_series (s := s) (w := 2 + (t : ℂ) * I) (hf _ (by simp; linarith))).tsum_eq
  simp_rw [hL] at hi
  refine ⟨hi, ?_⟩
  have hp : HasSum (fun n => a n * (n : ℂ) ^ (-s) * (cutoff k Y n : ℂ))
      (poly a N (cutoff k Y) s) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [ha]
    have hnN : N < n := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨by omega, h⟩)
    rw [cutoff_vanish (by omega : 1 ≤ k) hY (hN.trans (by exact_mod_cast hnN.le)), ofReal_zero,
      mul_zero]
  have he := hr.unique hp
  unfold verticalIntegral at he ⊢
  unfold smoothIntegrand
  norm_num at he ⊢
  simp_rw [hL] at he
  exact he

theorem riesz_at_zero (k : ℕ) : rieszNumerator k 0 = 1 := by
  unfold rieszNumerator
  simp only [zero_add, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, ← Nat.cast_prod,
    prod_range_add_one_eq_factorial]
  rw [Nat.cast_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k ! : ℂ) ≠ 0)

def rieszBound (k : ℕ) : ℝ := (k ! : ℝ) * 16 ^ k

theorem rieszBound_pos (k : ℕ) : 0 < rieszBound k := by unfold rieszBound; positivity

/-- Riesz decay with an adjustable margin to the first negative pole. -/
theorem norm_riesz_margin (k : ℕ) {K : ℝ} (hK : 2 ≤ K) {z : ℂ}
    (hz : 2 / K ≤ 1 + z.re) :
    ‖rieszNumerator k z‖ ≤ (k ! : ℝ) * K ^ k / (1 + |z.im|) ^ k := by
  have hk : 0 < K := by linarith
  have hl (j : ℕ) : (1 + |z.im|) / K ≤ ‖z + (j : ℂ) + 1‖ := by
    have h1 := Complex.re_le_norm (z + (j : ℂ) + 1)
    have h2 := Complex.abs_im_le_norm (z + (j : ℂ) + 1)
    simp only [add_re, natCast_re, one_re, add_im, natCast_im, add_zero, one_im] at h1 h2
    have hn : 2 / K ≤ ‖z + (j:ℂ) + 1‖ := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [div_le_iff₀ hk] at hn ⊢
    linarith [mul_le_mul_of_nonneg_left hK (norm_nonneg (z+(j:ℂ)+1))]
  have hprod : ((1 + |z.im|) / K) ^ k ≤ ∏ j ∈ range k, ‖z + (j : ℂ) + 1‖ :=
    (by simp only [prod_const, card_range] : ((1 + |z.im|) / K) ^ k =
      ∏ _j ∈ range k, ((1 + |z.im|) / K)).trans_le
      (prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hl j))
  rw [rieszNumerator, norm_div, Complex.norm_natCast, norm_prod,
    ← div_div_eq_mul_div, ← div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod

/-- The zero detector needs a slightly larger strip than the bound in Core
because the real part of the detected zero can approach one. -/
theorem norm_riesz_wide (k : ℕ) {z : ℂ} (hz : -7 / 8 ≤ z.re) :
    ‖rieszNumerator k z‖ ≤ rieszBound k / (1 + |z.im|) ^ k := by
  exact norm_riesz_margin k (K := 16) (by norm_num) (by linarith)

theorem riesz_decay {k l : ℕ} (h : l ≤ k) {z : ℂ} (hz : -7 / 8 ≤ z.re) :
    ‖rieszNumerator k z‖ ≤ rieszBound k / (1 + |z.im|) ^ l := by
  refine (norm_riesz_wide k hz).trans ?_
  exact div_le_div_of_nonneg_left (rieszBound_pos _).le (by positivity)
    (pow_le_pow_right₀ (by simp) h)

def line (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

@[simp] theorem line_re (x t : ℝ) : (line x t).re = x := by simp [line]
@[simp] theorem line_im (x t : ℝ) : (line x t).im = t := by simp [line]

theorem line_parts (z : ℂ) : line z.re z.im = z := Complex.re_add_im z

theorem line_translate (x t : ℝ) (z : ℂ) :
    line (x - z.re) t + z = line x (t + z.im) := by
  apply Complex.ext <;> simp

theorem integral_translate (G : ℂ → ℂ) (x : ℝ) (z : ℂ) :
    verticalIntegral (fun w => G (w + z)) (x - z.re) = verticalIntegral G x := by
  change (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, G (line (x - z.re) t + z)) =
    (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, G (line x t))
  simp_rw [line_translate]
  rw [integral_add_right_eq_self (fun t => G (line x t))]

end TruthMines.Results.HybridDensity
