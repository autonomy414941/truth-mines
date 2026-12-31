/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Mellin integrand of a finite Riesz band

The divided difference of two length powers cancels the kernel pole at zero.
The other pole at 1 - s can remain. The shared identities express the
right-line band as the difference of two ordinary Riesz inversions.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Analytic.RieszPolynomial

open Complex MeasureTheory
open scoped Nat
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im intBound norm_vertical_le)

/-- Divided difference joining two Riesz lengths; entire for positive lengths. -/
def diffPower (X Y : ℝ) : ℂ → ℂ :=
  dslope (fun z : ℂ => (Y : ℂ) ^ z - (X : ℂ) ^ z) 0

theorem diffPower_eq (X Y : ℝ) {z : ℂ} (hz : z ≠ 0) :
    diffPower X Y z = ((Y : ℂ) ^ z - (X : ℂ) ^ z) / z := by
  rw [diffPower, dslope_of_ne _ hz, slope_def_field]
  simp

theorem differentiable_diffPower {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Differentiable ℂ (diffPower X Y) := by
  rw [← differentiableOn_univ, diffPower, Complex.differentiableOn_dslope (by simp)]
  exact ((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hY.ne'))).sub
    (differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hX.ne')))).differentiableOn

theorem norm_diffPower_le {X Y e b : ℝ} {z : ℂ} (hX : 0 < X) (hY : 0 < Y)
    (he : 0 < e) (hz : e ≤ ‖z‖) (hYb : Y ^ z.re ≤ b) (hXb : X ^ z.re ≤ b) :
    ‖diffPower X Y z‖ ≤ 2 * b / e := by
  have hn := norm_pos_iff.mp (he.trans_le hz)
  rw [diffPower_eq X Y hn, norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) he hz).trans ?_
  apply div_le_div_of_nonneg_right _ he.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_cpow_eq_rpow_re_of_pos hX, norm_cpow_eq_rpow_re_of_pos hY]
  linarith

/-- Uniform tail estimate on the strip of right abscissa two. -/
private theorem norm_diffPower_right {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) {z : ℂ}
    (hz : z.re ≤ 2) (ht : 1 ≤ |z.im|) : ‖diffPower X Y z‖ ≤ 2 * Y ^ 2 := by
  have hY := hX.trans hXY
  have hX0 : 0 < X := by linarith
  have hb {U : ℝ} (hU : 1 ≤ U) (hu : U ≤ Y) : U ^ z.re ≤ Y ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hU hz
    rw [Real.rpow_ofNat] at h
    exact h.trans (by gcongr)
  simpa using norm_diffPower_le hX0 (hX0.trans_le hXY) one_pos
    (ht.trans (abs_im_le_norm z)) (hb hY le_rfl) (hb hX hXY)

/-- Numerator shared by the pole-cleared correlations and ratios. -/
def bandNumerator (G : ℂ → ℂ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  diffPower X Y z * G (s + z) * rieszNumerator k z

def bandPoleIntegrand (G : ℂ → ℂ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  bandNumerator G k X Y s z / (z - (1 - s))

theorem bandPoleIntegrand_eq (G : ℂ → ℂ) (k : ℕ) (X Y : ℝ) (s z : ℂ) :
    bandPoleIntegrand G k X Y s z =
      diffPower X Y z * (G (s + z) / (s + z - 1)) * rieszNumerator k z := by
  rw [bandPoleIntegrand, bandNumerator, show z - (1 - s) = s + z - 1 by ring]
  ring

theorem bandNumerator_differentiableOn {G : ℂ → ℂ} {S : Set ℂ} {k : ℕ}
    {X Y : ℝ} {s : ℂ} (hX : 0 < X) (hY : 0 < Y)
    (hG : DifferentiableOn ℂ (fun z => G (s + z)) S)
    (hS : ∀ z ∈ S, -1 < z.re) :
    DifferentiableOn ℂ (bandNumerator G k X Y s) S :=
  ((differentiable_diffPower hX hY).differentiableOn.mul hG).mul
    ((differentiableOn_rieszNumerator _).mono hS)

theorem norm_band_argument (s z : ℂ) (hz : |z.re| ≤ 2) :
    ‖s + z‖ + 1 ≤ (‖s‖ + 3) * (1 + |z.im|) := by
  nlinarith [norm_add_le s z, norm_le_abs_re_add_abs_im z, abs_nonneg z.im,
    mul_nonneg (norm_nonneg s) (abs_nonneg z.im)]

/-- Extend the uniform tail bound for a band to the full strip, with the
adjustable margin away from the poles of the Riesz numerator. -/
private theorem band_strip_decay {G : ℂ → ℂ} {k m : ℕ} {X Y a K A : ℝ} {s : ℂ}
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hK : 2 ≤ K) (ha : 2 / K ≤ 1 + a)
    (hk : m + 2 ≤ k) (hA : 0 ≤ A)
    (hd : ContinuousOn (bandNumerator G k X Y s) {z : ℂ | a ≤ z.re ∧ z.re ≤ 2})
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖G (s + z)‖ ≤ A * (1 + |z.im|) ^ m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 →
      ‖bandNumerator G k X Y s z‖ ≤ D / (1 + |z.im|) ^ 2 := by
  refine strip_decay_of_tail (T := 1) (C := 2 * Y ^ 2 * A * ((k ! : ℝ) * K ^ k))
    (by positivity) hd ?_
  intro z hz hz' ht
  rw [bandNumerator]
  apply norm_riesz_margin_product hK hk (by linarith) (by positivity)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_diffPower_right hX hXY hz' ht) (hb z hz hz' ht)
    (norm_nonneg _) (by positivity)

/-- The single remaining pole of a divided-difference Riesz band. -/
theorem band_shift {G : ℂ → ℂ} {k m : ℕ} {X Y a K A : ℝ} {s : ℂ}
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hK : 2 ≤ K) (ha : 2 / K ≤ 1 + a)
    (hk : m + 2 ≤ k) (hA : 0 ≤ A)
    (hp : -2 < a - (1 - s).re) (hp' : a < (1 - s).re) (hp'' : (1 - s).re < 2)
    (hd : DifferentiableOn ℂ (bandNumerator G k X Y s) {z : ℂ | a ≤ z.re ∧ z.re ≤ 2})
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖G (s + z)‖ ≤ A * (1 + |z.im|) ^ m) :
    verticalIntegral (bandPoleIntegrand G k X Y s) 2 =
      verticalIntegral (bandPoleIntegrand G k X Y s) a + bandNumerator G k X Y s (1 - s) := by
  obtain ⟨D, hD, h⟩ := band_strip_decay hX hXY hK ha hk hA hd.continuousOn hb
  exact Contour.vertical_pole hp hp' hp'' hd hD h

private theorem bandNumerator_sub (F : ℂ → ℂ) (k : ℕ) (X Y : ℝ) (s : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    bandNumerator F k X Y s z =
      smoothIntegrand F k s Y z - smoothIntegrand F k s X z := by
  rw [bandNumerator, diffPower_eq _ _ hz, smoothIntegrand, smoothIntegrand,
    rieszMellinKernel_eq]
  ring

/-- The exact integral difference on the initial right line, with an arbitrary
integrand agreeing there with the band numerator of the uncompleted function. -/
theorem vertical_band_sub {H F : ℂ → ℂ} {k : ℕ} {X Y : ℝ} {s : ℂ}
    (hH : ∀ t : ℝ, H (2 + (t : ℂ) * I) = bandNumerator F k X Y s (2 + (t : ℂ) * I))
    (iX : Integrable (fun t : ℝ => smoothIntegrand F k s X (2 + (t : ℂ) * I)))
    (iY : Integrable (fun t : ℝ => smoothIntegrand F k s Y (2 + (t : ℂ) * I))) :
    verticalIntegral H 2 = verticalIntegral (smoothIntegrand F k s Y) 2 -
      verticalIntegral (smoothIntegrand F k s X) 2 := by
  have he (t : ℝ) : H (2 + (t : ℂ) * I) =
      smoothIntegrand F k s Y (2 + (t : ℂ) * I) -
        smoothIntegrand F k s X (2 + (t : ℂ) * I) := by
    have ht : (2 : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    exact (hH t).trans (bandNumerator_sub F k X Y s ht)
  unfold verticalIntegral
  norm_num
  simp_rw [he]
  rw [integral_sub iY iX, mul_sub]

/-- The right-line Riesz band of an ordinary Dirichlet series. -/
theorem band_right {H F : ℂ → ℂ} {a : ℕ → ℂ} {N k : ℕ} {X Y : ℝ} {s : ℂ}
    (ha : a 0 = 0) (hf : ∀ w : ℂ, 1 < w.re → LSeriesHasSum a w (F w))
    (hk : 2 ≤ k) (hX : 0 < X) (hXY : X ≤ Y) (hN : Y ≤ N) (hs : 0 ≤ s.re)
    (hH : ∀ t : ℝ, H (2 + (t : ℂ) * I) = bandNumerator F k X Y s (2 + (t : ℂ) * I)) :
    verticalIntegral H 2 = poly a N (band k X Y) s := by
  obtain ⟨iX,eX⟩ := smooth_right ha hf hk hX (hXY.trans hN) hs
  obtain ⟨iY,eY⟩ := smooth_right ha hf hk (hX.trans_le hXY) hN hs
  rw [vertical_band_sub hH iX iY, eY, eX, poly_band]

/-- The left-line band estimate with its adjustable Riesz margin and a lower
bound e on distance from the removed kernel pole. -/
theorem norm_vertical_band_le {H F : ℂ → ℂ} {a e K X Y M : ℝ}
    {k m : ℕ} {s : ℂ} (he : 0 < e) (ha : e ≤ -a) (hK : 2 ≤ K)
    (hKa : 2 / K ≤ 1 + a) (hk : m + 2 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hM : 0 ≤ M)
    (hH : ∀ t : ℝ, H (line a t) = bandNumerator F k X Y s (line a t))
    (hF : ∀ t : ℝ, ‖F (s + line a t)‖ ≤ M * (1 + |t|) ^ m) :
    ‖verticalIntegral H a‖ ≤ intBound * (2 / e * ((k ! : ℝ) * K ^ k) * (X ^ a * M)) := by
  have hX0 : 0 < X := by linarith
  apply norm_vertical_le
  intro t
  let z := line a t
  have hz : z.re = a := line_re _ _
  have hm : e ≤ ‖z‖ := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have hdp := norm_diffPower_le hX0 (hX0.trans_le hXY) he hm
    (Real.rpow_le_rpow_of_nonpos hX0 hXY (by linarith : z.re ≤ 0)) le_rfl
  rw [hz] at hdp
  rw [hH t, bandNumerator]
  have hb : ‖diffPower X Y z * F (s + z)‖ ≤
      (2 / e * (X ^ a * M)) * (1 + |z.im|) ^ m := by
    rw [norm_mul, show z.im = t from line_im _ _]
    refine (mul_le_mul hdp (hF t) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have h := norm_riesz_margin_product hK hk (show 2 / K ≤ 1 + z.re by rw [hz]; exact hKa)
    (by positivity) hb
  rw [show z.im = t from line_im _ _] at h
  exact h.trans (le_of_eq (by ring))

end TruthMines.Core.NumberTheory.Analytic.RieszPolynomial
