/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Riesz smoothing with a common left line

The values being smoothed may have different real parts. Their error
integrals all involve the same real part u of the original functions.
No approximation to a dual polynomial is needed.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Analytic.RieszPolynomial

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im line_translate height_add intBound intBound_nonneg sum_norm_vertical_le)

open Complex Finset MeasureTheory Set
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

/-- Polynomial growth on the fixed closed strip `1/8 ≤ re z ≤ 3`. -/
def stripPolynomial (F : ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 / 8 ≤ w.re → w.re ≤ 3 →
    ‖F w‖ ≤ C * (1 + |w.im|) ^ m

/-- Shift from the right line to `u - s.re` with `1/8 ≤ u < 1/2 < s.re ≤ 1`.
This fixed range stays at least `1/8` away from the next kernel pole at -1. -/
theorem smooth_shift {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    {m k : ℕ} (hg : stripPolynomial F m) (hk : m + 2 ≤ k)
    {Y : ℝ} (hY : 1 ≤ Y) {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re ≤ 1)
    {u : ℝ} (hu : 1 / 8 ≤ u) (hu' : u < 1 / 2) :
    Integrable (fun t : ℝ => smoothIntegrand F k s Y (line (u - s.re) t)) ∧
    verticalIntegral (smoothIntegrand F k s Y) 2 =
      verticalIntegral (smoothIntegrand F k s Y) (u - s.re) + F s := by
  let H := fun z : ℂ => (Y : ℂ) ^ z * F (s + z) * rieszNumerator k z
  have hY0 : 0 < Y := by linarith
  have hd : DifferentiableOn ℂ H {z : ℂ | u - s.re ≤ z.re ∧ z.re ≤ 2} := by
    exact ((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hY0.ne'))).mul
      (hf.comp ((differentiable_const s).add differentiable_id))).differentiableOn.mul
        ((differentiableOn_rieszNumerator k).mono fun z hz => show -1 < z.re by linarith [hz.1])
  obtain ⟨C, hC, hc⟩ := hg
  let B := Y ^ 2 * (C * (1 + |s.im|) ^ m)
  have hB : 0 ≤ B := by unfold B; positivity
  have hbound (z : ℂ) (hz : u - s.re ≤ z.re) (hz' : z.re ≤ 2) :
      ‖H z‖ ≤ B * rieszBound k / (1 + |z.im|) ^ 2 := by
    refine norm_kernel_product hk (by linarith) hB ?_
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hY0]
    have hpow := Real.rpow_le_rpow_of_exponent_le hY hz'
    rw [Real.rpow_ofNat] at hpow
    have hF := hc (s + z) (by rw [add_re]; linarith) (by rw [add_re]; linarith)
    have hi : 1 + |(s + z).im| ≤ (1 + |s.im|) * (1 + |z.im|) := height_add _ _
    refine (mul_le_mul hpow hF (norm_nonneg _) (sq_nonneg _)).trans ?_
    calc
      _ ≤ Y ^ 2 * (C * ((1 + |s.im|) * (1 + |z.im|)) ^ m) := by gcongr
      _ = _ := by unfold B; rw [mul_pow]; ring
  obtain ⟨hi, _, he⟩ := vertical_shift_single_pole (F := H) (by linarith)
    (by linarith) (by norm_num) (mul_nonneg hB (rieszBound_pos k).le) hd hbound
  have heq : smoothIntegrand F k s Y = fun z => H z / z := by
    funext z
    rw [smoothIntegrand, rieszMellinKernel_eq, ← mul_div_assoc]
  have hzero : H 0 = F s := by simp [H, riesz_at_zero]
  rw [heq, he, hzero]
  exact ⟨hi, rfl⟩

/-- The exact smoothed polynomial remainder on the left vertical line. -/
theorem smooth_error {a : ℕ → ℂ} {F : ℂ → ℂ} {m k N : ℕ} {Y u : ℝ} {s : ℂ}
    (hf : Differentiable ℂ F) (hg : stripPolynomial F m) (ha : a 0 = 0)
    (hseries : ∀ w : ℂ, 1 < w.re → LSeriesHasSum a w (F w)) (hk : m + 2 ≤ k)
    (hY : 1 ≤ Y) (hN : Y ≤ N) (hs : 1 / 2 < s.re) (hs' : s.re ≤ 1)
    (hu : 1 / 8 ≤ u) (hu' : u < 1 / 2) :
    Integrable (fun t : ℝ => smoothIntegrand F k s Y (line (u - s.re) t)) ∧
      poly a N (cutoff k Y) s - F s = verticalIntegral (smoothIntegrand F k s Y) (u - s.re) := by
  obtain ⟨hi, hv⟩ := smooth_shift hf hg hk hY hs hs' hu hu'
  rw [(smooth_right ha hseries (by omega : 2 ≤ k) (by linarith : 0 < Y) hN
    (by linarith : 0 ≤ s.re)).2] at hv
  exact ⟨hi, sub_eq_of_eq_add hv⟩

private theorem pointwise_decay (F : ℂ → ℂ) {k r : ℕ} (hk : r + 2 ≤ k)
    {Y : ℝ} (hY : 1 ≤ Y) {s : ℂ} {σ u : ℝ} {b : ℝ} (hb0 : 1 / 2 < b) (hσ : b ≤ σ) (hs : σ ≤ s.re)
    (hs' : s.re ≤ 1) (hu : 1 / 8 ≤ u) (hu' : u ≤ 1 - b) (t : ℝ) :
    ‖smoothIntegrand F k s Y (line (u - s.re) t)‖ ≤
      (2 * b - 1)⁻¹ * rieszBound k * Y ^ (u - σ) / (1 + |t|) ^ (r + 2) * ‖F (line u (s.im + t))‖ := by
  let z := line (u - s.re) t
  have hY0 : 0 < Y := by linarith
  have hb := rieszBound_pos k
  have hgap : 0 < 2 * b - 1 := by linarith
  have hz : 2 * b - 1 ≤ ‖z‖ := by
    have h := abs_re_le_norm z
    rw [abs_le] at h
    have hz' : z.re = u - s.re := line_re _ _
    linarith
  have he : s + z = line u (s.im + t) := by
    unfold z
    rw [add_comm, line_translate, add_comm t]
  have hdec := riesz_decay hk (show -7 / 8 ≤ z.re by unfold z; rw [line_re]; linarith)
  change ‖smoothIntegrand F k s Y z‖ ≤ _
  rw [smoothIntegrand, rieszMellinKernel_eq, norm_mul, norm_mul, norm_div,
    norm_cpow_eq_rpow_re_of_pos hY0, he]
  rw [show z.im = t from line_im _ _] at hdec
  have hpow : Y ^ z.re ≤ Y ^ (u - σ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by unfold z; rw [line_re]; linarith)
  have hrat := (div_le_div_of_nonneg_right hdec (norm_nonneg z)).trans
    (div_le_div_of_nonneg_left (by positivity) hgap hz)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) hrat
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The first-moment constant including the reciprocal pole gap `(2 * b - 1)⁻¹`. -/
def smoothingConstant (k : ℕ) (b : ℝ) : ℝ := (2 * b - 1)⁻¹ * intBound * rieszBound k

theorem smoothingConstant_nonneg (k : ℕ) {b : ℝ} (hb : 1 / 2 < b) : 0 ≤ smoothingConstant k b :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) intBound_nonneg) (rieszBound_pos k).le

/-- A first-moment approximate formula, valid both for an ordinary series
and for its product with a finite mollifier. -/
theorem sum_smooth_error {ι : Type*} (J : Finset ι) (F : ι → ℂ → ℂ)
    (a : ι → ℕ → ℂ) (s : ι → ℂ) {Y u σ B : ℝ} {k m r N : ℕ}
    (hk : m + 2 ≤ k) (hk' : r + 2 ≤ k)
    (hY : 1 ≤ Y) (hN : Y ≤ N) {b : ℝ} (hu : 1 / 8 ≤ u) (hu' : u ≤ 1 - b)
    (hb0 : 1 / 2 < b) (hσ : b ≤ σ) (hs : ∀ j ∈ J, σ ≤ (s j).re ∧ (s j).re ≤ 1)
    (hf : ∀ j ∈ J, Differentiable ℂ (F j)) (hg : ∀ j ∈ J, stripPolynomial (F j) m)
    (ha : ∀ j ∈ J, a j 0 = 0)
    (hseries : ∀ j ∈ J, ∀ w : ℂ, 1 < w.re → LSeriesHasSum (a j) w (F j w))
    (hbound : ∀ t : ℝ, (∑ j ∈ J, ‖F j (line u ((s j).im + t))‖) ≤ B * (1 + |t|) ^ r) :
    (∑ j ∈ J, ‖poly (a j) N (cutoff k Y) (s j) - F j (s j)‖) ≤
      smoothingConstant k b * Y ^ (u - σ) * B := by
  let H (j : ι) := smoothIntegrand (F j) k (s j) Y
  let l (j : ι) := u - (s j).re
  have he (j : ι) (hj : j ∈ J) :
      Integrable (fun t : ℝ => H j (line (l j) t)) ∧
        poly (a j) N (cutoff k Y) (s j) - F j (s j) = verticalIntegral (H j) (l j) := by
    obtain ⟨h1, h2⟩ := hs j hj
    exact smooth_error (hf j hj) (hg j hj) (ha j hj) (hseries j hj) hk
      hY hN (by linarith) h2 hu (by linarith)
  have hp : (∑ j ∈ J, ‖poly (a j) N (cutoff k Y) (s j) - F j (s j)‖) =
      ∑ j ∈ J, ‖verticalIntegral (H j) (l j)‖ :=
    sum_congr rfl (fun j hj => congrArg norm (he j hj).2)
  rw [hp, smoothingConstant,
    show (2 * b - 1)⁻¹ * intBound * rieszBound k * Y ^ (u - σ) * B =
      intBound * ((2 * b - 1)⁻¹ * rieszBound k * Y ^ (u - σ) * B) by ring]
  apply sum_norm_vertical_le (fun j hj => (he j hj).1)
  intro t
  have hb := rieszBound_pos k
  have hgap : 0 < 2 * b - 1 := by linarith
  refine (sum_le_sum (fun j hj =>
    pointwise_decay (F j) hk' hY hb0 hσ (hs j hj).1 (hs j hj).2 hu hu' t)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hbound t) (by positivity)).trans (le_of_eq ?_)
  have hh : 0 < 1 + |t| := by positivity
  rw [pow_add]
  field_simp

end TruthMines.Core.NumberTheory.Analytic.RieszPolynomial
