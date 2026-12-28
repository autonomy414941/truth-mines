module

public import TruthMines.Results.PPWEigenvalueSumConjecture.WitnessRegularity

/-!
# 9-Slab Anisotropic Barta Reduction (`PlanarPPWBartaCoverHolds` → Rescaled Trial Energy Bound)

Bridges the finite rational certificate `PlanarPPWBartaCoverHolds` 1-to-1 to the pointwise
anisotropic Barta inequality across the full anisotropy interval `h ∈ [0, 1)`:

* **Slab 0 (`h ∈ [0, 36/200]`)**: `O(h²)`-divided disk Barta family (`Regime1SlabCert certSlab0`)
  with exact cancellation of the `O(h⁰)` and `O(h¹)` deficits and quadratic-over-affine
  perspective convexity.
* **Slabs 1–5 (`h ∈ [36/200, 170/200]`)**: disk-supported Barta witnesses (`DiskSlabCert`) with
  perspective-convex flux interpolation across each slab `[h_a, h_b]`.
* **Slabs 6–8 (`h ∈ [170/200, 1)`)**: elongated ellipse-supported (`R₁ > 1, R₂ > 1`) Barta
  witnesses (`EllipseSlabCert`) covering `{|y|² < 1}`, the outer ellipse annulus, and the
  ellipse exterior, including the degenerate `h_b = 1` endpoint of `certSlab8`.
-/


@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped BigOperators Real
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

/-! ## 1. Polar Ray Coordinates, Perspective Convexity, and Universal Witness Constructor -/

def rayT (y : Plane) : ℝ :=
  y.1 ^ 2 + y.2 ^ 2

def rayC (y : Plane) : ℝ :=
  if y.1 ^ 2 + y.2 ^ 2 = 0 then (1 / 2 : ℝ) else y.1 ^ 2 / (y.1 ^ 2 + y.2 ^ 2)

lemma rayT_nonneg (y : Plane) : 0 ≤ rayT y := by
  unfold rayT; positivity

lemma rayC_mem_Icc (y : Plane) : rayC y ∈ Icc (0 : ℝ) 1 := by
  unfold rayC
  by_cases h0 : y.1 ^ 2 + y.2 ^ 2 = 0
  · simp only [h0, ↓reduceIte]; constructor <;> norm_num
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < y.1 ^ 2 + y.2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    exact ⟨div_nonneg (sq_nonneg _) (le_of_lt hpos),
      (div_le_one hpos).mpr (by linarith [sq_nonneg y.2])⟩

lemma rayT_mul_rayC (y : Plane) : rayT y * rayC y = y.1 ^ 2 := by
  unfold rayT rayC
  by_cases h0 : y.1 ^ 2 + y.2 ^ 2 = 0
  · have hx : y.1 ^ 2 = 0 := by linarith [sq_nonneg y.1, sq_nonneg y.2]
    simp [hx]
  · simp only [h0, ↓reduceIte]; field_simp [h0]

lemma rayT_mul_one_sub_rayC (y : Plane) : rayT y * (1 - rayC y) = y.2 ^ 2 := by
  have h1 := rayT_mul_rayC y
  unfold rayT at h1 ⊢
  linarith

/-- Joint convexity of the perspective function `(n, d) ↦ n² / d`, including the degenerate
right endpoint `d₁ = 0, n₁ = 0` when `θ < 1`. -/
lemma sq_div_linear_le {θ d₀ d₁ n₀ n₁ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hd₀ : 0 < d₀) (hd₁ : 0 ≤ d₁)
    (hn₁ : d₁ = 0 → n₁ = 0) (hpos : θ < 1 ∨ 0 < d₁) :
    ((1 - θ) * n₀ + θ * n₁) ^ 2 / ((1 - θ) * d₀ + θ * d₁) ≤
      (1 - θ) * (n₀ ^ 2 / d₀) + θ * (n₁ ^ 2 / d₁) := by
  rcases eq_or_lt_of_le hd₁ with hd₁_zero | hd₁_pos
  · subst hd₁_zero
    rw [hn₁ rfl]
    have hθ1 : θ < 1 := hpos.resolve_right (lt_irrefl 0)
    have h1m : 1 - θ ≠ 0 := ne_of_gt (by linarith)
    have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
    simp only [mul_zero, add_zero, div_zero]
    apply le_of_eq
    field_simp [h1m, hd₀_ne]
  · have hd_pos : 0 < (1 - θ) * d₀ + θ * d₁ := by
      rcases eq_or_lt_of_le hθ.1 with h0 | h0
      · subst h0; simp [hd₀]
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith [hθ.2]) (le_of_lt hd₀))
          (mul_pos h0 hd₁_pos)
    rw [div_le_iff₀ hd_pos]
    have hdiff :
        ((1 - θ) * (n₀ ^ 2 / d₀) + θ * (n₁ ^ 2 / d₁)) * ((1 - θ) * d₀ + θ * d₁) -
          ((1 - θ) * n₀ + θ * n₁) ^ 2 =
        (1 - θ) * θ * (d₀ * n₁ - d₁ * n₀) ^ 2 / (d₀ * d₁) := by
      field_simp [ne_of_gt hd₀, ne_of_gt hd₁_pos]; ring
    have hnn : 0 ≤ (1 - θ) * θ * (d₀ * n₁ - d₁ * n₀) ^ 2 / (d₀ * d₁) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (by linarith [hθ.2]) hθ.1) (sq_nonneg _))
        (mul_nonneg (le_of_lt hd₀) (le_of_lt hd₁_pos))
    linarith

lemma ppwDelta_gt_one : 1 < ppwDelta :=
  one_lt_diff_sq_firstZeros

/-- Global uniform upper bound on `ppwBartaPotential h α` across all `y : Plane`. -/
lemma exists_upper_bound_ppwBartaPotential (h α : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Plane, ppwBartaPotential h α y ≤ M := by
  have hγ_ne : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
  let gW1 : ℝ → ℝ := fun s =>
    4 * (abProfileDeriv s / abLimitGamma) *
      (abProfile s / abLimitGamma + s * (abProfileDeriv s / abLimitGamma))
  have hgW1_cont : Continuous gW1 :=
    (continuous_const.mul (continuous_abProfileDeriv.div_const _)).mul
      ((continuous_abProfile.div_const _).add
        (continuous_id.mul (continuous_abProfileDeriv.div_const _)))
  obtain ⟨MW1, hMW1⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hgW1_cont.continuousOn
  let C1 : ℝ := max MW1 1
  have hC1_ge1 : 1 ≤ C1 := le_max_right _ _
  have hC1_nn : 0 ≤ C1 := by linarith
  have hΔ_pos : 0 < ppwDelta := lt_trans zero_lt_one ppwDelta_gt_one
  refine ⟨ppwDelta + |h| * C1 + |α|, by positivity, fun y => ?_⟩
  unfold ppwBartaPotential
  set t := y.1 ^ 2 + y.2 ^ 2
  set q := y.1 ^ 2 - y.2 ^ 2
  have ht_nn : 0 ≤ t := by positivity
  have hq_abs : |q| ≤ t :=
    abs_le.mpr ⟨by dsimp [q, t]; linarith [sq_nonneg y.1, sq_nonneg y.2],
                by dsimp [q, t]; linarith [sq_nonneg y.1, sq_nonneg y.2]⟩
  by_cases ht1 : t < 1
  · simp only [ht1, ↓reduceIte]
    have hD_ne : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht1)
    have hp_eq : besselP t = abProfile t / abLimitGamma := by
      unfold besselP abProfile; simp only [ht1, ↓reduceIte]; field_simp [hγ_ne, hD_ne]
    have hpd_eq : besselPD1 t = abProfileDeriv t / abLimitGamma := by
      unfold besselPD1 abProfileDeriv; simp only [ht1, ↓reduceIte]; field_simp [hγ_ne, hD_ne]
    have htp2_le : t * (besselP t) ^ 2 ≤ 1 := by
      have hrad : t * (besselP t) ^ 2 = abRadSq t := by
        unfold abRadSq; rw [hp_eq]; field_simp [hγ_ne]
      rw [hrad]; exact (abRadSq_bounds ht_nn).2
    have hW0_le : besselW0 t ≤ ppwDelta := by
      unfold besselW0
      nlinarith [htp2_le, hΔ_pos, sq_nonneg (besselP t),
        sq_nonneg (besselP t + 2 * t * besselPD1 t)]
    have hW1_abs : |q * besselW1Rad t| ≤ C1 := by
      rw [abs_mul]
      have hq1 : |q| ≤ 1 := hq_abs.trans (le_of_lt ht1)
      have hg_eq : besselW1Rad t = gW1 t := by
        unfold besselW1Rad; dsimp [gW1]; rw [hp_eq, hpd_eq]
      rw [hg_eq]
      have hgb : |gW1 t| ≤ C1 :=
        (Real.norm_eq_abs _ ▸ hMW1 t ⟨ht_nn, le_of_lt ht1⟩).trans (le_max_left _ _)
      nlinarith [abs_nonneg q, abs_nonneg (gW1 t)]
    have hW1_le : h * (q * besselW1Rad t) ≤ |h| * C1 := by
      calc
        h * (q * besselW1Rad t) ≤ |h * (q * besselW1Rad t)| := le_abs_self _
        _ = |h| * |q * besselW1Rad t| := abs_mul _ _
        _ ≤ |h| * C1 := mul_le_mul_of_nonneg_left hW1_abs (abs_nonneg h)
    have hqp2_abs : |q * (besselP t) ^ 2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (besselP t))]
      exact (mul_le_mul_of_nonneg_right hq_abs (sq_nonneg _)).trans htp2_le
    have hα_le : α * (q * (besselP t) ^ 2) ≤ |α| := by
      calc
        α * (q * (besselP t) ^ 2) ≤ |α * (q * (besselP t) ^ 2)| := le_abs_self _
        _ = |α| * |q * (besselP t) ^ 2| := abs_mul _ _
        _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left hqp2_abs (abs_nonneg α)
        _ = |α| := mul_one _
    linarith
  · simp only [ht1, ↓reduceIte]
    have ht_ge1 : 1 ≤ t := not_lt.mp ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hinv_nn : 0 ≤ 1 / t := by positivity
    have hinv_le1 : 1 / t ≤ 1 := div_le_one_of_le₀ ht_ge1 (le_of_lt ht_pos)
    have hqt_abs : |q * (1 / t)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hinv_nn]
      exact (mul_le_mul_of_nonneg_right hq_abs hinv_nn).trans
        (by rw [mul_one_div_cancel (ne_of_gt ht_pos)])
    have hW1_le : h * (-(q * (1 / t)) * (1 / t)) ≤ |h| * C1 := by
      have habs : |-(q * (1 / t)) * (1 / t)| ≤ C1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg hinv_nn]
        nlinarith [hqt_abs, hinv_le1, hC1_ge1, abs_nonneg (q * (1 / t))]
      calc
        h * (-(q * (1 / t)) * (1 / t)) ≤ |h * (-(q * (1 / t)) * (1 / t))| := le_abs_self _
        _ = |h| * |-(q * (1 / t)) * (1 / t)| := abs_mul _ _
        _ ≤ |h| * C1 := mul_le_mul_of_nonneg_left habs (abs_nonneg h)
    have hα_le : α * (q * (1 / t)) ≤ |α| := by
      calc
        α * (q * (1 / t)) ≤ |α * (q * (1 / t))| := le_abs_self _
        _ = |α| * |q * (1 / t)| := abs_mul _ _
        _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left hqt_abs (abs_nonneg α)
        _ = |α| := mul_one _
    linarith
/-- Synthesizes `AnisotropicBartaWitness R₁ R₂` automatically once the pointwise Barta deficit is
non-negative on `{y | 0 < w y}`. -/
def mkAnisotropicBartaWitness {R₁ R₂ h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) (α : ℝ)
    (w w11 w22 U1 U2 dU1 dU2 : Plane → ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (contDiff_w : ContDiff ℝ 1 w)
    (w_nonneg : ∀ y, 0 ≤ w y)
    (w_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
      |w y| ≤ B ∧ |(planeGrad w y).1| ≤ B ∧ |(planeGrad w y).2| ≤ B)
    (meas_w11 : AEStronglyMeasurable w11 volume)
    (meas_w22 : AEStronglyMeasurable w22 volume)
    (w2_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |w11 y| ≤ B ∧ |w22 y| ≤ B)
    (deriv_w11 : ∀ y, y ∉ bartaCurveSet R₁ R₂ →
      HasDerivAt (fun s => (planeGrad w (s, y.2)).1) (w11 y) y.1)
    (deriv_w22 : ∀ y, y ∉ bartaCurveSet R₁ R₂ →
      HasDerivAt (fun s => (planeGrad w (y.1, s)).2) (w22 y) y.2)
    (cont_U1 : Continuous U1)
    (cont_U2 : Continuous U2)
    (U_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |U1 y| ≤ B ∧ |U2 y| ≤ B)
    (meas_dU1 : AEStronglyMeasurable dU1 volume)
    (meas_dU2 : AEStronglyMeasurable dU2 volume)
    (dU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |dU1 y| ≤ B ∧ |dU2 y| ≤ B)
    (deriv_U1 : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => U1 (s, y.2)) (dU1 y) y.1)
    (deriv_U2 : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => U2 (y.1, s)) (dU2 y) y.2)
    (U_zero_of_w_zero : ∀ y, w y = 0 → U1 y = 0 ∧ U2 y = 0)
    (hpt_pos : ∀ y : Plane, 0 < w y →
      0 ≤ ppwBartaPotential h α y -
        firstZeroBesselJ0 ^ 2 * w y -
        (1 / 2 : ℝ) * ((1 - h) * w11 y + (1 + h) * w22 y) -
        (1 - h) * (dU1 y + (U1 y) ^ 2 / w y) -
        (1 + h) * (dU2 y + (U2 y) ^ 2 / w y)) :
    AnisotropicBartaWitness R₁ R₂ where
  w := w
  w11 := w11
  w22 := w22
  U1 := U1
  U2 := U2
  dU1 := dU1
  dU2 := dU2
  hR₁ := hR₁
  hR₂ := hR₂
  contDiff_w := contDiff_w
  w_nonneg := w_nonneg
  w_bdd := w_bdd
  meas_w11 := meas_w11
  meas_w22 := meas_w22
  w2_bdd := w2_bdd
  deriv_w11 := deriv_w11
  deriv_w22 := deriv_w22
  cont_U1 := cont_U1
  cont_U2 := cont_U2
  U_bdd := U_bdd
  meas_dU1 := meas_dU1
  meas_dU2 := meas_dU2
  dU_bdd := dU_bdd
  deriv_U1 := deriv_U1
  deriv_U2 := deriv_U2
  U_zero_of_w_zero := U_zero_of_w_zero
  quot_bdd := by
    obtain ⟨Mpot, hMpot0, hMpot⟩ := exists_upper_bound_ppwBartaPotential h α
    obtain ⟨Bw2, hBw20, hw2⟩ := w2_bdd
    obtain ⟨BdU, hBdU0, hdU⟩ := dU_bdd
    have h1m : 0 < 1 - h := by linarith
    have h1p : 0 < 1 + h := by linarith
    refine ⟨(Mpot + Bw2 + 4 * BdU) / (1 - h), div_nonneg (by linarith) (le_of_lt h1m), fun y => ?_⟩
    rcases eq_or_lt_of_le (w_nonneg y) with hw0 | hw_pos
    · rw [← hw0, div_zero, div_zero]
      exact ⟨div_nonneg (by linarith) (le_of_lt h1m), div_nonneg (by linarith) (le_of_lt h1m)⟩
    · have hpt := hpt_pos y hw_pos
      have hq1_nn : 0 ≤ (U1 y) ^ 2 / w y := div_nonneg (sq_nonneg _) (le_of_lt hw_pos)
      have hq2_nn : 0 ≤ (U2 y) ^ 2 / w y := div_nonneg (sq_nonneg _) (le_of_lt hw_pos)
      have hpot := hMpot y
      have hw11_le := (abs_le.mp (hw2 y).1).1
      have hw22_le := (abs_le.mp (hw2 y).2).1
      have hdU1_le := (abs_le.mp (hdU y).1).1
      have hdU2_le := (abs_le.mp (hdU y).2).1
      have hw_term_nn : 0 ≤ firstZeroBesselJ0 ^ 2 * w y :=
        mul_nonneg (sq_nonneg _) (le_of_lt hw_pos)
      have hsum_le :
          (1 - h) * ((U1 y) ^ 2 / w y) + (1 + h) * ((U2 y) ^ 2 / w y) ≤
            Mpot + Bw2 + 4 * BdU := by
        nlinarith
      constructor
      · rw [le_div_iff₀ h1m]
        nlinarith
      · rw [le_div_iff₀ h1m]
        nlinarith

/-! ## 2. Composable Weight and Drift Witness Pieces -/

lemma planeGrad_add_fn {f g : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (y : Plane) :
    planeGrad (fun p => f p + g p) y =
      ((planeGrad f y).1 + (planeGrad g y).1, (planeGrad f y).2 + (planeGrad g y).2) := by
  have hdf := (hf.differentiable (by simp) y).hasFDerivAt
  have hdg := (hg.differentiable (by simp) y).hasFDerivAt
  have hsum : HasFDerivAt (fun p => f p + g p) (fderiv ℝ f y + fderiv ℝ g y) y := hdf.add hdg
  unfold planeGrad
  rw [hsum.fderiv]
  simp

lemma planeGrad_const_mul_fn (c : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (y : Plane) :
    planeGrad (fun p => c * f p) y =
      (c * (planeGrad f y).1, c * (planeGrad f y).2) := by
  have hdf := ((hf.differentiable (by simp) y).hasFDerivAt).const_mul c
  unfold planeGrad
  rw [hdf.fderiv]
  simp [smul_eq_mul]

structure WeightPiece (R₁ R₂ : ℝ) where
  w : Plane → ℝ
  w11 : Plane → ℝ
  w22 : Plane → ℝ
  contDiff_w : ContDiff ℝ 1 w
  w_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
    |w y| ≤ B ∧ |(planeGrad w y).1| ≤ B ∧ |(planeGrad w y).2| ≤ B
  meas_w11 : AEStronglyMeasurable w11 volume
  meas_w22 : AEStronglyMeasurable w22 volume
  w2_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |w11 y| ≤ B ∧ |w22 y| ≤ B
  deriv_w11 : ∀ y, y ∉ bartaCurveSet R₁ R₂ →
    HasDerivAt (fun s => (planeGrad w (s, y.2)).1) (w11 y) y.1
  deriv_w22 : ∀ y, y ∉ bartaCurveSet R₁ R₂ →
    HasDerivAt (fun s => (planeGrad w (y.1, s)).2) (w22 y) y.2

def WeightPiece.add {R₁ R₂ : ℝ} (P Q : WeightPiece R₁ R₂) : WeightPiece R₁ R₂ where
  w := fun y => P.w y + Q.w y
  w11 := fun y => P.w11 y + Q.w11 y
  w22 := fun y => P.w22 y + Q.w22 y
  contDiff_w := P.contDiff_w.add Q.contDiff_w
  w_bdd := by
    obtain ⟨B₁, hB₁, h₁⟩ := P.w_bdd
    obtain ⟨B₂, hB₂, h₂⟩ := Q.w_bdd
    refine ⟨B₁ + B₂, by linarith, fun y => ?_⟩
    rw [planeGrad_add_fn P.contDiff_w Q.contDiff_w y]
    exact ⟨(abs_add_le _ _).trans (add_le_add (h₁ y).1 (h₂ y).1),
           (abs_add_le _ _).trans (add_le_add (h₁ y).2.1 (h₂ y).2.1),
           (abs_add_le _ _).trans (add_le_add (h₁ y).2.2 (h₂ y).2.2)⟩
  meas_w11 := P.meas_w11.add Q.meas_w11
  meas_w22 := P.meas_w22.add Q.meas_w22
  w2_bdd := by
    obtain ⟨B₁, hB₁, h₁⟩ := P.w2_bdd
    obtain ⟨B₂, hB₂, h₂⟩ := Q.w2_bdd
    exact ⟨B₁ + B₂, by linarith, fun y =>
      ⟨(abs_add_le _ _).trans (add_le_add (h₁ y).1 (h₂ y).1),
       (abs_add_le _ _).trans (add_le_add (h₁ y).2 (h₂ y).2)⟩⟩
  deriv_w11 := fun y hy => by
    have hfun : (fun s => (planeGrad (fun p => P.w p + Q.w p) (s, y.2)).1) =
        fun s => (planeGrad P.w (s, y.2)).1 + (planeGrad Q.w (s, y.2)).1 := by
      ext s; rw [planeGrad_add_fn P.contDiff_w Q.contDiff_w (s, y.2)]
    rw [hfun]; exact (P.deriv_w11 y hy).add (Q.deriv_w11 y hy)
  deriv_w22 := fun y hy => by
    have hfun : (fun s => (planeGrad (fun p => P.w p + Q.w p) (y.1, s)).2) =
        fun s => (planeGrad P.w (y.1, s)).2 + (planeGrad Q.w (y.1, s)).2 := by
      ext s; rw [planeGrad_add_fn P.contDiff_w Q.contDiff_w (y.1, s)]
    rw [hfun]; exact (P.deriv_w22 y hy).add (Q.deriv_w22 y hy)

def WeightPiece.smul {R₁ R₂ : ℝ} (c : ℝ) (P : WeightPiece R₁ R₂) : WeightPiece R₁ R₂ where
  w := fun y => c * P.w y
  w11 := fun y => c * P.w11 y
  w22 := fun y => c * P.w22 y
  contDiff_w := contDiff_const.mul P.contDiff_w
  w_bdd := by
    obtain ⟨B, hB, h⟩ := P.w_bdd
    refine ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => ?_⟩
    rw [planeGrad_const_mul_fn c P.contDiff_w y, abs_mul, abs_mul, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_left (h y).1 (abs_nonneg c),
           mul_le_mul_of_nonneg_left (h y).2.1 (abs_nonneg c),
           mul_le_mul_of_nonneg_left (h y).2.2 (abs_nonneg c)⟩
  meas_w11 := P.meas_w11.const_mul c
  meas_w22 := P.meas_w22.const_mul c
  w2_bdd := by
    obtain ⟨B, hB, h⟩ := P.w2_bdd
    refine ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => ?_⟩
    rw [abs_mul, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_left (h y).1 (abs_nonneg c),
           mul_le_mul_of_nonneg_left (h y).2 (abs_nonneg c)⟩
  deriv_w11 := fun y hy => by
    have hfun : (fun s => (planeGrad (fun p => c * P.w p) (s, y.2)).1) =
        fun s => c * (planeGrad P.w (s, y.2)).1 := by
      ext s; rw [planeGrad_const_mul_fn c P.contDiff_w (s, y.2)]
    rw [hfun]; exact (P.deriv_w11 y hy).const_mul c
  deriv_w22 := fun y hy => by
    have hfun : (fun s => (planeGrad (fun p => c * P.w p) (y.1, s)).2) =
        fun s => c * (planeGrad P.w (y.1, s)).2 := by
      ext s; rw [planeGrad_const_mul_fn c P.contDiff_w (y.1, s)]
    rw [hfun]; exact (P.deriv_w22 y hy).const_mul c

structure DriftPiece1 (R₁ R₂ : ℝ) where
  U : Plane → ℝ
  dU : Plane → ℝ
  cont_U : Continuous U
  U_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |U y| ≤ B
  meas_dU : AEStronglyMeasurable dU volume
  dU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |dU y| ≤ B
  deriv_U : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => U (s, y.2)) (dU y) y.1

def DriftPiece1.zero (R₁ R₂ : ℝ) : DriftPiece1 R₁ R₂ where
  U := fun _ => 0
  dU := fun _ => 0
  cont_U := continuous_const
  U_bdd := ⟨0, le_rfl, fun _ => by simp⟩
  meas_dU := aestronglyMeasurable_const
  dU_bdd := ⟨0, le_rfl, fun _ => by simp⟩
  deriv_U := fun y _ => hasDerivAt_const y.1 0

def DriftPiece1.add {R₁ R₂ : ℝ} (P Q : DriftPiece1 R₁ R₂) : DriftPiece1 R₁ R₂ where
  U := fun y => P.U y + Q.U y
  dU := fun y => P.dU y + Q.dU y
  cont_U := P.cont_U.add Q.cont_U
  U_bdd := by
    obtain ⟨B₁, hB₁, h₁⟩ := P.U_bdd
    obtain ⟨B₂, hB₂, h₂⟩ := Q.U_bdd
    exact ⟨B₁ + B₂, by linarith, fun y => (abs_add_le _ _).trans (add_le_add (h₁ y) (h₂ y))⟩
  meas_dU := P.meas_dU.add Q.meas_dU
  dU_bdd := by
    obtain ⟨B₁, hB₁, h₁⟩ := P.dU_bdd
    obtain ⟨B₂, hB₂, h₂⟩ := Q.dU_bdd
    exact ⟨B₁ + B₂, by linarith, fun y => (abs_add_le _ _).trans (add_le_add (h₁ y) (h₂ y))⟩
  deriv_U := fun y hy => (P.deriv_U y hy).add (Q.deriv_U y hy)

def DriftPiece1.smul {R₁ R₂ : ℝ} (c : ℝ) (P : DriftPiece1 R₁ R₂) : DriftPiece1 R₁ R₂ where
  U := fun y => c * P.U y
  dU := fun y => c * P.dU y
  cont_U := continuous_const.mul P.cont_U
  U_bdd := by
    obtain ⟨B, hB, h⟩ := P.U_bdd
    exact ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg c)⟩
  meas_dU := P.meas_dU.const_mul c
  dU_bdd := by
    obtain ⟨B, hB, h⟩ := P.dU_bdd
    exact ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg c)⟩
  deriv_U := fun y hy => (P.deriv_U y hy).const_mul c

structure DriftPiece2 (R₁ R₂ : ℝ) where
  U : Plane → ℝ
  dU : Plane → ℝ
  cont_U : Continuous U
  U_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |U y| ≤ B
  meas_dU : AEStronglyMeasurable dU volume
  dU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |dU y| ≤ B
  deriv_U : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => U (y.1, s)) (dU y) y.2

def DriftPiece2.add {R₁ R₂ : ℝ} (P Q : DriftPiece2 R₁ R₂) : DriftPiece2 R₁ R₂ where
  U := fun y => P.U y + Q.U y
  dU := fun y => P.dU y + Q.dU y
  cont_U := P.cont_U.add Q.cont_U
  U_bdd := by
    obtain ⟨B₁, hB₁, h₁⟩ := P.U_bdd
    obtain ⟨B₂, hB₂, h₂⟩ := Q.U_bdd
    exact ⟨B₁ + B₂, by linarith, fun y => (abs_add_le _ _).trans (add_le_add (h₁ y) (h₂ y))⟩
  meas_dU := P.meas_dU.add Q.meas_dU
  dU_bdd := by
    obtain ⟨B₁, hB₁, h₁⟩ := P.dU_bdd
    obtain ⟨B₂, hB₂, h₂⟩ := Q.dU_bdd
    exact ⟨B₁ + B₂, by linarith, fun y => (abs_add_le _ _).trans (add_le_add (h₁ y) (h₂ y))⟩
  deriv_U := fun y hy => (P.deriv_U y hy).add (Q.deriv_U y hy)

def DriftPiece2.smul {R₁ R₂ : ℝ} (c : ℝ) (P : DriftPiece2 R₁ R₂) : DriftPiece2 R₁ R₂ where
  U := fun y => c * P.U y
  dU := fun y => c * P.dU y
  cont_U := continuous_const.mul P.cont_U
  U_bdd := by
    obtain ⟨B, hB, h⟩ := P.U_bdd
    exact ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg c)⟩
  meas_dU := P.meas_dU.const_mul c
  dU_bdd := by
    obtain ⟨B, hB, h⟩ := P.dU_bdd
    exact ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg c)⟩
  deriv_U := fun y hy => (P.deriv_U y hy).const_mul c

def mkWitnessFromPieces {R₁ R₂ h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) (α : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (WP : WeightPiece R₁ R₂) (DP1 : DriftPiece1 R₁ R₂) (DP2 : DriftPiece2 R₁ R₂)
    (w_nonneg : ∀ y, 0 ≤ WP.w y)
    (U_zero : ∀ y, WP.w y = 0 → DP1.U y = 0 ∧ DP2.U y = 0)
    (hpt_pos : ∀ y : Plane, 0 < WP.w y →
      0 ≤ ppwBartaPotential h α y -
        firstZeroBesselJ0 ^ 2 * WP.w y -
        (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
        (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
        (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y)) :
    AnisotropicBartaWitness R₁ R₂ :=
  mkAnisotropicBartaWitness hh0 hh1 α WP.w WP.w11 WP.w22 DP1.U DP2.U DP1.dU DP2.dU
    hR₁ hR₂ WP.contDiff_w w_nonneg WP.w_bdd WP.meas_w11 WP.meas_w22 WP.w2_bdd
    WP.deriv_w11 WP.deriv_w22 DP1.cont_U DP2.cont_U
    (by
      obtain ⟨B₁, hB₁, h₁⟩ := DP1.U_bdd
      obtain ⟨B₂, hB₂, h₂⟩ := DP2.U_bdd
      exact ⟨max B₁ B₂, le_max_of_le_left hB₁, fun y =>
        ⟨(h₁ y).trans (le_max_left _ _), (h₂ y).trans (le_max_right _ _)⟩⟩)
    DP1.meas_dU DP2.meas_dU
    (by
      obtain ⟨B₁, hB₁, h₁⟩ := DP1.dU_bdd
      obtain ⟨B₂, hB₂, h₂⟩ := DP2.dU_bdd
      exact ⟨max B₁ B₂, le_max_of_le_left hB₁, fun y =>
        ⟨(h₁ y).trans (le_max_left _ _), (h₂ y).trans (le_max_right _ _)⟩⟩)
    DP1.deriv_U DP2.deriv_U U_zero hpt_pos

lemma exists_witness_of_pieces {R₁ R₂ h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) (α : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (WP : WeightPiece R₁ R₂) (DP1 : DriftPiece1 R₁ R₂) (DP2 : DriftPiece2 R₁ R₂)
    (w_nonneg : ∀ y, 0 ≤ WP.w y)
    (U_zero : ∀ y, WP.w y = 0 → DP1.U y = 0 ∧ DP2.U y = 0)
    (hpt_pos : ∀ y : Plane, 0 < WP.w y →
      0 ≤ ppwBartaPotential h α y -
        firstZeroBesselJ0 ^ 2 * WP.w y -
        (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
        (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
        (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y))
    (hpt_off : ∀ y : Plane, y ∉ bartaCurveSet R₁ R₂ →
      0 ≤ ppwBartaPotential h α y -
        firstZeroBesselJ0 ^ 2 * WP.w y -
        (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
        (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
        (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y)) :
    ∃ (R₁' R₂' α' : ℝ) (W : AnisotropicBartaWitness R₁' R₂'),
      ∀ y : Plane, y ∉ bartaCurveSet R₁' R₂' →
        0 ≤ ppwBartaPotential h α' y -
          firstZeroBesselJ0 ^ 2 * W.w y -
          (1 / 2 : ℝ) * ((1 - h) * W.w11 y + (1 + h) * W.w22 y) -
          (1 - h) * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) -
          (1 + h) * (W.dU2 y + (W.U2 y) ^ 2 / W.w y) :=
  ⟨R₁, R₂, α, mkWitnessFromPieces hh0 hh1 α hR₁ hR₂ WP DP1 DP2 w_nonneg U_zero hpt_pos, hpt_off⟩
def besselBaseU1 (y : Plane) : ℝ :=
  if y.1 ^ 2 + y.2 ^ 2 < 1 then 2 * y.1 * besselU0 (y.1 ^ 2 + y.2 ^ 2) else 0

def besselBaseDU1 (y : Plane) : ℝ :=
  if y.1 ^ 2 + y.2 ^ 2 < 1 then
    2 * besselU0 (y.1 ^ 2 + y.2 ^ 2) + 4 * y.1 ^ 2 * besselU0D1 (y.1 ^ 2 + y.2 ^ 2)
  else 0

def besselBaseU2 (y : Plane) : ℝ :=
  if y.1 ^ 2 + y.2 ^ 2 < 1 then 2 * y.2 * besselU0 (y.1 ^ 2 + y.2 ^ 2) else 0

def besselBaseDU2 (y : Plane) : ℝ :=
  if y.1 ^ 2 + y.2 ^ 2 < 1 then
    2 * besselU0 (y.1 ^ 2 + y.2 ^ 2) + 4 * y.2 ^ 2 * besselU0D1 (y.1 ^ 2 + y.2 ^ 2)
  else 0

def besselWeightPiece (R₁ R₂ : ℝ) : WeightPiece R₁ R₂ where
  w := besselBaseW
  w11 := besselBaseWD11
  w22 := besselBaseWD22
  contDiff_w := contDiff_besselBaseW
  w_bdd := by
    obtain ⟨Bw0, hBw0, hw0⟩ := exists_bound_of_continuous_zero_outside (R := 2) (by norm_num)
      contDiff_besselBaseW.continuous (fun y hy => besselBaseW_eq_zero_of_ge_one (by linarith))
    obtain ⟨Bdx, hBdx, hdx⟩ := exists_bound_of_continuous_zero_outside (R := 2) (by norm_num)
      (continuous_planeGrad_fst contDiff_besselBaseW) (fun y hy => by
        rw [planeGrad_besselBaseW_of_ne_one (ne_of_gt (by linarith))]
        simp [not_lt.mpr (by linarith : 1 ≤ y.1 ^ 2 + y.2 ^ 2)])
    obtain ⟨Bdz, hBdz, hdz⟩ := exists_bound_of_continuous_zero_outside (R := 2) (by norm_num)
      (continuous_planeGrad_snd contDiff_besselBaseW) (fun y hy => by
        rw [planeGrad_besselBaseW_of_ne_one (ne_of_gt (by linarith))]
        simp [not_lt.mpr (by linarith : 1 ≤ y.1 ^ 2 + y.2 ^ 2)])
    exact ⟨max Bw0 (max Bdx Bdz), le_max_of_le_left hBw0, fun y =>
      ⟨(hw0 y).trans (le_max_left _ _),
       (hdx y).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hdz y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  meas_w11 := by
    obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let g11 : Plane → ℝ := fun y =>
      2 * P.gp_c (y.1 ^ 2 + y.2 ^ 2) + 4 * y.1 ^ 2 * P.gpp_c (y.1 ^ 2 + y.2 ^ 2)
    have hg11_cont : Continuous g11 :=
      (continuous_const.mul (P.cont_gp.comp hcont_t)).add
        ((continuous_const.mul (continuous_fst.pow 2)).mul (P.cont_gpp.comp hcont_t))
    have heq11 : besselBaseWD11 = fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then g11 y else 0 := by
      ext y; unfold besselBaseWD11
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
        simp only [hlt, ↓reduceIte, g11, (P.eq_on _ hmem).1, (P.eq_on _ hmem).2.1]
      · simp only [hlt, ↓reduceIte]
    exact heq11 ▸ aestronglyMeasurable_if_normSq_lt hg11_cont
  meas_w22 := by
    obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let g22 : Plane → ℝ := fun y =>
      2 * P.gp_c (y.1 ^ 2 + y.2 ^ 2) + 4 * y.2 ^ 2 * P.gpp_c (y.1 ^ 2 + y.2 ^ 2)
    have hg22_cont : Continuous g22 :=
      (continuous_const.mul (P.cont_gp.comp hcont_t)).add
        ((continuous_const.mul (continuous_snd.pow 2)).mul (P.cont_gpp.comp hcont_t))
    have heq22 : besselBaseWD22 = fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then g22 y else 0 := by
      ext y; unfold besselBaseWD22
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
        simp only [hlt, ↓reduceIte, g22, (P.eq_on _ hmem).1, (P.eq_on _ hmem).2.1]
      · simp only [hlt, ↓reduceIte]
    exact heq22 ▸ aestronglyMeasurable_if_normSq_lt hg22_cont
  w2_bdd := by
    obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let g11 : Plane → ℝ := fun y =>
      2 * P.gp_c (y.1 ^ 2 + y.2 ^ 2) + 4 * y.1 ^ 2 * P.gpp_c (y.1 ^ 2 + y.2 ^ 2)
    let g22 : Plane → ℝ := fun y =>
      2 * P.gp_c (y.1 ^ 2 + y.2 ^ 2) + 4 * y.2 ^ 2 * P.gpp_c (y.1 ^ 2 + y.2 ^ 2)
    have hg11_cont : Continuous g11 :=
      (continuous_const.mul (P.cont_gp.comp hcont_t)).add
        ((continuous_const.mul (continuous_fst.pow 2)).mul (P.cont_gpp.comp hcont_t))
    have hg22_cont : Continuous g22 :=
      (continuous_const.mul (P.cont_gp.comp hcont_t)).add
        ((continuous_const.mul (continuous_snd.pow 2)).mul (P.cont_gpp.comp hcont_t))
    obtain ⟨B11, hB11, hb11⟩ := exists_bound_of_piecewise_ball (R := 1) (f := besselBaseWD11)
      zero_le_one hg11_cont
      (fun y hy => by
        have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hy⟩
        unfold besselBaseWD11; simp [hy, g11, (P.eq_on _ hmem).1, (P.eq_on _ hmem).2.1])
      (fun y hy => by unfold besselBaseWD11; simp [not_lt.mpr hy])
    obtain ⟨B22, hB22, hb22⟩ := exists_bound_of_piecewise_ball (R := 1) (f := besselBaseWD22)
      zero_le_one hg22_cont
      (fun y hy => by
        have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hy⟩
        unfold besselBaseWD22; simp [hy, g22, (P.eq_on _ hmem).1, (P.eq_on _ hmem).2.1])
      (fun y hy => by unfold besselBaseWD22; simp [not_lt.mpr hy])
    exact ⟨max B11 B22, le_max_of_le_left hB11, fun y =>
      ⟨(hb11 y).trans (le_max_left _ _), (hb22 y).trans (le_max_right _ _)⟩⟩
  deriv_w11 := fun y hy => hasDerivAt_besselBaseW_d11 (fun h1 => hy (Or.inl h1))
  deriv_w22 := fun y hy => hasDerivAt_besselBaseW_d22 (fun h1 => hy (Or.inl h1))

lemma continuous_besselBaseU1 : Continuous besselBaseU1 := by
  obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
  have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  let gU : Plane → ℝ := fun y =>
    2 * y.1 * ((1 - (y.1 ^ 2 + y.2 ^ 2)) * P.K0_c (y.1 ^ 2 + y.2 ^ 2))
  have hgU_cont : Continuous gU :=
    (continuous_const.mul continuous_fst).mul
      (((continuous_const.sub hcont_t)).mul (P.cont_K0.comp hcont_t))
  have heqU : besselBaseU1 = fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then gU y else 0 := by
    ext y; unfold besselBaseU1 besselU0
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      simp only [hlt, ↓reduceIte, gU, (P.eq_on _ hmem).2.2.2.2.2.1]
    · simp only [hlt, ↓reduceIte]
  rw [heqU]
  exact continuous_if_normSq_lt_one hgU_cont (fun y hy => by dsimp [gU]; rw [hy]; ring)

lemma continuous_besselBaseU2 : Continuous besselBaseU2 := by
  obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
  have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  let gU : Plane → ℝ := fun y =>
    2 * y.2 * ((1 - (y.1 ^ 2 + y.2 ^ 2)) * P.K0_c (y.1 ^ 2 + y.2 ^ 2))
  have hgU_cont : Continuous gU :=
    (continuous_const.mul continuous_snd).mul
      (((continuous_const.sub hcont_t)).mul (P.cont_K0.comp hcont_t))
  have heqU : besselBaseU2 = fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then gU y else 0 := by
    ext y; unfold besselBaseU2 besselU0
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      simp only [hlt, ↓reduceIte, gU, (P.eq_on _ hmem).2.2.2.2.2.1]
    · simp only [hlt, ↓reduceIte]
  rw [heqU]
  exact continuous_if_normSq_lt_one hgU_cont (fun y hy => by dsimp [gU]; rw [hy]; ring)

def besselDriftPiece1 (R₁ R₂ : ℝ) : DriftPiece1 R₁ R₂ where
  U := besselBaseU1
  dU := besselBaseDU1
  cont_U := continuous_besselBaseU1
  U_bdd := exists_bound_of_continuous_zero_outside (R := 1) zero_le_one continuous_besselBaseU1
    (fun y hy => by unfold besselBaseU1; simp [not_lt.mpr (le_of_lt hy)])
  meas_dU := by
    obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let gdU : Plane → ℝ := fun y =>
      2 * ((1 - (y.1 ^ 2 + y.2 ^ 2)) * P.K0_c (y.1 ^ 2 + y.2 ^ 2)) +
        4 * y.1 ^ 2 * P.U0D1_c (y.1 ^ 2 + y.2 ^ 2)
    have hgdU_cont : Continuous gdU :=
      (continuous_const.mul (((continuous_const.sub hcont_t)).mul (P.cont_K0.comp hcont_t))).add
        ((continuous_const.mul (continuous_fst.pow 2)).mul (P.cont_U0D1.comp hcont_t))
    have heqdU : besselBaseDU1 = fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then gdU y else 0 := by
      ext y; unfold besselBaseDU1 besselU0
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
        simp only [hlt, ↓reduceIte, gdU, (P.eq_on _ hmem).2.2.2.2.2.1,
          (P.eq_on _ hmem).2.2.2.2.2.2.1]
      · simp only [hlt, ↓reduceIte]
    exact heqdU ▸ aestronglyMeasurable_if_normSq_lt hgdU_cont
  dU_bdd := by
    obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let gdU : Plane → ℝ := fun y =>
      2 * ((1 - (y.1 ^ 2 + y.2 ^ 2)) * P.K0_c (y.1 ^ 2 + y.2 ^ 2)) +
        4 * y.1 ^ 2 * P.U0D1_c (y.1 ^ 2 + y.2 ^ 2)
    have hgdU_cont : Continuous gdU :=
      (continuous_const.mul (((continuous_const.sub hcont_t)).mul (P.cont_K0.comp hcont_t))).add
        ((continuous_const.mul (continuous_fst.pow 2)).mul (P.cont_U0D1.comp hcont_t))
    exact exists_bound_of_piecewise_ball (R := 1) zero_le_one hgdU_cont
      (fun y hy => by
        have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hy⟩
        unfold besselBaseDU1 besselU0
        simp [hy, gdU, (P.eq_on _ hmem).2.2.2.2.2.1, (P.eq_on _ hmem).2.2.2.2.2.2.1])
      (fun y hy => by unfold besselBaseDU1; simp [not_lt.mpr hy])
  deriv_U := fun y hy => by
    have hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1 := fun h1 => hy (Or.inl h1)
    have hct : Continuous (fun s : ℝ => s ^ 2 + y.2 ^ 2) :=
      (continuous_id.pow 2).add continuous_const
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · unfold besselBaseDU1; simp only [hlt, ↓reduceIte]
      have hev : (fun s => besselBaseU1 (s, y.2)) =ᶠ[𝓝 y.1]
          fun s => (2 * s) * besselU0 (s ^ 2 + y.2 ^ 2) := by
        filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
        unfold besselBaseU1; simp [show s ^ 2 + y.2 ^ 2 < 1 from hs]
      have ht_d : HasDerivAt (fun s : ℝ => s ^ 2 + y.2 ^ 2) (2 * y.1) y.1 := by
        simpa using (hasDerivAt_pow 2 y.1).add_const (y.2 ^ 2)
      have hcomp := HasDerivAt.comp y.1 (hasDerivAt_besselU0 hlt) ht_d
      change HasDerivAt (fun s : ℝ => besselU0 (s ^ 2 + y.2 ^ 2)) _ y.1 at hcomp
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 y.1 := by
        simpa using (hasDerivAt_id' y.1).const_mul 2
      exact ((hlin.mul hcomp).congr_deriv (by ring)).congr_of_eventuallyEq hev
    · have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
      unfold besselBaseDU1; simp only [hnot, ↓reduceIte]
      have hev : (fun s => besselBaseU1 (s, y.2)) =ᶠ[𝓝 y.1] fun _ => 0 := by
        filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
        unfold besselBaseU1; simp [not_lt.mpr (le_of_lt (show 1 < s ^ 2 + y.2 ^ 2 from hs))]
      exact (hasDerivAt_const y.1 (0 : ℝ)).congr_of_eventuallyEq hev

def besselDriftPiece2 (R₁ R₂ : ℝ) : DriftPiece2 R₁ R₂ where
  U := besselBaseU2
  dU := besselBaseDU2
  cont_U := continuous_besselBaseU2
  U_bdd := exists_bound_of_continuous_zero_outside (R := 1) zero_le_one continuous_besselBaseU2
    (fun y hy => by unfold besselBaseU2; simp [not_lt.mpr (le_of_lt hy)])
  meas_dU := by
    obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let gdU : Plane → ℝ := fun y =>
      2 * ((1 - (y.1 ^ 2 + y.2 ^ 2)) * P.K0_c (y.1 ^ 2 + y.2 ^ 2)) +
        4 * y.2 ^ 2 * P.U0D1_c (y.1 ^ 2 + y.2 ^ 2)
    have hgdU_cont : Continuous gdU :=
      (continuous_const.mul (((continuous_const.sub hcont_t)).mul (P.cont_K0.comp hcont_t))).add
        ((continuous_const.mul (continuous_snd.pow 2)).mul (P.cont_U0D1.comp hcont_t))
    have heqdU : besselBaseDU2 = fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then gdU y else 0 := by
      ext y; unfold besselBaseDU2 besselU0
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
        simp only [hlt, ↓reduceIte, gdU, (P.eq_on _ hmem).2.2.2.2.2.1,
          (P.eq_on _ hmem).2.2.2.2.2.2.1]
      · simp only [hlt, ↓reduceIte]
    exact heqdU ▸ aestronglyMeasurable_if_normSq_lt hgdU_cont
  dU_bdd := by
    obtain ⟨P⟩ := exists_clampedBesselPack certSlab0
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let gdU : Plane → ℝ := fun y =>
      2 * ((1 - (y.1 ^ 2 + y.2 ^ 2)) * P.K0_c (y.1 ^ 2 + y.2 ^ 2)) +
        4 * y.2 ^ 2 * P.U0D1_c (y.1 ^ 2 + y.2 ^ 2)
    have hgdU_cont : Continuous gdU :=
      (continuous_const.mul (((continuous_const.sub hcont_t)).mul (P.cont_K0.comp hcont_t))).add
        ((continuous_const.mul (continuous_snd.pow 2)).mul (P.cont_U0D1.comp hcont_t))
    exact exists_bound_of_piecewise_ball (R := 1) zero_le_one hgdU_cont
      (fun y hy => by
        have hmem : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hy⟩
        unfold besselBaseDU2 besselU0
        simp [hy, gdU, (P.eq_on _ hmem).2.2.2.2.2.1, (P.eq_on _ hmem).2.2.2.2.2.2.1])
      (fun y hy => by unfold besselBaseDU2; simp [not_lt.mpr hy])
  deriv_U := fun y hy => by
    have hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1 := fun h1 => hy (Or.inl h1)
    have hct : Continuous (fun s : ℝ => y.1 ^ 2 + s ^ 2) :=
      continuous_const.add (continuous_id.pow 2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · unfold besselBaseDU2; simp only [hlt, ↓reduceIte]
      have hev : (fun s => besselBaseU2 (y.1, s)) =ᶠ[𝓝 y.2]
          fun s => (2 * s) * besselU0 (y.1 ^ 2 + s ^ 2) := by
        filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
        unfold besselBaseU2; simp [show y.1 ^ 2 + s ^ 2 < 1 from hs]
      have ht_d : HasDerivAt (fun s : ℝ => y.1 ^ 2 + s ^ 2) (2 * y.2) y.2 := by
        simpa using (hasDerivAt_pow 2 y.2).const_add (y.1 ^ 2)
      have hcomp := HasDerivAt.comp y.2 (hasDerivAt_besselU0 hlt) ht_d
      change HasDerivAt (fun s : ℝ => besselU0 (y.1 ^ 2 + s ^ 2)) _ y.2 at hcomp
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 y.2 := by
        simpa using (hasDerivAt_id' y.2).const_mul 2
      exact ((hlin.mul hcomp).congr_deriv (by ring)).congr_of_eventuallyEq hev
    · have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
      unfold besselBaseDU2; simp only [hnot, ↓reduceIte]
      have hev : (fun s => besselBaseU2 (y.1, s)) =ᶠ[𝓝 y.2] fun _ => 0 := by
        filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
        unfold besselBaseU2; simp [not_lt.mpr (le_of_lt (show 1 < y.1 ^ 2 + s ^ 2 from hs))]
      exact (hasDerivAt_const y.2 (0 : ℝ)).congr_of_eventuallyEq hev

lemma ellSlack_ne_zero_of_not_curve {R₁ R₂ A₁ A₂ : ℝ}
    (hcurve : (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂))
    {y : Plane} (hy : y ∉ bartaCurveSet R₁ R₂) :
    ellSlack A₁ A₂ y ≠ 0 := by
  intro h0
  unfold ellSlack ellCoord at h0
  change ¬ (y.1 ^ 2 + y.2 ^ 2 = 1 ∨ (y.1 / R₁) ^ 2 + (y.2 / R₂) ^ 2 = 1) at hy
  rcases hcurve with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; apply hy; left; norm_num at h0; linarith
  · subst h1; subst h2; apply hy; right
    have eq1 : y.1 ^ 2 * (1 / A₁) ^ 2 = (y.1 / A₁) ^ 2 := by ring
    have eq2 : y.2 ^ 2 * (1 / A₂) ^ 2 = (y.2 / A₂) ^ 2 := by ring
    linarith

def truncEllWeightPiece (R₁ R₂ A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hcurve : (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂))
    (Φ Φx Φz Φxx Φzz : Plane → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hΦx_cont : Continuous Φx) (hΦz_cont : Continuous Φz)
    (hΦxx_cont : Continuous Φxx) (hΦzz_cont : Continuous Φzz)
    (hfderiv : ∀ p : Plane, HasFDerivAt Φ ((Φx p) • fst ℝ ℝ ℝ + (Φz p) • snd ℝ ℝ ℝ) p)
    (hdx : ∀ x z : ℝ, HasDerivAt (fun s => Φ (s, z)) (Φx (x, z)) x)
    (hdxx : ∀ x z : ℝ, HasDerivAt (fun s => Φx (s, z)) (Φxx (x, z)) x)
    (hdz : ∀ x z : ℝ, HasDerivAt (fun s => Φ (x, s)) (Φz (x, z)) z)
    (hdzz : ∀ x z : ℝ, HasDerivAt (fun s => Φz (x, s)) (Φzz (x, z)) z) :
    WeightPiece R₁ R₂ where
  w := truncEllWeight A₁ A₂ Φ
  w11 := truncEllWeightD11 A₁ A₂ Φ Φx Φxx
  w22 := truncEllWeightD22 A₁ A₂ Φ Φz Φzz
  contDiff_w := contDiff_truncEllWeight A₁ A₂ hΦ
  w_bdd := by
    let Rbound : ℝ := A₁ ^ 2 + A₂ ^ 2 + 1
    have hRb : 0 ≤ Rbound := by positivity
    have hslack_neg : ∀ y : Plane, Rbound ≤ y.1 ^ 2 + y.2 ^ 2 → ellSlack A₁ A₂ y ≤ 0 := by
      intro y hy
      by_contra hpos
      have hpos' : 0 < ellSlack A₁ A₂ y := not_le.mp hpos
      have hle := normSq_le_of_ellSlack_nonneg hA₁ hA₂ (le_of_lt hpos')
      dsimp [Rbound] at hy
      linarith
    have hw_cd := contDiff_truncEllWeight A₁ A₂ hΦ
    obtain ⟨Bw, hBw, hbw⟩ := exists_bound_of_continuous_zero_outside hRb hw_cd.continuous
      (fun y hy => by
        unfold truncEllWeight
        rw [posPartSq_eq_zero_of_nonpos (hslack_neg y (le_of_lt hy)), zero_mul])
    obtain ⟨Bdx, hBdx, hbdx⟩ := exists_bound_of_continuous_zero_outside hRb
      (continuous_planeGrad_fst hw_cd)
      (fun y hy => by
        rw [planeGrad_truncEllWeight A₁ A₂ hfderiv y,
          posPart_eq_zero_of_nonpos (hslack_neg y (le_of_lt hy))]
        ring)
    obtain ⟨Bdz, hBdz, hbdz⟩ := exists_bound_of_continuous_zero_outside hRb
      (continuous_planeGrad_snd hw_cd)
      (fun y hy => by
        rw [planeGrad_truncEllWeight A₁ A₂ hfderiv y,
          posPart_eq_zero_of_nonpos (hslack_neg y (le_of_lt hy))]
        ring)
    exact ⟨max Bw (max Bdx Bdz), le_max_of_le_left hBw, fun y =>
      ⟨(hbw y).trans (le_max_left _ _),
       (hbdx y).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hbdz y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  meas_w11 := by
    have hc_p := (contDiff_ellCoord A₁ A₂).continuous
    have hc_ue := (contDiff_ellSlack A₁ A₂).continuous
    refine aestronglyMeasurable_if_ellSlack_pos A₁ A₂ ?_
    exact continuous_const.mul
      (((((continuous_const.mul (continuous_fst.comp hc_p)).sub (continuous_const.mul hc_ue)).mul
          (hΦ.continuous.comp hc_p)).sub
        (((continuous_const.mul (continuous_fst.comp hc_p)).mul hc_ue).mul
          (hΦx_cont.comp hc_p))).add
      ((continuous_const.mul (hc_ue.pow 2)).mul
        ((hΦx_cont.comp hc_p).add
          ((continuous_const.mul (continuous_fst.comp hc_p)).mul (hΦxx_cont.comp hc_p)))))
  meas_w22 := by
    have hc_p := (contDiff_ellCoord A₁ A₂).continuous
    have hc_ue := (contDiff_ellSlack A₁ A₂).continuous
    refine aestronglyMeasurable_if_ellSlack_pos A₁ A₂ ?_
    exact continuous_const.mul
      (((((continuous_const.mul (continuous_snd.comp hc_p)).sub (continuous_const.mul hc_ue)).mul
          (hΦ.continuous.comp hc_p)).sub
        (((continuous_const.mul (continuous_snd.comp hc_p)).mul hc_ue).mul
          (hΦz_cont.comp hc_p))).add
      ((continuous_const.mul (hc_ue.pow 2)).mul
        ((hΦz_cont.comp hc_p).add
          ((continuous_const.mul (continuous_snd.comp hc_p)).mul (hΦzz_cont.comp hc_p)))))
  w2_bdd := by
    let Rbound : ℝ := A₁ ^ 2 + A₂ ^ 2 + 1
    have hRb : 0 ≤ Rbound := by positivity
    have hslack_neg : ∀ y : Plane, Rbound ≤ y.1 ^ 2 + y.2 ^ 2 → ellSlack A₁ A₂ y ≤ 0 := by
      intro y hy
      by_contra hpos
      have hpos' : 0 < ellSlack A₁ A₂ y := not_le.mp hpos
      have hle := normSq_le_of_ellSlack_nonneg hA₁ hA₂ (le_of_lt hpos')
      dsimp [Rbound] at hy; linarith
    let g11 : Plane → ℝ := fun y =>
      let p := ellCoord A₁ A₂ y
      let ue := ellSlack A₁ A₂ y
      (1 / A₁) ^ 2 *
        ((8 * p.1 - 4 * ue) * Φ p - 16 * p.1 * ue * Φx p + 2 * ue ^ 2 * (Φx p + 2 * p.1 * Φxx p))
    let g22 : Plane → ℝ := fun y =>
      let p := ellCoord A₁ A₂ y
      let ue := ellSlack A₁ A₂ y
      (1 / A₂) ^ 2 *
        ((8 * p.2 - 4 * ue) * Φ p - 16 * p.2 * ue * Φz p + 2 * ue ^ 2 * (Φz p + 2 * p.2 * Φzz p))
    have hc_p := (contDiff_ellCoord A₁ A₂).continuous
    have hc_ue := (contDiff_ellSlack A₁ A₂).continuous
    have hg11_cont : Continuous g11 :=
      continuous_const.mul
        (((((continuous_const.mul (continuous_fst.comp hc_p)).sub (continuous_const.mul hc_ue)).mul
            (hΦ.continuous.comp hc_p)).sub
          (((continuous_const.mul (continuous_fst.comp hc_p)).mul hc_ue).mul
            (hΦx_cont.comp hc_p))).add
        ((continuous_const.mul (hc_ue.pow 2)).mul
          ((hΦx_cont.comp hc_p).add
            ((continuous_const.mul (continuous_fst.comp hc_p)).mul (hΦxx_cont.comp hc_p)))))
    have hg22_cont : Continuous g22 :=
      continuous_const.mul
        (((((continuous_const.mul (continuous_snd.comp hc_p)).sub (continuous_const.mul hc_ue)).mul
            (hΦ.continuous.comp hc_p)).sub
          (((continuous_const.mul (continuous_snd.comp hc_p)).mul hc_ue).mul
            (hΦz_cont.comp hc_p))).add
        ((continuous_const.mul (hc_ue.pow 2)).mul
          ((hΦz_cont.comp hc_p).add
            ((continuous_const.mul (continuous_snd.comp hc_p)).mul (hΦzz_cont.comp hc_p)))))
    obtain ⟨B11, hB11, hb11⟩ := exists_bound_of_piecewise_ball (f := truncEllWeightD11 A₁ A₂ Φ Φx Φxx)
      hRb hg11_cont
      (fun y _ => by
        unfold truncEllWeightD11
        by_cases hgt : 0 < ellSlack A₁ A₂ y
        · simp [hgt, g11]
        · simp [hgt])
      (fun y hy => by unfold truncEllWeightD11; simp [not_lt.mpr (hslack_neg y hy)])
    obtain ⟨B22, hB22, hb22⟩ := exists_bound_of_piecewise_ball (f := truncEllWeightD22 A₁ A₂ Φ Φz Φzz)
      hRb hg22_cont
      (fun y _ => by
        unfold truncEllWeightD22
        by_cases hgt : 0 < ellSlack A₁ A₂ y
        · simp [hgt, g22]
        · simp [hgt])
      (fun y hy => by unfold truncEllWeightD22; simp [not_lt.mpr (hslack_neg y hy)])
    exact ⟨max B11 B22, le_max_of_le_left hB11, fun y =>
      ⟨(hb11 y).trans (le_max_left _ _), (hb22 y).trans (le_max_right _ _)⟩⟩
  deriv_w11 := fun y hy => hasDerivAt_truncEllWeight_d11 A₁ A₂ hfderiv hdx hdxx
    (ellSlack_ne_zero_of_not_curve hcurve hy)
  deriv_w22 := fun y hy => hasDerivAt_truncEllWeight_d22 A₁ A₂ hfderiv hdz hdzz
    (ellSlack_ne_zero_of_not_curve hcurve hy)

def truncChebWeightPiece (R₁ R₂ A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hcurve : (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂))
    (deg offset : ℕ) (cs : Array ℤ) : WeightPiece R₁ R₂ :=
  truncEllWeightPiece R₁ R₂ A₁ A₂ hA₁ hA₂ hcurve
    (fun p => bivarChebP deg offset cs certDenom p.1 p.2)
    (fun p => bivarChebPx deg offset cs certDenom p.1 p.2)
    (fun p => bivarChebPz deg offset cs certDenom p.1 p.2)
    (fun p => bivarChebPxx deg offset cs certDenom p.1 p.2)
    (fun p => bivarChebPzz deg offset cs certDenom p.1 p.2)
    ((contDiff_bivarChebP deg offset cs certDenom).of_le (by simp))
    (by unfold bivarChebPx; exact continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ =>
      ((continuous_const.mul ((contDiff_chebTD1 a).continuous.comp continuous_fst)).mul
        ((contDiff_chebT (d - a)).continuous.comp continuous_snd)))))
    (by unfold bivarChebPz; exact continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ =>
      ((continuous_const.mul ((contDiff_chebT a).continuous.comp continuous_fst)).mul
        ((contDiff_chebTD1 (d - a)).continuous.comp continuous_snd)))))
    (by unfold bivarChebPxx; exact continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ =>
      ((continuous_const.mul ((contDiff_chebTD2 a).continuous.comp continuous_fst)).mul
        ((contDiff_chebT (d - a)).continuous.comp continuous_snd)))))
    (by unfold bivarChebPzz; exact continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ =>
      ((continuous_const.mul ((contDiff_chebT a).continuous.comp continuous_fst)).mul
        ((contDiff_chebTD2 (d - a)).continuous.comp continuous_snd)))))
    (fun p => hasFDerivAt_bivarChebP deg offset cs certDenom p.1 p.2)
    (hasDerivAt_bivarChebP_x deg offset cs certDenom)
    (hasDerivAt_bivarChebPx_x deg offset cs certDenom)
    (hasDerivAt_bivarChebP_z deg offset cs certDenom)
    (hasDerivAt_bivarChebPz_z deg offset cs certDenom)

def truncEllDriftPiece1 (R₁ R₂ A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hcurve : (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂))
    (Ψ Ψx : Plane → ℝ) (hΨ : Continuous Ψ) (hΨx : Continuous Ψx)
    (hdx : ∀ x z : ℝ, HasDerivAt (fun s => Ψ (s, z)) (Ψx (x, z)) x) :
    DriftPiece1 R₁ R₂ where
  U := truncEllDrift1 A₁ A₂ Ψ
  dU := truncEllDriftD1 A₁ A₂ Ψ Ψx
  cont_U := continuous_truncEllDrift1 A₁ A₂ hΨ
  U_bdd := by
    let Rbound : ℝ := A₁ ^ 2 + A₂ ^ 2 + 1
    have hRb : 0 ≤ Rbound := by positivity
    have hslack_neg : ∀ y : Plane, Rbound ≤ y.1 ^ 2 + y.2 ^ 2 → ellSlack A₁ A₂ y ≤ 0 := by
      intro y hy
      by_contra hpos
      have hle := normSq_le_of_ellSlack_nonneg hA₁ hA₂ (le_of_lt (not_le.mp hpos))
      dsimp [Rbound] at hy; linarith
    exact exists_bound_of_continuous_zero_outside hRb (continuous_truncEllDrift1 A₁ A₂ hΨ)
      (fun y hy => by
        unfold truncEllDrift1
        rw [posPart_eq_zero_of_nonpos (hslack_neg y (le_of_lt hy))]; ring)
  meas_dU := by
    have hc_p := (contDiff_ellCoord A₁ A₂).continuous
    have hc_ue := (contDiff_ellSlack A₁ A₂).continuous
    refine aestronglyMeasurable_if_ellSlack_pos A₁ A₂ ?_
    exact continuous_const.mul
      ((((continuous_const.mul (continuous_fst.comp hc_p)).add hc_ue).mul (hΨ.comp hc_p)).add
        (((continuous_const.mul (continuous_fst.comp hc_p)).mul hc_ue).mul (hΨx.comp hc_p)))
  dU_bdd := by
    let Rbound : ℝ := A₁ ^ 2 + A₂ ^ 2 + 1
    have hRb : 0 ≤ Rbound := by positivity
    have hslack_neg : ∀ y : Plane, Rbound ≤ y.1 ^ 2 + y.2 ^ 2 → ellSlack A₁ A₂ y ≤ 0 := by
      intro y hy
      by_contra hpos
      have hle := normSq_le_of_ellSlack_nonneg hA₁ hA₂ (le_of_lt (not_le.mp hpos))
      dsimp [Rbound] at hy; linarith
    let gdU : Plane → ℝ := fun y =>
      let p := ellCoord A₁ A₂ y
      let ue := ellSlack A₁ A₂ y
      (1 / A₁) * ((-2 * p.1 + ue) * Ψ p + 2 * p.1 * ue * Ψx p)
    have hc_p := (contDiff_ellCoord A₁ A₂).continuous
    have hc_ue := (contDiff_ellSlack A₁ A₂).continuous
    have hgdU_cont : Continuous gdU :=
      continuous_const.mul
        ((((continuous_const.mul (continuous_fst.comp hc_p)).add hc_ue).mul (hΨ.comp hc_p)).add
          (((continuous_const.mul (continuous_fst.comp hc_p)).mul hc_ue).mul (hΨx.comp hc_p)))
    exact exists_bound_of_piecewise_ball (f := truncEllDriftD1 A₁ A₂ Ψ Ψx) hRb hgdU_cont
      (fun y _ => by
        unfold truncEllDriftD1
        by_cases hgt : 0 < ellSlack A₁ A₂ y
        · simp [hgt, gdU]
        · simp [hgt])
      (fun y hy => by unfold truncEllDriftD1; simp [not_lt.mpr (hslack_neg y hy)])
  deriv_U := fun y hy => hasDerivAt_truncEllDrift1 A₁ A₂ hdx
    (ellSlack_ne_zero_of_not_curve hcurve hy)

def truncEllDriftPiece2 (R₁ R₂ A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hcurve : (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂))
    (Ψ Ψz : Plane → ℝ) (hΨ : Continuous Ψ) (hΨz : Continuous Ψz)
    (hdz : ∀ x z : ℝ, HasDerivAt (fun s => Ψ (x, s)) (Ψz (x, z)) z) :
    DriftPiece2 R₁ R₂ where
  U := truncEllDrift2 A₁ A₂ Ψ
  dU := truncEllDriftD2 A₁ A₂ Ψ Ψz
  cont_U := continuous_truncEllDrift2 A₁ A₂ hΨ
  U_bdd := by
    let Rbound : ℝ := A₁ ^ 2 + A₂ ^ 2 + 1
    have hRb : 0 ≤ Rbound := by positivity
    have hslack_neg : ∀ y : Plane, Rbound ≤ y.1 ^ 2 + y.2 ^ 2 → ellSlack A₁ A₂ y ≤ 0 := by
      intro y hy
      by_contra hpos
      have hle := normSq_le_of_ellSlack_nonneg hA₁ hA₂ (le_of_lt (not_le.mp hpos))
      dsimp [Rbound] at hy; linarith
    exact exists_bound_of_continuous_zero_outside hRb (continuous_truncEllDrift2 A₁ A₂ hΨ)
      (fun y hy => by
        unfold truncEllDrift2
        rw [posPart_eq_zero_of_nonpos (hslack_neg y (le_of_lt hy))]; ring)
  meas_dU := by
    have hc_p := (contDiff_ellCoord A₁ A₂).continuous
    have hc_ue := (contDiff_ellSlack A₁ A₂).continuous
    refine aestronglyMeasurable_if_ellSlack_pos A₁ A₂ ?_
    exact continuous_const.mul
      ((((continuous_const.mul (continuous_snd.comp hc_p)).add hc_ue).mul (hΨ.comp hc_p)).add
        (((continuous_const.mul (continuous_snd.comp hc_p)).mul hc_ue).mul (hΨz.comp hc_p)))
  dU_bdd := by
    let Rbound : ℝ := A₁ ^ 2 + A₂ ^ 2 + 1
    have hRb : 0 ≤ Rbound := by positivity
    have hslack_neg : ∀ y : Plane, Rbound ≤ y.1 ^ 2 + y.2 ^ 2 → ellSlack A₁ A₂ y ≤ 0 := by
      intro y hy
      by_contra hpos
      have hle := normSq_le_of_ellSlack_nonneg hA₁ hA₂ (le_of_lt (not_le.mp hpos))
      dsimp [Rbound] at hy; linarith
    let gdU : Plane → ℝ := fun y =>
      let p := ellCoord A₁ A₂ y
      let ue := ellSlack A₁ A₂ y
      (1 / A₂) * ((-2 * p.2 + ue) * Ψ p + 2 * p.2 * ue * Ψz p)
    have hc_p := (contDiff_ellCoord A₁ A₂).continuous
    have hc_ue := (contDiff_ellSlack A₁ A₂).continuous
    have hgdU_cont : Continuous gdU :=
      continuous_const.mul
        ((((continuous_const.mul (continuous_snd.comp hc_p)).add hc_ue).mul (hΨ.comp hc_p)).add
          (((continuous_const.mul (continuous_snd.comp hc_p)).mul hc_ue).mul (hΨz.comp hc_p)))
    exact exists_bound_of_piecewise_ball (f := truncEllDriftD2 A₁ A₂ Ψ Ψz) hRb hgdU_cont
      (fun y _ => by
        unfold truncEllDriftD2
        by_cases hgt : 0 < ellSlack A₁ A₂ y
        · simp [hgt, gdU]
        · simp [hgt])
      (fun y hy => by unfold truncEllDriftD2; simp [not_lt.mpr (hslack_neg y hy)])
  deriv_U := fun y hy => hasDerivAt_truncEllDrift2 A₁ A₂ hdz
    (ellSlack_ne_zero_of_not_curve hcurve hy)

def truncChebDriftPiece1 (R₁ R₂ A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hcurve : (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂))
    (deg offset : ℕ) (cs : Array ℤ) : DriftPiece1 R₁ R₂ :=
  truncEllDriftPiece1 R₁ R₂ A₁ A₂ hA₁ hA₂ hcurve
    (fun p => bivarChebP deg offset cs certDenom p.1 p.2)
    (fun p => bivarChebPx deg offset cs certDenom p.1 p.2)
    (contDiff_bivarChebP deg offset cs certDenom).continuous
    (by unfold bivarChebPx; exact continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ =>
      ((continuous_const.mul ((contDiff_chebTD1 a).continuous.comp continuous_fst)).mul
        ((contDiff_chebT (d - a)).continuous.comp continuous_snd)))))
    (hasDerivAt_bivarChebP_x deg offset cs certDenom)

def truncChebDriftPiece2 (R₁ R₂ A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hcurve : (A₁ = 1 ∧ A₂ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂))
    (deg offset : ℕ) (cs : Array ℤ) : DriftPiece2 R₁ R₂ :=
  truncEllDriftPiece2 R₁ R₂ A₁ A₂ hA₁ hA₂ hcurve
    (fun p => bivarChebP deg offset cs certDenom p.1 p.2)
    (fun p => bivarChebPz deg offset cs certDenom p.1 p.2)
    (contDiff_bivarChebP deg offset cs certDenom).continuous
    (by unfold bivarChebPz; exact continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ =>
      ((continuous_const.mul ((contDiff_chebT a).continuous.comp continuous_fst)).mul
        ((contDiff_chebTD1 (d - a)).continuous.comp continuous_snd)))))
    (hasDerivAt_bivarChebP_z deg offset cs certDenom)
lemma ppwBartaPotential_convex_comb (θ ha hb alp0 alp1 : ℝ) (y : Plane) :
    ppwBartaPotential ((1 - θ) * ha + θ * hb) ((1 - θ) * alp0 + θ * alp1) y =
      (1 - θ) * ppwBartaPotential ha alp0 y + θ * ppwBartaPotential hb alp1 y := by
  unfold ppwBartaPotential
  dsimp only
  by_cases ht : y.1 ^ 2 + y.2 ^ 2 < 1 <;> simp only [ht, ↓reduceIte] <;> ring

lemma ppwBartaPotential_pos_of_disk_ext {hep alp : ℝ} {y : Plane}
    (ht : 1 < y.1 ^ 2 + y.2 ^ 2)
    (hc1 : 0 < ppwDelta - 1 - |alp - hep|)
    (hc0 : 0 < ppwDelta - |alp|) :
    0 < ppwBartaPotential hep alp y := by
  set t := y.1 ^ 2 + y.2 ^ 2
  have hnot : ¬ (t < 1) := not_lt.mpr (le_of_lt ht)
  unfold ppwBartaPotential
  change 0 < if t < 1 then _ else _
  simp only [hnot, ↓reduceIte]
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  set u := 1 / t
  set σ := (y.1 ^ 2 - y.2 ^ 2) * u
  have hu0 : 0 < u := one_div_pos.mpr ht_pos
  have hu1 : u < 1 := (div_lt_one ht_pos).mpr ht
  have hσ_abs : |σ| ≤ 1 := by
    dsimp [σ, u]; rw [abs_mul, abs_of_pos hu0]
    have hq : |y.1 ^ 2 - y.2 ^ 2| ≤ t :=
      abs_le.mpr ⟨by dsimp [t]; linarith [sq_nonneg y.1, sq_nonneg y.2],
                  by dsimp [t]; linarith [sq_nonneg y.1, sq_nonneg y.2]⟩
    exact (mul_le_mul_of_nonneg_right hq (le_of_lt hu0)).trans
      (by rw [mul_one_div_cancel (ne_of_gt ht_pos)])
  have he0 : 0 < ppwDelta + alp * σ := by
    have h1 : |alp * σ| ≤ |alp| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hσ_abs (abs_nonneg alp)).trans (by rw [mul_one])
    linarith [(abs_le.mp h1).1]
  have he1 : 0 < ppwDelta - 1 + (alp - hep) * σ := by
    have h1 : |(alp - hep) * σ| ≤ |alp - hep| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hσ_abs (abs_nonneg _)).trans (by rw [mul_one])
    linarith [(abs_le.mp h1).1]
  have hrew : (ppwDelta - u) + hep * (-σ * u) + alp * σ =
      (1 - u) * (ppwDelta + alp * σ) + u * (ppwDelta - 1 + (alp - hep) * σ) := by ring
  change 0 < (ppwDelta - u) + hep * (-σ * u) + alp * σ
  rw [hrew]
  nlinarith

/-! ## 3. Disk Slabs 1–5 (`DiskSlabCert` → `AnisotropicBartaWitness 1 1`) -/

def diskSlabWP (sl : DiskSlabData) : WeightPiece 1 1 :=
  (WeightPiece.smul (certCoeff sl.cw certDenom 0) (besselWeightPiece 1 1)).add
    (truncChebWeightPiece 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩) sl.degW 1 sl.cw)

def diskSlabEpDP1 (degU : ℕ) (ep : SlabEndpointData) : DriftPiece1 1 1 :=
  (DriftPiece1.smul (certCoeff ep.cu1 certDenom 0) (besselDriftPiece1 1 1)).add
    (truncChebDriftPiece1 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩) degU 1 ep.cu1)

def diskSlabEpDP2 (degU : ℕ) (ep : SlabEndpointData) : DriftPiece2 1 1 :=
  (DriftPiece2.smul (certCoeff ep.cu2 certDenom 0) (besselDriftPiece2 1 1)).add
    (truncChebDriftPiece2 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩) degU 1 ep.cu2)

theorem disk_slab_witness_of_cert (sl : DiskSlabData) (hCert : DiskSlabCert sl)
    {h : ℝ}
    (hha0 : 0 ≤ (sl.hANum : ℝ) / (sl.hDen : ℝ))
    (hhab : (sl.hANum : ℝ) / (sl.hDen : ℝ) < (sl.hBNum : ℝ) / (sl.hDen : ℝ))
    (hhb1 : (sl.hBNum : ℝ) / (sl.hDen : ℝ) < 1)
    (hh_mem : h ∈ Icc ((sl.hANum : ℝ) / (sl.hDen : ℝ)) ((sl.hBNum : ℝ) / (sl.hDen : ℝ))) :
    ∃ (R₁ R₂ α : ℝ) (W : AnisotropicBartaWitness R₁ R₂),
      ∀ y : Plane, y ∉ bartaCurveSet R₁ R₂ →
        0 ≤ ppwBartaPotential h α y -
          firstZeroBesselJ0 ^ 2 * W.w y -
          (1 / 2 : ℝ) * ((1 - h) * W.w11 y + (1 + h) * W.w22 y) -
          (1 - h) * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) -
          (1 + h) * (W.dU2 y + (W.U2 y) ^ 2 / W.w y) := by
  rcases hCert with ⟨hc0_u1, hc0_u0, hc1_u1, hc1_u0, hgrid⟩
  set ha : ℝ := (sl.hANum : ℝ) / (sl.hDen : ℝ)
  set hb : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
  set alp0 : ℝ := (sl.ep0.alpha : ℝ) / certDenom
  set alp1 : ℝ := (sl.ep1.alpha : ℝ) / certDenom
  have hh0 : 0 ≤ h := le_trans hha0 hh_mem.1
  have hh1 : h < 1 := lt_of_le_of_lt hh_mem.2 hhb1
  set θ : ℝ := (h - ha) / (hb - ha)
  have hba_pos : 0 < hb - ha := sub_pos.mpr hhab
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hh_mem.1) (le_of_lt hba_pos),
     (div_le_one hba_pos).mpr (sub_le_sub_right hh_mem.2 ha)⟩
  have hh_comb : (1 - θ) * ha + θ * hb = h := by
    dsimp [θ]; field_simp [ne_of_gt hba_pos]; ring
  set α : ℝ := (1 - θ) * alp0 + θ * alp1
  have h1m_ha : 0 < 1 - ha := by linarith
  have h1m_hb : 0 < 1 - hb := by linarith
  have h1p_ha : 0 < 1 + ha := by linarith
  have h1p_hb : 0 < 1 + hb := by linarith
  have h1m_h : 0 < 1 - h := by linarith
  have h1p_h : 0 < 1 + h := by linarith
  set WP : WeightPiece 1 1 := diskSlabWP sl
  set DP1_0 : DriftPiece1 1 1 := diskSlabEpDP1 sl.degU sl.ep0
  set DP1_1 : DriftPiece1 1 1 := diskSlabEpDP1 sl.degU sl.ep1
  set DP2_0 : DriftPiece2 1 1 := diskSlabEpDP2 sl.degU sl.ep0
  set DP2_1 : DriftPiece2 1 1 := diskSlabEpDP2 sl.degU sl.ep1
  let DP1 : DriftPiece1 1 1 :=
    DriftPiece1.smul (1 / (1 - h))
      ((DriftPiece1.smul ((1 - θ) * (1 - ha)) DP1_0).add
       (DriftPiece1.smul (θ * (1 - hb)) DP1_1))
  let DP2 : DriftPiece2 1 1 :=
    DriftPiece2.smul (1 / (1 + h))
      ((DriftPiece2.smul ((1 - θ) * (1 + ha)) DP2_0).add
       (DriftPiece2.smul (θ * (1 + hb)) DP2_1))
  have hslack11 : ∀ y : Plane, ellSlack 1 1 y = 1 - (y.1 ^ 2 + y.2 ^ 2) := by
    intro y; unfold ellSlack ellCoord; norm_num
  have hcoord11 : ∀ y : Plane, ellCoord 1 1 y = (y.1 ^ 2, y.2 ^ 2) := by
    intro y; unfold ellCoord; norm_num
  have hw_formula : ∀ y : Plane,
      WP.w y = if y.1 ^ 2 + y.2 ^ 2 < 1 then
        (1 - (y.1 ^ 2 + y.2 ^ 2)) ^ 2 * diskEvalH sl (rayT y) (rayC y) else 0 := by
    intro y
    change certCoeff sl.cw certDenom 0 * besselBaseW y +
      truncEllWeight 1 1 (fun p => bivarChebP sl.degW 1 sl.cw certDenom p.1 p.2) y = _
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · simp only [hlt, ↓reduceIte]
      rw [besselBaseW_eq_of_lt_one hlt]
      unfold truncEllWeight diskEvalH
      rw [hslack11 y, hcoord11 y, posPartSq_eq_sq_of_nonneg (by linarith),
        rayT_mul_rayC y, rayT_mul_one_sub_rayC y]
      unfold rayT; ring
    · simp only [hlt, ↓reduceIte]
      have hge : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := not_lt.mp hlt
      rw [besselBaseW_eq_zero_of_ge_one hge]
      unfold truncEllWeight
      rw [hslack11 y, posPartSq_eq_zero_of_nonpos (by linarith)]; ring
  have hw_nn : ∀ y : Plane, 0 ≤ WP.w y := by
    intro y; rw [hw_formula y]
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · simp only [hlt, ↓reduceIte]
      have hH := (hgrid (rayT y) ⟨rayT_nonneg y, hlt⟩ (rayC y) (rayC_mem_Icc y)).1
      exact mul_nonneg (sq_nonneg _) (le_of_lt hH)
    · simp [hlt]
  have hU_zero_ge1 : ∀ y : Plane, 1 ≤ y.1 ^ 2 + y.2 ^ 2 → DP1.U y = 0 ∧ DP2.U y = 0 := by
    intro y hge
    have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr hge
    have hsl_le : ellSlack 1 1 y ≤ 0 := by rw [hslack11 y]; linarith
    have hb1 : besselBaseU1 y = 0 := by unfold besselBaseU1; simp [hnot]
    have hb2 : besselBaseU2 y = 0 := by unfold besselBaseU2; simp [hnot]
    have ht1 : ∀ ep : SlabEndpointData,
        truncEllDrift1 1 1 (fun p => bivarChebP sl.degU 1 ep.cu1 certDenom p.1 p.2) y = 0 := by
      intro ep; unfold truncEllDrift1; rw [posPart_eq_zero_of_nonpos hsl_le]; ring
    have ht2 : ∀ ep : SlabEndpointData,
        truncEllDrift2 1 1 (fun p => bivarChebP sl.degU 1 ep.cu2 certDenom p.1 p.2) y = 0 := by
      intro ep; unfold truncEllDrift2; rw [posPart_eq_zero_of_nonpos hsl_le]; ring
    constructor
    · change (1 / (1 - h)) *
        (((1 - θ) * (1 - ha)) * (certCoeff sl.ep0.cu1 certDenom 0 * besselBaseU1 y +
            truncEllDrift1 1 1 (fun p => bivarChebP sl.degU 1 sl.ep0.cu1 certDenom p.1 p.2) y) +
         (θ * (1 - hb)) * (certCoeff sl.ep1.cu1 certDenom 0 * besselBaseU1 y +
            truncEllDrift1 1 1 (fun p => bivarChebP sl.degU 1 sl.ep1.cu1 certDenom p.1 p.2) y)) = 0
      rw [hb1, ht1 sl.ep0, ht1 sl.ep1]; ring
    · change (1 / (1 + h)) *
        (((1 - θ) * (1 + ha)) * (certCoeff sl.ep0.cu2 certDenom 0 * besselBaseU2 y +
            truncEllDrift2 1 1 (fun p => bivarChebP sl.degU 1 sl.ep0.cu2 certDenom p.1 p.2) y) +
         (θ * (1 + hb)) * (certCoeff sl.ep1.cu2 certDenom 0 * besselBaseU2 y +
            truncEllDrift2 1 1 (fun p => bivarChebP sl.degU 1 sl.ep1.cu2 certDenom p.1 p.2) y)) = 0
      rw [hb2, ht2 sl.ep0, ht2 sl.ep1]; ring
  have hU_zero : ∀ y : Plane, WP.w y = 0 → DP1.U y = 0 ∧ DP2.U y = 0 := by
    intro y hw0
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · rw [hw_formula y] at hw0; simp only [hlt, ↓reduceIte] at hw0
      have hH := (hgrid (rayT y) ⟨rayT_nonneg y, hlt⟩ (rayC y) (rayC_mem_Icc y)).1
      have hu_pos : 0 < (1 - (y.1 ^ 2 + y.2 ^ 2)) ^ 2 := sq_pos_of_pos (by linarith)
      linarith [mul_pos hu_pos hH]
    · exact hU_zero_ge1 y (not_lt.mp hlt)
  have hpt_lt1 : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 →
      0 ≤ ppwBartaPotential h α y -
        firstZeroBesselJ0 ^ 2 * WP.w y -
        (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
        (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
        (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) := by
    intro y hlt
    set t := rayT y
    set c := rayC y
    have ht_eq : y.1 ^ 2 + y.2 ^ 2 = t := rfl
    have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨rayT_nonneg y, hlt⟩
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := rayC_mem_Icc y
    obtain ⟨hH_pos, hE0_pos, hE1_pos⟩ := hgrid t ht_mem c hc_mem
    have hu_pos : 0 < 1 - t := by linarith
    have hsl_pos : 0 < ellSlack 1 1 y := by rw [hslack11 y]; exact hu_pos
    have hx2 : t * c = y.1 ^ 2 := rayT_mul_rayC y
    have hz2 : t * (1 - c) = y.2 ^ 2 := rayT_mul_one_sub_rayC y
    have hw_eq : WP.w y = (1 - t) ^ 2 * diskEvalH sl t c := by
      rw [hw_formula y]; simp only [hlt, ↓reduceIte]; rfl
    have hw_pos : 0 < WP.w y := by rw [hw_eq]; exact mul_pos (sq_pos_of_pos hu_pos) hH_pos
    have hpersp1 :
        (1 - h) * ((DP1.U y) ^ 2 / WP.w y) ≤
          (1 - θ) * ((1 - ha) * ((DP1_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 - hb) * ((DP1_1.U y) ^ 2 / WP.w y)) := by
      have hd_comb : (1 - θ) * (1 - ha) + θ * (1 - hb) = 1 - h := by
        linear_combination -hh_comb
      have hU_comb : DP1.U y =
          ((1 - θ) * ((1 - ha) * DP1_0.U y) + θ * ((1 - hb) * DP1_1.U y)) / (1 - h) := by
        change (1 / (1 - h)) * (((1 - θ) * (1 - ha)) * DP1_0.U y + (θ * (1 - hb)) * DP1_1.U y) = _
        ring
      have hsq := sq_div_linear_le hθ_mem h1m_ha (le_of_lt h1m_hb)
        (fun h0 => absurd h0 (ne_of_gt h1m_hb)) (Or.inr h1m_hb)
        (n₀ := (1 - ha) * DP1_0.U y) (n₁ := (1 - hb) * DP1_1.U y)
      rw [hd_comb] at hsq
      have hlhs : (1 - h) * ((DP1.U y) ^ 2 / WP.w y) =
          (((1 - θ) * ((1 - ha) * DP1_0.U y) + θ * ((1 - hb) * DP1_1.U y)) ^ 2 / (1 - h)) /
            WP.w y := by
        rw [hU_comb]; field_simp [ne_of_gt h1m_h, ne_of_gt hw_pos]
      have hrhs :
          ((1 - θ) * (((1 - ha) * DP1_0.U y) ^ 2 / (1 - ha)) +
           θ * (((1 - hb) * DP1_1.U y) ^ 2 / (1 - hb))) / WP.w y =
          (1 - θ) * ((1 - ha) * ((DP1_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 - hb) * ((DP1_1.U y) ^ 2 / WP.w y)) := by
        field_simp [ne_of_gt h1m_ha, ne_of_gt h1m_hb, ne_of_gt hw_pos]
      rw [hlhs, ← hrhs]
      exact div_le_div_of_nonneg_right hsq (le_of_lt hw_pos)
    have hpersp2 :
        (1 + h) * ((DP2.U y) ^ 2 / WP.w y) ≤
          (1 - θ) * ((1 + ha) * ((DP2_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 + hb) * ((DP2_1.U y) ^ 2 / WP.w y)) := by
      have hd_comb : (1 - θ) * (1 + ha) + θ * (1 + hb) = 1 + h := by
        linear_combination hh_comb
      have hU_comb : DP2.U y =
          ((1 - θ) * ((1 + ha) * DP2_0.U y) + θ * ((1 + hb) * DP2_1.U y)) / (1 + h) := by
        change (1 / (1 + h)) * (((1 - θ) * (1 + ha)) * DP2_0.U y + (θ * (1 + hb)) * DP2_1.U y) = _
        ring
      have hsq := sq_div_linear_le hθ_mem h1p_ha (le_of_lt h1p_hb)
        (fun h0 => absurd h0 (ne_of_gt h1p_hb)) (Or.inr h1p_hb)
        (n₀ := (1 + ha) * DP2_0.U y) (n₁ := (1 + hb) * DP2_1.U y)
      rw [hd_comb] at hsq
      have hlhs : (1 + h) * ((DP2.U y) ^ 2 / WP.w y) =
          (((1 - θ) * ((1 + ha) * DP2_0.U y) + θ * ((1 + hb) * DP2_1.U y)) ^ 2 / (1 + h)) /
            WP.w y := by
        rw [hU_comb]; field_simp [ne_of_gt h1p_h, ne_of_gt hw_pos]
      have hrhs :
          ((1 - θ) * (((1 + ha) * DP2_0.U y) ^ 2 / (1 + ha)) +
           θ * (((1 + hb) * DP2_1.U y) ^ 2 / (1 + hb))) / WP.w y =
          (1 - θ) * ((1 + ha) * ((DP2_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 + hb) * ((DP2_1.U y) ^ 2 / WP.w y)) := by
        field_simp [ne_of_gt h1p_ha, ne_of_gt h1p_hb, ne_of_gt hw_pos]
      rw [hlhs, ← hrhs]
      exact div_le_div_of_nonneg_right hsq (le_of_lt hw_pos)
    have hpot_comb : ppwBartaPotential h α y =
        (1 - θ) * ppwBartaPotential ha alp0 y + θ * ppwBartaPotential hb alp1 y := by
      rw [← hh_comb]; exact ppwBartaPotential_convex_comb θ ha hb alp0 alp1 y
    have hdU1_comb : (1 - h) * DP1.dU y =
        (1 - θ) * ((1 - ha) * DP1_0.dU y) + θ * ((1 - hb) * DP1_1.dU y) := by
      change (1 - h) * ((1 / (1 - h)) *
        (((1 - θ) * (1 - ha)) * DP1_0.dU y + (θ * (1 - hb)) * DP1_1.dU y)) = _
      field_simp [ne_of_gt h1m_h]
    have hdU2_comb : (1 + h) * DP2.dU y =
        (1 - θ) * ((1 + ha) * DP2_0.dU y) + θ * ((1 + hb) * DP2_1.dU y) := by
      change (1 + h) * ((1 / (1 + h)) *
        (((1 - θ) * (1 + ha)) * DP2_0.dU y + (θ * (1 + hb)) * DP2_1.dU y)) = _
      field_simp [ne_of_gt h1p_h]
    have hw_lin : (1 - h) * WP.w11 y + (1 + h) * WP.w22 y =
        (1 - θ) * ((1 - ha) * WP.w11 y + (1 + ha) * WP.w22 y) +
        θ * ((1 - hb) * WP.w11 y + (1 + hb) * WP.w22 y) := by
      linear_combination (WP.w22 y - WP.w11 y) * hh_comb.symm
    have hq1_ep : ∀ (ep : SlabEndpointData) (DP : DriftPiece1 1 1),
        DP.U y = certCoeff ep.cu1 certDenom 0 * besselBaseU1 y +
          truncEllDrift1 1 1 (fun p => bivarChebP sl.degU 1 ep.cu1 certDenom p.1 p.2) y →
        (DP.U y) ^ 2 / WP.w y =
          (t * c) *
            (certCoeff ep.cu1 certDenom 0 * 2 * besselK0 t +
              bivarChebP sl.degU 1 ep.cu1 certDenom (t * c) (t * (1 - c))) ^ 2 /
            diskEvalH sl t c := by
      intro ep DP hDP
      rw [hDP, hw_eq]
      unfold besselBaseU1 besselU0 truncEllDrift1
      simp only [hlt, ↓reduceIte]
      rw [hslack11 y, hcoord11 y, ht_eq, posPart_eq_self_of_nonneg (le_of_lt hu_pos), ← hx2, ← hz2]
      have hu_ne : 1 - t ≠ 0 := ne_of_gt hu_pos
      have hH_ne : diskEvalH sl t c ≠ 0 := ne_of_gt hH_pos
      have hy1_sq : y.1 ^ 2 = t * c := hx2.symm
      field_simp [hu_ne, hH_ne]
      linear_combination (certCoeff ep.cu1 certDenom 0 * 2 * besselK0 t +
        bivarChebP sl.degU 1 ep.cu1 certDenom (t * c) (t * (1 - c))) ^ 2 * hy1_sq
    have hq2_ep : ∀ (ep : SlabEndpointData) (DP : DriftPiece2 1 1),
        DP.U y = certCoeff ep.cu2 certDenom 0 * besselBaseU2 y +
          truncEllDrift2 1 1 (fun p => bivarChebP sl.degU 1 ep.cu2 certDenom p.1 p.2) y →
        (DP.U y) ^ 2 / WP.w y =
          (t * (1 - c)) *
            (certCoeff ep.cu2 certDenom 0 * 2 * besselK0 t +
              bivarChebP sl.degU 1 ep.cu2 certDenom (t * c) (t * (1 - c))) ^ 2 /
            diskEvalH sl t c := by
      intro ep DP hDP
      rw [hDP, hw_eq]
      unfold besselBaseU2 besselU0 truncEllDrift2
      simp only [hlt, ↓reduceIte]
      rw [hslack11 y, hcoord11 y, ht_eq, posPart_eq_self_of_nonneg (le_of_lt hu_pos), ← hx2, ← hz2]
      have hu_ne : 1 - t ≠ 0 := ne_of_gt hu_pos
      have hH_ne : diskEvalH sl t c ≠ 0 := ne_of_gt hH_pos
      have hy2_sq : y.2 ^ 2 = t * (1 - c) := hz2.symm
      field_simp [hu_ne, hH_ne]
      linear_combination (certCoeff ep.cu2 certDenom 0 * 2 * besselK0 t +
        bivarChebP sl.degU 1 ep.cu2 certDenom (t * c) (t * (1 - c))) ^ 2 * hy2_sq
    have hep_eq : ∀ (hep : ℝ) (ep : SlabEndpointData)
        (DPa : DriftPiece1 1 1) (DPb : DriftPiece2 1 1),
        DPa.U y = certCoeff ep.cu1 certDenom 0 * besselBaseU1 y +
          truncEllDrift1 1 1 (fun p => bivarChebP sl.degU 1 ep.cu1 certDenom p.1 p.2) y →
        DPa.dU y = certCoeff ep.cu1 certDenom 0 * besselBaseDU1 y +
          truncEllDriftD1 1 1
            (fun p => bivarChebP sl.degU 1 ep.cu1 certDenom p.1 p.2)
            (fun p => bivarChebPx sl.degU 1 ep.cu1 certDenom p.1 p.2) y →
        DPb.U y = certCoeff ep.cu2 certDenom 0 * besselBaseU2 y +
          truncEllDrift2 1 1 (fun p => bivarChebP sl.degU 1 ep.cu2 certDenom p.1 p.2) y →
        DPb.dU y = certCoeff ep.cu2 certDenom 0 * besselBaseDU2 y +
          truncEllDriftD2 1 1
            (fun p => bivarChebP sl.degU 1 ep.cu2 certDenom p.1 p.2)
            (fun p => bivarChebPz sl.degU 1 ep.cu2 certDenom p.1 p.2) y →
        ppwBartaPotential hep ((ep.alpha : ℝ) / certDenom) y -
          firstZeroBesselJ0 ^ 2 * WP.w y -
          (1 / 2 : ℝ) * ((1 - hep) * WP.w11 y + (1 + hep) * WP.w22 y) -
          (1 - hep) * (DPa.dU y + (DPa.U y) ^ 2 / WP.w y) -
          (1 + hep) * (DPb.dU y + (DPb.U y) ^ 2 / WP.w y) =
          diskEvalEp sl hep ep t c := by
      intro hep ep DPa DPb hUa hdUa hUb hdUb
      rw [hq1_ep ep DPa hUa, hq2_ep ep DPb hUb, hdUa, hdUb, hw_eq]
      change ppwBartaPotential hep ((ep.alpha : ℝ) / certDenom) y -
        firstZeroBesselJ0 ^ 2 * ((1 - t) ^ 2 * diskEvalH sl t c) -
        (1 / 2 : ℝ) *
          ((1 - hep) * (certCoeff sl.cw certDenom 0 * besselBaseWD11 y +
            truncEllWeightD11 1 1
              (fun p => bivarChebP sl.degW 1 sl.cw certDenom p.1 p.2)
              (fun p => bivarChebPx sl.degW 1 sl.cw certDenom p.1 p.2)
              (fun p => bivarChebPxx sl.degW 1 sl.cw certDenom p.1 p.2) y) +
           (1 + hep) * (certCoeff sl.cw certDenom 0 * besselBaseWD22 y +
            truncEllWeightD22 1 1
              (fun p => bivarChebP sl.degW 1 sl.cw certDenom p.1 p.2)
              (fun p => bivarChebPz sl.degW 1 sl.cw certDenom p.1 p.2)
              (fun p => bivarChebPzz sl.degW 1 sl.cw certDenom p.1 p.2) y)) - _ - _ = _
      unfold ppwBartaPotential besselBaseWD11 besselBaseWD22 besselBaseDU1 besselBaseDU2
        truncEllWeightD11 truncEllWeightD22 truncEllDriftD1 truncEllDriftD2
        diskEvalEp diskEvalH
      dsimp only
      simp only [hlt, hsl_pos, ↓reduceIte]
      rw [hslack11 y, hcoord11 y, ht_eq, ← hx2, ← hz2]
      norm_num; ring
    have hE0 := hep_eq ha sl.ep0 DP1_0 DP2_0 rfl rfl rfl rfl
    have hE1 := hep_eq hb sl.ep1 DP1_1 DP2_1 rfl rfl rfl rfl
    have hcomb_ge :
        (1 - θ) * diskEvalEp sl ha sl.ep0 t c + θ * diskEvalEp sl hb sl.ep1 t c ≤
          ppwBartaPotential h α y -
            firstZeroBesselJ0 ^ 2 * WP.w y -
            (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
            (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
            (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) := by
      have hid :
          (ppwBartaPotential h α y -
            firstZeroBesselJ0 ^ 2 * WP.w y -
            (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
            (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
            (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y)) -
          ((1 - θ) * diskEvalEp sl ha sl.ep0 t c + θ * diskEvalEp sl hb sl.ep1 t c) =
          ((1 - θ) * ((1 - ha) * ((DP1_0.U y) ^ 2 / WP.w y)) +
            θ * ((1 - hb) * ((DP1_1.U y) ^ 2 / WP.w y)) -
            (1 - h) * ((DP1.U y) ^ 2 / WP.w y)) +
          ((1 - θ) * ((1 + ha) * ((DP2_0.U y) ^ 2 / WP.w y)) +
            θ * ((1 + hb) * ((DP2_1.U y) ^ 2 / WP.w y)) -
            (1 + h) * ((DP2.U y) ^ 2 / WP.w y)) := by
        rw [← hE0, ← hE1]
        dsimp only [alp0, alp1] at hpot_comb
        linear_combination hpot_comb - (1 / 2 : ℝ) * hw_lin - hdU1_comb - hdU2_comb -
          firstZeroBesselJ0 ^ 2 * WP.w y * (show (1 - θ) + θ = 1 by ring).symm
      exact sub_nonneg.mp (by rw [hid]; exact add_nonneg (sub_nonneg.mpr hpersp1) (sub_nonneg.mpr hpersp2))
    exact (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hθ_mem.2) (le_of_lt hE0_pos))
      (mul_nonneg hθ_mem.1 (le_of_lt hE1_pos))).trans hcomb_ge
  refine exists_witness_of_pieces hh0 hh1 α zero_lt_one zero_lt_one WP DP1 DP2 hw_nn hU_zero
    (fun y hwy => by
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · exact hpt_lt1 y hlt
      · rw [hw_formula y] at hwy; simp [hlt] at hwy)
    (fun y hy => ?_)
  have hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1 := fun h1 => hy (Or.inl h1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpt_lt1 y hlt
  · have hge : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := le_of_lt hgt
    have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr hge
    have hsl_neg : ¬ (0 < ellSlack 1 1 y) := by rw [hslack11 y]; linarith
    have hw0 : WP.w y = 0 := by rw [hw_formula y]; simp [hnot]
    have hU0 := hU_zero y hw0
    have hw11_0 : WP.w11 y = 0 := by
      change certCoeff sl.cw certDenom 0 * besselBaseWD11 y +
        truncEllWeightD11 1 1
          (fun p => bivarChebP sl.degW 1 sl.cw certDenom p.1 p.2)
          (fun p => bivarChebPx sl.degW 1 sl.cw certDenom p.1 p.2)
          (fun p => bivarChebPxx sl.degW 1 sl.cw certDenom p.1 p.2) y = 0
      unfold besselBaseWD11 truncEllWeightD11; simp [hnot, hsl_neg]
    have hw22_0 : WP.w22 y = 0 := by
      change certCoeff sl.cw certDenom 0 * besselBaseWD22 y +
        truncEllWeightD22 1 1
          (fun p => bivarChebP sl.degW 1 sl.cw certDenom p.1 p.2)
          (fun p => bivarChebPz sl.degW 1 sl.cw certDenom p.1 p.2)
          (fun p => bivarChebPzz sl.degW 1 sl.cw certDenom p.1 p.2) y = 0
      unfold besselBaseWD22 truncEllWeightD22; simp [hnot, hsl_neg]
    have hdU1_0 : DP1.dU y = 0 := by
      change (1 / (1 - h)) *
        (((1 - θ) * (1 - ha)) * (certCoeff sl.ep0.cu1 certDenom 0 * besselBaseDU1 y +
          truncEllDriftD1 1 1
            (fun p => bivarChebP sl.degU 1 sl.ep0.cu1 certDenom p.1 p.2)
            (fun p => bivarChebPx sl.degU 1 sl.ep0.cu1 certDenom p.1 p.2) y) +
         (θ * (1 - hb)) * (certCoeff sl.ep1.cu1 certDenom 0 * besselBaseDU1 y +
          truncEllDriftD1 1 1
            (fun p => bivarChebP sl.degU 1 sl.ep1.cu1 certDenom p.1 p.2)
            (fun p => bivarChebPx sl.degU 1 sl.ep1.cu1 certDenom p.1 p.2) y)) = 0
      unfold besselBaseDU1 truncEllDriftD1; simp [hnot, hsl_neg]
    have hdU2_0 : DP2.dU y = 0 := by
      change (1 / (1 + h)) *
        (((1 - θ) * (1 + ha)) * (certCoeff sl.ep0.cu2 certDenom 0 * besselBaseDU2 y +
          truncEllDriftD2 1 1
            (fun p => bivarChebP sl.degU 1 sl.ep0.cu2 certDenom p.1 p.2)
            (fun p => bivarChebPz sl.degU 1 sl.ep0.cu2 certDenom p.1 p.2) y) +
         (θ * (1 + hb)) * (certCoeff sl.ep1.cu2 certDenom 0 * besselBaseDU2 y +
          truncEllDriftD2 1 1
            (fun p => bivarChebP sl.degU 1 sl.ep1.cu2 certDenom p.1 p.2)
            (fun p => bivarChebPz sl.degU 1 sl.ep1.cu2 certDenom p.1 p.2) y)) = 0
      unfold besselBaseDU2 truncEllDriftD2; simp [hnot, hsl_neg]
    rw [hw0, hw11_0, hw22_0, hdU1_0, hdU2_0, hU0.1, hU0.2]
    simp only [mul_zero, add_zero, sub_zero, div_zero]
    rw [← hh_comb, ppwBartaPotential_convex_comb θ ha hb alp0 alp1 y]
    have hp0 := ppwBartaPotential_pos_of_disk_ext hgt hc0_u1 hc0_u0
    have hp1 := ppwBartaPotential_pos_of_disk_ext hgt hc1_u1 hc1_u0
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hθ_mem.2) (le_of_lt hp0))
      (mul_nonneg hθ_mem.1 (le_of_lt hp1))

end

end TruthMines.PPWEigenvalueSumConjecture
