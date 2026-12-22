module

public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.RightLine
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Contour

/-! # Contour reflection and the imaginary-axis transformation law -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter MeasureTheory Set
open scoped Topology Real
namespace TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

open ExtendedRiemannHypothesis.Rectangle

/-- A point on the strictly positive imaginary axis. -/
def imaginaryPoint (y : ℝ) (hy : 0 < y) : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩

private theorem axis_term (a : ℕ → ℂ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    fourierTerm a (imaginaryPoint y hy) n = a n * (Real.exp (-(2 * Real.pi * y * n)) : ℂ) := by
  rw [fourierTerm, Function.Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 2
  change (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (y * Complex.I) / (1 : ℝ)) = _
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Right-edge integrability of the completed Dirichlet series follows entirely from
polynomial growth and Euler's integral. -/
theorem completion_vertical {a : ℕ → ℂ} {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    {σ : ℝ} (hσ : 1 ≤ σ) (hA : LSeriesSummable a σ)
    (hagree : ∀ t, L (xy σ t) = dirichletCompletion a (xy σ t)) :
    VerticalIntegrable L σ := by
  let B := ∑' n, ‖LSeries.term a σ n‖
  let D := (2 * Real.pi) ^ (-σ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb (t : ℝ) : ‖L (xy σ t)‖ ≤ (D * B) * ‖Complex.Gamma (xy σ t)‖ := by
    rw [hagree, dirichletCompletion, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 2 * Real.pi)]
    simp only [Complex.neg_re, xy_re]
    calc D * ‖Complex.Gamma (xy σ t)‖ * ‖LSeries a (xy σ t)‖ ≤
        D * ‖Complex.Gamma (xy σ t)‖ * B :=
          mul_le_mul_of_nonneg_left (norm_lseries_le hA t) (mul_nonneg hD (norm_nonneg _))
      _ = _ := by ring
  exact ((gamma_vertical hσ).norm.const_mul (D * B)).mono'
    (hL.continuous.comp (by fun_prop : Continuous (fun t : ℝ => (σ : ℂ) + t * Complex.I))).aestronglyMeasurable (Eventually.of_forall hb)

theorem fourier_eq_inverse_right {a : ℕ → ℂ} (ha : PolynomialGrowth a) (ha0 : a 0 = 0)
    {L : ℂ → ℂ} {σ : ℝ} (hσ : 1 ≤ σ) (hA : LSeriesSummable a σ)
    (hagree : ∀ t, L (xy σ t) = dirichletCompletion a (xy σ t))
    {u : ℝ} (hu : 0 < u) : fourier a (imaginaryPoint u hu) = mellinInv σ L u := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h := inverse_gamma_dirichlet ha0 hσ hA (mul_pos hp hu)
  have hf := hasSum_fourier ha (imaginaryPoint u hu)
  rw [funext (axis_term a hu)] at hf
  have hs := hf.unique h
  rw [hs]
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change ((2 * Real.pi * u : ℝ) : ℂ) ^ (-xy σ t) • _ = (u : ℂ) ^ (-xy σ t) • L (xy σ t)
    rw [hagree, dirichletCompletion]
    rw [show ((2 * Real.pi * u : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (u : ℂ) by push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg hp.le hu.le]
    simp only [smul_eq_mul, xy]
    ring

private theorem reflect_xy (k : ℕ) (σ t : ℝ) :
    (k : ℂ) - xy ((k : ℝ) - σ) (-t) = xy σ t := by
  simp [xy]; ring

theorem reflected_vertical {k : ℕ} {σ : ℝ} {L V : ℂ → ℂ} {ε : ℂ}
    (hFE : ∀ s, L s = ε * V ((k : ℂ) - s)) (h : VerticalIntegrable V σ) :
    VerticalIntegrable L ((k : ℝ) - σ) := by
  refine (h.comp_neg.const_mul (ε)).congr (Eventually.of_forall fun t => ?_)
  change ε * V (xy σ (-t)) = L (xy ((k : ℝ) - σ) t)
  rw [hFE (xy ((k : ℝ) - σ) t), ← reflect_xy k σ (-t), neg_neg]

/-- Reflection of the inverse Mellin integral for two possibly distinct completions
and an arbitrary complex root number. The change of variable is the actual
measure-preserving reflection on the real line. -/
theorem inverse_reflection {k : ℕ} {σ : ℝ} {L V : ℂ → ℂ} {ε : ℂ}
    (hFE : ∀ s, L s = ε * V ((k : ℂ) - s)) {u : ℝ} (hu : 0 < u) :
    mellinInv ((k : ℝ) - σ) L u =
      (ε * ((u : ℂ) ^ k)⁻¹) * mellinInv σ V u⁻¹ := by
  let a := (k : ℝ) - σ
  let c := ε * ((u : ℂ) ^ k)⁻¹
  have hp (t : ℝ) : (u : ℂ) ^ (-xy a (-t)) =
      ((u : ℂ) ^ k)⁻¹ * ((u⁻¹ : ℝ) : ℂ) ^ (-xy σ t) := by
    have he : -xy a (-t) = -(k : ℂ) + xy σ t := by dsimp [a, xy]; push_cast; ring
    rw [he, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne'),
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, Complex.cpow_neg,
      Complex.cpow_neg, Complex.cpow_natCast, inv_inv]
  have e : (∫ t : ℝ, (u : ℂ) ^ (-xy a t) • L (xy a t)) =
      c * ∫ t : ℝ, ((u⁻¹ : ℝ) : ℂ) ^ (-xy σ t) • V (xy σ t) := by
    rw [← integral_neg_eq_self (fun t : ℝ => (u : ℂ) ^ (-xy a t) • L (xy a t)) volume,
      ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [hp t, hFE (xy a (-t)), reflect_xy]
      simp only [smul_eq_mul, c]
      ring
  unfold mellinInv
  simp only [RCLike.real_smul_eq_coe_mul]
  change _ * (∫ t : ℝ, (u : ℂ) ^ (-xy a t) • L (xy a t)) =
    c * (_ * ∫ t : ℝ, ((u⁻¹ : ℝ) : ℂ) ^ (-xy σ t) • V (xy σ t))
  rw [e]
  ring

/-- The right half-plane, reflection, and contour shift give the actual generator
law on the positive imaginary axis, with no modularity assumed. -/
theorem fourier_axis {k : ℕ} {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : PolynomialGrowth a)
    {L : ℂ → ℂ} (hL : Differentiable ℂ L) (hB : BoundedVerticalStrips L)
    (hagree : ∃ A : ℝ, ∀ s : ℂ, A < s.re → L s = dirichletCompletion a s)
    (hFE : ∀ s, L s = Complex.I ^ k * L ((k : ℂ) - s)) {u : ℝ} (hu : 0 < u) :
    fourier a (imaginaryPoint u⁻¹ (inv_pos.mpr hu)) =
      ((u : ℂ) * Complex.I) ^ k * fourier a (imaginaryPoint u hu) := by
  obtain ⟨A, hA⟩ := exists_abs_line ha
  obtain ⟨B, hagr⟩ := hagree
  obtain ⟨σ, hσ⟩ := exists_gt (max 1 (max A B))
  have h1 : 1 ≤ σ := (le_max_left ..).trans hσ.le
  have hAB : max A B < σ := lt_of_le_of_lt (le_max_right ..) hσ
  have habs := hA σ (by simpa using lt_of_le_of_lt (le_max_left ..) hAB)
  have hline (t : ℝ) := hagr (xy σ t) (by simpa using lt_of_le_of_lt (le_max_right ..) hAB)
  have hr := completion_vertical hL h1 habs hline
  have hl := reflected_vertical hFE hr
  have hinv := inv_pos.mpr hu
  rw [fourier_eq_inverse_right ha ha0 h1 habs hline hinv,
    fourier_eq_inverse_right ha ha0 h1 habs hline hu,
    mellinInv_line_shift L hL hB _ _ hl hr hinv, inverse_reflection hFE hinv,
    inv_inv, Complex.ofReal_inv, inv_pow, inv_inv, mul_pow, mul_comm (Complex.I ^ k)]

end TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
