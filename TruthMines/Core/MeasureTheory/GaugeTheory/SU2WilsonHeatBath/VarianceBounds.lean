module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.Covariance

/-!
# Quantitative vMF covariance bounds

The axial Stein identity follows from integration by parts in the genuine SU(2)
Haar conjugacy-angle integral. The resulting bounds apply to the exact axial
and transverse covariance eigenvalues, and therefore to arbitrary signed
staple combinations in the Wilson single-link probability.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory ProbabilityTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix Topology ProbabilityTheory

private theorem halfTrace_bounds (g : SUN 2) : -1 ≤ halfTrace g ∧ halfTrace g ≤ 1 := by
  have h := abs_spinCharacter_le 1 g
  rw [spinCharacter_one] at h
  norm_num at h
  apply abs_le.mp
  rw [halfTrace, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa using h)

/-- The affine axial Stein identity of the genuine vMF probability measure:
E[(3u - t(1-u²)) φ(u)] = E[(1-u²) φ'(u)], here φ(u)=a+b u.
The proof uses the exact Haar angle density sin²θ rather than differentiating
at the singular endpoints of the axial-coordinate density. -/
theorem su2_vmf_axial_affine_stein (t a b : ℝ) :
    (∫ g : SUN 2,
      ((3 * halfTrace g - t * (1 - halfTrace g ^ 2)) * (a + b * halfTrace g) -
        b * (1 - halfTrace g ^ 2)) ∂(su2VmfMeasure t 1)) = 0 := by
  let F : ℝ → ℝ := fun u =>
    ((3 * u - t * (1 - u ^ 2)) * (a + b * u) - b * (1 - u ^ 2)) * Real.exp (t * u)
  have hF : Continuous F := by dsimp [F]; fun_prop
  let H : ℝ → ℝ := fun θ => Real.sin θ ^ 3 * (a + b * Real.cos θ) *
    Real.exp (t * Real.cos θ)
  have hderiv (θ : ℝ) : HasDerivAt H (Real.sin θ ^ 2 * F (Real.cos θ)) θ := by
    have h1 := (Real.hasDerivAt_sin θ).pow 3
    have h2 := ((Real.hasDerivAt_cos θ).const_mul b).const_add a
    have h3 := (Real.hasDerivAt_exp (t * Real.cos θ)).comp θ
      ((Real.hasDerivAt_cos θ).const_mul t)
    have hs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    convert (h1.mul h2).mul h3 using 1
    · funext x
      rfl
    · dsimp only [F]
      rw [hs]
      norm_num
      ring
  have hcont : Continuous (fun θ : ℝ => Real.sin θ ^ 2 * F (Real.cos θ)) := by
    fun_prop
  have hn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hderiv θ) (hcont.intervalIntegrable 0 Real.pi)
  have hangle : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (Real.cos θ)) = 0 := by
    simpa [H, Real.sin_pi] using hn
  have hHaar : (∫ g : SUN 2, F (halfTrace g) ∂(sunHaar 2)) = 0 := by
    rw [integral_halfTrace_sunHaar F hF, hangle, mul_zero]
  rw [su2VmfMeasure, integral_tilted]
  simp only [inv_one, mul_one, smul_eq_mul]
  let Z := ∫ g : SUN 2, Real.exp (t * halfTrace g) ∂(sunHaar 2)
  have he : (fun g : SUN 2 =>
      Real.exp (t * halfTrace g) / Z *
        ((3 * halfTrace g - t * (1 - halfTrace g ^ 2)) * (a + b * halfTrace g) -
          b * (1 - halfTrace g ^ 2))) = fun g => F (halfTrace g) / Z := by
    funext g
    dsimp [F]
    ring
  change (∫ g : SUN 2, (Real.exp (t * halfTrace g) / Z) *
      ((3 * halfTrace g - t * (1 - halfTrace g ^ 2)) * (a + b * halfTrace g) -
        b * (1 - halfTrace g ^ 2)) ∂(sunHaar 2)) = 0
  rw [he, integral_div, hHaar, zero_div]

/-- Two-sided estimates for the transverse moment of the vMF law, with the
upper estimate expressed in terms of its actual axial variance. -/
theorem su2_vmf_axial_transverse_bounds {t : ℝ} (ht : 0 ≤ t) :
    3 / (4 + t) ≤ (∫ g : SUN 2, (1 - halfTrace g ^ 2) ∂(su2VmfMeasure t 1)) ∧
    (∫ g : SUN 2, (1 - halfTrace g ^ 2) ∂(su2VmfMeasure t 1)) ≤
      (3 + 2 * t) * Var[halfTrace; su2VmfMeasure t 1] := by
  let μ := su2VmfMeasure t 1
  let u := halfTrace
  let m := ∫ g : SUN 2, u g ∂μ
  let w : SUN 2 → ℝ := fun g => 1 - u g ^ 2
  let s : ℝ → ℝ := fun x => 3 * x - t * (1 - x ^ 2)
  have hu : Continuous u := continuous_halfTrace
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hi {f : SUN 2 → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hμ : μ.real Set.univ = 1 := by simp [μ, Measure.real]
  have h0raw := su2_vmf_axial_affine_stein t 1 0
  have hscore : (∫ g : SUN 2, s (u g) ∂μ) = 0 := by
    simpa [s, u, μ] using h0raw
  have h1raw := su2_vmf_axial_affine_stein t 0 1
  have hmoment : (∫ g : SUN 2, s (u g) * u g - w g ∂μ) = 0 := by
    simpa [s, u, w, μ] using h1raw
  have hmoment' : (∫ g : SUN 2, u g * s (u g) ∂μ) = ∫ g : SUN 2, w g ∂μ := by
    have h := hmoment
    have hsui : Integrable (fun g : SUN 2 => s (u g) * u g) μ := hi (by fun_prop)
    rw [integral_sub hsui (hi hw), sub_eq_zero] at h
    simpa only [mul_comm] using h
  have hpoint : (fun g : SUN 2 => s (u g) * u g - w g) =
      fun g => 3 - (4 + t * u g) * w g := by
    funext g
    dsimp [s, w]
    ring
  have hterm : Continuous (fun g : SUN 2 => (4 + t * u g) * w g) := by fun_prop
  have hidentity := hmoment
  rw [hpoint, integral_sub (integrable_const 3) (hi hterm), integral_const, hμ,
    smul_eq_mul, one_mul, sub_eq_zero] at hidentity
  have hw_nn (g : SUN 2) : 0 ≤ w g := by
    have h := halfTrace_bounds g
    dsimp [w, u]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - halfTrace g)
      (by linarith : 0 ≤ 1 + halfTrace g)]
  have hupper : (∫ g : SUN 2, (4 + t * u g) * w g ∂μ) ≤
      (4 + t) * ∫ g : SUN 2, w g ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hi hterm) (hi (continuous_const.mul hw))
    intro g
    have h := mul_le_mul_of_nonneg_left (halfTrace_bounds g).2 ht
    exact mul_le_mul_of_nonneg_right (by change 4 + t * halfTrace g ≤ 4 + t; linarith) (hw_nn g)
  have hlow : 3 / (4 + t) ≤ ∫ g : SUN 2, w g ∂μ := by
    rw [div_le_iff₀ (by linarith : 0 < 4 + t), mul_comm]
    linarith
  have hmlo : -1 ≤ m := by
    have h := integral_mono (integrable_const (-1 : ℝ)) (hi hu)
      (fun g => (halfTrace_bounds g).1)
    rw [integral_const, hμ, smul_eq_mul, one_mul] at h
    exact h
  have hmhi : m ≤ 1 := by
    have h := integral_mono (hi hu) (integrable_const (1 : ℝ))
      (fun g => (halfTrace_bounds g).2)
    rw [integral_const, hμ, smul_eq_mul, one_mul] at h
    exact h
  have hcov : (∫ g : SUN 2, (u g - m) * (s (u g) - s m) ∂μ) =
      ∫ g : SUN 2, w g ∂μ := by
    have he : (fun g : SUN 2 => (u g - m) * (s (u g) - s m)) =
        fun g => ((u g * s (u g) - m * s (u g)) - s m * u g) + s m * m := by
      funext g
      ring
    rw [he, integral_add (hi (by fun_prop)) (integrable_const _),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (show Continuous (fun g : SUN 2 => u g * s (u g)) from by fun_prop))
        (hi (show Continuous (fun g : SUN 2 => m * s (u g)) from by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const, hμ, smul_eq_mul, one_mul,
      hmoment', hscore]
    change _ - m * 0 - s m * m + s m * m = _
    ring
  have hcovUpper : (∫ g : SUN 2, (u g - m) * (s (u g) - s m) ∂μ) ≤
      (3 + 2 * t) * ∫ g : SUN 2, (u g - m) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hi (by fun_prop)) (hi (by fun_prop))
    intro g
    have he : (u g - m) * (s (u g) - s m) =
        (3 + t * (u g + m)) * (u g - m) ^ 2 := by
      dsimp [s]
      ring
    change (u g - m) * (s (u g) - s m) ≤ (3 + 2 * t) * (u g - m) ^ 2
    rw [he]
    have hh : u g + m ≤ 2 := by
      have := (halfTrace_bounds g).2
      change halfTrace g + m ≤ 2
      linarith
    have hh' := mul_le_mul_of_nonneg_left hh ht
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hcov] at hcovUpper
  have hvar : Var[u; μ] = ∫ g : SUN 2, (u g - m) ^ 2 ∂μ :=
    variance_eq_integral hu.measurable.aemeasurable
  rw [← hvar] at hcovUpper
  exact ⟨hlow, hcovUpper⟩

/-- The transverse covariance eigenvalue is E[1-u²]/3 at positive concentration,
and the axial eigenvalue is the derivative of the spin-one Bessel ratio. -/
theorem su2_vmf_transverse_moment {t : ℝ} (ht : 0 < t) :
    wilsonNormalizedCoeff 1 t / t =
      (∫ g : SUN 2, (1 - halfTrace g ^ 2) ∂(su2VmfMeasure t 1)) / 3 := by
  let μ := su2VmfMeasure t 1
  have h := su2_vmf_axial_affine_stein t 1 0
  simp only [zero_mul, add_zero, mul_one, sub_zero] at h
  change (∫ g : SUN 2, 3 * halfTrace g - t * (1 - halfTrace g ^ 2) ∂μ) = 0 at h
  have hi {f : SUN 2 → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hxi : Integrable (fun g : SUN 2 => 3 * halfTrace g) μ :=
    hi (continuous_const.mul continuous_halfTrace)
  have hwi : Integrable (fun g : SUN 2 => t * (1 - halfTrace g ^ 2)) μ :=
    hi (continuous_const.mul (continuous_const.sub (continuous_halfTrace.pow 2)))
  rw [integral_sub hxi hwi, integral_const_mul, integral_const_mul] at h
  change 3 * (∫ g : SUN 2, halfTrace g ∂(su2VmfMeasure t 1)) -
    t * (∫ g : SUN 2, (1 - halfTrace g ^ 2) ∂(su2VmfMeasure t 1)) = 0 at h
  rw [su2_vmf_axial_mean] at h
  field_simp [ht.ne']
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory
