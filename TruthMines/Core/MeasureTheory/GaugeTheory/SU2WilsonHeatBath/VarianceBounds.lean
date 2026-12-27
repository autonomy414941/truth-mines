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

/-- The affine axial Stein identity of the genuine vMF probability measure:
E[(3u - t(1-u²)) φ(u)] = E[(1-u²) φ'(u)], here φ(u)=a+b u.
The proof uses the existing first and second angular recurrences at n=1,
transported through the exact Haar angle density sin²θ. -/
theorem su2_vmf_axial_affine_stein (t a b : ℝ) :
    (∫ g : SUN 2,
      ((3 * halfTrace g - t * (1 - halfTrace g ^ 2)) * (a + b * halfTrace g) -
        b * (1 - halfTrace g ^ 2)) ∂(su2VmfMeasure t 1)) = 0 := by
  let F : ℝ → ℝ := fun u =>
    ((3 * u - t * (1 - u ^ 2)) * (a + b * u) - b * (1 - u ^ 2)) * Real.exp (t * u)
  have hF : Continuous F := by dsimp [F]; fun_prop
  let M (n k : ℕ) (θ : ℝ) := angularWeight n t θ * Real.cos θ ^ k
  have hM (n k : ℕ) : Continuous (M n k) := continuous_momentIntegrand n k t
  have hrec0 := angularMoment_first_recurrence 1 t
  have hrec1 := angularMoment_second_recurrence 1 t
  have hsquares := angularMoment_sq_add_succ 1 t
  norm_num at hrec0 hrec1 hsquares
  have hrec2 : 3 * angularMoment 1 2 t =
      angularMoment 2 0 t + t * angularMoment 2 1 t := by linarith
  have hpoint (θ : ℝ) :
      Real.sin θ ^ 2 * F (Real.cos θ) =
        a * (3 * M 1 1 θ - t * M 2 0 θ) +
        b * (3 * M 1 2 θ - t * M 2 1 θ - M 2 0 θ) := by
    have hsin : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    dsimp [F, M, angularWeight]
    rw [hsin]
    ring
  have hA : Continuous (fun θ => 3 * M 1 1 θ - t * M 2 0 θ) :=
    (continuous_const.mul (hM 1 1)).sub (continuous_const.mul (hM 2 0))
  have hB : Continuous (fun θ => 3 * M 1 2 θ - t * M 2 1 θ - M 2 0 θ) :=
    ((continuous_const.mul (hM 1 2)).sub (continuous_const.mul (hM 2 1))).sub (hM 2 0)
  have h11i : IntervalIntegrable (fun θ => 3 * M 1 1 θ) volume 0 Real.pi :=
    (continuous_const.mul (hM 1 1)).intervalIntegrable _ _
  have h20i : IntervalIntegrable (fun θ => t * M 2 0 θ) volume 0 Real.pi :=
    (continuous_const.mul (hM 2 0)).intervalIntegrable _ _
  have h12i : IntervalIntegrable (fun θ => 3 * M 1 2 θ) volume 0 Real.pi :=
    (continuous_const.mul (hM 1 2)).intervalIntegrable _ _
  have h21i : IntervalIntegrable (fun θ => t * M 2 1 θ) volume 0 Real.pi :=
    (continuous_const.mul (hM 2 1)).intervalIntegrable _ _
  have hsubi : IntervalIntegrable (fun θ => 3 * M 1 2 θ - t * M 2 1 θ) volume 0 Real.pi :=
    h12i.sub h21i
  have hA0 : (∫ θ in (0 : ℝ)..Real.pi, 3 * M 1 1 θ - t * M 2 0 θ) = 0 := by
    rw [intervalIntegral.integral_sub h11i h20i, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    change 3 * angularMoment 1 1 t - t * angularMoment 2 0 t = 0
    linarith
  have hB0 : (∫ θ in (0 : ℝ)..Real.pi, 3 * M 1 2 θ - t * M 2 1 θ - M 2 0 θ) = 0 := by
    rw [intervalIntegral.integral_sub hsubi ((hM 2 0).intervalIntegrable _ _),
      intervalIntegral.integral_sub h12i h21i,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change 3 * angularMoment 1 2 t - t * angularMoment 2 1 t - angularMoment 2 0 t = 0
    linarith
  have hAi : IntervalIntegrable (fun θ => a * (3 * M 1 1 θ - t * M 2 0 θ)) volume 0 Real.pi :=
    (continuous_const.mul hA).intervalIntegrable _ _
  have hBi : IntervalIntegrable (fun θ => b * (3 * M 1 2 θ - t * M 2 1 θ - M 2 0 θ)) volume 0 Real.pi :=
    (continuous_const.mul hB).intervalIntegrable _ _
  have hangle : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (Real.cos θ)) = 0 := by
    rw [intervalIntegral.integral_congr (fun θ _ => hpoint θ),
      intervalIntegral.integral_add hAi hBi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hA0, hB0]
    ring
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
    have h := halfTrace_mem_Icc g
    dsimp [w, u]
    nlinarith [mul_nonneg (by linarith [h.2] : 0 ≤ 1 - halfTrace g)
      (by linarith [h.1] : 0 ≤ 1 + halfTrace g)]
  have hupper : (∫ g : SUN 2, (4 + t * u g) * w g ∂μ) ≤
      (4 + t) * ∫ g : SUN 2, w g ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hi hterm) (hi (continuous_const.mul hw))
    intro g
    have h := mul_le_mul_of_nonneg_left (halfTrace_mem_Icc g).2 ht
    exact mul_le_mul_of_nonneg_right (by change 4 + t * halfTrace g ≤ 4 + t; linarith) (hw_nn g)
  have hlow : 3 / (4 + t) ≤ ∫ g : SUN 2, w g ∂μ := by
    rw [div_le_iff₀ (by linarith : 0 < 4 + t), mul_comm]
    linarith
  have hmlo : -1 ≤ m := by
    have h := integral_mono (integrable_const (-1 : ℝ)) (hi hu)
      (fun g => (halfTrace_mem_Icc g).1)
    rw [integral_const, hμ, smul_eq_mul, one_mul] at h
    exact h
  have hmhi : m ≤ 1 := by
    have h := integral_mono (hi hu) (integrable_const (1 : ℝ))
      (fun g => (halfTrace_mem_Icc g).2)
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
      have := (halfTrace_mem_Icc g).2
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
and the axial eigenvalue is the derivative of the spin-1/2 (fundamental) Bessel ratio. -/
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


/-- Riccati form of the axial eigenvalue: the derivative of the fundamental
Bessel ratio is 1 − 3R(t)/t − R(t)² at t>0. -/
theorem deriv_wilsonNormalizedCoeff_fundamental_riccati {t : ℝ} (ht : 0 < t) :
    deriv (wilsonNormalizedCoeff 1) t =
      1 - 3 * wilsonNormalizedCoeff 1 t / t - wilsonNormalizedCoeff 1 t ^ 2 := by
  let μ := su2VmfMeasure t 1
  have hm : MemLp halfTrace 2 μ :=
    continuous_halfTrace.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv := variance_eq_sub hm
  change Var[halfTrace; μ] = (∫ g : SUN 2, halfTrace g ^ 2 ∂μ) -
    (∫ g : SUN 2, halfTrace g ∂μ) ^ 2 at hv
  have he : (∫ g : SUN 2, (1 - halfTrace g ^ 2) ∂μ) =
      1 - ∫ g : SUN 2, halfTrace g ^ 2 ∂μ := by
    have h2 : Integrable (fun g : SUN 2 => halfTrace g ^ 2) μ :=
      (continuous_halfTrace.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) h2, integral_const]
    simp [μ, Measure.real]
  have htr := su2_vmf_transverse_moment ht
  change wilsonNormalizedCoeff 1 t / t =
    (∫ g : SUN 2, (1 - halfTrace g ^ 2) ∂μ) / 3 at htr
  rw [he] at htr
  have h2 : (∫ g : SUN 2, halfTrace g ^ 2 ∂μ) = 1 - 3 * (wilsonNormalizedCoeff 1 t / t) := by
    linarith
  have hmean := su2_vmf_axial_mean t
  change (∫ g : SUN 2, halfTrace g ∂μ) = _ at hmean
  rw [h2, hmean] at hv
  rw [← su2_vmf_axial_variance]
  convert hv using 1
  ring

/-- Closed Bessel-ratio form of the genuine SU(2) vMF covariance eigenvalues. -/
theorem su2_vmf_variance_closed (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    {t : ℝ} (ht : 0 < t) (V : SUN 2) :
    let a := su2StapleObservable A V
    let R := wilsonNormalizedCoeff 1 t
    Var[su2StapleObservable A; su2VmfMeasure t V] =
      (1 - 3 * R / t - R ^ 2) * a ^ 2 + R / t * (A.det.re - a ^ 2) := by
  intro a R
  rw [(su2_vmf_mean_variance A h11 h10 ht V).2,
    deriv_wilsonNormalizedCoeff_fundamental_riccati ht]

end TruthMines.Core.MeasureTheory.GaugeTheory
