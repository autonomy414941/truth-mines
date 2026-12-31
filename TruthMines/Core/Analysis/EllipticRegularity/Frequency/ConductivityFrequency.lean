/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.SphereMeasure.BallFlux
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityRellich
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.FrequencyODE
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Frequency of actual scalar conductivity solutions

The Green and Rellich identities give the derivatives of the true
Euclidean sphere height and ball Dirichlet integral. This is the scalar
isotropic specialization of the Garofalo--Lin frequency method (§2).
The coefficient error is controlled from the actual first derivative of a.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace
namespace TruthMines.Core.Analysis.EllipticRegularity.Frequency

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.MeasureTheory.SphereMeasure
variable {n : ℕ}

/-- Derivative in the outward unit direction at a radial point. -/
def normalDerivative (u : E n → ℝ) (r : ℝ) (w : UnitSphere n) : ℝ :=
  fderiv ℝ u (r • (w:E n)) w

theorem unitSphere_norm (w : UnitSphere n) : ‖(w:E n)‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using w.property

theorem unitSphere_sum_sq (w : UnitSphere n) : ∑ i : Fin n, ((w:E n) i)^2 = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (w:E n)
  simpa [unitSphere_norm,Real.norm_eq_abs,sq_abs] using h.symm

theorem smul_unitSphere_mem_closedBall (w : UnitSphere n) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    r • (w:E n) ∈ closedBall (0:E n) R := by
  simpa [Metric.mem_closedBall,dist_zero_right,norm_smul,unitSphere_norm,abs_of_nonneg hr] using h

theorem directional_eq_sum (u : E n → ℝ) (x v : E n) :
    fderiv ℝ u x v = ∑ i : Fin n, v i * partialDeriv i u x := by
  have hv := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have h := congrArg (fderiv ℝ u x) hv
  simpa [partialDeriv,stdBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,
    map_sum,ContinuousLinearMap.map_smul,smul_eq_mul] using h.symm

theorem radialDeriv_eq_directional (u : E n → ℝ) (r : ℝ) (w : UnitSphere n) :
    radialDeriv u (r • (w:E n)) = r * normalDerivative u r w := by
  unfold radialDeriv normalDerivative
  rw [directional_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.smul_apply,smul_eq_mul]
  ring

def conductivityHeight (a u : E n → ℝ) (r : ℝ) : ℝ :=
  sphereIntegral (fun x => a x * u x ^ 2) r

def conductivityFlux (a u : E n → ℝ) (r : ℝ) : ℝ :=
  ∫ w : UnitSphere n, a (r • (w:E n)) * u (r • (w:E n)) * normalDerivative u r w
    ∂surfaceMeasure n

def conductivitySurfaceEnergy (a u : E n → ℝ) (r : ℝ) : ℝ :=
  ∫ w : UnitSphere n, a (r • (w:E n)) * (normalDerivative u r w)^2 ∂surfaceMeasure n

def conductivityEnergy (a u : E n → ℝ) (r : ℝ) : ℝ :=
  ∫ x in ball (0:E n) r, a x * gradSq u x

def heightError (a u : E n → ℝ) (r : ℝ) : ℝ :=
  ∫ w : UnitSphere n, normalDerivative a r w * (u (r • (w:E n)))^2 ∂surfaceMeasure n

def energyError (a u : E n → ℝ) (r : ℝ) : ℝ :=
  ∫ x in ball (0:E n) r, radialDeriv a x * gradSq u x

theorem sphere_integrable {f : UnitSphere n → ℝ} (hf : Continuous f) :
    Integrable f (surfaceMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem radial_continuous {u : E n → ℝ} (hu : Continuous u) (r : ℝ) :
    Continuous (fun w : UnitSphere n => u (r • (w:E n))) :=
  hu.comp ((continuous_const : Continuous (fun _ : UnitSphere n => r)).smul continuous_subtype_val)

theorem normalDerivative_continuous {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) (r : ℝ) :
    Continuous (normalDerivative u r) :=
  ((hu.continuous_fderiv (by simp)).comp ((continuous_const : Continuous (fun _ : UnitSphere n => r)).smul continuous_subtype_val)).clm_apply
    continuous_subtype_val

theorem ball_integrable {f : E n → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (ball (0:E n) r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

/-- Green's flux identity on any ball where the native PDE holds. -/
theorem conductivityEnergy_eq_flux (hn : 0 < n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r)
    (hpde : ∀ x ∈ ball (0:E n) r, conductivityDiv a u x = 0) :
    conductivityEnergy a u r = r^(n-1)*conductivityFlux a u r := by
  have h := integral_ball_div_eq_flux hn (greenField_smooth ha hu) hr
  unfold conductivityEnergy conductivityFlux sphereFlux at *
  calc
    ∫ x in ball (0:E n) r, a x * gradSq u x =
        ∫ x in ball (0:E n) r, coordDiv (greenField a u) x := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      rw [green_div ha hu,hpde x hx,mul_zero,add_zero]
    _ = _ := h
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with w
      rw [normalDerivative,directional_eq_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [greenField]
      ring

/-- Derivative of the actual sphere height, including the coefficient drift. -/
theorem conductivityHeight_deriv {a u : E n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) (r : ℝ) :
    HasDerivAt (conductivityHeight a u) (2*conductivityFlux a u r + heightError a u r) r := by
  have h := hasDerivAt_sphereIntegral ((ha.mul (hu.pow 2)).of_le (by simp)) r
  have hc := radial_continuous ha.continuous r
  have hd := radial_continuous hu.continuous r
  have hda := normalDerivative_continuous ha r
  have hdu := normalDerivative_continuous hu r
  unfold conductivityHeight conductivityFlux heightError
  convert h using 1
  have hi : Integrable (fun w : UnitSphere n => 2*(a (r • (w:E n))*u (r • (w:E n))*normalDerivative u r w)) (surfaceMeasure n) :=
    sphere_integrable (continuous_const.mul ((hc.mul hd).mul hdu))
  have hj : Integrable (fun w : UnitSphere n => normalDerivative a r w * u (r • (w:E n))^2) (surfaceMeasure n) :=
    sphere_integrable (hda.mul (hd.pow 2))
  rw [← integral_const_mul,← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with w
  have hp := ((ha.differentiable (by simp) (r • (w:E n))).hasFDerivAt.mul
    ((hu.differentiable (by simp) (r • (w:E n))).hasFDerivAt.pow 2)).fderiv
  change _ = fderiv ℝ (a * fun x => u x^2) (r • (w:E n)) w
  rw [hp]
  simp [normalDerivative]
  ring

theorem conductivityEnergy_deriv (hn : 0 < n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (conductivityEnergy a u) (sphereSurfaceIntegral (fun x => a x * gradSq u x) r) r :=
  hasDerivAt_ballIntegral hn (ha.continuous.mul (gradSq_smooth hu).continuous) hr

theorem conductivityRellich_integral (hn : 2 ≤ n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r)
    (hpde : ∀ x ∈ ball (0:E n) r, conductivityDiv a u x = 0) :
    r*sphereSurfaceIntegral (fun x => a x * gradSq u x) r =
      ((n:ℝ)-2)*conductivityEnergy a u r + 2*r^n*conductivitySurfaceEnergy a u r
      + energyError a u r := by
  have hf := integral_ball_div_eq_flux (by omega : 0 < n) (rellichField_smooth ha hu) hr
  have hleft : ∫ x in ball (0:E n) r, coordDiv (rellichField a u) x =
      ((n:ℝ)-2)*conductivityEnergy a u r + energyError a u r := by
    trans ∫ x in ball (0:E n) r, ((n:ℝ)-2)*(a x*gradSq u x)+radialDeriv a x*gradSq u x
    · apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      rw [rellich_div ha hu,hpde x hx,mul_zero,sub_zero]
      ring
    · have hi : IntegrableOn (fun x => ((n:ℝ)-2)*(a x*gradSq u x)) (ball (0:E n) r) :=
        ball_integrable (continuous_const.mul (ha.continuous.mul (gradSq_smooth hu).continuous)) r
      have hj : IntegrableOn (fun x => radialDeriv a x*gradSq u x) (ball (0:E n) r) :=
        ball_integrable ((radialDeriv_smooth ha).continuous.mul (gradSq_smooth hu).continuous) r
      rw [integral_add hi hj,integral_const_mul]
      rfl
  have hright : sphereFlux (rellichField a u) r =
      r*sphereSurfaceIntegral (fun x => a x*gradSq u x) r -
        2*r^n*conductivitySurfaceEnergy a u r := by
    unfold sphereFlux sphereSurfaceIntegral sphereIntegral conductivitySurfaceEnergy
    have hpoint (w : UnitSphere n) :
        ∑ i : Fin n, rellichField a u (r • (w:E n)) i * (w:E n) i =
          r*(a (r • (w:E n))*gradSq u (r • (w:E n))) -
          2*r*(a (r • (w:E n))*(normalDerivative u r w)^2) := by
      simp only [rellichField,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin n, (a (r • (w:E n))*gradSq u (r • (w:E n))) *
          (r*((w:E n) i))*(w:E n) i =
          r*(a (r • (w:E n))*gradSq u (r • (w:E n))) := by
        trans (r*(a (r • (w:E n))*gradSq u (r • (w:E n))))*
            ∑ i : Fin n, ((w:E n) i)^2
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        · rw [unitSphere_sum_sq,mul_one]
      rw [h1,radialDeriv_eq_directional]
      have hs : ∑ i : Fin n, (2*(r*normalDerivative u r w))*
          (a (r • (w:E n))*partialDeriv i u (r • (w:E n)))*(w:E n) i =
          (2*(r*normalDerivative u r w)*a (r • (w:E n))) *
            ∑ i : Fin n, (w:E n) i*partialDeriv i u (r • (w:E n)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs,← directional_eq_sum,← normalDerivative]
      ring
    simp_rw [hpoint]
    have hi : Integrable (fun w : UnitSphere n => r*(a (r • (w:E n))*gradSq u (r • (w:E n)))) (surfaceMeasure n) :=
      sphere_integrable (continuous_const.mul ((radial_continuous ha.continuous r).mul
        (radial_continuous (gradSq_smooth hu).continuous r)))
    have hj : Integrable (fun w : UnitSphere n => (2*r)*(a (r • (w:E n))*(normalDerivative u r w)^2)) (surfaceMeasure n) :=
      sphere_integrable (continuous_const.mul ((radial_continuous ha.continuous r).mul
        ((normalDerivative_continuous hu r).pow 2)))
    rw [integral_sub hi hj,integral_const_mul,integral_const_mul]
    have hpow : r^n = r^(n-1)*r := by conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    rw [hpow]
    ring
  rw [hleft,hright] at hf
  linarith

/-- Derivative of the unit-sphere Green flux. -/
theorem conductivityFlux_deriv (hn : 2 ≤ n) {a u : E n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {R r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) R)
    (hpde : ∀ x ∈ ball (0:E n) R, conductivityDiv a u x = 0) :
    HasDerivAt (conductivityFlux a u)
      (2*conductivitySurfaceEnergy a u r-conductivityFlux a u r/r+energyError a u r/r^n) r := by
  have hp t (ht : t ∈ Ioo (0:ℝ) R) : ∀ x ∈ ball (0:E n) t, conductivityDiv a u x = 0 :=
    fun x hx => hpde x (ball_subset_ball ht.2.le hx)
  have hg := conductivityEnergy_eq_flux (by omega : 0 < n) ha hu hr.1 (hp r hr)
  have hrel := conductivityRellich_integral hn ha hu hr.1 (hp r hr)
  have hpw : HasDerivAt (fun t : ℝ => t^(n-1)) (((n-1:ℕ):ℝ)*r^(n-2)) r := by
    simpa [show n-1-1=n-2 by omega] using (hasDerivAt_id r).fun_pow (n-1)
  have hd := (conductivityEnergy_deriv (by omega : 0 < n) ha hu hr.1).div hpw (pow_ne_zero _ hr.1.ne')
  have hd' : HasDerivAt (fun t => conductivityEnergy a u t / t^(n-1))
      (2*conductivitySurfaceEnergy a u r-conductivityFlux a u r/r+energyError a u r/r^n) r := by
    apply hd.congr_deriv
    have hS : sphereSurfaceIntegral (fun x => a x*gradSq u x) r =
        (((n:ℝ)-2)*conductivityEnergy a u r+2*r^n*conductivitySurfaceEnergy a u r+energyError a u r)/r :=
      (eq_div_iff hr.1.ne').mpr (by nlinarith [hrel])
    rw [hS,hg,Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    have hn1 : r^n = r^(n-1)*r := by conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    have hn2 : r^(n-1) = r^(n-2)*r := by
      conv_lhs => rw [show n-1=(n-2)+1 by omega,pow_succ]
    rw [hn1,hn2]
    field_simp [hr.1.ne',pow_ne_zero (n-2) hr.1.ne']
    ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
  rw [conductivityEnergy_eq_flux (by omega : 0<n) ha hu ht.1 (hp t ht),
    mul_div_cancel_left₀ _ (pow_ne_zero _ ht.1.ne')]

/-- Positive conductivity gives Cauchy--Schwarz for the actual radial flux. -/
theorem conductivityFlux_cauchy (a u : E n → ℝ) (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
    (r : ℝ) (hpos : ∀ w : UnitSphere n, 0 ≤ a (r • (w:E n)))
    (hH : 0 < conductivityHeight a u r) :
    (conductivityFlux a u r)^2 ≤ conductivityHeight a u r * conductivitySurfaceEnergy a u r := by
  let v (w : UnitSphere n) := u (r • (w:E n))
  let D := normalDerivative u r
  let A (w : UnitSphere n) := a (r • (w:E n))
  let t := conductivityFlux a u r / conductivityHeight a u r
  have hcA := radial_continuous ha.continuous r
  have hcv := radial_continuous hu.continuous r
  have hcw := normalDerivative_continuous hu r
  have hi := integral_nonneg (μ:=surfaceMeasure n)
    (f:=fun w => A w * (t*v w-D w)^2) (fun w => mul_nonneg (hpos w) (sq_nonneg _))
  have he : ∫ w : UnitSphere n, A w * (t*v w-D w)^2 ∂surfaceMeasure n =
      t^2*conductivityHeight a u r - 2*t*conductivityFlux a u r + conductivitySurfaceEnergy a u r := by
    simp_rw [show ∀ w : UnitSphere n, A w * (t*v w-D w)^2 =
      t^2*(A w*v w^2)- (2*t)*(A w*v w*D w) + A w*(D w)^2 from fun w => by ring]
    have h1 : Integrable (fun w : UnitSphere n => t^2*(A w*v w^2)) (surfaceMeasure n) :=
      sphere_integrable (continuous_const.mul (hcA.mul (hcv.pow 2)))
    have h2 : Integrable (fun w : UnitSphere n => (2*t)*(A w*v w*D w)) (surfaceMeasure n) :=
      sphere_integrable (continuous_const.mul ((hcA.mul hcv).mul hcw))
    have h3 : Integrable (fun w : UnitSphere n => A w*(D w)^2) (surfaceMeasure n) :=
      sphere_integrable (hcA.mul (hcw.pow 2))
    have h12 : Integrable (fun w : UnitSphere n => t^2*(A w*v w^2)-(2*t)*(A w*v w*D w)) (surfaceMeasure n) :=
      h1.sub h2
    rw [integral_add h12 h3,integral_sub h1 h2,integral_const_mul,integral_const_mul]
    rfl
  rw [he] at hi
  unfold t at hi
  have h := mul_nonneg hH.le hi
  have heq : conductivityHeight a u r *
      ((conductivityFlux a u r / conductivityHeight a u r)^2*conductivityHeight a u r -
      2*(conductivityFlux a u r / conductivityHeight a u r)*conductivityFlux a u r +
      conductivitySurfaceEnergy a u r) =
      conductivityHeight a u r*conductivitySurfaceEnergy a u r-(conductivityFlux a u r)^2 := by
    field_simp [hH.ne']
    ring
  rw [heq] at h
  exact sub_nonneg.mp h

/-- From a positive minimum and a derivative bound on a compact ball,
obtain a true relative bound on the coefficient derivative. -/
theorem exists_conductivity_derivative_bound {a : E n → ℝ} (ha : ContDiff ℝ ∞ a)
    {R : ℝ} (hR : 0 < R) (hpos : ∀ x ∈ closedBall (0:E n) R, 0 < a x) :
    ∃ C ≥ 0, ∀ x ∈ closedBall (0:E n) R, ∀ v : E n, |fderiv ℝ a x v| ≤ C * a x * ‖v‖ := by
  let K := closedBall (0:E n) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have hne : K.Nonempty := ⟨0,mem_closedBall_self hR.le⟩
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hne ha.continuous.continuousOn
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (ha.continuous_fderiv (by simp)).continuousOn
  let C := max M 0 / a p
  refine ⟨C,div_nonneg (le_max_right _ _) (hpos p hp).le,fun x hx v => ?_⟩
  have hMp : M ≤ max M 0 := le_max_left _ _
  have h1 : ‖fderiv ℝ a x‖ ≤ max M 0 := (hM x hx).trans hMp
  have h2 : max M 0 ≤ C * a x := by
    dsimp [C]
    have h := mul_le_mul_of_nonneg_left (hmin hx) (div_nonneg (le_max_right M 0) (hpos p hp).le)
    simpa [div_mul_cancel₀ _ (hpos p hp).ne'] using h
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _))

end TruthMines.Core.Analysis.EllipticRegularity.Frequency
end
