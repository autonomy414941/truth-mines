/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisher.CircleSphere
public import TruthMines.Core.Probability.VonMisesFisherBessel

/-!
# Sharp Poincare inequalities on round spheres and under exponential tilt

The native round-sphere law in every ambient dimension at least two
satisfies the sharp spherical Poincare inequality. In dimensions at
least three the bound is uniform over all von Mises–Fisher vector tilts.

The round-sphere result is the classical Lichnerowicz sharp spectral gap
on the sphere (Ledoux, *The Geometry of Markov Diffusion Generators*,
Eq. (1.18)). The tilted result follows by the positive ground-state
comparison of Lemma A1 and Appendix D in *The Yang–Mills Mass Gap from
One Bound at One Scale*, applied directly to the radial and angular
Dirichlet forms. No spectral hypotheses are assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory ProbabilityTheory
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.Core.Geometry.SphericalRotationalAverage
open scoped RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

local notation "E" => EuclideanSpace ℝ
local notation "S[" n "]" => Metric.sphere (0 : E (Fin n)) 1

private theorem polarWeight_integral_pos (n : ℕ) (κ : ℝ) :
    0 < ∫ θ in 0..Real.pi, polarWeight n κ θ := by
  apply intervalIntegral.integral_pos Real.pi_pos (polarWeight_contDiff n κ).continuous.continuousOn
  · intro θ hθ
    exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) _) (Real.exp_pos _).le
  · exact ⟨Real.pi / 2,⟨by positivity,by linarith [Real.pi_pos]⟩,
      polarWeight_pos n κ ⟨by positivity,by linarith [Real.pi_pos]⟩⟩

private theorem projection_axis_polar (n : ℕ) (κ θ : ℝ) (y : S[n+1]) :
    projection (n+2) (κ • e0 (n+2)) (polarSphere (n+1) θ y) = κ * Real.cos θ := by
  unfold projection
  rw [real_inner_smul_left, real_inner_comm (polarSphere (n+1) θ y).1 (e0 (n+2)), inner_e0]
  rfl

/-- Integral of a continuous observable under the native axial vMF tilt
in the actual polar chart. The denominator is the integral of the
unnormalized positive polar density. -/
theorem integral_vmf_axis_polar (n : ℕ) (κ : ℝ) {G : S[n+2] → ℝ} (hG : Continuous G) :
    (∫ x, G x ∂vmf (n+2) (κ • e0 (n+2))) =
      (∫ θ in 0..Real.pi, polarWeight n κ θ *
        (∫ y, G (polarSphere (n+1) θ y) ∂uniformSphere (E (Fin (n+1))))) /
        (∫ θ in 0..Real.pi, polarWeight n κ θ) := by
  let h := projection (n+2) (κ • e0 (n+2))
  let μ := uniformSphere (E (Fin (n+2)))
  let H : ℝ × S[n+1] → ℝ := fun p => G (polarSphere (n+1) p.1 p.2)
  let A := polarAverage (uniformSphere (E (Fin (n+1)))) H
  have hA : Continuous A := continuous_polarAverage _ (hG.comp (continuous_polarSphere _))
  have hh : Continuous h := continuous_projection _ _
  have hnorm : (∫ x, Real.exp (h x) ∂μ) =
      (∫ θ in 0..Real.pi, polarWeight n κ θ) / wallisIntegral n := by
    have hc : Continuous (fun x : S[n+2] => Real.exp (h x)) :=
      Real.continuous_exp.comp hh
    rw [integral_uniformSphere_polar n hc]
    simp_rw [show ∀ θ y, h (polarSphere (n+1) θ y) = κ * Real.cos θ from
      fun θ y => projection_axis_polar n κ θ y, integral_const]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    rw [integral_uniformLatitude n]
    rfl
  have hnum : (∫ x, Real.exp (h x) * G x ∂μ) =
      (∫ θ in 0..Real.pi, polarWeight n κ θ * A θ) / wallisIntegral n := by
    have hc : Continuous (fun x : S[n+2] => Real.exp (h x) * G x) :=
      (Real.continuous_exp.comp hh).mul hG
    rw [integral_uniformSphere_polar n hc]
    simp_rw [show ∀ θ y, h (polarSphere (n+1) θ y) = κ * Real.cos θ from
      fun θ y => projection_axis_polar n κ θ y,integral_const_mul]
    rw [integral_uniformLatitude n]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    unfold polarWeight A polarAverage H
    ring
  change (∫ x, G x ∂μ.tilted h) = _
  rw [MeasureTheory.integral_tilted]
  simp only [smul_eq_mul]
  have he :
      (fun x => Real.exp (h x) / (∫ y, Real.exp (h y) ∂μ) * G x) =
        fun x => (Real.exp (h x) * G x) / (∫ y, Real.exp (h y) ∂μ) := by
    funext x; ring
  rw [he,integral_div,hnorm,hnum]
  field_simp [wallisIntegral_ne_zero n,(polarWeight_integral_pos n κ).ne']
  rfl

/-- One polar induction step: the unweighted Poincare estimate on the
angular sphere implies the axial vMF estimate on the next sphere.
The last two instances used below are the dimensions two and three. -/
private theorem vmf_axis_poincare_step (n : ℕ) (κ : ℝ)
    (hprev : ∀ {g : E (Fin (n+2)) → ℝ}, ContDiff ℝ 1 g →
      ((n : ℝ) + 1) *
        (∫ y : S[n+2], (g y.1 - ∫ z : S[n+2], g z.1 ∂uniformSphere (E (Fin (n+2)))) ^ 2
          ∂uniformSphere (E (Fin (n+2)))) ≤
        ∫ y : S[n+2], roundGradientSq g y.1 ∂uniformSphere (E (Fin (n+2))))
    {f : E (Fin (n+3)) → ℝ} (hf : ContDiff ℝ 1 f) :
    ((n : ℝ) + 2) *
      (∫ x : S[n+3],
        (f x.1 - ∫ z : S[n+3], f z.1 ∂vmf (n+3) (κ • e0 (n+3))) ^ 2
        ∂vmf (n+3) (κ • e0 (n+3))) ≤
      ∫ x : S[n+3], roundGradientSq f x.1 ∂vmf (n+3) (κ • e0 (n+3)) := by
  let μ := uniformSphere (E (Fin (n+2)))
  let ν := vmf (n+3) (κ • e0 (n+3))
  let m : ℝ := ∫ x : S[n+3], f x.1 ∂ν
  let F : ℝ × S[n+2] → ℝ := fun p => f (polarPoint (n+2) p.1 p.2.1)
  let F' : ℝ × S[n+2] → ℝ := fun p =>
    inner ℝ (gradient f (polarPoint (n+2) p.1 p.2.1)) (polarRadialVector (n+2) p.1 p.2.1)
  let G : ℝ × S[n+2] → ℝ := fun p => polarTransverseSq (n+2) f p.1 p.2.1
  have hgc : Continuous (gradient f) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E (Fin (n+3)))).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hp : Continuous (fun p : ℝ × S[n+2] => polarPoint (n+2) p.1 p.2.1) :=
    (continuous_polarPoint _).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hpr : Continuous (fun p : ℝ × S[n+2] => polarRadialVector (n+2) p.1 p.2.1) :=
    (continuous_polarRadialVector _).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hF : Continuous F := hf.continuous.comp hp
  have hF' : Continuous F' := (hgc.comp hp).inner hpr
  have hgt : Continuous (fun p : ℝ × S[n+2] => polarTransverseGradient (n+2) f p.1 p.2.1) :=
    continuous_snd.comp ((continuous_splitCoord _).comp (hgc.comp hp))
  have hgi : Continuous (fun p : ℝ × S[n+2] =>
      inner ℝ (polarTransverseGradient (n+2) f p.1 p.2.1) p.2.1) :=
    hgt.inner (continuous_subtype_val.comp continuous_snd)
  have hgs : Continuous (fun p : ℝ × S[n+2] =>
      inner ℝ (polarTransverseGradient (n+2) f p.1 p.2.1) p.2.1 • p.2.1) :=
    hgi.smul (continuous_subtype_val.comp continuous_snd)
  have hgD : Continuous (fun p : ℝ × S[n+2] =>
      polarTransverseGradient (n+2) f p.1 p.2.1 -
        inner ℝ (polarTransverseGradient (n+2) f p.1 p.2.1) p.2.1 • p.2.1) :=
    hgt.sub hgs
  have hG : Continuous G := hgD.norm.pow 2
  have hderiv : ∀ θ y, HasDerivAt (fun t => F (t,y)) (F' (θ,y)) θ := by
    intro θ y
    change HasDerivAt (fun t => f (polarPoint (n+2) t y.1))
      (inner ℝ (gradient f (polarPoint (n+2) θ y.1)) (polarRadialVector (n+2) θ y.1)) θ
    rw [inner_gradient_left]
    exact (hf.differentiable (by norm_num) (polarPoint (n+2) θ y.1)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_polarPoint (n+2) θ y.1)
  have hleft : ∀ y z : S[n+2], F (0,y) = F (0,z) := by
    intro y z; simp [F,polarPoint]
  have hright : ∀ y z : S[n+2], F (Real.pi,y) = F (Real.pi,z) := by
    intro y z; simp [F,polarPoint]
  have hang : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ((n+1 : ℕ) : ℝ) *
      polarAverage μ (fun p => (F p - polarAverage μ F p.1) ^ 2) θ ≤
        Real.sin θ ^ 2 * polarAverage μ G θ := by
    intro θ _
    have htest : ContDiff ℝ 1 (polarAngularTest (n+2) f θ) := by
      unfold polarAngularTest polarPoint joinCoord
      have hc : ContDiff ℝ 1 (fun y : E (Fin (n+2)) => Real.sin θ • y) :=
        contDiff_const_smul (Real.sin θ)
      have hc' : ContDiff ℝ 1 (fun y : E (Fin (n+2)) => (Real.cos θ,Real.sin θ • y)) :=
        contDiff_const.prodMk hc
      exact hf.comp ((joinCoordCLM _).contDiff.comp hc')
    have h := hprev htest
    have hpoint (y : S[n+2]) : roundGradientSq (polarAngularTest (n+2) f θ) y.1 =
        Real.sin θ ^ 2 * polarTransverseSq (n+2) f θ y.1 :=
      roundGradientSq_polarAngularTest (n+2) hf θ y.1
        (by simpa only [Metric.mem_sphere,dist_zero_right] using y.2)
    simp_rw [hpoint,integral_const_mul] at h
    simpa only [polarAverage,F,G,μ,polarAngularTest,Nat.cast_succ] using h
  have hfi : Integrable (fun x : S[n+3] => f x.1) ν :=
    (hf.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmean0 : (∫ x : S[n+3], f x.1 - m ∂ν) = 0 := by
    rw [integral_sub hfi (integrable_const m),integral_const]
    simp [m]
  have hmc : Continuous (fun x : S[n+3] => f x.1 - m) :=
    (hf.continuous.comp continuous_subtype_val).sub continuous_const
  have hm' := integral_vmf_axis_polar (n+1) κ hmc
  change (∫ x : S[n+3], f x.1 - m ∂ν) = _ at hm'
  rw [hmean0] at hm'
  have hn' := (div_eq_zero_iff.mp hm'.symm).resolve_right (polarWeight_integral_pos (n+1) κ).ne'
  have hmean : (∫ θ in 0..Real.pi, polarWeight (n+1) κ θ *
      (polarAverage μ F θ - m)) = 0 := by
    have hinner (θ : ℝ) : (∫ y : S[n+2], f (polarSphere (n+2) θ y).1 - m ∂μ) =
        polarAverage μ F θ - m := by
      have hi : Integrable (fun y : S[n+2] => f (polarSphere (n+2) θ y).1) μ :=
        (hf.continuous.comp (continuous_subtype_val.comp
          ((continuous_polarSphere _).comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hi (integrable_const m), integral_const]
      simp only [measureReal_def,measure_univ, ENNReal.toReal_one, one_smul]
      rfl
    change (∫ θ in 0..Real.pi, polarWeight (n+1) κ θ *
      (∫ y : S[n+2], f (polarSphere (n+2) θ y).1 - m ∂μ)) = 0 at hn'
    simp_rw [hinner] at hn'
    exact hn'
  have hpoin := polar_product_poincare μ (n+1) κ (by omega) hF hF' hG hderiv
    hleft hright hang hmean
  have hVc : Continuous (fun x : S[n+3] => (f x.1-m)^2) :=
    ((hf.continuous.comp continuous_subtype_val).sub continuous_const).pow 2
  have hEc : Continuous (fun x : S[n+3] => roundGradientSq f x.1) :=
    (continuous_roundGradientSq hf).comp continuous_subtype_val
  have hV := integral_vmf_axis_polar (n+1) κ hVc
  have hE := integral_vmf_axis_polar (n+1) κ hEc
  have hEp : ∀ θ,
      (∫ y : S[n+2], roundGradientSq f (polarSphere (n+2) θ y).1 ∂μ) =
        polarAverage μ (fun p => F' p ^ 2) θ + polarAverage μ G θ := by
    intro θ
    have hpoint (y : S[n+2]) : roundGradientSq f (polarSphere (n+2) θ y).1 =
        F' (θ,y)^2 + G (θ,y) := by
      change roundGradientSq f (polarPoint (n+2) θ y.1) = _
      rw [roundGradientSq_polarPoint (n+2) hf θ y.1
          (by simpa only [Metric.mem_sphere,dist_zero_right] using y.2),
        deriv_polarRadialTest (n+2) hf]
    simp_rw [hpoint]
    exact integral_add ((hF'.pow 2).comp (continuous_const.prodMk continuous_id)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change (∫ x : S[n+3], roundGradientSq f x.1 ∂ν) =
    (∫ θ in 0..Real.pi, polarWeight (n+1) κ θ *
      (∫ y : S[n+2], roundGradientSq f (polarSphere (n+2) θ y).1 ∂μ)) /
      (∫ θ in 0..Real.pi, polarWeight (n+1) κ θ) at hE
  simp_rw [hEp] at hE
  change (∫ x : S[n+3], (f x.1-m)^2 ∂ν) =
    (∫ θ in 0..Real.pi, polarWeight (n+1) κ θ *
      polarAverage μ (fun p => (F p-m)^2) θ) /
      (∫ θ in 0..Real.pi, polarWeight (n+1) κ θ) at hV
  change ((n : ℝ) + 2) * (∫ x : S[n+3], (f x.1-m)^2 ∂ν) ≤
    ∫ x : S[n+3], roundGradientSq f x.1 ∂ν
  rw [hV,hE,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (polarWeight_integral_pos (n+1) κ).le
  simpa only [polarAverage, F, μ,Nat.cast_succ, add_assoc, one_add_one_eq_two] using hpoin

/-- The sharp round-sphere Poincare inequality in every ambient
dimension at least two, in centered integral form. -/
private theorem uniformSphere_poincare_mul (n : ℕ) :
    ∀ {f : E (Fin (n+2)) → ℝ}, ContDiff ℝ 1 f →
      ((n : ℝ)+1) * (∫ x : S[n+2], (f x.1 - ∫ z : S[n+2], f z.1 ∂uniformSphere (E (Fin (n+2)))) ^ 2
        ∂uniformSphere (E (Fin (n+2)))) ≤
      ∫ x : S[n+2], roundGradientSq f x.1 ∂uniformSphere (E (Fin (n+2))) := by
  induction n with
  | zero =>
    intro f hf
    simpa using uniformCircle_poincare hf
  | succ n ih =>
    intro f hf
    have h := vmf_axis_poincare_step n 0 (fun {g} hg => ih hg) hf
    have hcoeff : ((n.succ : ℕ) : ℝ)+1 = (n : ℝ)+2 := by push_cast; ring
    rw [hcoeff]
    simpa [vmf_zero] using h

/-- Sharp round-sphere Poincare inequality, in native variance notation. -/
theorem uniformSphere_poincare (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {f : E (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    Var[(fun x : S[n] => f x.1); uniformSphere (E (Fin n))] ≤
      (1 / ((n : ℝ)-1)) * ∫ x : S[n], roundGradientSq f x.1 ∂uniformSphere (E (Fin n)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have hc : Continuous (fun x : S[k+2] => f x.1) := hf.continuous.comp continuous_subtype_val
  rw [variance_eq_integral (μ := uniformSphere (E (Fin (k+2)))) hc.measurable.aemeasurable]
  have h := uniformSphere_poincare_mul k hf
  have hcoeff : (((k + 2 : ℕ) : ℝ) - 1) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcoeff, one_div_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < (k : ℝ)+1)).2
  rw [mul_comm]
  exact h

/-- Axis tilt in every ambient dimension at least three. -/
private theorem vmf_axis_poincare_mul (n : ℕ) (κ : ℝ) {f : E (Fin (n+3)) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    ((n : ℝ)+2) * (∫ x : S[n+3],
      (f x.1 - ∫ z : S[n+3], f z.1 ∂vmf (n+3) (κ • e0 (n+3))) ^ 2
        ∂vmf (n+3) (κ • e0 (n+3))) ≤
      ∫ x : S[n+3], roundGradientSq f x.1 ∂vmf (n+3) (κ • e0 (n+3)) :=
  vmf_axis_poincare_step n κ (fun {_g} hg => uniformSphere_poincare_mul n hg) hf

private theorem integral_vmf_orth {n : ℕ} [NeZero n]
    (R : E (Fin n) ≃ₗᵢ[ℝ] E (Fin n)) (b : E (Fin n))
    {G : S[n] → ℝ} (hG : Continuous G) :
    (∫ x, G x ∂vmf n (R b)) = ∫ x, G (sphereMap R x) ∂vmf n b := by
  let μ := uniformSphere (E (Fin n))
  let Z := ∫ x, Real.exp (projection n (R b) x) ∂μ
  let H : S[n] → ℝ := fun x => Real.exp (projection n (R b) x) / Z * G x
  have hZ : Z = ∫ x, Real.exp (projection n b x) ∂μ := by
    simp only [Z, μ, radial_partition, R.norm_map]
  have hH : Continuous H :=
    ((Real.continuous_exp.comp (continuous_projection n (R b))).div_const Z).mul hG
  change (∫ x, G x ∂μ.tilted (projection n (R b))) =
    ∫ x, G (sphereMap R x) ∂μ.tilted (projection n b)
  simp only [_root_.MeasureTheory.integral_tilted, smul_eq_mul]
  change (∫ x, H x ∂μ) = _
  calc
    _ = ∫ x, H x ∂μ.map (sphereMap R) := by rw [show μ.map (sphereMap R) = μ from map_uniformSphere R]
    _ = ∫ x, H (sphereMap R x) ∂μ :=
      integral_map (continuous_sphereMap R).measurable.aemeasurable hH.aestronglyMeasurable
    _ = _ := by
      simp only [H, hZ, projection, sphereMap, R.inner_map_map]

private theorem gradient_comp_linearIsometryEquiv {n : ℕ}
    (R : E (Fin n) ≃ₗᵢ[ℝ] E (Fin n)) {f : E (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : E (Fin n)) :
    gradient (f ∘ R) x = R.symm (gradient f (R x)) := by
  have hF := (hf.differentiable (by norm_num) (R x)).hasFDerivAt.comp x
    R.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have hg : HasGradientAt (f ∘ R) (R.symm (gradient f (R x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hF using 1
    ext v
    rw [ContinuousLinearMap.comp_apply, ← inner_gradient_left]
    change inner ℝ (R.symm (gradient f (R x))) v =
      inner ℝ (gradient f (R x)) (R v)
    rw [← R.inner_map_map (R.symm (gradient f (R x))) v, R.apply_symm_apply]
  exact hg.gradient

private theorem roundGradientSq_comp_isometry {n : ℕ}
    (R : E (Fin n) ≃ₗᵢ[ℝ] E (Fin n)) {f : E (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : E (Fin n)) :
    roundGradientSq (f ∘ R) x = roundGradientSq f (R x) := by
  unfold roundGradientSq
  rw [gradient_comp_linearIsometryEquiv R hf,
    ← R.inner_map_map (R.symm (gradient f (R x))) x, R.apply_symm_apply]
  rw [← R.norm_map (R.symm (gradient f (R x)) -
    inner ℝ (gradient f (R x)) (R x) • x), map_sub, map_smul, R.apply_symm_apply]

/-- Uniform sharp Poincare estimate for the actual round vMF measure in every
ambient dimension at least three,
for every vector tilt. The energy is the squared norm of the round
tangential gradient of the test function. -/
theorem vmf_poincare (n : ℕ) [NeZero n] (hn : 3 ≤ n) (b : E (Fin n))
    {f : E (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    Var[(fun x : S[n] => f x.1); vmf n b] ≤
      (1 / ((n : ℝ)-1)) * ∫ x : S[n], roundGradientSq f x.1 ∂vmf n b := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  let a := ‖b‖ • e0 (k+3)
  let R := (ℝ ∙ (a - b))ᗮ.reflection
  have hnorm : ‖a‖ = ‖b‖ := by simp [a, norm_smul, norm_e0]
  have hRb : R a = b := Submodule.reflection_sub hnorm
  let fR := f ∘ R
  have hfR : ContDiff ℝ 1 fR := hf.comp R.toContinuousLinearEquiv.contDiff
  have hmean :
      (∫ x : S[k+3], f x.1 ∂vmf (k+3) b) = ∫ x : S[k+3], fR x.1 ∂vmf (k+3) a := by
    have h := integral_vmf_orth R a (hf.continuous.comp continuous_subtype_val)
    rw [hRb] at h
    exact h
  have hV :
      (∫ x : S[k+3], (f x.1 - ∫ z : S[k+3], f z.1 ∂vmf (k+3) b)^2 ∂vmf (k+3) b) =
        ∫ x : S[k+3], (fR x.1 - ∫ z : S[k+3], fR z.1 ∂vmf (k+3) a)^2 ∂vmf (k+3) a := by
    have hc : Continuous (fun x : S[k+3] => (f x.1 - ∫ z : S[k+3], f z.1 ∂vmf (k+3) b)^2) :=
      ((hf.continuous.comp continuous_subtype_val).sub continuous_const).pow 2
    have h := integral_vmf_orth R a hc
    rw [hRb] at h
    rw [h, hmean]
    rfl
  have hE :
      (∫ x : S[k+3], roundGradientSq f x.1 ∂vmf (k+3) b) =
        ∫ x : S[k+3], roundGradientSq fR x.1 ∂vmf (k+3) a := by
    have hc : Continuous (fun x : S[k+3] => roundGradientSq f x.1) :=
      (continuous_roundGradientSq hf).comp continuous_subtype_val
    have h := integral_vmf_orth R a hc
    rw [hRb] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards [] with x
    exact (roundGradientSq_comp_isometry R hf x.1).symm
  have hc : Continuous (fun x : S[k+3] => f x.1) := hf.continuous.comp continuous_subtype_val
  rw [variance_eq_integral (μ := vmf (k+3) b) hc.measurable.aemeasurable, hV, hE]
  have h := vmf_axis_poincare_mul k ‖b‖ hfR
  change ((k : ℝ)+2) * (∫ x : S[k+3], (fR x.1 - ∫ z : S[k+3], fR z.1 ∂vmf (k+3) a)^2 ∂vmf (k+3) a) ≤
    ∫ x : S[k+3], roundGradientSq fR x.1 ∂vmf (k+3) a at h
  have hcoeff : (((k + 3 : ℕ) : ℝ) - 1) = (k : ℝ) + 2 := by push_cast; ring
  rw [hcoeff, one_div_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < (k : ℝ)+2)).2
  rw [mul_comm]
  exact h

/-- The zero tilt attains equality on a nonconstant coordinate function,
so the constant in the uniform inequality cannot be decreased. -/
theorem vmf_poincare_equality (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ f : E (Fin n) → ℝ, ContDiff ℝ 1 f ∧
      Var[(fun x : S[n] => f x.1); vmf n 0] = 1 / (n : ℝ) ∧
      (∫ x : S[n], roundGradientSq f x.1 ∂vmf n 0) = ((n : ℝ)-1) / n := by
  let A : E (Fin n) := e0 n
  let f : E (Fin n) → ℝ := fun x => inner ℝ A x
  have hf : ContDiff ℝ 1 f := (InnerProductSpace.toDual ℝ (E (Fin n)) A).contDiff
  have hgrad (x : E (Fin n)) : gradient f x = A := by
    have hg : HasGradientAt f A x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (E (Fin n)) A).hasFDerivAt
    exact hg.gradient
  have hv := mean_variance_zero n hn A
  have hvar : Var[(fun x : S[n] => f x.1); vmf n 0] = 1 / (n : ℝ) := by
    change Var[projection n A; vmf n 0] = 1 / (n : ℝ)
    rw [hv.2]
    simp [A,norm_e0]
  have hm : (∫ x : S[n], f x.1 ∂vmf n 0) = 0 := hv.1
  have hs := hvar
  have hc : Continuous (fun x : S[n] => f x.1) := hf.continuous.comp continuous_subtype_val
  rw [variance_eq_integral (μ := vmf n 0) hc.measurable.aemeasurable, hm] at hs
  simp only [sub_zero] at hs
  refine ⟨f,hf,hvar,?_⟩
  have he (x : S[n]) : roundGradientSq f x.1 = 1 - f x.1 ^ 2 := by
    rw [roundGradientSq_eq_quadratic f (sphere_norm n x), hgrad,
      show ‖A‖ = 1 from norm_e0 n, one_pow]
  simp_rw [he]
  have hi : Integrable (fun x : S[n] => f x.1 ^ 2) (vmf n 0) :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x : S[n], 1-f x.1^2 ∂vmf n 0) = _
  rw [integral_sub (integrable_const 1) hi, integral_const]
  simp only [measureReal_def,measure_univ, ENNReal.toReal_one, one_smul]
  change (1 : ℝ) - (∫ x : S[n], f x.1 ^ 2 ∂vmf n 0) = ((n : ℝ)-1) / n
  rw [hs]
  have hp : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Uniform optimality in every ambient dimension at least two. -/
theorem vmf_poincare_optimal (n : ℕ) [NeZero n] (hn : 2 ≤ n) (C : ℝ)
    (hC : ∀ {f : E (Fin n) → ℝ}, ContDiff ℝ 1 f →
      Var[(fun x : S[n] => f x.1); vmf n 0] ≤
        C * ∫ x : S[n], roundGradientSq f x.1 ∂vmf n 0) :
    1 / ((n : ℝ)-1) ≤ C := by
  obtain ⟨f,hf,hvar,henergy⟩ := vmf_poincare_equality n hn
  have h := hC hf
  rw [hvar,henergy,← mul_div_assoc] at h
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hgap : 0 < (n : ℝ)-1 := by linarith
  exact (div_le_iff₀ hgap).2 ((div_le_div_iff_of_pos_right hp).mp h)

/-- Sharpness of the round-sphere estimate is attained by a
unit coordinate function in every ambient dimension at least two. -/
theorem uniformSphere_poincare_equality (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ f : E (Fin n) → ℝ, ContDiff ℝ 1 f ∧
      Var[(fun x : S[n] => f x.1); uniformSphere (E (Fin n))] = 1 / (n : ℝ) ∧
      (∫ x : S[n], roundGradientSq f x.1 ∂uniformSphere (E (Fin n))) = ((n : ℝ)-1) / n := by
  simpa only [vmf_zero] using vmf_poincare_equality n hn

/-- The sharp round-sphere Poincare constant cannot be decreased. -/
theorem uniformSphere_poincare_optimal (n : ℕ) [NeZero n] (hn : 2 ≤ n) (C : ℝ)
    (hC : ∀ {f : E (Fin n) → ℝ}, ContDiff ℝ 1 f →
      Var[(fun x : S[n] => f x.1); uniformSphere (E (Fin n))] ≤
        C * ∫ x : S[n], roundGradientSq f x.1 ∂uniformSphere (E (Fin n))) :
    1 / ((n : ℝ)-1) ≤ C := by
  apply vmf_poincare_optimal n hn C
  intro f hf
  simpa only [vmf_zero] using hC hf

end
end TruthMines.Core.Probability.VonMisesFisher
