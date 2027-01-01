/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductModeSpace
public import TruthMines.Core.Probability.VonMisesFisher.SphereDisintegration
import TruthMines.Core.Probability.VonMisesFisher.CircleSphere

/-! # The true surface mean and power moments

The probability is the product of native normalized surface measures,
transported by linear isometries and the prescribed first radius.
The latitude formula follows from the existing sphere disintegration;
one integration by parts yields its exact moment recurrence.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1300000

open Set Filter Function InnerProductSpace MeasureTheory
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.Core.Geometry.SphericalRotationalAverage

local notation "E" => EuclideanSpace ℝ
local notation "U[" n "]" => Metric.sphere (0:E (Fin (n+2))) 1

def latitudePowerMoment (n p : ℕ) : ℝ :=
  (∫ t in 0..Real.pi, Real.sin t^n*Real.cos t^p)/wallisIntegral n

private theorem euclidAxisMoment (n p : ℕ) :
    (∫ x : U[n],⟪e0 (n+2),x.val⟫_ℝ^p ∂uniformSphere (E (Fin (n+2)))) =
      latitudePowerMoment n p := by
  have hc : Continuous (fun x : U[n]=>⟪e0 (n+2),x.val⟫_ℝ^p) :=
    (continuous_const.inner continuous_subtype_val).pow p
  rw [integral_uniformSphere_polar n hc]
  have he (θ : ℝ) (y : Metric.sphere (0:E (Fin (n+1))) 1) :
      ⟪e0 (n+2),(polarSphere (n+1) θ y).val⟫_ℝ=Real.cos θ := by
    rw [real_inner_comm,inner_e0]
    rfl
  simp only [he,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact integral_uniformLatitude n

private theorem euclidUnitMoment (n p : ℕ) (a : E (Fin (n+2))) (ha : ‖a‖=1) :
    (∫ x : U[n],⟪a,x.val⟫_ℝ^p ∂uniformSphere (E (Fin (n+2)))) =
      latitudePowerMoment n p := by
  let R := ((ℝ ∙ (a-e0 (n+2)))ᗮ).reflection
  have hR : R a=e0 (n+2) := Submodule.reflection_sub (ha.trans (norm_e0 _).symm)
  have he (x : U[n]) : ⟪a,x.val⟫_ℝ=⟪e0 (n+2),(sphereMap R x).val⟫_ℝ := by
    rw [coe_sphereMap,← hR,R.inner_map_map]
  simp_rw [he]
  let g : U[n]→ℝ := fun x=>⟪e0 (n+2),x.val⟫_ℝ^p
  have hg : Continuous g := (continuous_const.inner continuous_subtype_val).pow p
  have h := integral_map (μ:=uniformSphere (E (Fin (n+2)))) (f:=g)
    (continuous_sphereMap R).measurable.aemeasurable hg.aestronglyMeasurable
  rw [map_uniformSphere] at h
  exact h.symm.trans (euclidAxisMoment n p)

/-- The exact round-sphere moment identity, derived by integrating the
derivative of a boundary-vanishing trigonometric polynomial. -/
theorem latitudePowerMoment_recurrence (n p : ℕ) :
    (p:ℝ)*((p:ℝ)-1)*latitudePowerMoment n (p-2)=
      (p:ℝ)*((p:ℝ)+n)*latitudePowerMoment n p := by
  cases p with
  | zero => simp
  | succ p =>
    cases p with
    | zero =>
      have hD (t : ℝ) : HasDerivAt (fun t=>Real.sin t^(n+1))
          ((n+1:ℝ)*Real.sin t^n*Real.cos t) t := by
        convert (Real.hasDerivAt_sin t).pow (n+1) using 1
        simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t)
        (show IntervalIntegrable (fun t=>(n+1:ℝ)*Real.sin t^n*Real.cos t) volume 0 Real.pi from
          (by fun_prop : Continuous (fun t=>(n+1:ℝ)*Real.sin t^n*Real.cos t)).intervalIntegrable _ _)
      simp only [Real.sin_pi,Real.sin_zero,zero_pow (Nat.succ_ne_zero n),sub_self] at hI
      have hJ : (n+1:ℝ)*(∫ t in 0..Real.pi,Real.sin t^n*Real.cos t)=0 := by
        rw [← intervalIntegral.integral_const_mul]
        simpa only [mul_assoc] using hI
      have hz : (∫ t in 0..Real.pi,Real.sin t^n*Real.cos t)=0 :=
        (mul_eq_zero.mp hJ).resolve_left (by positivity)
      simp [latitudePowerMoment,hz]
    | succ p =>
      let F : ℝ→ℝ := fun t=>Real.sin t^(n+1)*Real.cos t^(p+1)
      have hD (t : ℝ) : HasDerivAt F
          ((n+p+2:ℝ)*(Real.sin t^n*Real.cos t^(p+2))-
            (p+1:ℝ)*(Real.sin t^n*Real.cos t^p)) t := by
        have h := ((Real.hasDerivAt_sin t).pow (n+1)).mul ((Real.hasDerivAt_cos t).pow (p+1))
        convert h using 1
        · simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
          have he := Real.sin_sq_add_cos_sq t
          linear_combination (p+1:ℝ)*Real.sin t^n*Real.cos t^p*he
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t)
        (show IntervalIntegrable (fun t=>(n+p+2:ℝ)*(Real.sin t^n*Real.cos t^(p+2))-
            (p+1:ℝ)*(Real.sin t^n*Real.cos t^p)) volume 0 Real.pi from
          (by fun_prop : Continuous (fun t=>(n+p+2:ℝ)*(Real.sin t^n*Real.cos t^(p+2))-
            (p+1:ℝ)*(Real.sin t^n*Real.cos t^p))).intervalIntegrable _ _)
      have hzero : F Real.pi-F 0=0 := by
        simp [F,Real.sin_pi,Real.sin_zero,zero_pow (Nat.succ_ne_zero n)]
      have hI₁ : IntervalIntegrable (fun t=>(n+p+2:ℝ)*(Real.sin t^n*Real.cos t^(p+2))) volume 0 Real.pi :=
        (by fun_prop : Continuous (fun t=>(n+p+2:ℝ)*(Real.sin t^n*Real.cos t^(p+2)))).intervalIntegrable _ _
      have hI₂ : IntervalIntegrable (fun t=>(p+1:ℝ)*(Real.sin t^n*Real.cos t^p)) volume 0 Real.pi :=
        (by fun_prop : Continuous (fun t=>(p+1:ℝ)*(Real.sin t^n*Real.cos t^p))).intervalIntegrable _ _
      rw [hzero,intervalIntegral.integral_sub hI₁ hI₂,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hI
      change (n+p+2:ℝ)*(∫ t in 0..Real.pi,Real.sin t^n*Real.cos t^(p+2))-
        (p+1:ℝ)*(∫ t in 0..Real.pi,Real.sin t^n*Real.cos t^p)=0 at hI
      simp only [Nat.cast_add,Nat.cast_one,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      rw [show p+1+1=p+2 by omega]
      unfold latitudePowerMoment
      have he : (p+1:ℝ)*(∫ t in 0..Real.pi,Real.sin t^n*Real.cos t^p)=
          (n+p+2:ℝ)*(∫ t in 0..Real.pi,Real.sin t^n*Real.cos t^(p+2)) := by linarith
      calc
        _ = (p+2:ℝ)*((p+1:ℝ)*(∫ t in 0..Real.pi,Real.sin t^n*Real.cos t^p)/wallisIntegral n) := by ring
        _ = _ := by rw [he]; ring

/-- A chosen genuine isometry between the two equivalent Euclidean
ambient coordinate models. -/
def zonalEuclidIso (n : ℕ) :
    E (Fin (n+2)) ≃ₗᵢ[ℝ] ZonalSpace (ZonalRadialSpace n) :=
  ((zonalBasis n).reindex (Fintype.equivFinOfCardEq (by simp; omega))).repr.symm

variable {i j : ℕ} {k : ℝ}
local notation "P" => AngularAmbient i j
local notation "S" => sphereProduct (i:=i) (j:=j) k

/-- Actual product of the normalized sphere probabilities, with the
first sphere rescaled by the stated radius. -/
def sphereProductPoint (hk : 0<k) (x : U[i]×U[j]) : S := by
  let z : P := WithLp.toLp 2 (k⁻¹ • zonalEuclidIso i x.1.val,zonalEuclidIso j x.2.val)
  have hx : ‖x.1.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.1.property
  have hy : ‖x.2.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.2.property
  refine ⟨z,?_⟩
  constructor
  · simp only [radialQX,z,WithLp.toLp_fst,norm_smul,LinearIsometryEquiv.norm_map,hx,mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    field_simp [hk.ne']
  · simp [radialQY,z,hy]

theorem sphereProductPoint_continuous (hk : 0<k) :
    Continuous (sphereProductPoint (i:=i) (j:=j) hk) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : U[i]×U[j]=>WithLp.toLp 2
    (k⁻¹ • zonalEuclidIso i x.1.val,zonalEuclidIso j x.2.val))
  fun_prop

def sphereProductProbability (hk : 0<k) : Measure S :=
  ((uniformSphere (E (Fin (i+2)))).prod (uniformSphere (E (Fin (j+2))))).map (sphereProductPoint hk)

theorem sphereProductProbability_isProbability (hk : 0<k) :
    IsProbabilityMeasure (sphereProductProbability (i:=i) (j:=j) hk) :=
  (Measure.isProbabilityMeasure_map_iff (sphereProductPoint_continuous hk).measurable.aemeasurable).2 inferInstance

def sphereMean (hk : 0<k) : C(S,ℝ)→ₗ[ℝ] ℝ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp (sphereProduct_compact hk)
  let μ := sphereProductProbability (i:=i) (j:=j) hk
  let : IsProbabilityMeasure μ := sphereProductProbability_isProbability hk
  exact {
    toFun := fun f=>∫ z,f z ∂μ
    map_add' := fun f g=>integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := fun r f=>integral_smul r _ }

theorem sphereMean_apply (hk : 0<k) (f : C(S,ℝ)) :
    sphereMean hk f=∫ z,f z ∂sphereProductProbability hk := rfl

theorem sphereMean_one (hk : 0<k) : sphereMean (i:=i) (j:=j) hk (1:C(S,ℝ))=1 := by
  let : IsProbabilityMeasure (sphereProductProbability (i:=i) (j:=j) hk) :=
    sphereProductProbability_isProbability hk
  simp [sphereMean_apply]

theorem sphereMean_powerMode (hk : 0<k)
    (a : ZonalSpace (ZonalRadialSpace i)) (b : ZonalSpace (ZonalRadialSpace j))
    (ha : ‖a‖=1) (hb : ‖b‖=1) (p q : ℕ) :
    sphereMean hk (spherePowerMode a b p q)=latitudePowerMoment i p*latitudePowerMoment j q := by
  let μ := uniformSphere (E (Fin (i+2)))
  let ν := uniformSphere (E (Fin (j+2)))
  rw [sphereMean_apply,sphereProductProbability,integral_map (sphereProductPoint_continuous hk).measurable.aemeasurable
    (spherePowerMode a b p q).continuous.aestronglyMeasurable]
  change (∫ x : U[i]×U[j],
    (k*⟪a,k⁻¹ • zonalEuclidIso i x.1.val⟫_ℝ)^p*⟪b,zonalEuclidIso j x.2.val⟫_ℝ^q ∂μ.prod ν)=_
  have hx (x : U[i]) : k*⟪a,k⁻¹ • zonalEuclidIso i x.val⟫_ℝ=
      ⟪(zonalEuclidIso i).symm a,x.val⟫_ℝ := by
    rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
    have h := (zonalEuclidIso i).inner_map_map ((zonalEuclidIso i).symm a) x.val
    rwa [(zonalEuclidIso i).apply_symm_apply] at h
  have hy (y : U[j]) : ⟪b,zonalEuclidIso j y.val⟫_ℝ=
      ⟪(zonalEuclidIso j).symm b,y.val⟫_ℝ := by
    have h := (zonalEuclidIso j).inner_map_map ((zonalEuclidIso j).symm b) y.val
    rwa [(zonalEuclidIso j).apply_symm_apply] at h
  simp_rw [hx,hy]
  rw [integral_prod_mul (μ:=μ) (ν:=ν)
    (fun x : U[i]=>⟪(zonalEuclidIso i).symm a,x.val⟫_ℝ^p)
    (fun y : U[j]=>⟪(zonalEuclidIso j).symm b,y.val⟫_ℝ^q)]
  rw [euclidUnitMoment i p _ (by rw [LinearIsometryEquiv.norm_map,ha]),
    euclidUnitMoment j q _ (by rw [LinearIsometryEquiv.norm_map,hb])]

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
