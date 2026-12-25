module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.LorentzGeometry
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.LinearOrbit
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The genuine Euclidean and Lorentz time-space flows

The same spatial unit vector determines the skew Euclidean rotation
generator and the symmetric Minkowski boost generator. The parameter
derivatives are computed on the original four-coordinate spaces.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Submodule Module
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

local notation "S3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => Euclidean4

private abbrev e : E4 := timeVector 1
private abbrev v (u : S3) : E4 := spacetimePoint 0 u

private theorem inner_e (x : E4) : inner ℝ e x=x 0 := by
  simp [timeVector,EuclideanSpace.inner_single_left]

private theorem inner_v (u : S3) (x : E4) : inner ℝ (v u) x=inner ℝ u (spatialPart x) := by
  rw [spatial_inner_split]
  simp

private theorem space_e : spatialPart e=0 := by
  ext j
  simp [spatialPart,timeVector,EuclideanSpace.single]

private theorem inner_ee : inner ℝ e e=1 := by rw [inner_e]; simp
private theorem inner_ev (u : S3) : inner ℝ e (v u)=0 := by simp [inner_e]
private theorem inner_ve (u : S3) : inner ℝ (v u) e=0 := by simp [inner_v,space_e]
private theorem inner_vv (u : S3) (hu : inner ℝ u u=1) : inner ℝ (v u) (v u)=1 := by
  rw [inner_v,spatialPart_point]
  exact hu

/-- The off-diagonal spatial-to-time linear map in the selected plane. -/
def timeFromSpace (u : S3) : E4→L[ℝ]E4 := (innerSL ℝ (v u)).smulRight e

/-- The off-diagonal time-to-spatial linear map in the selected plane. -/
def spaceFromTime (u : S3) : E4→L[ℝ]E4 := (innerSL ℝ e).smulRight (v u)

theorem timeFromSpace_apply (u : S3) (x : E4) :
    timeFromSpace u x=(inner ℝ u (spatialPart x))•timeVector 1 := by
  change (inner ℝ (v u) x)•e=_
  rw [inner_v]

theorem spaceFromTime_apply (u : S3) (x : E4) :
    spaceFromTime u x=(x 0)•spacetimePoint 0 u := by
  change (inner ℝ e x)•v u=_
  rw [inner_e]

private def planeProjection (u : S3) : E4→L[ℝ]E4 :=
  (innerSL ℝ e).smulRight e + (innerSL ℝ (v u)).smulRight (v u)

/-- Euclidean and Minkowski Lie generators of the same plane. -/
@[expose] def rotationGenerator (u : S3) : E4→L[ℝ]E4 := spaceFromTime u-timeFromSpace u
@[expose] def boostGenerator (u : S3) : E4→L[ℝ]E4 := spaceFromTime u+timeFromSpace u

private theorem P_apply (u : S3) (x : E4) :
    planeProjection u x=(inner ℝ e x)•e+(inner ℝ (v u) x)•v u := rfl
private theorem M_apply (u : S3) (x : E4) :
    boostGenerator u x=(inner ℝ e x)•v u+(inner ℝ (v u) x)•e := rfl

private theorem J_P (u : S3) (hu : inner ℝ u u=1) (x : E4) :
    rotationGenerator u (planeProjection u x)=rotationGenerator u x := by
  simp only [rotationGenerator,spaceFromTime,timeFromSpace,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,P_apply,inner_add_right,real_inner_smul_right,inner_ee,inner_ev,
    inner_ve,inner_vv u hu,mul_zero,mul_one,add_zero,zero_add]

private theorem J_J (u : S3) (hu : inner ℝ u u=1) (x : E4) :
    rotationGenerator u (rotationGenerator u x)=-planeProjection u x := by
  simp only [rotationGenerator,spaceFromTime,timeFromSpace,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,P_apply,inner_sub_right,real_inner_smul_right,inner_ee,inner_ev,
    inner_ve,inner_vv u hu,mul_zero,mul_one,sub_zero,zero_sub,neg_smul]
  abel

private theorem M_P (u : S3) (hu : inner ℝ u u=1) (x : E4) :
    boostGenerator u (planeProjection u x)=boostGenerator u x := by
  simp only [M_apply,P_apply,inner_add_right,real_inner_smul_right,inner_ee,inner_ev,
    inner_ve,inner_vv u hu,mul_zero,mul_one,add_zero,zero_add]

private theorem M_M (u : S3) (hu : inner ℝ u u=1) (x : E4) :
    boostGenerator u (boostGenerator u x)=planeProjection u x := by
  simp only [M_apply,P_apply,inner_add_right,real_inner_smul_right,inner_ee,inner_ev,
    inner_ve,inner_vv u hu,mul_zero,mul_one,add_zero,zero_add]
  abel

private theorem P_M (u : S3) (hu : inner ℝ u u=1) (x : E4) :
    planeProjection u (boostGenerator u x)=boostGenerator u x := by
  simp only [M_apply,P_apply,inner_add_right,real_inner_smul_right,inner_ee,inner_ev,
    inner_ve,inner_vv u hu,mul_zero,mul_one,add_zero,zero_add]
  abel

private def normal (u : S3) (t : ℝ) : E4 :=
  Real.cos (t/2)•e+Real.sin (t/2)•v u

private theorem normal_norm_sq (u : S3) (hu : inner ℝ u u=1) (t : ℝ) :
    ‖normal u t‖^2=1 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [normal,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    inner_ee,inner_ev,inner_ve,inner_vv u hu,mul_zero,mul_one,add_zero,zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]

private def hyperReflection (a : E4) : E4≃ₗᵢ[ℝ]E4 := ((ℝ∙a)ᗮ).reflection

private theorem hyperReflection_apply (a x : E4) :
    hyperReflection a x=x-(2*(inner ℝ a x/‖a‖^2))•a := by
  unfold hyperReflection
  rw [reflection_orthogonal_apply,reflection_singleton_apply,neg_sub,mul_smul,two_smul ℕ,two_smul ℝ]
  rfl

private theorem hyper_det (a : E4) (ha : a≠0) :
    LinearMap.det (hyperReflection a).toLinearMap = -1 := by
  unfold hyperReflection
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton ha,pow_one]

/-- A genuine proper Euclidean rotation, with the usual angular parameter. -/
def euclideanPlaneRotation (u : S3) (t : ℝ) : E4≃ₗᵢ[ℝ]E4 :=
  (hyperReflection e).trans (hyperReflection (normal u t))

theorem euclideanPlaneRotation_det (u : S3) (hu : inner ℝ u u=1) (t : ℝ) :
    LinearMap.det (euclideanPlaneRotation u t).toLinearEquiv.toLinearMap=1 := by
  have he : e≠0 := fun h=>by
    have he' := inner_ee
    rw [h,inner_zero_left] at he'
    norm_num at he'
  have hn : normal u t≠0 := fun h=>by
    have hh := normal_norm_sq u hu t
    simp [h] at hh
  change LinearMap.det ((hyperReflection (normal u t)).toLinearMap.comp
    (hyperReflection e).toLinearMap)=1
  rw [LinearMap.det_comp,hyper_det _ hn,hyper_det _ he]
  norm_num

private theorem rotation_formula (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (x : E4) :
    euclideanPlaneRotation u t x=x+(Real.cos t-1)•planeProjection u x+
      Real.sin t•rotationGenerator u x := by
  have he : ‖e‖^2=1 := by rw [←real_inner_self_eq_norm_sq,inner_ee]
  change hyperReflection (normal u t) (hyperReflection e x)=_
  rw [hyperReflection_apply,normal_norm_sq u hu,hyperReflection_apply,he,div_one,div_one]
  simp only [normal,inner_add_left,real_inner_smul_left,inner_sub_right,real_inner_smul_right,
    inner_ee,inner_ve,mul_one,mul_zero,P_apply,rotationGenerator,spaceFromTime,timeFromSpace,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_add,smul_sub,smul_smul]
  have hcos : Real.cos t=2*Real.cos (t/2)^2-1 := by
    rw [show t=2*(t/2) by ring,Real.cos_two_mul]
    congr 1; ring_nf
  have hsin : Real.sin t=2*Real.sin (t/2)*Real.cos (t/2) := by
    conv_lhs => rw [show t=2*(t/2) by ring,Real.sin_two_mul]
  rw [hcos,hsin]
  ext j
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination (-2*inner ℝ (v u) x*(v u).ofLp j)*(Real.sin_sq_add_cos_sq (t/2))

/-- Coordinate form of the proper Euclidean plane rotation. -/
theorem euclideanPlaneRotation_components (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (x : E4) :
    euclideanPlaneRotation u t x=
      spacetimePoint (x 0*Real.cos t-inner ℝ u (spatialPart x)*Real.sin t)
        (spatialPart x+(x 0*Real.sin t+(Real.cos t-1)*inner ℝ u (spatialPart x))•u) := by
  rw [rotation_formula u hu,P_apply,inner_e,inner_v,rotationGenerator,
    ContinuousLinearMap.sub_apply,spaceFromTime_apply,timeFromSpace_apply]
  ext μ
  refine Fin.cases ?_ (fun j=>?_) μ
  · simp [smul_add,smul_sub,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      e,v,timeVector,spacetimePoint,EuclideanSpace.single]
    ring
  · simp [smul_add,smul_sub,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      e,v,timeVector,spacetimePoint,EuclideanSpace.single,spatialPart]
    ring

theorem euclideanPlaneRotation_zero (u : S3) (hu : inner ℝ u u=1) (x : E4) :
    euclideanPlaneRotation u 0 x=x := by rw [rotation_formula u hu]; simp

theorem euclideanPlaneRotation_hasDerivAt (u : S3) (hu : inner ℝ u u=1) (x : E4) (t : ℝ) :
    HasDerivAt (fun s=>euclideanPlaneRotation u s x)
      (rotationGenerator u (euclideanPlaneRotation u t x)) t := by
  have h := (((Real.hasDerivAt_cos t).sub_const 1).smul_const (planeProjection u x)).const_add x
  have h := h.add ((Real.hasDerivAt_sin t).smul_const (rotationGenerator u x))
  have h' : HasDerivAt (fun s=>euclideanPlaneRotation u s x)
      ((-Real.sin t)•planeProjection u x+Real.cos t•rotationGenerator u x) t :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s=>rotation_formula u hu s x))
  convert h' using 1
  rw [rotation_formula u hu,map_add,map_add,map_smul,map_smul,J_P u hu,J_J u hu,smul_neg,neg_smul]
  module

/-- The genuine rapidity-parameterized proper orthochronous boost. -/
def rapidBoost (u : S3) (hu : inner ℝ u u=1) (t : ℝ) : E4≃L[ℝ]E4 :=
  (Lorentz.boost u hu (Real.exp t) (Real.exp_pos t)).linear

private theorem boost_formula (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (x : E4) :
    rapidBoost u hu t x=x+(Real.cosh t-1)•planeProjection u x+
      Real.sinh t•boostGenerator u x := by
  unfold rapidBoost
  rw [Lorentz.boost_formula,←Real.exp_neg,←Real.cosh_eq,←Real.sinh_eq]
  rw [P_apply,M_apply,inner_v,inner_e]
  ext j
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [spacetimePoint,timeVector,EuclideanSpace.single]
    ring
  · change x i.succ+((Real.sinh t)*x 0+((Real.cosh t)-1)*inner ℝ u (spatialPart x))*u i=_
    simp [spacetimePoint,timeVector,EuclideanSpace.single]
    ring

theorem rapidBoost_zero (u : S3) (hu : inner ℝ u u=1) (x : E4) :
    rapidBoost u hu 0 x=x := by rw [boost_formula]; simp

theorem rapidBoost_inverse (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (x : E4) :
    rapidBoost u hu (-t) (rapidBoost u hu t x)=x := by
  simpa only [rapidBoost,Real.exp_neg] using Lorentz.boost_comp_inverse u hu (Real.exp t) (Real.exp_pos t) x

theorem rapidBoost_hasDerivAt (u : S3) (hu : inner ℝ u u=1) (x : E4) (t : ℝ) :
    HasDerivAt (fun s=>rapidBoost u hu s x)
      (boostGenerator u (rapidBoost u hu t x)) t := by
  have h := (((Real.hasDerivAt_cosh t).sub_const 1).smul_const (planeProjection u x)).const_add x
  have h := h.add ((Real.hasDerivAt_sinh t).smul_const (boostGenerator u x))
  have h' : HasDerivAt (fun s=>rapidBoost u hu s x)
      (Real.sinh t•planeProjection u x+Real.cosh t•boostGenerator u x) t :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s=>boost_formula u hu s x))
  convert h' using 1
  rw [boost_formula u hu,map_add,map_add,map_smul,map_smul,M_P u hu,M_M u hu]
  module

theorem rapidBoost_commute (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (x : E4) :
    rapidBoost u hu t (boostGenerator u x)=boostGenerator u (rapidBoost u hu t x) := by
  rw [boost_formula u hu t (boostGenerator u x),boost_formula u hu t x,
    map_add,map_add,map_smul,map_smul,M_P u hu,P_M u hu]

/-- The diagonal real linear map on all spacetime slots. -/
@[expose] def slotLinear (n : ℕ) (A : E4→L[ℝ]E4) : (Fin n→E4)→L[ℝ](Fin n→E4) :=
  ContinuousLinearMap.pi fun i=>A.comp (ContinuousLinearMap.proj i)

@[simp] theorem slotLinear_apply (n : ℕ) (A : E4→L[ℝ]E4) (x : Fin n→E4) (i : Fin n) :
    slotLinear n A x i=A (x i) := rfl

theorem slotLinear_add (n : ℕ) (A B : E4→L[ℝ]E4) :
    slotLinear n (A+B)=slotLinear n A+slotLinear n B := by ext x i; rfl

/-- Diagonal Euclidean rotation and boost paths in the genuine tuple space. -/
def rotationOrbit (n : ℕ) (u : S3) (t : ℝ) :
    (Fin n→E4)≃L[ℝ](Fin n→E4) :=
  ContinuousLinearEquiv.piCongrRight fun _=> (euclideanPlaneRotation u t).toContinuousLinearEquiv

def boostOrbit (n : ℕ) (u : S3) (hu : inner ℝ u u=1) (t : ℝ) :
    (Fin n→E4)≃L[ℝ](Fin n→E4) :=
  ContinuousLinearEquiv.piCongrRight fun _=> rapidBoost u hu t

theorem rotationOrbit_apply (n : ℕ) (u : S3) (t : ℝ) (x : Fin n→E4) (i : Fin n) :
    rotationOrbit n u t x i=euclideanPlaneRotation u t (x i) := by
  unfold rotationOrbit
  rfl

theorem rotationOrbit_continuous (n : ℕ) (u : S3) (hu : inner ℝ u u=1) :
    Continuous (fun t=>(rotationOrbit n u t).toContinuousLinearMap) := by
  have h : (fun t=>(rotationOrbit n u t).toContinuousLinearMap)=
      (fun t=>ContinuousLinearMap.id ℝ _+(Real.cos t-1)•slotLinear n (planeProjection u)+
        Real.sin t•slotLinear n (rotationGenerator u)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    funext i
    change euclideanPlaneRotation u t (x i)=_
    rw [rotation_formula u hu]
    rfl
  rw [h]
  exact (continuous_const.add ((Real.continuous_cos.sub continuous_const).smul continuous_const)).add
    (Real.continuous_sin.smul continuous_const)

theorem boostOrbit_apply (n : ℕ) (u : S3) (hu : inner ℝ u u=1) (t : ℝ)
    (x : Fin n→E4) (i : Fin n) :
    boostOrbit n u hu t x i=(Lorentz.boost u hu (Real.exp t) (Real.exp_pos t)).linear (x i) := by
  unfold boostOrbit rapidBoost
  rfl

theorem boostOrbit_continuous (n : ℕ) (u : S3) (hu : inner ℝ u u=1) :
    Continuous (fun t=>(boostOrbit n u hu t).toContinuousLinearMap) := by
  have h : (fun t=>(boostOrbit n u hu t).toContinuousLinearMap)=
      (fun t=>ContinuousLinearMap.id ℝ _+(Real.cosh t-1)•slotLinear n (planeProjection u)+
        Real.sinh t•slotLinear n (boostGenerator u)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    funext i
    change rapidBoost u hu t (x i)=_
    rw [boost_formula u hu]
    rfl
  rw [h]
  exact (continuous_const.add ((Real.continuous_cosh.sub continuous_const).smul continuous_const)).add
    (Real.continuous_sinh.smul continuous_const)

theorem rotationOrbit_zero (n : ℕ) (u : S3) (hu : inner ℝ u u=1) (x : Fin n→E4) :
    rotationOrbit n u 0 x=x := funext fun i=>euclideanPlaneRotation_zero u hu (x i)

theorem boostOrbit_zero (n : ℕ) (u : S3) (hu : inner ℝ u u=1) (x : Fin n→E4) :
    boostOrbit n u hu 0 x=x := funext fun i=>rapidBoost_zero u hu (x i)

theorem rotationOrbit_deriv (n : ℕ) (u : S3) (hu : inner ℝ u u=1)
    (t : ℝ) (x : Fin n→E4) :
    HasDerivAt (fun s=>rotationOrbit n u s x) (slotLinear n (rotationGenerator u) (rotationOrbit n u t x)) t :=
  hasDerivAt_pi.2 fun i=>euclideanPlaneRotation_hasDerivAt u hu (x i) t

theorem boostOrbit_deriv (n : ℕ) (u : S3) (hu : inner ℝ u u=1)
    (t : ℝ) (x : Fin n→E4) :
    HasDerivAt (fun s=>boostOrbit n u hu s x) (slotLinear n (boostGenerator u) (boostOrbit n u hu t x)) t :=
  hasDerivAt_pi.2 fun i=>rapidBoost_hasDerivAt u hu (x i) t

theorem boostOrbit_commute (n : ℕ) (u : S3) (hu : inner ℝ u u=1)
    (t : ℝ) (x : Fin n→E4) :
    boostOrbit n u hu t (slotLinear n (boostGenerator u) x)=
      slotLinear n (boostGenerator u) (boostOrbit n u hu t x) :=
  funext fun i=>rapidBoost_commute u hu t (x i)

theorem boostOrbit_inverse (n : ℕ) (u : S3) (hu : inner ℝ u u=1) (t : ℝ) (x : Fin n→E4) :
    boostOrbit n u hu (-t) (boostOrbit n u hu t x)=x :=
  funext fun i=>rapidBoost_inverse u hu t (x i)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
