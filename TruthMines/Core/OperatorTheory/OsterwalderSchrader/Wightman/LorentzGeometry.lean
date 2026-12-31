module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Minkowski
public import TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

/-!
# Proper Lorentz boosts on the actual four spacetime coordinates

The null-coordinate decomposition uses the existing scalar Wightman
Minkowski square and forward cone. In particular every proper
orthochronous transformation decomposes into a boost and a spatial
rotation, and symmetric boosts separate the exterior of the cone.
-/

public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

local notation "S3" => EuclideanSpace ℝ (Fin 3)

/-- Spatial component of a genuine four-coordinate point, shared with the continuous
Lorentzian chart geometry. -/
@[expose] def spatialPart (x : Euclidean4) : S3 :=
  TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4 x

/-- Insert a time coordinate in the actual Euclidean coordinate space. -/
@[expose] def spacetimePoint (t : ℝ) (z : S3) : Euclidean4 :=
  TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.joinTimeSpatial4 t z

@[simp] theorem spacetimePoint_time (t : ℝ) (z : S3) : spacetimePoint t z 0=t :=
  TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.joinTimeSpatial4_zero t z

@[simp] theorem spatialPart_point (t : ℝ) (z : S3) : spatialPart (spacetimePoint t z)=z :=
  TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4_joinTimeSpatial4 t z

@[simp] theorem spacetimePoint_decompose (x : Euclidean4) :
    spacetimePoint (x 0) (spatialPart x)=x :=
  TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.joinTimeSpatial4_spatialProj4 x

@[simp] theorem spatialPart_add (x y : Euclidean4) : spatialPart (x+y)=spatialPart x+spatialPart y :=
  TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4_add x y

@[simp] theorem spatialPart_smul (r : ℝ) (x : Euclidean4) : spatialPart (r • x)=r • spatialPart x :=
  TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4_smul r x

theorem minkowskiSq_time_space (x : Euclidean4) :
    minkowskiSq x=x 0^2-‖spatialPart x‖^2 := by
  have h := Finset.sum_erase_add (s:=Finset.univ) (a:=(0:Fin 4))
    (f:=fun i : Fin 4 => x i^2) (Finset.mem_univ _)
  rw [Fin.sum_univ_succ] at h
  unfold minkowskiSq
  rw [EuclideanSpace.norm_sq_eq]
  simp only [spatialPart,
    TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4_apply,Real.norm_eq_abs,sq_abs]
  linarith

private abbrev spatialFunctional (u : S3) : S3→ₗ[ℝ]ℝ := (innerSL ℝ u).toLinearMap

private theorem spatialFunctional_apply (u z : S3) : spatialFunctional u z=inner ℝ u z := rfl

private abbrev Transverse (u : S3) := LinearMap.ker (spatialFunctional u)

private def transversePart (u : S3) (hu : inner ℝ u u=1) (z : S3) : Transverse u :=
  ⟨z-spatialFunctional u z • u, by
    change inner ℝ u (z-inner ℝ u z • u)=0
    rw [inner_sub_right,real_inner_smul_right,hu,mul_one,sub_self]⟩

private theorem transverse_gram (u : S3) (hu : inner ℝ u u=1) (z w : S3) :
    inner ℝ ((transversePart u hu z : Transverse u):S3)
      ((transversePart u hu w : Transverse u):S3)=
      inner ℝ z w - spatialFunctional u z * spatialFunctional u w := by
  change inner ℝ (z-spatialFunctional u z • u) (w-spatialFunctional u w • u)=_
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    spatialFunctional_apply,hu]
  rw [real_inner_comm z u]
  ring

private def nullCoordinates (u : S3) (hu : inner ℝ u u=1) :
    Euclidean4 ≃ₗ[ℝ] (ℝ × ℝ) × Transverse u where
  toFun x := (((x 0+spatialFunctional u (spatialPart x))/2,
    (x 0-spatialFunctional u (spatialPart x))/2),transversePart u hu (spatialPart x))
  invFun p := spacetimePoint (p.1.1+p.1.2) ((p.2:S3)+(p.1.1-p.1.2) • u)
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change (x 0+spatialFunctional u (spatialPart x))/2+
        (x 0-spatialFunctional u (spatialPart x))/2=x 0
      ring
    · change x j.succ-spatialFunctional u (spatialPart x)*u j+
        ((x 0+spatialFunctional u (spatialPart x))/2-
          (x 0-spatialFunctional u (spatialPart x))/2)*u j=x j.succ
      ring
  right_inv p := by
    let z : S3 := (p.2:S3)+(p.1.1-p.1.2) • u
    have hp : spatialFunctional u (p.2:S3)=0 := LinearMap.mem_ker.mp p.2.property
    have hz : spatialFunctional u z=p.1.1-p.1.2 := by
      simp only [z,map_add,map_smul,hp,spatialFunctional_apply,hu,smul_eq_mul,mul_one,zero_add]
    apply Prod.ext
    · change (((p.1.1+p.1.2)+spatialFunctional u z)/2,
        ((p.1.1+p.1.2)-spatialFunctional u z)/2)=p.1
      rw [hz]
      exact Prod.ext (by ring) (by ring)
    · apply Subtype.ext
      change z-spatialFunctional u z • u=(p.2:S3)
      rw [hz]
      dsimp [z]
      abel
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext
      · change ((x 0+y 0)+spatialFunctional u (spatialPart (x+y)))/2=
          (x 0+spatialFunctional u (spatialPart x))/2+(y 0+spatialFunctional u (spatialPart y))/2
        rw [spatialPart_add,map_add]
        ring
      · change ((x 0+y 0)-spatialFunctional u (spatialPart (x+y)))/2=
          (x 0-spatialFunctional u (spatialPart x))/2+(y 0-spatialFunctional u (spatialPart y))/2
        rw [spatialPart_add,map_add]
        ring
    · apply Subtype.ext
      change spatialPart (x+y)-spatialFunctional u (spatialPart (x+y)) • u=
        (spatialPart x-spatialFunctional u (spatialPart x) • u)+
          (spatialPart y-spatialFunctional u (spatialPart y) • u)
      rw [spatialPart_add,map_add,add_smul]
      abel
  map_smul' r x := by
    apply Prod.ext
    · apply Prod.ext
      · change (r*x 0+spatialFunctional u (spatialPart (r • x)))/2=
          r*((x 0+spatialFunctional u (spatialPart x))/2)
        rw [spatialPart_smul,map_smul,smul_eq_mul]
        ring
      · change (r*x 0-spatialFunctional u (spatialPart (r • x)))/2=
          r*((x 0-spatialFunctional u (spatialPart x))/2)
        rw [spatialPart_smul,map_smul,smul_eq_mul]
        ring
    · apply Subtype.ext
      change spatialPart (r • x)-spatialFunctional u (spatialPart (r • x)) • u=
        r • (spatialPart x-spatialFunctional u (spatialPart x) • u)
      rw [spatialPart_smul,map_smul,smul_sub,smul_smul,smul_eq_mul]

private theorem null_time (u : S3) (hu : inner ℝ u u=1) (x : Euclidean4) :
    x 0=(nullCoordinates u hu x).1.1+(nullCoordinates u hu x).1.2 := by
  change x 0=(x 0+spatialFunctional u (spatialPart x))/2+
    (x 0-spatialFunctional u (spatialPart x))/2
  ring

private theorem null_minkowski (u : S3) (hu : inner ℝ u u=1) (x : Euclidean4) :
    minkowskiSq x=4*(nullCoordinates u hu x).1.1*(nullCoordinates u hu x).1.2-
      ‖((nullCoordinates u hu x).2:S3)‖^2 := by
  rw [minkowskiSq_time_space]
  change x 0^2-‖spatialPart x‖^2=
    4*((x 0+spatialFunctional u (spatialPart x))/2)*((x 0-spatialFunctional u (spatialPart x))/2)-
      ‖((transversePart u hu (spatialPart x)):S3)‖^2
  have hG := transverse_gram u hu (spatialPart x) (spatialPart x)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hG
  rw [hG]
  ring

theorem spatial_inner_split (x y : Euclidean4) :
    inner ℝ x y=x 0*y 0+inner ℝ (spatialPart x) (spatialPart y) := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial,spatialPart,
    TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4.spatialProj4_apply]
  ring

private theorem null_euclidean (u : S3) (hu : inner ℝ u u=1) (x y : Euclidean4) :
    inner ℝ x y=2*(nullCoordinates u hu x).1.1*(nullCoordinates u hu y).1.1+
      2*(nullCoordinates u hu x).1.2*(nullCoordinates u hu y).1.2+
      inner ℝ ((nullCoordinates u hu x).2:S3) ((nullCoordinates u hu y).2:S3) := by
  rw [spatial_inner_split]
  change x 0*y 0+inner ℝ (spatialPart x) (spatialPart y)=
    2*((x 0+spatialFunctional u (spatialPart x))/2)*((y 0+spatialFunctional u (spatialPart y))/2)+
    2*((x 0-spatialFunctional u (spatialPart x))/2)*((y 0-spatialFunctional u (spatialPart y))/2)+
      inner ℝ ((transversePart u hu (spatialPart x)):S3) ((transversePart u hu (spatialPart y)):S3)
  rw [transverse_gram]
  ring

private def nullDilation (u : S3) (r : ℝ) (hr : r≠0) :
    ((ℝ × ℝ) × Transverse u) ≃ₗ[ℝ] ((ℝ × ℝ) × Transverse u) :=
  ((LinearEquiv.smulOfNeZero ℝ ℝ r hr).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ r⁻¹ (inv_ne_zero hr))).prodCongr
      (LinearEquiv.refl ℝ (Transverse u))

private theorem nullDilation_det (u : S3) (r : ℝ) (hr : r≠0) :
    (nullDilation u r hr).toLinearMap.det=1 := by
  change (LinearMap.prodMap
    (LinearMap.prodMap (LinearEquiv.smulOfNeZero ℝ ℝ r hr).toLinearMap
      (LinearEquiv.smulOfNeZero ℝ ℝ r⁻¹ (inv_ne_zero hr)).toLinearMap)
      (LinearMap.id : Transverse u →ₗ[ℝ] Transverse u)).det=1
  rw [LinearMap.det_prodMap,LinearMap.det_prodMap]
  change (LinearMap.mulLeft ℝ r).det*(LinearMap.mulLeft ℝ r⁻¹).det*
    (LinearMap.id : Transverse u→ₗ[ℝ]Transverse u).det=1
  rw [LinearMap.det_mulLeft,LinearMap.det_mulLeft,LinearMap.det_id,mul_inv_cancel₀ hr,mul_one]

private def boostLinear (u : S3) (hu : inner ℝ u u=1) (r : ℝ) (hr : r≠0) :
    Euclidean4 ≃ₗ[ℝ] Euclidean4 :=
  ((nullCoordinates u hu).trans (nullDilation u r hr)).trans (nullCoordinates u hu).symm

private theorem null_boost (u : S3) (hu : inner ℝ u u=1) (r : ℝ) (hr : r≠0) (x : Euclidean4) :
    nullCoordinates u hu (boostLinear u hu r hr x)=
      ((r*(nullCoordinates u hu x).1.1,r⁻¹*(nullCoordinates u hu x).1.2),(nullCoordinates u hu x).2) := by
  simp only [boostLinear,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

private theorem boostLinear_det (u : S3) (hu : inner ℝ u u=1) (r : ℝ) (hr : r≠0) :
    (boostLinear u hu r hr).toLinearMap.det=1 :=
  (LinearMap.det_conj (nullDilation u r hr).toLinearMap (nullCoordinates u hu).symm).trans
    (nullDilation_det u r hr)

private theorem boostLinear_metric (u : S3) (hu : inner ℝ u u=1) (r : ℝ) (hr : r≠0) (x : Euclidean4) :
    minkowskiSq (boostLinear u hu r hr x)=minkowskiSq x := by
  rw [null_minkowski u hu (boostLinear u hu r hr x),null_minkowski u hu x,null_boost]
  simp only
  linear_combination (4*(nullCoordinates u hu x).1.1*(nullCoordinates u hu x).1.2)*
    (mul_inv_cancel₀ hr)

private theorem null_future (u : S3) (hu : inner ℝ u u=1) (x : Euclidean4) :
    x∈forwardCone ↔ 0≤(nullCoordinates u hu x).1.1 ∧
      0≤(nullCoordinates u hu x).1.2 ∧ 0≤minkowskiSq x := by
  change (0≤x 0 ∧ 0≤minkowskiSq x) ↔ _
  rw [null_time u hu x]
  constructor
  · rintro ⟨ht,hQ⟩
    have hs : 0≤‖((nullCoordinates u hu x).2:S3)‖^2 := sq_nonneg _
    have hprod : 0≤(nullCoordinates u hu x).1.1*(nullCoordinates u hu x).1.2 := by
      rw [null_minkowski u hu x] at hQ
      nlinarith
    refine ⟨?_,?_,hQ⟩
    · by_contra! hl
      have hr : 0<(nullCoordinates u hu x).1.2 := by linarith
      exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hl hr)
    · by_contra! hr
      have hl : 0<(nullCoordinates u hu x).1.1 := by linarith
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hl hr)
  · rintro ⟨h₁,h₂,hQ⟩
    exact ⟨add_nonneg h₁ h₂,hQ⟩

/-- The genuine proper boost of positive null-coordinate scale `r`. -/
def Lorentz.boost (u : S3) (hu : inner ℝ u u=1) (r : ℝ) (hr : 0<r) : Lorentz where
  linear := (boostLinear u hu r hr.ne').toContinuousLinearEquiv
  metric := boostLinear_metric u hu r hr.ne'
  proper := boostLinear_det u hu r hr.ne'
  future x := by
    change boostLinear u hu r hr.ne' x∈forwardCone ↔ x∈forwardCone
    rw [null_future u hu (boostLinear u hu r hr.ne' x),null_future u hu x,
      null_boost,boostLinear_metric]
    simp only [mul_nonneg_iff_of_pos_left hr,mul_nonneg_iff_of_pos_left (inv_pos.mpr hr)]

theorem Lorentz.boost_symmetric (u : S3) (hu : inner ℝ u u=1) (r : ℝ) (hr : 0<r)
    (x y : Euclidean4) :
    inner ℝ ((Lorentz.boost u hu r hr).linear x) y=
      inner ℝ x ((Lorentz.boost u hu r hr).linear y) := by
  change inner ℝ (boostLinear u hu r hr.ne' x) y=inner ℝ x (boostLinear u hu r hr.ne' y)
  rw [null_euclidean u hu (boostLinear u hu r hr.ne' x) y,
    null_euclidean u hu x (boostLinear u hu r hr.ne' y),null_boost,null_boost]
  ring

theorem Lorentz.boost_formula (u : S3) (hu : inner ℝ u u=1) (r : ℝ) (hr : 0<r) (x : Euclidean4) :
    (Lorentz.boost u hu r hr).linear x=
      spacetimePoint (((r+r⁻¹)/2)*x 0+((r-r⁻¹)/2)*inner ℝ u (spatialPart x))
        (spatialPart x + (((r-r⁻¹)/2)*x 0+((r+r⁻¹)/2-1)*inner ℝ u (spatialPart x)) • u) := by
  change boostLinear u hu r hr.ne' x=_
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · have h := null_time u hu (boostLinear u hu r hr.ne' x)
    rw [null_boost] at h
    change _ = r*((x 0+spatialFunctional u (spatialPart x))/2)+
      r⁻¹*((x 0-spatialFunctional u (spatialPart x))/2) at h
    rw [h,spacetimePoint_time,spatialFunctional_apply]
    ring
  · change (spacetimePoint
      ((r*((x 0+spatialFunctional u (spatialPart x))/2))+
        (r⁻¹*((x 0-spatialFunctional u (spatialPart x))/2)))
      (((transversePart u hu (spatialPart x)):S3)+
        ((r*((x 0+spatialFunctional u (spatialPart x))/2))-
          (r⁻¹*((x 0-spatialFunctional u (spatialPart x))/2))) • u)) j.succ=_
    change x j.succ-spatialFunctional u (spatialPart x)*u j+
      (r*((x 0+spatialFunctional u (spatialPart x))/2)-
        r⁻¹*((x 0-spatialFunctional u (spatialPart x))/2))*u j=
      x j.succ+(((r-r⁻¹)/2)*x 0+((r+r⁻¹)/2-1)*inner ℝ u (spatialPart x))*u j
    rw [spatialFunctional_apply]
    ring

theorem Lorentz.boost_one (u : S3) (hu : inner ℝ u u=1) (x : Euclidean4) :
    (Lorentz.boost u hu 1 one_pos).linear x=x := by
  rw [Lorentz.boost_formula]
  simp

theorem Lorentz.boost_comp_inverse (u : S3) (hu : inner ℝ u u=1)
    (r : ℝ) (hr : 0<r) (x : Euclidean4) :
    (Lorentz.boost u hu r⁻¹ (inv_pos.mpr hr)).linear ((Lorentz.boost u hu r hr).linear x)=x := by
  apply (nullCoordinates u hu).injective
  change nullCoordinates u hu
    (boostLinear u hu r⁻¹ (inv_pos.mpr hr).ne' (boostLinear u hu r hr.ne' x))=_
  rw [null_boost,null_boost]
  simp only [inv_inv]
  rw [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

private theorem normalized_spatial (z : S3) (h : 0<‖z‖) :
    inner ℝ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z)=1 ∧ inner ℝ (‖z‖⁻¹ • z) z=‖z‖ := by
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq]
  constructor <;> field_simp [h.ne']

private theorem rest_minkowski : minkowskiSq (timeVector 1)=1 := by
  rw [minkowskiSq_time_space]
  change (1:ℝ)^2-‖spatialPart (timeVector 1)‖^2=1
  have h : spatialPart (timeVector 1)=0 := by ext j; simp [spatialPart,timeVector,EuclideanSpace.single]
  rw [h,norm_zero]
  norm_num

private theorem rest_future : timeVector 1∈forwardCone := by
  change 0≤timeVector 1 0 ∧ 0≤minkowskiSq (timeVector 1)
  rw [rest_minkowski]
  exact ⟨by simp [timeVector],zero_le_one⟩

private theorem boost_rest (p : Euclidean4) (hp : p∈forwardCone) (hq : minkowskiSq p=1) :
    ∃ (u : S3) (hu : inner ℝ u u=1) (s : ℝ),
      (Lorentz.boost u hu (Real.exp s) (Real.exp_pos s)).linear (timeVector 1)=p := by
  let z := spatialPart p
  let t := p 0
  have ht : 0≤t := hp.1
  have hP : t^2-‖z‖^2=1 := by simpa [minkowskiSq_time_space,t,z] using hq
  by_cases hz : z=0
  · have ht1 : t=1 := by rw [hz,norm_zero] at hP; nlinarith
    refine ⟨EuclideanSpace.single 0 1,?_,0,?_⟩
    · rw [real_inner_self_eq_norm_sq]; simp [EuclideanSpace.single,PiLp.norm_single]
    · simp only [Real.exp_zero,Lorentz.boost_one]
      rw [←spacetimePoint_decompose p]
      change timeVector 1=spacetimePoint t z
      rw [ht1,hz]
      ext i
      refine Fin.cases ?_ (fun j=>?_) i <;> simp [timeVector,spacetimePoint,EuclideanSpace.single]
  let ρ := ‖z‖
  have hρ : 0<ρ := norm_pos_iff.mpr hz
  let u : S3 := ρ⁻¹ • z
  obtain ⟨hu,huz⟩ := normalized_spatial z hρ
  let r := t+ρ
  have hr : 0<r := add_pos_of_nonneg_of_pos ht hρ
  have hprod : r*(t-ρ)=1 := by dsimp [r,ρ]; nlinarith [hP]
  have hinv : r⁻¹=t-ρ := by
    calc
      r⁻¹=r⁻¹*(r*(t-ρ)) := by rw [hprod,mul_one]
      _=t-ρ := by rw [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  refine ⟨u,hu,Real.log r,?_⟩
  rw [Lorentz.boost_formula,Real.exp_log hr,hinv]
  have hs : spatialPart (timeVector 1)=0 := by ext j; simp [spatialPart,timeVector,EuclideanSpace.single]
  rw [hs,inner_zero_right]
  have hh : timeVector 1 0=1 := by simp [timeVector]
  rw [hh,←spacetimePoint_decompose p]
  change spacetimePoint (((r+(t-ρ))/2)*1+((r-(t-ρ))/2)*0)
    (0+(((r-(t-ρ))/2)*1+((r+(t-ρ))/2-1)*0) • u)=spacetimePoint t z
  congr 1
  · dsimp [r]; ring
  · have hd : ((0:ℝ)+ρ) • u=z := by dsimp [u]; rw [zero_add,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
    have hc : ((r-(t-ρ))/2)*1+((r+(t-ρ))/2-1)*0=ρ := by dsimp [r]; ring
    rw [hc,zero_add]; simpa using hd

private theorem fixes_rest_isometry (L : Lorentz) (hL : L.linear (timeVector 1)=timeVector 1) :
    ∃ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      R.toLinearEquiv=L.linear.toLinearEquiv ∧ ∀ x, R x 0=x 0 := by
  have hadd (x : Euclidean4) : minkowskiSq (x+timeVector 1)=minkowskiSq x+2*x 0+1 := by
    rw [minkowskiSq_time_space,minkowskiSq_time_space,spatialPart_add]
    have hs : spatialPart (timeVector 1)=0 := by ext j; simp [spatialPart,timeVector,EuclideanSpace.single]
    have ht : timeVector 1 0=1 := by simp [timeVector]
    simp only [hs,add_zero,PiLp.add_apply,ht]
    ring
  have ht (x : Euclidean4) : L.linear x 0=x 0 := by
    have h := L.metric (x+timeVector 1)
    rw [map_add,hL,hadd,hadd,L.metric] at h
    linarith
  have hN (x : Euclidean4) : ‖L.linear x‖=‖x‖ := by
    have hq := L.metric x
    rw [minkowskiSq_time_space,minkowskiSq_time_space,ht] at hq
    have hs : ‖spatialPart (L.linear x)‖^2=‖spatialPart x‖^2 := by linarith
    have e : ‖L.linear x‖^2=‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq (L.linear x),EuclideanSpace.real_norm_sq_eq x]
      rw [Fin.sum_univ_succ (fun i : Fin 4=>(L.linear x) i^2),
        Fin.sum_univ_succ (fun i : Fin 4=>x i^2),ht]
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hs
      exact congrArg (fun z : ℝ=>(x 0)^2+z) hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  exact ⟨{toLinearEquiv := L.linear.toLinearEquiv,norm_map' := hN},rfl,ht⟩

/-- Every actual proper orthochronous Lorentz map is a rapidity boost
after a proper Euclidean isometry fixing the time coordinate. -/
theorem Lorentz.decompose (L : Lorentz) :
    ∃ (u : S3) (hu : inner ℝ u u=1) (s : ℝ) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
      R.toLinearEquiv.toLinearMap.det=1 ∧ (∀ x, R x 0=x 0) ∧
      ∀ x, L.linear x=(Lorentz.boost u hu (Real.exp s) (Real.exp_pos s)).linear (R x) := by
  obtain ⟨u,hu,s,hP⟩ := boost_rest (L.linear (timeVector 1))
    ((L.future _).2 rest_future) ((L.metric _).trans rest_minkowski)
  let B := Lorentz.boost u hu (Real.exp s) (Real.exp_pos s)
  let Q := B.inverse.comp L
  have hQ : Q.linear (timeVector 1)=timeVector 1 := by
    change B.linear.symm (L.linear (timeVector 1))=timeVector 1
    rw [←hP,B.linear.symm_apply_apply]
  obtain ⟨R,hR,ht⟩ := fixes_rest_isometry Q hQ
  refine ⟨u,hu,s,R,?_,ht,?_⟩
  · rw [hR]
    exact Q.proper
  · intro x
    have h := LinearEquiv.congr_fun hR x
    change R x=B.linear.symm (L.linear x) at h
    change L.linear x=B.linear (R x)
    rw [h,B.linear.apply_symm_apply]

/-- Each vector outside the true Minkowski forward cone has negative
time coordinate in some volume-preserving Euclidean-symmetric Lorentz frame. -/
theorem Lorentz.separate_forwardCone {p : Euclidean4} (hp : p∉forwardCone) :
    ∃ B : Lorentz, (∀ x y, inner ℝ (B.linear x) y=inner ℝ x (B.linear y)) ∧ B.linear p 0<0 := by
  by_cases ht : 0≤p 0
  · let z := spatialPart p
    let ρ := ‖z‖
    have hQ : minkowskiSq p<0 := lt_of_not_ge (fun h=>hp ⟨ht,h⟩)
    rw [minkowskiSq_time_space] at hQ
    have htr : p 0<ρ := by dsimp [ρ,z]; nlinarith [norm_nonneg (spatialPart p)]
    have hρ : 0<ρ := ht.trans_lt htr
    let u : S3 := ρ⁻¹ • z
    obtain ⟨hu,huz⟩ := normalized_spatial z hρ
    let l := (p 0+ρ)/2
    let q := (p 0-ρ)/2
    have hl : 0≤l := by dsimp [l]; positivity
    have hq : q<0 := by dsimp [q]; linarith
    let r := Real.sqrt ((-q)/(l+1))
    have hL : 0<l+1 := by linarith
    have hr : 0<r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hq) hL)
    have hrsq : r^2=(-q)/(l+1) := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hq.le) hL.le)
    refine ⟨Lorentz.boost u hu r hr,Lorentz.boost_symmetric u hu r hr,?_⟩
    change boostLinear u hu r hr.ne' p 0<0
    rw [null_time u hu (boostLinear u hu r hr.ne' p),null_boost]
    change r*((p 0+spatialFunctional u (spatialPart p))/2)+
      r⁻¹*((p 0-spatialFunctional u (spatialPart p))/2)<0
    rw [spatialFunctional_apply,huz]
    change r*l+r⁻¹*q<0
    have haux : r*(r*l+r⁻¹*q)=q/(l+1) := by
      calc
        _=r^2*l+(r*r⁻¹)*q := by ring
        _=((-q)/(l+1))*l+q := by rw [hrsq,mul_inv_cancel₀ hr.ne',one_mul]
        _=q/(l+1) := by field_simp [hL.ne']; ring
    exact lt_of_mul_lt_mul_left (by rw [haux,mul_zero]; exact div_neg_of_neg_of_pos hq hL) hr.le
  · refine ⟨Lorentz.identity,?_,?_⟩
    · intro x y
      rfl
    · exact lt_of_not_ge ht

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
