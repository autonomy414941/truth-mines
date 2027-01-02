/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GeodesicRadius
public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
import Mathlib.Tactic

/-! # The actual lapse Jacobi test on an area geodesic

For the area metric the normal component of the spatial lapse test is
the genuine radius U V. Its Jacobi equation has a nonnegative source,
which is strictly positive at a transverse horizon crossing where the
horizon twist derivative is nonzero. No minimizing hypothesis enters
the curvature identity or the ground-state integration by parts.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner

def nativeOpticalPotential (S:Space)(T:GlobalTwist S)(p v:OrbitPlane):ℝ:=
  let F:=nativeAreaFields S T
  2*(v.1*rotateCov S.μ (d (logRadius F) p) 0+
      v.2*rotateCov S.μ (d (logRadius F) p) 1)^2+
    (v.1*rotateCov S.μ (rotationComponent F p) 0+
      v.2*rotateCov S.μ (rotationComponent F p) 1)^2/2

theorem nativeOpticalPotential_nonneg (S:Space)(T:GlobalTwist S)(p v:OrbitPlane):
    0≤nativeOpticalPotential S T p v:=by unfold nativeOpticalPotential;positivity

theorem nativeOpticalPotential_eq (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)(a b:ℝ):
    let F:=nativeAreaFields S T
    eval2 (opticalTensor S.μ F p) a b=nativeOpticalPotential S T p (a,b):=by
  dsimp only
  unfold eval2 nativeOpticalPotential
  simp only [Fin.sum_univ_two,native_tensor_identity S T hp,coords,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem nativeJacobi_coefficient (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)(a b:ℝ)
    (hu:areaMetric S.μ (nativeAreaFields S T) p (a,b) (a,b)=1):
    let F:=nativeAreaFields S T
    gaussianCurvature S.μ F p+
      eval2 (fun i j=>orbitHess (conformalBase S.μ F.k) (orbitRadius F) i j p) a b/orbitRadius F p=
      nativeOpticalPotential S T p (a,b):=by
  dsimp only
  rw [←nativeOpticalPotential_eq S T hp]
  have h : eval2 (fun i j=>conformalBase S.μ (nativeAreaFields S T).k p j i) a b=1:=by
    rw [←hu]
    simp [eval2,coords,Fin.sum_univ_two,conformalBase,CircularNative.sym2,areaMetric,areaScale]
    ring
  conv_rhs=>unfold eval2 opticalTensor
  unfold eval2 at h
  unfold eval2
  simp only [Fin.sum_univ_two,coords,Matrix.cons_val_zero,Matrix.cons_val_one] at h ⊢
  linear_combination -(gaussianCurvature S.μ (nativeAreaFields S T) p)*h

theorem nativeRadius_speedJacobi (S:Space)(T:GlobalTwist S){x y a b:ℝ→ℝ}{s:ℝ}
    (hp:curvePoint x y s∈Exterior)
    (hu:areaMetric S.μ (nativeAreaFields S T) (curvePoint x y s) (a s,b s) (a s,b s)=1)
    (dx:HasDerivAt x (a s) s)(dy:HasDerivAt y (b s) s)
    (da:HasDerivAt a (geoAcceleration S.μ (nativeAreaFields S T) (curvePoint x y s) (a s) (b s) 0) s)
    (db:HasDerivAt b (geoAcceleration S.μ (nativeAreaFields S T) (curvePoint x y s) (a s) (b s) 1) s):
    let F:=nativeAreaFields S T
    let ρ:=orbitRadius F
    let q:=curvePoint x y
    HasDerivAt (fun t=>scalarSpeed ρ (q t) (a t) (b t))
      (ρ (q s)*(nativeOpticalPotential S T (q s) (a s,b s)-gaussianCurvature S.μ F (q s))) s:=by
  dsimp only
  let F:=nativeAreaFields S T
  let q:=curvePoint x y
  have hr:ContDiffAt ℝ 2 (orbitRadius F) (q s):=
    ((U_smooth S).mul (V_smooth S)).contDiffAt.of_le (by simp)
  have H:=hessian_along_geodesic hr dx dy da db
  have E:=nativeJacobi_coefficient S T hp (a s) (b s) hu
  have pos:0<orbitRadius F (q s):=mul_pos (U_pos S hp) (V_pos S hp)
  dsimp only at E
  rw [show eval2 (fun i j=>orbitHess (conformalBase S.μ F.k) (orbitRadius F) i j (q s)) (a s) (b s)=
      orbitRadius F (q s)*(nativeOpticalPotential S T (q s) (a s,b s)-gaussianCurvature S.μ F (q s)) by
        dsimp [F,q] at *
        field_simp [pos.ne'] at E
        linear_combination E] at H
  exact H

theorem nativeOpticalPotential_horizon_pos (S:Space)(T:GlobalTwist S){x y a b:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi)
    (hT:orbD 1 T.Y (x,y)≠0)(ha:a≠0):
    0<nativeOpticalPotential S T (x,y) (a,b):=by
  have hsin:Real.sin x=0:=by rcases hx with rfl|rfl <;> simp
  have h0:orbD 0 T.Y (x,y)=0:=reflected_derivativeX_zero T.smooth T.reflected hsin
  have v:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    (S.quotient_pos (x,y) ⟨by rcases hx with rfl|rfl <;> simp [Real.pi_pos.le],Ioo_subset_Icc_self hy⟩).2
  have H:a*rotateCov S.μ (rotationComponent (nativeAreaFields S T) (x,y)) 0+
      b*rotateCov S.μ (rotationComponent (nativeAreaFields S T) (x,y)) 1≠0:=by
    unfold rotateCov rotationComponent
    change a*(S.μ*(orbD 1 T.Y (x,y)/(S.V (x,y))^2))+
      b*(-S.μ⁻¹*(orbD 0 T.Y (x,y)/(S.V (x,y))^2))≠0
    rw [h0,zero_div,mul_zero,mul_zero,add_zero]
    exact mul_ne_zero ha (mul_ne_zero S.μ_pos.ne' (div_ne_zero hT (pow_ne_zero _ v.ne')))
  unfold nativeOpticalPotential
  dsimp only
  positivity

/-- Ground-state identity for the genuine Jacobi index density on a
compact regular interval. In particular, a cutoff of the positive
radius contributes only its weighted Dirichlet cost, not a boundary
term. -/
theorem radiusJacobi_cutoff_identity {l r:ℝ}(hlr:l≤r)
    {ρ ρ₁ ρ₂ η η₁ K:ℝ→ℝ}
    (hρ:∀t∈Icc l r,HasDerivAt ρ (ρ₁ t) t)
    (hρ₁:∀t∈Icc l r,HasDerivAt ρ₁ (ρ₂ t) t)
    (hη:∀t∈Icc l r,HasDerivAt η (η₁ t) t)
    (cρ₂:ContinuousOn ρ₂ (Icc l r))(cη₁:ContinuousOn η₁ (Icc l r))
    (cK:ContinuousOn K (Icc l r))(hηl:η l=0)(hηr:η r=0):
    (∫t in l..r,(η₁ t*ρ t+η t*ρ₁ t)^2-K t*(η t*ρ t)^2)=
      ∫t in l..r,(ρ t)^2*(η₁ t)^2-(η t)^2*ρ t*(ρ₂ t+K t*ρ t):=by
  let F:=fun t=>η t^2*ρ t*ρ₁ t
  let G:=fun t=>2*η t*η₁ t*ρ t*ρ₁ t+η t^2*(ρ₁ t^2+ρ t*ρ₂ t)
  have D(t:ℝ)(ht:t∈Icc l r):HasDerivAt F (G t) t:=by
    convert (((hη t ht).pow 2).mul (hρ t ht)).mul (hρ₁ t ht) using 1
    dsimp [G]
    ring
  have A:ContinuousOn ρ (Icc l r):=fun t ht=>(hρ t ht).continuousAt.continuousWithinAt
  have B:ContinuousOn ρ₁ (Icc l r):=fun t ht=>(hρ₁ t ht).continuousAt.continuousWithinAt
  have C:ContinuousOn η (Icc l r):=fun t ht=>(hη t ht).continuousAt.continuousWithinAt
  have gC:ContinuousOn G (Icc l r):=
    ((((C.const_mul 2).mul cη₁).mul A).mul B).add ((C.pow 2).mul ((B.pow 2).add (A.mul cρ₂)))
  have gz:∫t in l..r,G t=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>D t (uIcc_of_le hlr ▸ ht)) (gC.intervalIntegrable_of_Icc hlr)]
    simp [F,hηl,hηr]
  have hI:ContinuousOn (fun t=>(ρ t)^2*(η₁ t)^2-(η t)^2*ρ t*(ρ₂ t+K t*ρ t)) (Icc l r):=
    ((A.pow 2).mul (cη₁.pow 2)).sub (((C.pow 2).mul A).mul (cρ₂.add (cK.mul A)))
  calc
    (∫t in l..r,(η₁ t*ρ t+η t*ρ₁ t)^2-K t*(η t*ρ t)^2) =
        (∫t in l..r,((ρ t)^2*(η₁ t)^2-(η t)^2*ρ t*(ρ₂ t+K t*ρ t))+G t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      unfold G
      ring
    _=_:=by
      rw [intervalIntegral.integral_add (hI.intervalIntegrable_of_Icc hlr) (gC.intervalIntegrable_of_Icc hlr),gz,add_zero]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
