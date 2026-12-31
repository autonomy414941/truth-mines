module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalCyclicFrame
import Mathlib.Tactic

/-! # The actual principal cyclic covectors have separated coefficients -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem axial_slices (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    {K:ℝ}(hk:0<K)(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=K*Q.sigma S P p)
    {k:ℝ}(prod:∀p∈closedOrbitRect2,S.U p*S.V p=k*Q.Rx S P p.1*Q.Py S P p.2):
    let m:=Real.pi/2
    ∀p∈Exterior,Q.radialAxial S P p=Q.radialAxial S P (m,p.2)∧
      Q.polarAxial S P p=Q.polarAxial S P (p.1,m):=by
  let m:=Real.pi/2
  have hm:m∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  dsimp only
  intro p h
  have R(q:OrbitPlane)(hq:q∈Exterior):=
    Q.axial_ratio_forms S P q hq (Q.Rx_ne S P hT hq.1) (Q.Py_ne S P hD hJ ht hp hq.2)
      (prod q ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩)
  have dr(t:ℝ)(ht':t∈Ioo 0 Real.pi):
      HasDerivAt (fun x=>sinhRatio S P (x,p.2)) 0 t:=by
    obtain ⟨d,_,z,_⟩:=Q.separated_boost_ratios S P hD ht hp hk he (t,p.2) ⟨ht',h.2⟩
    have e:HasDerivAt (fun x:ℝ=>(x,p.2)) (1,0) t:=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
    have D:HasDerivAt (fun x=>sinhRatio S P (x,p.2)) (orbD 0 (sinhRatio S P) (t,p.2)) t:=by
      change HasDerivAt (sinhRatio S P ∘ fun x:ℝ=>(x,p.2))
        ((fderiv ℝ (sinhRatio S P) (t,p.2)) (1,0)) t
      exact d.hasFDerivAt.comp_hasDerivAt t e
    rwa [z] at D
  have dp(t:ℝ)(ht':t∈Ioo 0 Real.pi):
      HasDerivAt (fun y=>coshRatio S P (p.1,y)) 0 t:=by
    obtain ⟨_,d,_,z⟩:=Q.separated_boost_ratios S P hD ht hp hk he (p.1,t) ⟨h.1,ht'⟩
    have e:HasDerivAt (fun y:ℝ=>(p.1,y)) (0,1) t:=
      (hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)
    have D:HasDerivAt (fun y=>coshRatio S P (p.1,y)) (orbD 1 (coshRatio S P) (p.1,t)) t:=by
      change HasDerivAt (coshRatio S P ∘ fun y:ℝ=>(p.1,y))
        ((fderiv ℝ (coshRatio S P) (p.1,t)) (0,1)) t
      exact d.hasFDerivAt.comp_hasDerivAt t e
    rwa [z] at D
  obtain ⟨u,hu⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun t ht'=>(dr t ht').differentiableAt.differentiableWithinAt)
    (fun t ht'=>(dr t ht').deriv)
  obtain ⟨v,hv⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun t ht'=>(dp t ht').differentiableAt.differentiableWithinAt)
    (fun t ht'=>(dp t ht').deriv)
  change Q.radialAxial S P p=Q.radialAxial S P (m,p.2) ∧
    Q.polarAxial S P p=Q.polarAxial S P (p.1,m)
  rw [(R p h).1,(R (m,p.2) ⟨hm,h.2⟩).1,(R p h).2,(R (p.1,m) ⟨h.1,hm⟩).2]
  have eu:sinhRatio S P p=sinhRatio S P (m,p.2):=(hu p.1 h.1).trans (hu m hm).symm
  have ev:coshRatio S P p=coshRatio S P (p.1,m):=(hv p.2 h.2).trans (hv m hm).symm
  rw [eu,ev]
  exact ⟨rfl,rfl⟩

theorem principal_axial_polynomials (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    {K:ℝ}(hk:0<K)(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=K*Q.sigma S P p)
    {k:ℝ}(prod:∀p∈closedOrbitRect2,S.U p*S.V p=k*Q.Rx S P p.1*Q.Py S P p.2):
    ∃b:ℝ,∀p∈Exterior,Q.radialAxial S P p=b-K*k*Q.cT.re*(Q.polarCoordinate S P p.2)^2 ∧
      Q.polarAxial S P p=b+K*k*Q.cT.re*(Q.radialCoordinate S P p.1)^2:=by
  let m:=Real.pi/2
  have hm:m∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have s:=Q.axial_slices S P hD ht hp hJ hT hk he prod
  have d(p:OrbitPlane)(h:p∈Exterior):Q.polarAxial S P p-Q.radialAxial S P p=
      K*k*Q.cT.re*((Q.radialCoordinate S P p.1)^2+(Q.polarCoordinate S P p.2)^2):=by
    have e:=Q.separated_axial_difference S P ht hp p h (Q.Rx_ne S P hT h.1)
      (Q.Py_ne S P hD hJ ht hp h.2) (prod p ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
    rw [he p ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩] at e
    unfold sigma at e
    linear_combination e
  let b:=Q.polarAxial S P (m,m)-K*k*Q.cT.re*(Q.radialCoordinate S P m)^2
  refine ⟨b,fun p h=>?_⟩
  have r:=d (m,p.2) ⟨hm,h.2⟩
  have rr:Q.radialAxial S P p=b-K*k*Q.cT.re*(Q.polarCoordinate S P p.2)^2:=by
    rw [(s p h).1]
    rw [(s (m,p.2) ⟨hm,h.2⟩).2] at r
    unfold b
    linear_combination -r
  refine ⟨rr,?_⟩
  have e:=d p h
  linear_combination e+rr

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
