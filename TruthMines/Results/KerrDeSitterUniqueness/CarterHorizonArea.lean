module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterHorizonCyclic
import Mathlib.Tactic

/-! # The actual horizon areas agree with the reconstructed model -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

theorem horizon_boost_cosh {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Icc 0 Real.pi):
    halfCosh S P (x,y)=1:=by
  rcases P.smooth_conformal with ⟨_,_,Ω,u0,v0,l,jx,jy,OΩ,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,_⟩
  have xc:x∈Icc 0 Real.pi:=by rcases hx with e|e <;> simp [e,Real.pi_pos.le]
  have e:P.lam (x,y)=0:=by
    rw [lf (x,y) (sub ⟨xc,hy⟩)]
    rcases hx with e|e <;> simp [e]
  unfold halfCosh ep em
  simp [e]

namespace PrincipalPotential
variable (Q:PrincipalPotential S P)
namespace RotatingCarterModel
variable (H:RotatingCarterModel S P Q)

theorem closed_polar_weighted_coframe (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    ∀p∈closedOrbitRect2,Real.exp (S.a p)*S.V p*halfCosh S P p=
      H.L*((Q.polarCoordinate S P 0)^2+(Q.radialCoordinate S P p.1)^2)*Q.Py S P p.2:=by
  have c:= (axis_boost_continuous S P).2
  have lc:ContinuousOn (fun p=>Real.exp (S.a p)*S.V p*halfCosh S P p) closedOrbitRect2:=
    (((Real.continuous_exp.comp S.a_smooth.continuous).mul (V_smooth S).continuous).continuousOn).mul c
  have rc:Continuous (fun p:OrbitPlane=>H.L*((Q.polarCoordinate S P 0)^2+
      (Q.radialCoordinate S P p.1)^2)*Q.Py S P p.2):=
    (continuous_const.mul (continuous_const.add (((Q.radial_smooth S P).continuous.comp continuous_fst).pow 2))).mul
      ((Q.Py_smooth S P).continuous.comp continuous_snd)
  have e:EqOn (fun p=>Real.exp (S.a p)*S.V p*halfCosh S P p)
      (fun p=>H.L*((Q.polarCoordinate S P 0)^2+(Q.radialCoordinate S P p.1)^2)*Q.Py S P p.2) Exterior:=by
    intro p h
    have e:=H.axial_p p h
    unfold polarAxial at e
    exact (div_eq_iff (Q.Py_ne S P hD hJ ht hp h.2)).mp e
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact fun p h=>e.of_subset_closure lc rc.continuousOn (cl ▸ subset_closure) (cl ▸ subset_rfl) h

theorem horizon_area_length_formula (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    ∀x:ℝ,x=0∨x=Real.pi → areaCoord S x Real.pi*H.xi S P Q=
      2*H.α^2*((Q.radialCoordinate S P x)^2+(Q.polarCoordinate S P 0)^2):=by
  intro x hx
  have xc:x∈Icc 0 Real.pi:=by rcases hx with e|e <;> simp [e,Real.pi_pos.le]
  let y:=Real.pi/2
  have hy:y∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hyc:=Ioo_subset_Icc_self hy
  let L:=areaCoord S x Real.pi
  let c:=Q.cP.re+S.drag (x,0)*Q.cT.re
  let d:=(Q.polarCoordinate S P 0)^2+(Q.radialCoordinate S P x)^2
  have e:=H.closed_polar_weighted_coframe S P Q hD ht hp hJ (x,y) ⟨xc,hyc⟩
  rw [horizon_boost_cosh S P hx hyc,mul_one,Q.horizon_polar_rate S P ht hp hx hyc] at e
  change horizonDensity S x y=H.L*d*(-c*horizonDensity S x y) at e
  have den:0<horizonDensity S x y:=mul_pos (Real.exp_pos _)
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _))
  have e1:H.L*d*c= -1:=by
    apply mul_left_cancel₀ den.ne'
    linear_combination e
  have e2:c*L=2*Q.polarCoordinate S P 0:=Q.horizon_cyclic_area S P hD ht hp hJ hx
  have e3:L= -2*H.L*d*Q.polarCoordinate S P 0:=by
    linear_combination L*e1-H.L*d*e2
  have sc:H.L*Q.polarCoordinate S P 0*H.xi S P Q= -H.α^2:=H.axis_scale
  change L*H.xi S P Q=2*H.α^2*((Q.radialCoordinate S P x)^2+(Q.polarCoordinate S P 0)^2)
  rw [e3]
  unfold d
  linear_combination -2*((Q.polarCoordinate S P 0)^2+(Q.radialCoordinate S P x)^2)*sc

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
