module

public import TruthMines.Results.KerrDeSitterUniqueness.TypeDGlobalFirstIntegrals
import Mathlib.Tactic

/-! # Genuine gradient components of the global principal potential

The homogeneous factors give a linear relation between the
gradient and constant cyclic coefficients. Its right hand side
extends to the rods, where the Dirichlet boost and the
appropriate Killing norm vanish. -/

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

def cyclic (p:OrbitPlane):ℂ:=Q.cP+(S.drag p:ℂ)*Q.cT

def X (p:OrbitPlane):ℂ:=(Real.exp (S.a p):ℂ)/2*
  (xp S P p*((S.U p:ℂ)*Q.cT-(S.V p:ℂ)*Q.cyclic S P p)+
    xm S P p*((S.U p:ℂ)*Q.cT+(S.V p:ℂ)*Q.cyclic S P p))

def Y (p:OrbitPlane):ℂ:=Complex.I*(Real.exp (S.a p):ℂ)/2*
  (xp S P p*((S.U p:ℂ)*Q.cT-(S.V p:ℂ)*Q.cyclic S P p)-
    xm S P p*((S.U p:ℂ)*Q.cT+(S.V p:ℂ)*Q.cyclic S P p))

theorem principal_chiral (p:OrbitPlane)(hp:p∈Exterior):
    dzConformal S.μ Q.phi p=
      (Real.exp (S.a p):ℂ)/2*xp S P p*((S.U p:ℂ)*Q.cT-(S.V p:ℂ)*Q.cyclic S P p) ∧
    dbarConformal S.μ Q.phi p=
      (Real.exp (S.a p):ℂ)/2*xm S P p*((S.U p:ℂ)*Q.cT+(S.V p:ℂ)*Q.cyclic S P p):=by
  have bil:Q.phi p*BV S P p=Q.cyclic S P p:=by
    have T:=Q.time p hp
    have A:=Q.axial p hp
    unfold BP at A
    unfold cyclic
    linear_combination A+(S.drag p:ℂ)*T
  have tp:(2*(S.U p:ℂ)*(Real.exp (S.a p):ℂ))*timePref S p=1:=by
    unfold timePref
    rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have h:(Real.exp (S.a p):ℂ)*(Real.exp (-S.a p):ℂ)=1:=by
      rw [←Complex.ofReal_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
    calc _=((Real.exp (S.a p):ℂ)*(Real.exp (-S.a p):ℂ))*((2*(S.U p:ℂ))/(2*(S.U p:ℂ))):=by ring
      _=1:=by rw [h,div_self (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (U_pos S hp).ne')),one_mul]
  have vp:(2*(S.V p:ℂ)*(Real.exp (S.a p):ℂ))*axialPref S p=1:=by
    unfold axialPref
    rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have h:(Real.exp (S.a p):ℂ)*(Real.exp (-S.a p):ℂ)=1:=by
      rw [←Complex.ofReal_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
    calc _=((Real.exp (S.a p):ℂ)*(Real.exp (-S.a p):ℂ))*((2*(S.V p:ℂ))/(2*(S.V p:ℂ))):=by ring
      _=1:=by rw [h,div_self (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (V_pos S hp).ne')),one_mul]
  have TT:Q.phi p*(xp S P p*F S P p+xm S P p*G S P p)=
      2*(S.U p:ℂ)*(Real.exp (S.a p):ℂ)*Q.cT:=by
    have e:=Q.time p hp
    unfold BT at e
    linear_combination (2*(S.U p:ℂ)*(Real.exp (S.a p):ℂ))*e-
      Q.phi p*(xp S P p*F S P p+xm S P p*G S P p)*tp
  have VV:Q.phi p*(xp S P p*F S P p-xm S P p*G S P p)=
      2*(S.V p:ℂ)*(Real.exp (S.a p):ℂ)*Q.cyclic S P p:=by
    unfold BV at bil
    linear_combination (2*(S.V p:ℂ)*(Real.exp (S.a p):ℂ))*bil-
      Q.phi p*(xp S P p*F S P p-xm S P p*G S P p)*vp
  have z:=Q.dz p hp
  have b:=Q.dbar p hp
  constructor
  · rw [z]
    linear_combination (xp S P p/4)*(TT-VV)-(G S P p*Q.phi p/2)*xp_mul_xm S P p
  · rw [b]
    linear_combination (xm S P p/4)*(TT+VV)-(F S P p*Q.phi p/2)*xp_mul_xm S P p

theorem principal_x (p:OrbitPlane)(hp:p∈Exterior):
    (S.μ⁻¹:ℂ)*((dxConformal (fun q=>(Q.phi q).re) p:ℂ)+
      Complex.I*(dxConformal (fun q=>(Q.phi q).im) p:ℂ))=Q.X S P p:=by
  have e:dzConformal S.μ Q.phi p+dbarConformal S.μ Q.phi p=Q.X S P p:=by
    obtain ⟨a,b⟩:=Q.principal_chiral S P p hp
    rw [a,b];unfold X;ring
  rw [←e]
  apply Complex.ext
  · simp only [←Complex.ofReal_inv,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,dzConformal_re,dbarConformal_re]
    ring
  · simp only [←Complex.ofReal_inv,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,dzConformal_im,dbarConformal_im]
    ring

theorem principal_y (p:OrbitPlane)(hp:p∈Exterior):
    (dyConformal (fun q=>(Q.phi q).re) p:ℂ)+
      Complex.I*(dyConformal (fun q=>(Q.phi q).im) p:ℂ)=Q.Y S P p:=by
  have e:Complex.I*(dzConformal S.μ Q.phi p-dbarConformal S.μ Q.phi p)=Q.Y S P p:=by
    obtain ⟨a,b⟩:=Q.principal_chiral S P p hp
    rw [a,b];unfold Y;ring
  rw [←e]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      dzConformal_re,dbarConformal_re,dzConformal_im,dbarConformal_im]
    ring
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      dzConformal_re,dbarConformal_re,dzConformal_im,dbarConformal_im]
    ring

private theorem lambda_boundary(p:OrbitPlane)(hp:p∈closedOrbitRect2)
    (edge:Real.sin p.1=0∨Real.sin p.2=0):P.lam p=0:=by
  rcases P.smooth_conformal with ⟨hm,hΛ,Ω,u,v,l,jx,jy,OΩ,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,_⟩
  rw [lf p (sub hp)]
  rcases edge with h|h <;> simp [h]

theorem horizon_gradient (p:OrbitPlane)(hp:p∈closedOrbitRect2)(h:Real.sin p.1=0):
    Q.X S P p=0∧Q.Y S P p= -Complex.I*(Real.exp (S.a p):ℂ)*(S.V p:ℂ)*Q.cyclic S P p:=by
  have lh:=lambda_boundary S P p hp (Or.inl h)
  have uh:S.U p=0:=by unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U;rw [h,zero_mul]
  unfold X Y xp xm
  simp only [lh,zero_div,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul,uh,Complex.ofReal_zero,
    zero_mul,zero_sub,zero_add,neg_add_cancel,add_neg_cancel,mul_zero,sub_neg_eq_add]
  constructor <;> first | trivial | ring

theorem axis_gradient (p:OrbitPlane)(hp:p∈closedOrbitRect2)(h:Real.sin p.2=0):
    Q.X S P p=(Real.exp (S.a p):ℂ)*(S.U p:ℂ)*Q.cT∧Q.Y S P p=0:=by
  have lh:=lambda_boundary S P p hp (Or.inr h)
  have vh:S.V p=0:=by unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V;rw [h,zero_mul]
  unfold X Y xp xm
  simp only [lh,zero_div,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul,vh,Complex.ofReal_zero,
    zero_mul,sub_zero,add_zero,sub_self,mul_zero]
  constructor <;> first | trivial | ring

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
