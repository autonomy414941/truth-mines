module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalMetricComponents
public import TruthMines.Results.KerrDeSitterUniqueness.CarterPositiveRadial
import Mathlib.Tactic

/-! # Regular-axis values of the actual Carter cyclic coframe -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

theorem axis_boost_continuous:
    ContinuousOn (halfSinh S P) closedOrbitRect2 ∧ ContinuousOn (halfCosh S P) closedOrbitRect2:=by
  rcases P.smooth_conformal with ⟨_,_,Ω,u0,v0,l,jx,jy,OΩ,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,_⟩
  have lc:ContinuousOn P.lam closedOrbitRect2:=by
    apply ContinuousOn.mono _ sub
    exact (((Real.continuous_sin.comp continuous_fst).continuousOn.mul
      (Real.continuous_sin.comp continuous_snd).continuousOn).mul l3.continuousOn).congr lf
  have ec:ContinuousOn (ep S P) closedOrbitRect2:=
    Real.continuous_exp.comp_continuousOn (lc.div_const 2)
  have fc:ContinuousOn (em S P) closedOrbitRect2:=
    Real.continuous_exp.comp_continuousOn (lc.neg.div_const 2)
  exact ⟨(ec.sub fc).div_const 2,(ec.add fc).div_const 2⟩

theorem axis_boost_values (x:ℝ)(hx:x∈Icc 0 Real.pi):
    halfSinh S P (x,0)=0 ∧ halfCosh S P (x,0)=1:=by
  rcases P.smooth_conformal with ⟨_,_,Ω,u0,v0,l,jx,jy,OΩ,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,_⟩
  have e:P.lam (x,0)=0:=by
    rw [lf (x,0) (sub ⟨hx,⟨le_rfl,Real.pi_pos.le⟩⟩)]
    simp
  unfold halfSinh halfCosh ep em
  simp [e]

namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

def polarSlopeCoefficient:ℝ:= -(Q.cP.re+S.drag (0,0)*Q.cT.re)

theorem polarSlopeCoefficient_ne (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):Q.polarSlopeCoefficient S P≠0:=by
  intro z
  have eq:=Q.Py_formula S P (Real.pi/2)
  change Q.Py S P (Real.pi/2)=Q.polarSlopeCoefficient S P*horizonDensity S 0 (Real.pi/2) at eq
  rw [z,zero_mul] at eq
  exact Q.Py_ne S P hD hJ ht hp ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩ eq

theorem polar_axis_slope:
    Q.Pyy S P 0=Q.polarSlopeCoefficient S P*Real.exp (2*S.a (0,0)):=by
  have a:=sliceY_hasDeriv S.a_smooth 0 0
  have v:=sliceY_hasDeriv S.v₀_smooth 0 0
  have D:=(((a.exp).mul ((Real.hasDerivAt_sin 0).mul v)).const_mul (Q.polarSlopeCoefficient S P))
  have e:Q.Py S P=fun y=>Q.polarSlopeCoefficient S P*
      (Real.exp (S.a (0,y))*(Real.sin y*S.v₀ (0,y))):=by
    funext y
    rw [Q.Py_formula S P]
    rfl
  change HasDerivAt (fun y=>Q.polarSlopeCoefficient S P*
    (Real.exp (S.a (0,y))*(Real.sin y*S.v₀ (0,y)))) _ 0 at D
  unfold Pyy
  rw [e,D.deriv]
  simp only [Pi.mul_apply]
  rw [Real.sin_zero,Real.cos_zero,(S.strut_free_axes 0 ⟨le_rfl,Real.pi_pos.le⟩).1]
  rw [show Real.exp (2*S.a (0,0))=Real.exp (S.a (0,0))*Real.exp (S.a (0,0)) by rw [←Real.exp_add];congr 1;ring]
  ring

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
