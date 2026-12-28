module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiAxisNormalization
import Mathlib.Tactic

/-! # True rotating Nariai dragging profile from the first-integral twist -/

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
namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)

def draggingAmplitude:ℝ:=2*S.μ*Q.radialCoordinate S P 0*Q.cP.re*H.C*H.lapseAmp
def rigidDragging:ℝ:=S.drag (Real.pi/2,Real.pi/2)

theorem dragging_polar_derivative_zero (_H:ConfluentQuarticData S P Q) (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):dyConformal S.drag p=0:=by
  have tx:=(Q.confluent_twist_components S P hD ht hp hJ hT _H.Cpos _H.conformal p h).1
  unfold twistRX at tx
  have x0: S.μ⁻¹*dxConformal P.Y p=0:=by
    have e: S.μ⁻¹*dxConformal P.Y p=0*(S.V p)^2:=(div_eq_iff (pow_ne_zero 2 (V_pos S h).ne')).mp tx
    simpa only [zero_mul] using e
  have e:=P.twist_dx p h
  rw [x0] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (div_ne_zero (pow_ne_zero 3 (V_pos S h).ne') (U_pos S h).ne')

theorem dragging_separated (_H:ConfluentQuarticData S P Q) (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):S.drag p=S.drag (p.1,Real.pi/2):=by
  have dz(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt (fun y=>S.drag (p.1,y)) 0 y:=by
    have pp:(p.1,y)∈Exterior:=⟨h.1,hy⟩
    have e:=_H.dragging_polar_derivative_zero S P Q hD ht hp hJ hT (p.1,y) pp
    have d:=sliceY_hasDeriv S.drag_smooth p.1 y
    change orbD 1 S.drag (p.1,y)=0 at e
    rwa [e] at d
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun y hy=>(dz y hy).differentiableAt.differentiableWithinAt)
    (fun y hy=>(dz y hy).deriv)
  exact (hc p.2 h.2).trans (hc (Real.pi/2) ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).symm

theorem dragging_radial_derivative (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    dxConformal S.drag p= -H.draggingAmplitude S P Q*Real.sin p.1:=by
  have jy:=(Q.confluent_twist_components S P hD ht hp hJ hT H.Cpos H.conformal p h).2
  have u0: S.U p≠0:=(U_pos S h).ne'
  have v0: S.V p≠0:=(V_pos S h).ne'
  have py:=(Q.confluent_boost_and_polar S P hD ht hp hJ hT p h).2
  have eq:=P.twist_dy p h
  have e:S.μ⁻¹*dxConformal S.drag p= -(twistRY S P p)*S.U p/S.V p:=by
    unfold twistRY
    rw [eq]
    field_simp [u0,v0]
  rw [jy,py,Q.confluent_lapse_separated S P hD ht hp hJ hT p h] at e
  have ep:Real.exp (S.a p)*Real.exp (S.a p)=H.C*Q.sigma S P p:=by
    rw [←Real.exp_add,show S.a p+S.a p=2*S.a p by ring,H.conformal p ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩]
  have sig0:Q.sigma S P p≠0:=by
    intro z
    rw [z,mul_zero] at ep
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' ep
  have ed:S.μ⁻¹*dxConformal S.drag p= -2*Q.radialCoordinate S P 0*Q.cP.re*H.C*confluentLapse S p.1:=by
    rw [e]
    field_simp [v0,sig0]
    linear_combination -Q.radialCoordinate S P 0*Q.cP.re*confluentLapse S p.1*ep
  rw [H.lapse p.1 (Ioo_subset_Icc_self h.1)] at ed
  unfold draggingAmplitude
  apply mul_left_cancel₀ (inv_ne_zero S.μ_pos.ne')
  rw [ed]
  field_simp [S.μ_pos.ne']

theorem dragging_cosine (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    S.drag p=rigidDragging S+H.draggingAmplitude S P Q*Real.cos p.1:=by
  let A:=H.draggingAmplitude S P Q
  let f:=fun x=>S.drag (x,Real.pi/2)-A*Real.cos x
  have m:Real.pi/2∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have d(x:ℝ)(hx:x∈Ioo 0 Real.pi):HasDerivAt f 0 x:=by
    have ds:=sliceX_hasDeriv S.drag_smooth x (Real.pi/2)
    have e:=H.dragging_radial_derivative S P Q hD ht hp hJ hT (x,Real.pi/2) ⟨hx,m⟩
    change orbD 0 S.drag (x,Real.pi/2)= -A*Real.sin x at e
    rw [e] at ds
    unfold f
    convert ds.sub ((Real.hasDerivAt_cos x).const_mul A) using 1 <;> ring
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun x hx=>(d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>(d x hx).deriv)
  have e:f p.1=f (Real.pi/2):=(hc p.1 h.1).trans (hc (Real.pi/2) m).symm
  unfold f at e
  rw [Real.cos_pi_div_two,mul_zero,sub_zero] at e
  rw [H.dragging_separated S P Q hD ht hp hJ hT p h]
  unfold rigidDragging
  linear_combination e

end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
