/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinHarmonicStrip
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinNariaiSubsolution
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparisonFields
import Mathlib.Tactic

/-! Exact axial data of the finite harmonic comparison. The true
stationary twist and the comparison agree at every repeated pole,
with two vanishing transverse derivatives. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

theorem twist_reflectY (S:Space)(T:GlobalTwist S)(x y:ℝ):
    T.Y (x,-y)=T.Y (x,y):=by
  let f:=fun y:ℝ=>T.Y (x,-y)-T.Y (x,y)
  have D(t:ℝ):HasDerivAt f 0 t:=by
    have A:HasDerivAt (fun y:ℝ=>T.Y (x,-y)) (-(orbD 1 T.Y (x,-t))) t:=by
      simpa [Function.comp_def] using (sliceY_hasDeriv T.smooth x (-t)).comp t
        ((hasDerivAt_id t).neg)
    have H:orbD 1 T.Y (x,-t)= -(orbD 1 T.Y (x,t)):=by
      rw [T.dy,T.dy,(twistY_signed S).signY];ring
    have B:=A.sub (sliceY_hasDeriv T.smooth x t)
    rw [H,neg_neg,sub_self] at B
    exact B
  have e:=is_const_of_deriv_eq_zero (fun t=>(D t).differentiableAt) (fun t=>(D t).deriv) y 0
  change T.Y (x,-y)-T.Y (x,y)=T.Y (x,-(0:ℝ))-T.Y (x,0) at e
  rw [neg_zero,sub_self] at e
  exact sub_eq_zero.mp e

theorem twist_reflectY_right (S:Space)(T:GlobalTwist S)(x y:ℝ):
    T.Y (x,2*π-y)=T.Y (x,y):=by
  let f:=fun y:ℝ=>T.Y (x,2*π-y)-T.Y (x,y)
  have D(t:ℝ):HasDerivAt f 0 t:=by
    have A:HasDerivAt (fun y:ℝ=>T.Y (x,2*π-y)) (-(orbD 1 T.Y (x,2*π-t))) t:=by
      simpa [Function.comp_def] using (sliceY_hasDeriv T.smooth x (2*π-t)).comp t
        ((hasDerivAt_id t).const_sub (2*π))
    have H:orbD 1 T.Y (x,2*π-t)= -(orbD 1 T.Y (x,t)):=by
      rw [T.dy,T.dy]
      have e:twistY S ((x,-t)+(0,2*π))=twistY S (x,-t):=(twistY_signed S).py (x,-t)
      change twistY S (x+0,-t+2*π)=twistY S (x,-t) at e
      rw [add_zero,show -t+2*π=2*π-t by ring,(twistY_signed S).signY] at e
      simpa using e
    have B:=A.sub (sliceY_hasDeriv T.smooth x t)
    rw [H,neg_neg,sub_self] at B
    exact B
  have e:=is_const_of_deriv_eq_zero (fun t=>(D t).differentiableAt) (fun t=>(D t).deriv) y π
  change T.Y (x,2*π-y)-T.Y (x,y)=T.Y (x,2*π-π)-T.Y (x,π) at e
  rw [show 2*π-π=π by ring,sub_self] at e
  exact sub_eq_zero.mp e

theorem twist_periodY (S:Space)(T:GlobalTwist S)(x:ℝ):
    Function.Periodic (fun y=>T.Y (x,y)) (2*π):=
  SmoothAxisDivision.two_reflections_periodic (twist_reflectY S T x) (twist_reflectY_right S T x)

theorem angle_at_sin_zero (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(p:OrbitPlane)(h:sin p.2=0):
    stripAngle μ N M c d p=p.2:=by
  obtain ⟨k,hk⟩:=sin_eq_zero_iff.mp h
  have H(n:ℕ):sin ((n:ℝ)*p.2)=0:=by
    rw [←hk,show (n:ℝ)*((k:ℝ)*π)=((n:ℤ)*k:ℤ)*π by push_cast;ring,
      sin_int_mul_pi]
  simp [stripAngle,stripTerm,H]

theorem strip_axial_sin_zero (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(p:OrbitPlane)(h:sin p.2=0):
    sin (stripAngle μ N M c d p)=0:=by rw [angle_at_sin_zero μ N M c d p h,h]

theorem angle_xderiv_at_sin_zero (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(x y:ℝ)(h:sin y=0):
    orbD 0 (stripAngle μ N M c d) (x,y)=0:=by
  have E:(fun t=>stripAngle μ N M c d (t,y))=fun _=>y:=
    funext fun t=>angle_at_sin_zero μ N M c d (t,y) h
  have H:=sliceX_hasDeriv (angle_smooth μ N M c d) x y
  rw [E] at H
  exact H.unique (hasDerivAt_const x y)

theorem twist_hat_smooth (J:ℝ){v:OrbitPlane→ℝ}(hv:ContDiff ℝ ∞ v):
    ContDiff ℝ ∞ (nariaiComparisonY J v):=
  (contDiff_const.mul (contDiff_cos.comp hv)).mul
    (contDiff_const.sub ((contDiff_cos.comp hv).pow 2))

theorem twist_hat_axis (S:Space)(T:GlobalTwist S)(μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)
    (p:OrbitPlane)(hp:sin p.2=0):
    nariaiComparisonY T.J (stripAngle μ N M c d) p=T.Y p:=by
  unfold nariaiComparisonY
  rw [angle_at_sin_zero μ N M c d p hp]
  obtain ⟨k,hk⟩:=sin_eq_zero_iff.mp hp
  let l:ℤ:=k/2
  have H:k=2*l∨k=2*l+1:=by unfold l;omega
  rcases H with h|h
  · have E:p.2=(0:ℝ)+l*(2*π):=by rw [←hk,h]; push_cast;ring
    have Y:T.Y (p.1,p.2)= -4*T.J:=by
      rw [E,zero_add]
      exact ((twist_periodY S T p.1).int_mul_eq l).trans (T.axisLeft p.1)
    rw [show p=(p.1,p.2) from Prod.eta _] at *
    rw [Y,E,zero_add,cos_int_mul_two_pi]
    ring
  · have E:p.2=π+l*(2*π):=by rw [←hk,h];push_cast;ring
    have Y:T.Y (p.1,p.2)=4*T.J:=by
      rw [E]
      exact ((twist_periodY S T p.1).int_mul l π).trans (T.axisRight p.1)
    rw [show p=(p.1,p.2) from Prod.eta _,Y,E,cos_add_int_mul_two_pi,cos_pi]
    ring

theorem twist_hat_deriv (J:ℝ){v:OrbitPlane→ℝ}(hv:ContDiff ℝ ∞ v)
    (p:OrbitPlane)(i:OrbitSlot):
    orbD i (nariaiComparisonY J v) p=6*J*(sin (v p))^3*orbD i v p:=by
  have cosS:ContDiff ℝ ∞ (fun q=>cos (v q)):=contDiff_cos.comp hv
  have cs:orbD i (fun q=>cos (v q)) p= -sin (v p)*orbD i v p:=by
    have d:HasFDerivAt (cos ∘ v) _ p:=(hasDerivAt_cos (v p)).comp_hasFDerivAt p
      ((hv.differentiable (by simp) p).hasFDerivAt)
    change fderiv ℝ (cos ∘ v) p (planarBasis i)=_
    rw [d.fderiv];rfl
  unfold nariaiComparisonY
  rw [orbD_mul (contDiff_const.mul cosS) (contDiff_const.sub (cosS.pow 2)),
    orbD_mul contDiff_const cosS,orbD_sub contDiff_const (cosS.pow 2),orbD_pow cosS 2]
  have E:orbD i (fun _ : OrbitPlane => -2*J) p=0:=by simp [orbD]
  have F:orbD i (fun _ : OrbitPlane => (3:ℝ)) p=0:=by simp [orbD]
  rw [E,F,cs]
  simp only [zero_mul,zero_add,zero_sub,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  have q:cos (v p)^2=1-sin (v p)^2:=by linarith [sin_sq_add_cos_sq (v p)]
  ring_nf
  rw [q]
  ring

theorem twist_hat_jets (S:Space)(T:GlobalTwist S){v:OrbitPlane→ℝ}(hv:ContDiff ℝ ∞ v)
    (hSin:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)(p:OrbitPlane)(hp:sin p.2=0):
    orbD 1 (nariaiComparisonY T.J v) p=orbD 1 T.Y p ∧
      orbD 1 (orbD 1 (nariaiComparisonY T.J v)) p=orbD 1 (orbD 1 T.Y) p:=by
  have e:=hSin p hp
  have z:S.V p=0:=by simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hp]
  constructor
  · rw [twist_hat_deriv T.J hv,T.dy]
    simp [e,twistY,z]
  have A:orbD 1 (nariaiComparisonY T.J v)=fun q=>6*T.J*(sin (v q))^3*orbD 1 v q:=
    funext fun q=>twist_hat_deriv T.J hv q 1
  have V0:=V_smooth S
  have B:orbD 1 T.Y=twistY S:=funext T.dy
  have sn:ContDiff ℝ ∞ (fun q=>sin (v q)):=contDiff_sin.comp hv
  rw [A,B,orbD_mul (contDiff_const.mul (sn.pow 3)) (orbD_smooth hv 1),
    orbD_mul contDiff_const (sn.pow 3),orbD_pow sn 3]
  have c:orbD 1 (fun _ :OrbitPlane=>6*T.J) p=0:=by simp [orbD]
  rw [c,e]
  unfold twistY
  rw [orbD_mul (V0.pow 2) (sinY_smooth.mul (jY_signed S).smooth),orbD_pow V0 2,z]
  norm_num

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
