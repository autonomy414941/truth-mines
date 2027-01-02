/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularLapseEquations
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonScalarLimit
import Mathlib.Tactic

/-! # Exact regular twist equation and target energy

The fourth-order regular profile of the actual twist converts its
native weighted conservation equation to the indicially regular
equation with coefficient `5 cot y` and mass term `-4W`.
The same profile gives both physical target components of the
twist gradient, including the fixed charge term of the given
orientation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def twistRegularPolar (J:ℝ) (W:OrbitPlane→ℝ) (p:OrbitPlane):ℝ :=
  6*J+4*Real.cos p.2*W p+Real.sin p.2*orbD 1 W p

def twistRegularBx (S:Space) (W:OrbitPlane→ℝ) (p:OrbitPlane):ℝ :=
  (1/2:ℝ)*Real.exp (-2*regularLogV S p)*(Real.sin p.2)^2*S.μ⁻¹*orbD 0 W p

def twistRegularBy (S:Space) (T:GlobalTwist S) (W:OrbitPlane→ℝ) (p:OrbitPlane):ℝ :=
  (1/2:ℝ)*Real.exp (-2*regularLogV S p)*Real.sin p.2*twistRegularPolar T.J W p

theorem referenceTwist_x (J:ℝ) (p:OrbitPlane):
    orbD 0 (referenceTwist J) p=0:=
  (sliceX_hasDeriv (referenceTwist_smooth J) p.1 p.2).unique
    (hasDerivAt_const p.1 (referenceTwist J p))

theorem regularTwist_first {S:Space} (T:GlobalTwist S) {W:OrbitPlane→ℝ}
    (Ws:ContDiff ℝ ∞ W)
    (eq:∀p,T.Y p=referenceTwist T.J p+(Real.sin p.2)^4*W p)
    (p:OrbitPlane):
    orbD 0 T.Y p=(Real.sin p.2)^4*orbD 0 W p ∧
    orbD 1 T.Y p=(Real.sin p.2)^3*twistRegularPolar T.J W p:=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have si0:orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0:=sineCoord_first 1 0 p
  have si1:orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2:=sineCoord_first 1 1 p
  rw [funext eq]
  constructor
  · rw [orbD_add (referenceTwist_smooth _) ((si.pow 4).mul Ws),
      orbD_mul (si.pow 4) Ws,orbD_pow si 4,referenceTwist_x,si0]
    ring
  · rw [orbD_add (referenceTwist_smooth _) ((si.pow 4).mul Ws),
      orbD_mul (si.pow 4) Ws,orbD_pow si 4,referenceTwist_y,si1]
    unfold twistRegularPolar
    norm_num
    ring

theorem regularTwist_polar_smooth (J:ℝ) {W:OrbitPlane→ℝ} (Ws:ContDiff ℝ ∞ W):
    ContDiff ℝ ∞ (twistRegularPolar J W):=by
  unfold twistRegularPolar
  exact (contDiff_const.add ((contDiff_const.mul (cosineCoord_smooth 1)).mul Ws)).add
    ((sineCoord_smooth 1).mul (orbD_smooth Ws 1))

theorem regularTwist_polar_rate (J:ℝ) {W:OrbitPlane→ℝ} (Ws:ContDiff ℝ ∞ W)
    (p:OrbitPlane):
    orbD 1 (twistRegularPolar J W) p =
      -4*Real.sin p.2*W p+5*Real.cos p.2*orbD 1 W p+
        Real.sin p.2*orbD 1 (orbD 1 W) p:=by
  have co:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.cos q.2):=cosineCoord_smooth 1
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have co1:orbD 1 (fun q:OrbitPlane=>Real.cos q.2) p= -Real.sin p.2:=cosineCoord_first 1 1 p
  have si1:orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2:=sineCoord_first 1 1 p
  have k:ContDiff ℝ ∞ (fun q:OrbitPlane=>(4:ℝ)*Real.cos q.2):=contDiff_const.mul co
  have c:orbD 1 (fun _ :OrbitPlane=>6*J) p=0:=by simp [orbD]
  have k1:orbD 1 (fun q:OrbitPlane=>4*Real.cos q.2) p=4*(-Real.sin p.2):=by
    rw [orbD_mul (F:=fun _=>4) (H:=fun q=>Real.cos q.2) contDiff_const co,co1]
    simp [orbD]
  unfold twistRegularPolar
  rw [orbD_add (F:=fun q=>6*J+(4*Real.cos q.2)*W q) (H:=fun q=>Real.sin q.2*orbD 1 W q)
    (contDiff_const.add (k.mul Ws)) (si.mul (orbD_smooth Ws 1)),
    orbD_add (F:=fun _=>6*J) (H:=fun q=>4*Real.cos q.2*W q) contDiff_const (k.mul Ws),
    orbD_mul k Ws,orbD_mul si (orbD_smooth Ws 1),c,k1,si1]
  ring

theorem regularTwist_second {S:Space} (T:GlobalTwist S) {W:OrbitPlane→ℝ}
    (Ws:ContDiff ℝ ∞ W)
    (eq:∀p,T.Y p=referenceTwist T.J p+(Real.sin p.2)^4*W p)
    {p:OrbitPlane}(hy:Real.sin p.2≠0):
    orbD 0 (orbD 0 T.Y) p=(Real.sin p.2)^4*orbD 0 (orbD 0 W) p ∧
    orbD 1 (orbD 1 T.Y) p-3*cotY p*orbD 1 T.Y p=
      (Real.sin p.2)^4*(orbD 1 (orbD 1 W) p+5*cotY p*orbD 1 W p-4*W p):=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have si0:orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0:=sineCoord_first 1 0 p
  have si1:orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2:=sineCoord_first 1 1 p
  have E0:orbD 0 T.Y=fun q=>(Real.sin q.2)^4*orbD 0 W q:=
    funext fun q=>(regularTwist_first T Ws eq q).1
  have E1:orbD 1 T.Y=fun q=>(Real.sin q.2)^3*twistRegularPolar T.J W q:=
    funext fun q=>(regularTwist_first T Ws eq q).2
  constructor
  · rw [E0,orbD_mul (si.pow 4) (orbD_smooth Ws 0),orbD_pow si 4,si0]
    ring
  · rw [E1,orbD_mul (si.pow 3) (regularTwist_polar_smooth T.J Ws),
      orbD_pow si 3,si1,regularTwist_polar_rate T.J Ws]
    unfold cotY
    norm_num
    field_simp [hy]
    ring

theorem regularTwist_target_energy {S:Space} (T:GlobalTwist S) {W:OrbitPlane→ℝ}
    (Ws:ContDiff ℝ ∞ W)
    (eq:∀p,T.Y p=referenceTwist T.J p+(Real.sin p.2)^4*W p)
    {p:OrbitPlane}(hp:p∈Exterior):
    twistEnergy S T p = (twistRegularBx S W p)^2+(twistRegularBy S T W p)^2:=by
  have hy:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have he:Real.exp (regularLogV S p)=S.v₀ p:=Real.exp_log (vProfile_pos S p)
  have hneg:Real.exp (-2*regularLogV S p)=(S.v₀ p)^(-2:ℤ):=by
    rw [show -2*regularLogV S p=-(regularLogV S p+regularLogV S p) by ring,
      Real.exp_neg,Real.exp_add,he]
    simp [zpow_neg,pow_two]
  unfold twistEnergy twistRegularBx twistRegularBy conformalDot
  change (S.μ⁻¹^2*(orbD 0 T.Y p*orbD 0 T.Y p)+orbD 1 T.Y p*orbD 1 T.Y p)/(4*S.V p^4)=_
  rw [(regularTwist_first T Ws eq p).1,(regularTwist_first T Ws eq p).2,hneg]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  simp only [show (-2:ℤ)= -(2:ℤ) by norm_num,zpow_neg,zpow_natCast]
  field_simp [hy,(vProfile_pos S p).ne']
  ring

def regularTwistResidual (S:Space) (T:GlobalTwist S) (W:OrbitPlane→ℝ) (p:OrbitPlane):ℝ :=
  conformalLaplacian S.μ W p+S.μ⁻¹^2*cotX p*orbD 0 W p+
    5*cotY p*orbD 1 W p-4*W p+
    S.μ⁻¹^2*(orbD 0 (regularRhoLog S) p-4*orbD 0 (regularLogV S) p)*orbD 0 W p+
    (orbD 1 (regularRhoLog S) p-4*orbD 1 (regularLogV S) p)*orbD 1 W p+
    (6*T.J+4*Real.cos p.2*W p)*(orbD 1 (regularRhoLog S) p-4*orbD 1 (regularLogV S) p)/Real.sin p.2

theorem regular_twist_equation {S:Space} (T:GlobalTwist S) {W:OrbitPlane→ℝ}
    (Ws:ContDiff ℝ ∞ W)
    (eq:∀p,T.Y p=referenceTwist T.J p+(Real.sin p.2)^4*W p)
    {p:OrbitPlane}(hp:p∈Exterior):
    regularTwistResidual S T W p=0:=by
  have hx:Real.sin p.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have hy:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have H:=TypeD.twist_equation_expanded S T p hp
  have u0:orbD 0 S.U p/S.U p=orbD 0 (regularLogU S) p+cotX p:=by
    rw [nativeU_sineExp]
    exact sineExp_ratio (regularLogU_smooth S) 0 0 hx
  have u1:orbD 1 S.U p/S.U p=orbD 1 (regularLogU S) p:=by
    rw [nativeU_sineExp]
    simpa using sineExp_ratio (regularLogU_smooth S) 0 1 (p:=p) hx
  have v0:orbD 0 S.V p/S.V p=orbD 0 (regularLogV S) p:=by
    rw [nativeV_sineExp]
    simpa using sineExp_ratio (regularLogV_smooth S) 1 0 (p:=p) hy
  have v1:orbD 1 S.V p/S.V p=orbD 1 (regularLogV S) p+cotY p:=by
    rw [nativeV_sineExp]
    exact sineExp_ratio (regularLogV_smooth S) 1 1 hy
  have y1:orbD 1 (orbD 1 T.Y) p =
      3*cotY p*orbD 1 T.Y p+(Real.sin p.2)^4*
        (orbD 1 (orbD 1 W) p+5*cotY p*orbD 1 W p-4*W p):=by
    linarith only [(regularTwist_second T Ws eq hy).2]
  have E:
      S.μ⁻¹^2*orbD 0 (orbD 0 T.Y) p+orbD 1 (orbD 1 T.Y) p+
      S.μ⁻¹^2*(orbD 0 S.U p/S.U p)*orbD 0 T.Y p+(orbD 1 S.U p/S.U p)*orbD 1 T.Y p-
      3*(S.μ⁻¹^2*(orbD 0 S.V p/S.V p)*orbD 0 T.Y p+(orbD 1 S.V p/S.V p)*orbD 1 T.Y p)=0:=by
    have h:
        S.μ⁻¹^2*orbD 0 (orbD 0 T.Y) p+orbD 1 (orbD 1 T.Y) p+
        S.μ⁻¹^2*(orbD 0 S.U p/S.U p)*orbD 0 T.Y p+(orbD 1 S.U p/S.U p)*orbD 1 T.Y p-
        3*(S.μ⁻¹^2*(orbD 0 S.V p/S.V p)*orbD 0 T.Y p+(orbD 1 S.V p/S.V p)*orbD 1 T.Y p)=
        lap S.μ T.Y p+dot S.μ S.U T.Y p/S.U p-3*dot S.μ S.V T.Y p/S.V p:=by
      unfold lap dot
      ring
    rw [h,H]
  rw [u0,u1,v0,v1,(regularTwist_second T Ws eq hy).1,y1,
    (regularTwist_first T Ws eq p).1,(regularTwist_first T Ws eq p).2] at E
  have K:(Real.sin p.2)^4*regularTwistResidual S T W p=0:=by
    unfold regularTwistResidual conformalLaplacian
    simp only [show dxConformal=orbD 0 by rfl,show dyConformal=orbD 1 by rfl]
    unfold regularRhoLog
    rw [orbD_add (regularLogU_smooth S) (regularLogV_smooth S),
      orbD_add (regularLogU_smooth S) (regularLogV_smooth S)]
    unfold twistRegularPolar at E
    unfold cotY at *
    field_simp [hy] at E ⊢
    linear_combination E
  exact (mul_eq_zero.mp K).resolve_left (pow_ne_zero _ hy)

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
