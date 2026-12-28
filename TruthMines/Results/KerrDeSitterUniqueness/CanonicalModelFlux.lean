module

public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalFluxModel
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKerrEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
import Mathlib.Tactic

/-! # True flux ratio of the realized Kerr--de Sitter and Nariai models

The surface gravities here are the derivatives of the actual lapse
in the positive smooth conformal chart, not unconstrained numerical
fields in a reduced data record. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
namespace TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux

def fluxLeft(S:Space):ℝ:=surfaceGravityProfile S (0,0)*S.horizonAreaLeft
def fluxRight(S:Space):ℝ:=surfaceGravityProfile S (Real.pi,0)*S.horizonAreaRight
def actualRatio(S:Space):ℝ:=fluxLeft S/fluxRight S

theorem fluxLeft_pos(S:Space):0<fluxLeft S:=mul_pos (surfaceGravityProfile_pos S _) (horizonArea_pos S 0)
theorem fluxRight_pos(S:Space):0<fluxRight S:=mul_pos (surfaceGravityProfile_pos S _) (horizonArea_pos S Real.pi)
theorem actualRatio_pos(S:Space):0<actualRatio S:=div_pos (fluxLeft_pos S) (fluxRight_pos S)

namespace Kerr

variable (P:SubextremalKerrDeSitterParams)(C:RadialClock P)(D:Kerr.AngleClock P)

private theorem gravity_at_zero_delta(x:ℝ)(h:Kerr.Δr P C (x,0)=0):
    surfaceGravityProfile (Kerr.realized P C D (Kerr.model_einstein P C D)) (x,0)=
      Radial.rootQuot P C x/(clockScale C*Kerr.xi P*Kerr.R P C (x,0)):=by
  let p:OrbitPlane:=(x,0)
  have e:Kerr.A P C D p=(Kerr.R P C p)^2*Kerr.Δu P D p:=by
    unfold Kerr.A
    change _=_ at h
    rw [show Kerr.Δr P C p=0 from h]
    ring
  have rp:=Kerr.R_pos P C p
  have dp:=Kerr.Δu_pos P D p
  have sp:=Kerr.sig_pos P C D p
  have rs:Real.sqrt (Kerr.A P C D p)=Kerr.R P C p*Real.sqrt (Kerr.Δu P D p):=by
    rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq rp.le]
  change Kerr.u₀ P C D p*Real.exp (-(Kerr.a P C D p))*(Kerr.μ P C D)⁻¹=_
  unfold Kerr.u₀ Kerr.a Kerr.μ
  rw [Real.exp_neg,Real.exp_log (mul_pos (clockScale_pos D) (Real.sqrt_pos_of_pos sp)),rs]
  field_simp [(clockScale_pos C).ne',(clockScale_pos D).ne',(Kerr.xi_pos P).ne',rp.ne',
    (Real.sqrt_pos_of_pos dp).ne',(Real.sqrt_pos_of_pos sp).ne']
  change Radial.rootQuot P C x=Kerr.R P C p*Radial.rootQuot P C x/Kerr.R P C p
  field_simp [rp.ne']

private theorem rootQuot_left:
    Radial.rootQuot P C 0=(P.r_c-P.r_b)/2*clockScale C*
      ((P.Λ/3)*(P.r_b-P.r_m)*(2*P.r_b+P.r_m+P.r_c)):=by
  unfold Radial.rootQuot
  rw [clockSineQuot_zero,clockAngle_zero]
  have e:Radial.speed P 0^2=(P.Λ/3)*(P.r_b-P.r_m)*(2*P.r_b+P.r_m+P.r_c):=by
    unfold Radial.speed angleSpeed
    rw [Real.sq_sqrt (Radial.speed_radicand_pos P 0).le]
    have h:angleR P.r_b P.r_c 0=P.r_b:=by unfold angleR;norm_num;ring
    rw [h]
    ring
  calc
    _=(P.r_c-P.r_b)/2*clockScale C*(Radial.speed P 0)^2:=by ring
    _=_:=by rw [e]

private theorem rootQuot_right:
    Radial.rootQuot P C Real.pi=(P.r_c-P.r_b)/2*clockScale C*
      ((P.Λ/3)*(P.r_c-P.r_m)*(2*P.r_c+P.r_m+P.r_b)):=by
  unfold Radial.rootQuot
  rw [clockSineQuot_pi,clockAngle_pi]
  have e:Radial.speed P Real.pi^2=(P.Λ/3)*(P.r_c-P.r_m)*(2*P.r_c+P.r_m+P.r_b):=by
    unfold Radial.speed angleSpeed
    rw [Real.sq_sqrt (Radial.speed_radicand_pos P Real.pi).le]
    have h:angleR P.r_b P.r_c Real.pi=P.r_c:=by unfold angleR;norm_num
    rw [h]
    ring
  calc
    _=(P.r_c-P.r_b)/2*clockScale C*(Radial.speed P Real.pi)^2:=by ring
    _=_:=by rw [e]

theorem actual_fluxLeft:
    fluxLeft (Kerr.realized P C D (Kerr.model_einstein P C D))=
      (4*Real.pi)*((P.r_c-P.r_b)/2)*((P.Λ/3)*(P.r_b-P.r_m)*(2*P.r_b+P.r_m+P.r_c))/(Kerr.xi P)^2:=by
  have h:Kerr.Δr P C (0,0)=0:=by unfold Kerr.Δr Kerr.r;rw [Radial.r_zero,P.root_b]
  unfold fluxLeft
  rw [gravity_at_zero_delta P C D 0 h,Kerr.area_left,rootQuot_left P C]
  have e:Kerr.R P C (0,0)=P.r_b^2+P.a^2:=by unfold Kerr.R Kerr.r;rw [Radial.r_zero]
  rw [e]
  change _*(4*Real.pi*(P.r_b^2+P.a^2)/Kerr.xi P)=_
  have p0:P.r_b^2+P.a^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos (Radial.rb_pos P)) (sq_nonneg _)).ne'
  field_simp [p0,(clockScale_pos C).ne',(Kerr.xi_pos P).ne']

theorem actual_fluxRight:
    fluxRight (Kerr.realized P C D (Kerr.model_einstein P C D))=
      (4*Real.pi)*((P.r_c-P.r_b)/2)*((P.Λ/3)*(P.r_c-P.r_m)*(2*P.r_c+P.r_m+P.r_b))/(Kerr.xi P)^2:=by
  have h:Kerr.Δr P C (Real.pi,0)=0:=by unfold Kerr.Δr Kerr.r;rw [Radial.r_pi,P.root_c]
  unfold fluxRight
  rw [gravity_at_zero_delta P C D Real.pi h,Kerr.area_right,rootQuot_right P C]
  have e:Kerr.R P C (Real.pi,0)=P.r_c^2+P.a^2:=by unfold Kerr.R Kerr.r;rw [Radial.r_pi]
  rw [e]
  change _*(4*Real.pi*(P.r_c^2+P.a^2)/Kerr.xi P)=_
  have p0:P.r_c^2+P.a^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos (Radial.rc_pos P)) (sq_nonneg _)).ne'
  field_simp [p0,(clockScale_pos C).ne',(Kerr.xi_pos P).ne']

theorem actual_model_ratio:
    actualRatio (Kerr.realized P C D (Kerr.model_einstein P C D))=
      rootFluxRatio (P.r_b/P.r_c) (P.r_m/P.r_c):=by
  have rc:0<P.r_c:=Radial.rc_pos P
  have rm:0≤P.r_m:=P.r_m_nonneg
  have rb:0<P.r_b:=Radial.rb_pos P
  have dx:0<P.r_c-P.r_b:=sub_pos.mpr P.r_b_lt_r_c
  have dm:0<P.r_c-P.r_m:=sub_pos.mpr (P.r_m_lt_r_b.trans P.r_b_lt_r_c)
  have ds:0<2*P.r_c+P.r_m+P.r_b:=by positivity
  have h:1-P.r_m/P.r_c≠0:=(by
    apply ne_of_gt
    exact sub_pos.mpr ((div_lt_one rc).2 (P.r_m_lt_r_b.trans P.r_b_lt_r_c)))
  have k:2+P.r_b/P.r_c+P.r_m/P.r_c≠0:=by
    have br:0≤P.r_b/P.r_c:=div_nonneg rb.le rc.le
    have mr:0≤P.r_m/P.r_c:=div_nonneg rm rc.le
    positivity
  unfold actualRatio rootFluxRatio
  rw [actual_fluxLeft,actual_fluxRight]
  field_simp [rc.ne',Real.pi_pos.ne',dx.ne',dm.ne',ds.ne',P.Λ_pos.ne',(Kerr.xi_pos P).ne',h,k]
  ring

end Kerr

namespace Nariai
variable (Q:KerrNariaiParams)(C:Nariai.AngleClock Q)

theorem actual_model_ratio:
    actualRatio (Nariai.realized Q C (Nariai.model_einstein Q C))=1:=by
  let S:=Nariai.realized Q C (Nariai.model_einstein Q C)
  have h:surfaceGravityProfile S (0,0)=surfaceGravityProfile S (Real.pi,0):=rfl
  unfold actualRatio fluxLeft fluxRight
  change (surfaceGravityProfile S (0,0)*S.horizonAreaLeft)/(surfaceGravityProfile S (Real.pi,0)*S.horizonAreaRight)=1
  rw [h,Nariai.area_left,Nariai.area_right]
  exact div_self (by
    have hpos:=surfaceGravityProfile_pos S (Real.pi,0)
    have apos:0<Q.horizonArea:=by rw [←Nariai.area_right Q C (Nariai.model_einstein Q C)];exact horizonArea_pos S Real.pi
    positivity)

end Nariai
end TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux
