/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeNormalTrace
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonDisplacementODE
import Mathlib.Tactic

/-! # Actual twist trace after conformal gauge fixing

The zero target-frame variation is exactly the zero variation of
the physical twist potential. Taking its true normal derivative
at the two moving horizons gives the homogeneous first-order
displacement trace used by the kernel exclusion.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace JointRegularFamily

variable (F:JointRegularFamily)

def rawTwist (J:ℝ)(z:JointPoint):ℝ:=referenceTwist J z.2+(Real.sin z.2.2)^4*F.W z

theorem rawTwist_profile_smooth (J:ℝ):ContDiff ℝ ∞ (F.rawTwist J):=
  ((referenceTwist_smooth J).comp contDiff_snd).add
    (((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).pow 4).mul F.W_smooth)

theorem rawTwist_reflected (hrefl:F.ReflectedFamily)(J t:ℝ):IsReflectedEven2D (fun q=>F.rawTwist J (t,q)):=by
  intro x y
  unfold rawTwist
  obtain ⟨A0,Aπ,A1,A2⟩:=referenceTwist_reflected J x y
  obtain ⟨B0,Bπ,B1,B2⟩:=hrefl.W t x y
  simp only [A0,Aπ,A1,A2,B0,Bπ,B1,B2,Real.sin_neg,Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi,
    zero_mul,one_mul,zero_sub]
  rw [show (-Real.sin y)^4=(Real.sin y)^4 by ring]
  exact ⟨True.intro,True.intro,rfl,rfl⟩

theorem rawTwist_atNative (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t):
    (fun p=>F.rawTwist Q.J (t,p))=Q.Y:=by
  rw [←nativeRegularFields_twist S Q]
  funext p
  unfold rawTwist RegularTrialFields.twist
  rw [h.W_eq p]

theorem physicalTwist_moving (Λ J:ℝ):(F.physicalTarget Λ J).Y=F.rawTwist J∘F.movingCoordinate:=by
  funext z
  unfold physicalTarget rawTwist movingCoordinate Wm referenceTwist
  rfl

def physicalTwistVariation (S:Space)(L:RegularVariation)(p:OrbitPlane):ℝ:=2*(S.V p)^2*L.Z p

theorem moving_twist_rate_eq (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t):
    parameterRate ((F.physicalTarget S.Λ Q.J).Y) t=physicalTwistVariation S (F.regularVariation t):=by
  funext p
  have H:=jointSlice_time_rate ((F.physicalTwist_smooth S.Λ Q.J).differentiable (by simp) (t,p))
  have D:=((jointSlice_time_rate (F.Wm_smooth.differentiable (by simp) (t,p))).const_mul
    ((Real.sin p.2)^4)).const_add (referenceTwist Q.J p)
  have Y0:parameterRate (F.physicalTarget S.Λ Q.J).Y t p=(Real.sin p.2)^4*parameterRate F.Wm t p:=H.unique D
  rw [Y0]
  unfold physicalTwistVariation
  change _=2*(S.V p)^2*((1/2:ℝ)*Real.exp (-2*F.A (t,p))*(Real.sin p.2)^2*parameterRate F.Wm t p)
  rw [(F.atNative_scaled S Q h p).2.1,←nativeRegularFields_axial S Q]
  unfold RegularTrialFields.axial sineExp sineCoord
  rw [show -2*(nativeRegularFields S Q).a p=
      -((nativeRegularFields S Q).a p+(nativeRegularFields S Q).a p) by ring,Real.exp_neg,Real.exp_add]
  simp only [Fin.isValue,one_ne_zero,ite_false]
  field_simp [Real.exp_ne_zero _]


theorem moving_twist_normal (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily){x y:ℝ}(hx:x=0∨x=Real.pi):
    d S.μ 0 (physicalTwistVariation S (F.regularVariation t)) (x,y)=
      F.movingShift S.μ t x*d S.μ 0 (d S.μ 0 Q.Y) (x,y):=by
  rw [←F.moving_twist_rate_eq S Q h,F.physicalTwist_moving S.Λ Q.J]
  have D:=F.movingRate_normal S.μ S.μ_pos.ne' (F.rawTwist_profile_smooth Q.J) h.scale_one x y
    (reflected_normal_zero S.μ (F.rawTwist_profile_smooth Q.J) (F.rawTwist_reflected hrefl Q.J) hx y)
  rwa [F.rawTwist_atNative S Q h] at D

end JointRegularFamily

open JointRegularFamily

theorem native_regular_twistB (S:Space)(Q:GlobalTwist S)(i:Fin 2)(p:OrbitPlane):
    2*(S.V p)^2*translationRegularB S.μ (nativeRegularFields S Q) Q.J i p=d S.μ i Q.Y p:=by
  let F:=nativeRegularFields S Q
  rw [←nativeRegularFields_twist S Q,←nativeRegularFields_axial S Q]
  change 2*F.axial p^2*translationRegularB S.μ F Q.J i p=d S.μ i (F.twist Q.J) p
  have expEq:Real.exp (-2*F.a p)=(Real.exp (F.a p)*Real.exp (F.a p))⁻¹:=by
    rw [show -2*F.a p=-(F.a p+F.a p) by ring,Real.exp_neg,Real.exp_add]
  fin_cases i
  · change 2*F.axial p^2*(S.μ⁻¹*F.Bx p)=d S.μ 0 (F.twist Q.J) p
    rw [d0]
    change 2*F.axial p^2*(S.μ⁻¹*F.Bx p)=S.μ⁻¹*orbD 0 (F.twist Q.J) p
    rw [(F.twist_rates Q.J p).1]
    unfold RegularTrialFields.axial RegularTrialFields.Bx sineExp sineCoord
    rw [expEq]
    simp only [Fin.isValue,one_ne_zero,ite_false]
    field_simp [Real.exp_ne_zero _]
  · change 2*F.axial p^2*F.By Q.J p=d S.μ 1 (F.twist Q.J) p
    rw [d1]
    change _=orbD 1 (F.twist Q.J) p
    rw [(F.twist_rates Q.J p).2]
    unfold RegularTrialFields.axial RegularTrialFields.By sineExp sineCoord
    rw [expEq]
    simp only [Fin.isValue,one_ne_zero,ite_false]
    field_simp [Real.exp_ne_zero _]

theorem gauge_twist_rate_eq (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G):
    physicalTwistVariation S (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J)=
      gaugeDrift S.μ G Q.Y:=by
  funext p
  let F:=nativeRegularFields S Q
  change 2*(S.V p)^2*(G.u p*translationRegularB S.μ F Q.J 0 p+
    G.η p*translationRegularB S.μ F Q.J 1 p)=_
  calc _=G.u p*(2*(S.V p)^2*translationRegularB S.μ F Q.J 0 p)+
      G.η p*(2*(S.V p)^2*translationRegularB S.μ F Q.J 1 p):=by ring
    _=_:=by rw [native_regular_twistB S Q 0 p,native_regular_twistB S Q 1 p];rfl

theorem nativeGauge_twistNormal (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily)(G:ConformalGauge)
    (P:PolarGaugeFactor G){t:ℝ}(hn:F.AtNative S Q t)(hrefl:F.ReflectedFamily)
    (hcr:GaugeCR S.μ G closedOrbitRect2){x:ℝ}(hx:x=0∨x=Real.pi)
    (hZ:∀p∈Exterior,((F.regularVariation t).add
      (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J)).Z p=0):
    HorizonTwistNormalTrace S Q x (gaugeHorizonDisplacement S F G t x):=by
  let L:=F.regularVariation t
  let Lg:=regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J
  let V:=L.add Lg
  let δY:=physicalTwistVariation S V
  have δYs:ContDiff ℝ ∞ δY:=contDiff_const.mul ((V_smooth S).pow 2) |>.mul V.Z_smooth
  have δ0:∀p∈Exterior,δY p=0:=by
    intro p hp
    unfold δY physicalTwistVariation V
    rw [hZ p hp,mul_zero]
  have dd:∀p∈Exterior,d S.μ 0 δY p=0:=by
    intro p hp
    have E:δY=ᶠ[𝓝 p] fun _=>0:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
      exact δ0 q hq
    rw [d_local_eq S.μ 0 E]
    simp [d,TruthMines.Core.Geometry.Lorentzian.Ernst.directional_const]
  have ddAll:∀p∈closedOrbitRect2,d S.μ 0 δY p=0:=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      (regularVariation_d_smooth S.μ 0 δYs).continuous.continuousOn continuous_const.continuousOn dd
  have E:δY=fun q=>physicalTwistVariation S L q+physicalTwistVariation S Lg q:=by
    funext q
    unfold δY physicalTwistVariation V RegularVariation.add
    ring
  have Yx:∀y,d S.μ 0 Q.Y (x,y)=0:=by
    intro y
    have h:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
    rw [d0]
    change S.μ⁻¹*orbD 0 Q.Y (x,y)=0
    rw [reflected_derivativeX_zero Q.smooth Q.reflected h,mul_zero]
  have Yxy(y:ℝ):d S.μ 1 (d S.μ 0 Q.Y) (x,y)=0:=by
    have D:=sliceY_hasDeriv (regularVariation_d_smooth S.μ 0 Q.smooth) x y
    rw [funext Yx] at D
    exact D.unique (hasDerivAt_const y (0:ℝ))
  intro y hy
  have hx':x∈Icc (0:ℝ) Real.pi:=by rcases hx with H|H <;> simp [H,Real.pi_pos.le]
  have p0:(x,y)∈closedOrbitRect2:=⟨hx',Ioo_subset_Icc_self hy⟩
  have H:=ddAll (x,y) p0
  have Vs(V:RegularVariation):ContDiff ℝ ∞ (physicalTwistVariation S V):=
    (contDiff_const.mul ((V_smooth S).pow 2)).mul V.Z_smooth
  rw [E,d_sumTwo S.μ 0 (f:=physicalTwistVariation S L) (g:=physicalTwistVariation S Lg)
    ((Vs L).differentiable (by simp) (x,y)) ((Vs Lg).differentiable (by simp) (x,y))] at H
  change d S.μ 0 (physicalTwistVariation S (F.regularVariation t)) (x,y)+
    d S.μ 0 (physicalTwistVariation S (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J)) (x,y)=0 at H
  rw [F.moving_twist_normal S Q hn hrefl hx,gauge_twist_rate_eq S Q G P,
    gaugeDrift_d_commute S.μ G 0 Q.smooth.contDiffAt] at H
  unfold gaugeDrift at H
  rw [Yxy y,Yx y] at H
  have cr:d S.μ 0 G.η (x,y)= -d S.μ 1 G.u (x,y):=by
    have K:=(hcr (x,y) p0).2
    linarith
  rw [cr] at H
  unfold gaugeHorizonDisplacement
  have dD:deriv (fun z=>Real.cos x*(G.u (x,z)+F.movingShift S.μ t x)) y=
      Real.cos x*d S.μ 1 G.u (x,y):=
    (((sliceY_hasDeriv G.us x y).add_const (F.movingShift S.μ t x)).const_mul (Real.cos x)).deriv
  rw [dD]
  linear_combination Real.cos x*H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
