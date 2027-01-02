/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroModelTransport
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentModelRegularTwist
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentClockOrientation
import all TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
import Mathlib.Tactic

/-! The actual canonical model fields have equatorial parity.
The normalized Holder chart can therefore ignore either of the
two allowed polar orientations of a fixed-spin transition. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

theorem polar_u_equator {l a:ℝ}(C:PolarClock l a)(y:ℝ):
    Polar.u C (Real.pi-y)= -Polar.u C y:=by
  have H:=clock_reflected_speed_pair C C (fun t=>by simp [polarSpeed,Real.cos_pi_sub])
  have E:=H.2.1 y
  unfold Polar.u
  rw [E,Real.cos_pi_sub,neg_neg]

theorem polar_quotient_equator {l a:ℝ}(C:PolarClock l a)(y:ℝ):
    Polar.quotient C (Real.pi-y)=Polar.quotient C y:=by
  have H:=clock_reflected_speed_pair C C (fun t=>by simp [polarSpeed,Real.cos_pi_sub])
  exact (H.2.2 y).symm

theorem polar_delta_equator {l a:ℝ}(C:PolarClock l a)(y:ℝ):
    Polar.δ C (Real.pi-y)=Polar.δ C y:=by
  unfold Polar.δ
  rw [polar_u_equator,neg_sq]

/-- Equatorial parity of the true native regular trial fields. -/
def EquatorialRegular (S:Space)(T:GlobalTwist S):Prop:=
  (∀x y,(nativeRegularFields S T).r (x,Real.pi-y)=(nativeRegularFields S T).r (x,y))∧
  (∀x y,(nativeRegularFields S T).a (x,Real.pi-y)=(nativeRegularFields S T).a (x,y))∧
  (∀x y,(nativeRegularFields S T).b (x,Real.pi-y)=(nativeRegularFields S T).b (x,y))∧
  (∀x y,(nativeRegularFields S T).W (x,Real.pi-y)= -(nativeRegularFields S T).W (x,y))

theorem equatorialRegular_of_profiles (S:Space)(T:GlobalTwist S)
    (hu:∀x y,S.u₀ (x,Real.pi-y)=S.u₀ (x,y))
    (hv:∀x y,S.v₀ (x,Real.pi-y)=S.v₀ (x,y))
    (ha:∀x y,S.a (x,Real.pi-y)=S.a (x,y))
    (hY:∀x y,T.Y (x,Real.pi-y)= -T.Y (x,y)):
    EquatorialRegular S T:=by
  let F:=nativeRegularFields S T
  refine ⟨?_,?_,ha,?_⟩
  · intro x y
    change Real.log (S.u₀ (x,Real.pi-y))+Real.log (S.v₀ (x,Real.pi-y))=_
    rw [hu,hv]
    rfl
  · intro x y
    change Real.log (S.v₀ (x,Real.pi-y))=_
    rw [hv]
    rfl
  · intro x y
    have E(p:OrbitPlane)(hp:Real.sin p.2≠0):
        F.W (p.1,Real.pi-p.2)= -F.W p:=by
      have h:T.Y (p.1,Real.pi-p.2)= -T.Y p:=hY p.1 p.2
      rw [←nativeRegularFields_twist S T] at h
      change F.twist T.J (p.1,Real.pi-p.2)= -F.twist T.J p at h
      unfold RegularTrialFields.twist referenceTwist at h
      simp only [Real.sin_pi_sub,Real.cos_pi_sub] at h
      apply mul_left_cancel₀ (pow_ne_zero 4 hp)
      linear_combination h
    have h1:Continuous (fun p:OrbitPlane=>F.W (p.1,Real.pi-p.2)):=
      F.W_smooth.continuous.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
    exact eq_all_y h1 F.W_smooth.continuous.neg E (x,y)

namespace Kerr

variable (P:SubextremalKerrDeSitterParams)(C:RadialClock P)(D:AngleClock P)

theorem sig_equator (x y:ℝ):sig P C D (x,Real.pi-y)=sig P C D (x,y):=by
  simp [sig,r,u,polar_u_equator]
theorem A_equator (x y:ℝ):A P C D (x,Real.pi-y)=A P C D (x,y):=by
  simp [A,R,Δu,Δr,r,u,polar_u_equator,polar_delta_equator]
theorem u₀_equator (x y:ℝ):u₀ P C D (x,Real.pi-y)=u₀ P C D (x,y):=by
  simp [u₀,Δu,polar_delta_equator,sig_equator,A_equator]
theorem v₀_equator (x y:ℝ):v₀ P C D (x,Real.pi-y)=v₀ P C D (x,y):=by
  simp [v₀,polar_quotient_equator,sig_equator,A_equator]
theorem a_equator (x y:ℝ):a P C D (x,Real.pi-y)=a P C D (x,y):=by
  simp [a,sig_equator]

theorem equatorialRegular (hEin:∀q∈exteriorRectDomain4,∀i j,
    ricci4 (modelMetric P C D) q i j=P.Λ*modelMetric P C D q i j)
    (T:GlobalTwist (realized P C D hEin)):
    EquatorialRegular (realized P C D hEin) T:=by
  apply equatorialRegular_of_profiles _ T (u₀_equator P C D) (v₀_equator P C D) (a_equator P C D)
  intro x y
  rw [twist_closed_algebra P C D hEin T]
  change -2*T.J*komarPrimitive (r P C (x,Real.pi-y)) P.a (u P D (x,Real.pi-y))=
    -(-2*T.J*komarPrimitive (r P C (x,y)) P.a (u P D (x,y)))
  simp [komarPrimitive,r,u,polar_u_equator]
  ring

end Kerr

namespace Nariai

variable (Q:KerrNariaiParams)(C:AngleClock Q)

theorem sig_equator (y:ℝ):sig Q C (Real.pi-y)=sig Q C y:=by
  simp [sig,u,polar_u_equator]
theorem u₀_equator (x y:ℝ):u₀ Q C (x,Real.pi-y)=u₀ Q C (x,y):=by
  simp [u₀,uP,sig_equator]
theorem v₀_equator (x y:ℝ):v₀ Q C (x,Real.pi-y)=v₀ Q C (x,y):=by
  simp [v₀,vP,sig_equator,Δu,polar_delta_equator,polar_quotient_equator]
theorem a_equator (x y:ℝ):a Q C (x,Real.pi-y)=a Q C (x,y):=by
  simp [a,aP,sig_equator]

theorem equatorialRegular (hEin:∀q∈exteriorRectDomain4,∀i j,
    ricci4 (modelMetric Q C) q i j=Q.Λ*modelMetric Q C q i j)
    (T:GlobalTwist (realized Q C hEin)):
    EquatorialRegular (realized Q C hEin) T:=by
  apply equatorialRegular_of_profiles _ T (u₀_equator Q C) (v₀_equator Q C) (a_equator Q C)
  intro x y
  rw [twist_closed_algebra Q C hEin T]
  simp [komarPrimitive,polar_u_equator]
  ring

end Nariai

theorem swap_equatorialRegular (S:Space)(T:GlobalTwist S)(Q:GlobalTwist (HorizonReversal.swap S))
    (h:EquatorialRegular S T):EquatorialRegular (HorizonReversal.swap S) Q:=by
  obtain ⟨hr,ha,hb,hW⟩:=h
  have hR(x y:ℝ):(nativeRegularFields (HorizonReversal.swap S) Q).r (x,y)=
      (nativeRegularFields S T).r (Real.pi-x,y):=rfl
  have hA(x y:ℝ):(nativeRegularFields (HorizonReversal.swap S) Q).a (x,y)=
      (nativeRegularFields S T).a (Real.pi-x,y):=rfl
  have hB(x y:ℝ):(nativeRegularFields (HorizonReversal.swap S) Q).b (x,y)=
      (nativeRegularFields S T).b (Real.pi-x,y):=rfl
  let V:=fun p:OrbitPlane=> -(nativeRegularFields S T).W (HorizonReversal.orbitRev p)
  have hV:Continuous V:=((nativeRegularFields S T).W_smooth.continuous.comp
    HorizonReversal.orbitRev_smooth.continuous).neg
  have hYT(p:OrbitPlane):T.Y p=referenceTwist T.J p+(sin p.2)^4*(nativeRegularFields S T).W p:=
    (congrFun (nativeRegularFields_twist S T) p).symm
  have hYQ(p:OrbitPlane):Q.Y p=referenceTwist Q.J p+(sin p.2)^4*(nativeRegularFields (HorizonReversal.swap S) Q).W p:=
    (congrFun (nativeRegularFields_twist _ Q) p).symm
  have hQV(p:OrbitPlane):Q.Y p=referenceTwist Q.J p+(sin p.2)^4*V p:=
    swap_regular_twist_algebra S T Q hYT p
  have hW'(x y:ℝ):(nativeRegularFields (HorizonReversal.swap S) Q).W (x,y)=
      -(nativeRegularFields S T).W (Real.pi-x,y):=
    congrFun (continuous_fourth_twist_unique Q (nativeRegularFields (HorizonReversal.swap S) Q).W_smooth.continuous
      hV hYQ hQV) (x,y)
  exact ⟨fun x y=>by rw [hR,hR,hr],fun x y=>by rw [hA,hA,ha],fun x y=>by rw [hB,hB,hb],
    fun x y=>by rw [hW',hW',hW]⟩

/-- Exact actual transition transport to any true equatorially
symmetric model with the same nonzero signed charge. -/
theorem equatorial_chart_transport {S R:Space}{I:Transition.Between S R}(E:Transition.Extension I)
    (T:GlobalTwist S)(Q:GlobalTwist R)(hJ:T.J=Q.J)(hJne:T.J≠0)
    (h:EquatorialRegular R Q):
    TimeScale.meanZeroHolderChart S T=TimeScale.meanZeroHolderChart R Q:=
  Transition.meanZeroHolderChart_eq_of_transition E T Q hJ hJne h.1 h.2.1 h.2.2.1 h.2.2.2

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
