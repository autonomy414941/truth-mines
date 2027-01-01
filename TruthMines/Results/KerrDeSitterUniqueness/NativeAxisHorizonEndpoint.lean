/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonCrossing
import Mathlib.Tactic

/-! # Regular endpoint extension of an intrinsic minimizing crossing

The starting pole is a single point only in the collapsed metric.
Its actual coordinate representative is obtained from the regular
polar geodesic theorem. The other endpoint lies on a smooth reflected
horizon, where the genuine normal-chart continuation is transverse. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

private theorem root_endpoint_limit {γ β:ℝ→OrbitPlane}
    (hb:ContinuousAt β 0)
    (agree:∀ᶠ t in 𝓝[>] (0:ℝ),γ (t^2)=β t):
    Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (β 0)):=by
  have root:Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    have H:ContinuousAt Real.sqrt (0:ℝ):=Real.continuous_sqrt.continuousAt
    refine ⟨by simpa only [Real.sqrt_zero] using (H.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)),?_⟩
    have E:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
    exact E.mono fun s hs=>Real.sqrt_pos.2 hs
  have T:=hb.tendsto.comp (root.mono_right nhdsWithin_le_nhds)
  refine T.congr' ?_
  filter_upwards [root.eventually agree,self_mem_nhdsWithin] with t ht tp
  rw [Real.sq_sqrt (le_of_lt (show 0<t from tp))] at ht
  exact ht.symm

private theorem lower_polar_start_limit {μ L:ℝ}(hm:0<μ)(hL:0<L){F:Fields}{v a:OrbitPlane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (V:∀z:OrbitPlane,F.axial z=Real.sin z.2*v z)(A:F.conformal=a)
    (vp:∀z∈Dπ,0<v z)
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y))
    {γ:ℝ→OrbitPlane}
    (reg:∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t)
    (inside:MapsTo γ (Ioo 0 L) Exterior)
    (limY:Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0))
    (distance:∀t∈Ioo 0 L,finiteAreaDistance μ F Dπ (0,0) (γ t)=t)
    (unit:∀t∈Ioo 0 L,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 L,HasDerivAt (deriv γ) (conformalAcceleration μ F.k (γ t) (deriv γ t)) t):
    ∃x∈Ioo (0:ℝ) Real.pi,Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (x,0)):=by
  obtain ⟨x,_,β,hx,_,bs,b0,_,_,agree⟩:=
    native_lower_axis_endpoint hm hL vs as V A vp
      (fun x y=>(vr x y).1) (fun x y=>(ar x y).1)
      (fun x y=>(vr x y).2.1) (fun x y=>(ar x y).2.1)
      (fun x y=>(vr x y).2.2) (fun x y=>(ar x y).2.2)
      reg inside limY distance unit acc
  exact ⟨x,hx,b0 ▸ root_endpoint_limit bs.continuousAt agree⟩

theorem native_area_k_regular (S:Space)(T:GlobalTwist S):
    ContDiffOn ℝ ∞ (nativeAreaFields S T).k ((univ:Set ℝ)×ˢIoo 0 Real.pi):=by
  intro p hp
  have Vp:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (vProfile_pos S p)
  exact (S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log Vp.ne')).contDiffWithinAt

theorem native_area_k_left (S:Space)(T:GlobalTwist S)(x y:ℝ):
    (nativeAreaFields S T).k (2*0-x,y)=(nativeAreaFields S T).k (x,y):=by
  change S.a (2*0-x,y)+Real.log (S.V (2*0-x,y))=S.a (x,y)+Real.log (S.V (x,y))
  simp only [mul_zero,zero_sub,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  rw [(S.a_reflected x y).1,(S.v₀_reflected x y).1]

theorem native_area_k_right (S:Space)(T:GlobalTwist S)(x y:ℝ):
    (nativeAreaFields S T).k (2*Real.pi-x,y)=(nativeAreaFields S T).k (x,y):=by
  change S.a (2*Real.pi-x,y)+Real.log (S.V (2*Real.pi-x,y))=S.a (x,y)+Real.log (S.V (x,y))
  simp only [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  rw [(S.a_reflected x y).2.1,(S.v₀_reflected x y).2.1]

theorem native_axis_coordinate_limit (S:Space)(T:GlobalTwist S)
    {L c:ℝ}(hL:0<L)(hc:c=0∨c=Real.pi){γ:ℝ→OrbitPlane}
    (reg:∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t)
    (inside:MapsTo γ (Ioo 0 L) Exterior)
    (limY:Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 c))
    (distance:∀t∈Ioo 0 L,finiteAreaDistance S.μ (nativeAreaFields S T) Dπ (0,c) (γ t)=t)
    (unit:∀t∈Ioo 0 L,areaMetric S.μ (nativeAreaFields S T) (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 L,HasDerivAt (deriv γ)
      (conformalAcceleration S.μ (nativeAreaFields S T).k (γ t) (deriv γ t)) t):
    ∃x∈Ioo (0:ℝ) Real.pi,Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (x,c)):=by
  let F:=nativeAreaFields S T
  rcases hc with h|h
  · subst c
    exact lower_polar_start_limit S.μ_pos hL S.v₀_smooth S.a_smooth (F:=F) (fun _=>rfl) rfl
      (fun p _=>vProfile_pos S p)
      (fun x y=>⟨(S.v₀_reflected x y).1,(S.v₀_reflected x y).2.1,(S.v₀_reflected x y).2.2.1⟩)
      (fun x y=>⟨(S.a_reflected x y).1,(S.a_reflected x y).2.1,(S.a_reflected x y).2.2.1⟩)
      reg inside limY distance unit acc
  · subst c
    let γ' := fun t:ℝ=>verticalReflect Real.pi (γ t)
    let F':=reflectedAreaFields Real.pi F
    let v':=fun z:OrbitPlane=>S.v₀ (verticalReflect Real.pi z)
    let a':=fun z:OrbitPlane=>S.a (verticalReflect Real.pi z)
    have vs':ContDiff ℝ ∞ v':=S.v₀_smooth.comp (verticalReflect_smooth _)
    have as':ContDiff ℝ ∞ a':=S.a_smooth.comp (verticalReflect_smooth _)
    have V'(z:OrbitPlane):F'.axial z=Real.sin z.2*v' z:=by
      change S.V (verticalReflect Real.pi z)=_
      simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,verticalReflect,v',Real.sin_pi_sub]
    have A':F'.conformal=a':=rfl
    have vp'(z:OrbitPlane)(_hz:z∈Dπ):0<v' z:=vProfile_pos S _
    have vr'(x y:ℝ):v' (-x,y)=v' (x,y)∧v' (2*Real.pi-x,y)=v' (x,y)∧v' (x,-y)=v' (x,y):=by
      refine ⟨(S.v₀_reflected x (Real.pi-y)).1,(S.v₀_reflected x (Real.pi-y)).2.1,?_⟩
      change S.v₀ (x,Real.pi-(-y))=S.v₀ (x,Real.pi-y)
      rw [show Real.pi-(-y)=2*Real.pi-(Real.pi-y) by ring]
      exact (S.v₀_reflected x (Real.pi-y)).2.2.2
    have ar'(x y:ℝ):a' (-x,y)=a' (x,y)∧a' (2*Real.pi-x,y)=a' (x,y)∧a' (x,-y)=a' (x,y):=by
      refine ⟨(S.a_reflected x (Real.pi-y)).1,(S.a_reflected x (Real.pi-y)).2.1,?_⟩
      change S.a (x,Real.pi-(-y))=S.a (x,Real.pi-y)
      rw [show Real.pi-(-y)=2*Real.pi-(Real.pi-y) by ring]
      exact (S.a_reflected x (Real.pi-y)).2.2.2
    have inside':MapsTo γ' (Ioo 0 L) Exterior:=fun t ht=>
      ⟨(inside ht).1,sub_pos.mpr (inside ht).2.2,sub_lt_self _ (inside ht).2.1⟩
    have ylim':Tendsto (fun t=>(γ' t).2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [γ',verticalReflect] using (tendsto_const_nhds (x:=Real.pi)).sub limY
    have distance'(t:ℝ)(ht:t∈Ioo 0 L):finiteAreaDistance S.μ F' Dπ (0,0) (γ' t)=t:=
      ((reflect_nearest_distances S.μ F (γ t)).1).trans (distance t ht)
    let rev:=fun t:ℝ=>γ (L-t)
    have jets:=reverse_nearest_geodesic (F:=F) reg unit acc
    have kd(t:ℝ)(ht:t∈Ioo 0 L):DifferentiableAt ℝ F.k (rev t):=
      ((native_area_k_regular S T).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _,(inside (show L-t∈Ioo 0 L from ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)).2⟩)).differentiableAt (by simp)
    have jd:=reversed_reflected_geodesic (c:=Real.pi) (γ:=rev) (F:=F)
      (fun t ht=>(jets t ht).1) kd (fun t ht=>(jets t ht).2.1) (fun t ht=>(jets t ht).2.2)
    dsimp only at jd
    have eq:(fun s:ℝ=>verticalReflect Real.pi (rev (L-s)))=γ':=by
      funext s;dsimp [rev,γ'];rw [show L-(L-s)=s by ring]
    rw [eq] at jd
    obtain ⟨x,hx,lim⟩:=lower_polar_start_limit S.μ_pos hL vs' as' V' A' vp' vr' ar'
      (fun t ht=>(jd t ht).1) inside' ylim' distance'
      (fun t ht=>by rw [←congrFun eq t];exact (jd t ht).2.2.1)
      (fun t ht=>by rw [←congrFun eq t]; exact (jd t ht).2.2.2)
    have H:=((verticalReflect_smooth Real.pi).continuous.continuousAt (x:=(x,0))).tendsto.comp lim
    refine ⟨x,hx,?_⟩
    change Tendsto (fun t=>verticalReflect Real.pi (verticalReflect Real.pi (γ t))) _ (𝓝 (verticalReflect Real.pi (x,0))) at H
    rw [show (fun t=>verticalReflect Real.pi (verticalReflect Real.pi (γ t)))=γ from funext (fun t=>verticalReflect_involutive Real.pi (γ t))] at H
    simpa [verticalReflect] using H

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
