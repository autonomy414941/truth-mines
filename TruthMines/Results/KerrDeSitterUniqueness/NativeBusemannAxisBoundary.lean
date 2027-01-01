/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisFormula
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import Mathlib.Tactic

/-! # The continuous axis value of the true Busemann comparison

The regular side expressions agree with the actual Busemann
quantity throughout the positive angular band. Their local
smoothness and elementary-flatness boundary value give a single
continuous extension on the closed orbit rectangle and uniform
convergence to four at both axes. Away from the axes the extension
is smooth and retains the actual horizon reflections. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

/-- Extension with the elementary-flatness value on both polar rods. -/
def nativeBusemannF (S:Space)(T:GlobalTwist S)(z:OrbitPlane):ℝ:=
  if z.2=0 ∨ z.2=Real.pi then 4 else nativeBusemannRawF S T z

theorem nativeBusemannF_axis (S:Space)(T:GlobalTwist S)(x:ℝ):
    nativeBusemannF S T (x,0)=4 ∧ nativeBusemannF S T (x,Real.pi)=4:=by
  simp [nativeBusemannF]

theorem nativeBusemannF_eq_raw (S:Space)(T:GlobalTwist S){z:OrbitPlane}
    (hy:z.2∈Ioo 0 Real.pi):
    nativeBusemannF S T z=nativeBusemannRawF S T z:=by
  simp [nativeBusemannF,hy.1.ne',hy.2.ne]

private theorem positiveV_of_angle (S:Space){z:OrbitPlane}(hy:z.2∈Ioo 0 Real.pi):0<S.V z:=by
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S z)

private theorem side_denom_north {y:ℝ}(hy:0≤y)(hp:y<Real.pi):
    1+relativeAxisSign true*Real.cos y≠0:=by
  have h:=Real.cos_lt_cos_of_nonneg_of_le_pi hy (le_refl Real.pi) hp
  rw [Real.cos_pi] at h
  simp [relativeAxisSign]
  linarith

private theorem side_denom_south {y:ℝ}(hy:0<y)(hp:y≤Real.pi):
    1+relativeAxisSign false*Real.cos y≠0:=by
  have h:=Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) hp hy
  rw [Real.cos_zero] at h
  simp [relativeAxisSign]
  linarith

private theorem opposite_radicand_north (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {z:OrbitPlane}(hy:0≤z.2)(hp:z.2<Real.pi):
    0<(S.V z)^4+(T.Y z-relativeAxisTwistValue T (!true))^2:=by
  rcases hy.eq_or_lt with h|h
  · rw [show z=(z.1,0) from Prod.ext rfl h.symm,T.axisLeft]
    change 0 < (S.V (z.1,0))^4 + (-4*T.J-(-4*T.J*(-1)))^2
    have hd:-4*T.J-(-4*T.J*(-1))≠0:=by
      intro E
      apply hJ
      linarith
    positivity
  · have hv:=positiveV_of_angle S (show z.2∈Ioo 0 Real.pi from ⟨h,hp⟩)
    positivity

private theorem opposite_radicand_south (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {z:OrbitPlane}(hy:0<z.2)(hp:z.2≤Real.pi):
    0<(S.V z)^4+(T.Y z-relativeAxisTwistValue T (!false))^2:=by
  rcases hp.eq_or_lt with h|h
  · rw [show z=(z.1,Real.pi) from Prod.ext rfl h,T.axisRight]
    change 0 < (S.V (z.1,Real.pi))^4 + (4*T.J-(-4*T.J*1))^2
    have hd:4*T.J-(-4*T.J*1)≠0:=by
      intro E
      apply hJ
      linarith
    positivity
  · have hv:=positiveV_of_angle S (show z.2∈Ioo 0 Real.pi from ⟨hy,h⟩)
    positivity

theorem nativeBusemannF_eq_regular_north (S:Space)(T:GlobalTwist S)
    {z:OrbitPlane}(hz:z∈closedOrbitRect2)(hy:z.2<Real.pi):
    nativeBusemannF S T z=nativeBusemannRegularF S T true z:=by
  rcases hz.2.1.eq_or_lt with h|h
  · have E:z=(z.1,0):=Prod.ext rfl h.symm
    have X:=nativeBusemannRegularF_axis S T true z.1 hz.1
    rw [E]
    exact (nativeBusemannF_axis S T z.1).1.trans (by simpa using X.symm)
  · rw [nativeBusemannF_eq_raw S T ⟨h,hy⟩]
    exact nativeBusemannRawF_eq_regular S T true (positiveV_of_angle S ⟨h,hy⟩)

theorem nativeBusemannF_eq_regular_south (S:Space)(T:GlobalTwist S)
    {z:OrbitPlane}(hz:z∈closedOrbitRect2)(hy:0<z.2):
    nativeBusemannF S T z=nativeBusemannRegularF S T false z:=by
  rcases hz.2.2.eq_or_lt with h|h
  · have E:z=(z.1,Real.pi):=Prod.ext rfl h
    have X:=nativeBusemannRegularF_axis S T false z.1 hz.1
    rw [E]
    exact (nativeBusemannF_axis S T z.1).2.trans (by simpa using X.symm)
  · rw [nativeBusemannF_eq_raw S T ⟨hy,h⟩]
    exact nativeBusemannRawF_eq_regular S T false (positiveV_of_angle S ⟨hy,h⟩)

theorem nativeBusemannF_continuousOn (S:Space)(T:GlobalTwist S)(hJ:T.J≠0):
    ContinuousOn (nativeBusemannF S T) closedOrbitRect2:=by
  intro z hz
  rcases hz.2.2.eq_or_lt with h|h
  · have hy:0<z.2:=h.symm ▸ Real.pi_pos
    have hs:=nativeBusemannRegularF_smoothAt S T false
      (side_denom_south hy hz.2.2) (opposite_radicand_south S T hJ hy hz.2.2)
    have he: nativeBusemannRegularF S T false =ᶠ[𝓝[closedOrbitRect2] z] nativeBusemannF S T:=by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hy)] with w hw hwy
      exact (nativeBusemannF_eq_regular_south S T hw hwy).symm
    change Tendsto (nativeBusemannF S T) (𝓝[closedOrbitRect2] z) (𝓝 (nativeBusemannF S T z))
    rw [nativeBusemannF_eq_regular_south S T hz hy]
    exact (hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he
  · have hs:=nativeBusemannRegularF_smoothAt S T true
      (side_denom_north hz.2.1 h) (opposite_radicand_north S T hJ hz.2.1 h)
    have he: nativeBusemannRegularF S T true =ᶠ[𝓝[closedOrbitRect2] z] nativeBusemannF S T:=by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)] with w hw hwy
      exact (nativeBusemannF_eq_regular_north S T hw hwy).symm
    change Tendsto (nativeBusemannF S T) (𝓝[closedOrbitRect2] z) (𝓝 (nativeBusemannF S T z))
    rw [nativeBusemannF_eq_regular_north S T hz h]
    exact (hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he

theorem nativeBusemannF_uniform_axis_limit (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    (ε:ℝ)(hε:0<ε):
    ∃δ>0,∀x∈Icc 0 Real.pi,∀y∈Icc 0 Real.pi,
      (y<δ→|nativeBusemannF S T (x,y)-4|<ε) ∧
      (Real.pi-y<δ→|nativeBusemannF S T (x,y)-4|<ε):=by
  have hc:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,H⟩:=Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (nativeBusemannF_continuousOn S T hJ)) ε hε
  refine ⟨δ,hδ,fun x hx y hy=>⟨?_,?_⟩⟩
  · intro h
    have E:=H (x,y) (show (x,y)∈closedOrbitRect2 from ⟨hx,hy⟩)
      (x,0) (show (x,0)∈closedOrbitRect2 from ⟨hx,⟨le_rfl,Real.pi_pos.le⟩⟩)
      (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hy.1,max_eq_right hy.1] using h)
    rwa [(nativeBusemannF_axis S T x).1,Real.dist_eq] at E
  · intro h
    have E:=H (x,y) (show (x,y)∈closedOrbitRect2 from ⟨hx,hy⟩)
      (x,Real.pi) (show (x,Real.pi)∈closedOrbitRect2 from ⟨hx,⟨Real.pi_pos.le,le_rfl⟩⟩)
      (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.2),
        neg_sub,max_eq_right (sub_nonneg.mpr hy.2)] using h)
    rwa [(nativeBusemannF_axis S T x).2,Real.dist_eq] at E

theorem nativeBusemannF_smoothAt_band (S:Space)(T:GlobalTwist S){z:OrbitPlane}
    (hy:z.2∈Ioo 0 Real.pi):
    ContDiffAt ℝ ∞ (nativeBusemannF S T) z:=by
  have hv:=positiveV_of_angle S hy
  have hOpp:0<(S.V z)^4+(T.Y z-relativeAxisTwistValue T (!true))^2:=by positivity
  apply (nativeBusemannRegularF_smoothAt S T true
    (side_denom_north hy.1.le hy.2) hOpp).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually (lt_mem_nhds hy.1),
    continuous_snd.continuousAt.tendsto.eventually (gt_mem_nhds hy.2)] with w h1 h2
  rw [nativeBusemannF_eq_raw S T ⟨h1,h2⟩]
  exact nativeBusemannRawF_eq_regular S T true (positiveV_of_angle S ⟨h1,h2⟩)


private theorem selfDot_horizon_reflections (μ:ℝ){f:OrbitPlane→ℝ}
    (hf:ContDiff ℝ ∞ f)(hL:∀x y,f (-x,y)=f (x,y))
    (hR:∀x y,f (2*Real.pi-x,y)=f (x,y))(x y:ℝ):
    conformalDot μ f f (-x,y)=conformalDot μ f f (x,y) ∧
    conformalDot μ f f (2*Real.pi-x,y)=conformalDot μ f f (x,y):=by
  have l0:orbD 0 f (-x,y)= -orbD 0 f (x,y):=by
    simpa using orbD_signX hf 1 (fun x y=>by simpa using hL x y) 0 x y
  have l1:orbD 1 f (-x,y)=orbD 1 f (x,y):=by
    simpa using orbD_signX hf 1 (fun x y=>by simpa using hL x y) 1 x y
  have hp:Function.Periodic f (2*Real.pi,0):=by
    intro z
    change f (z.1+2*Real.pi,z.2+0)=f z
    rw [add_zero,show z.1+2*Real.pi=2*Real.pi-(-z.1) by ring,hR,hL]
  have right_eq(i:OrbitSlot):orbD i f (2*Real.pi-x,y)=orbD i f (-x,y):=by
    have H:=orbD_periodicX hf hp i (-x,y)
    change orbD i f (-x+2*Real.pi,y+0)=_ at H
    rwa [show -x+2*Real.pi=2*Real.pi-x by ring,add_zero] at H
  have h0:=right_eq 0
  have h1:=right_eq 1
  simp only [dot_eq_dsum μ,Fin.sum_univ_two,d0,d1,
      show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl,h0,h1,l0,l1]
  constructor <;> ring

/-- Smooth even reflection across each genuine horizon, away from
the axes. The derivatives in the energy are transformed with the
actual sign of the reflected coordinate, not treated as scalar
even fields. -/
theorem nativeBusemannF_horizon_reflections (S:Space)(T:GlobalTwist S)(x y:ℝ)
    (hy:y∈Ioo 0 Real.pi):
    nativeBusemannF S T (-x,y)=nativeBusemannF S T (x,y) ∧
    nativeBusemannF S T (2*Real.pi-x,y)=nativeBusemannF S T (x,y):=by
  have hVL(x y:ℝ):S.V (-x,y)=S.V (x,y):=by
    simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,(S.v₀_reflected x y).1]
  have hVR(x y:ℝ):S.V (2*Real.pi-x,y)=S.V (x,y):=by
    simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,(S.v₀_reflected x y).2.1]
  have hdV:=selfDot_horizon_reflections S.μ (V_smooth S) hVL hVR x y
  have hdY:=selfDot_horizon_reflections S.μ T.smooth T.reflectX T.reflectRight x y
  have raw(z:OrbitPlane)(hz:z.2∈Ioo 0 Real.pi):
      nativeBusemannF S T z=
      (Real.exp (-2*S.a z)/(S.V z)^4*
        (4*conformalDot S.μ S.V S.V z+conformalDot S.μ T.Y T.Y z/(S.V z)^2))*
        (S.V z/Real.sqrt ((S.V z)^4+(T.Y z-relativeAxisTwistValue T true)^2)+
         S.V z/Real.sqrt ((S.V z)^4+(T.Y z-relativeAxisTwistValue T false)^2))⁻¹^4:=by
    rw [nativeBusemannF_eq_raw S T hz,nativeBusemannRawF,nativeBusemann_energy_formula S T (positiveV_of_angle S hz)]
    unfold targetWeightSum
    rw [nativeTargetWeight_eq S T _ (positiveV_of_angle S hz),
      nativeTargetWeight_eq S T _ (positiveV_of_angle S hz)]
  rw [raw (-x,y) hy,raw (2*Real.pi-x,y) hy,raw (x,y) hy]
  rw [hVL,hVR,T.reflectX,T.reflectRight,hdV.1,hdV.2,hdY.1,hdY.2,
    (S.a_reflected x y).1,(S.a_reflected x y).2.1]
  exact ⟨rfl,rfl⟩

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
