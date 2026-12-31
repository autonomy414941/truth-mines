/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadiusKernel
import Mathlib.Tactic

/-! # Sign of a horizon displacement with a genuine twist trace

The nonvanishing tangential twist derivative makes the displacement
trace a scalar first-order homogeneous ODE on the open interval.
The integrating factor determines its sign, including the zero
solution case; no eigenfunction sign assumption is introduced.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem firstOrder_displacement_sign {D a:ℝ→ℝ}(ds:ContDiff ℝ ∞ D)
    (am:Measurable a)(ac:ContinuousOn a (Ioo (0:ℝ) Real.pi))
    (he:∀y∈Ioo (0:ℝ) Real.pi,deriv D y=a y*D y):
    (∀y∈Ioo (0:ℝ) Real.pi,D y=0)∨
      (∀y∈Ioo (0:ℝ) Real.pi,0<D y)∨
      (∀y∈Ioo (0:ℝ) Real.pi,D y<0):=by
  let b:ℝ:=Real.pi/2
  have hb:b∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  let A:=fun y=>∫t in b..y,a t
  have dA(y:ℝ)(hy:y∈Ioo (0:ℝ) Real.pi):HasDerivAt A (a y) y:=by
    have hsub:uIcc b y⊆Ioo (0:ℝ) Real.pi:=by
      rcases le_total b y with H|H
      · rw [uIcc_of_le H]; exact fun t ht=>⟨lt_of_lt_of_le hb.1 ht.1,lt_of_le_of_lt ht.2 hy.2⟩
      · rw [uIcc_of_ge H]; exact fun t ht=>⟨lt_of_lt_of_le hy.1 ht.1,lt_of_le_of_lt ht.2 hb.2⟩
    have hi:IntervalIntegrable a volume b y:=(ac.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hi am.aestronglyMeasurable.stronglyMeasurableAtFilter
      (ac.continuousAt (isOpen_Ioo.mem_nhds hy))
  let f:=fun y=>D y*Real.exp (-A y)
  have df(y:ℝ)(hy:y∈Ioo (0:ℝ) Real.pi):HasDerivAt f 0 y:=by
    have H:=((ds.differentiable (by simp) y).hasDerivAt).mul ((dA y hy).neg.exp)
    rw [he y hy] at H
    convert H using 1
    ring
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun y hy=>(df y hy).differentiableAt.differentiableWithinAt) (fun y hy=>(df y hy).deriv)
  have E(y:ℝ)(hy:y∈Ioo (0:ℝ) Real.pi):D y*Real.exp (-A y)=c:=hc y hy
  rcases lt_trichotomy c 0 with H|H|H
  · exact Or.inr (Or.inr fun y hy=>neg_of_mul_neg_left ((E y hy).symm ▸ H) (Real.exp_pos _).le)
  · exact Or.inl fun y hy=>(mul_eq_zero.mp ((E y hy).trans H)).resolve_right (Real.exp_ne_zero _)
  · exact Or.inr (Or.inl fun y hy=>pos_of_mul_pos_left ((E y hy).symm ▸ H) (Real.exp_pos _).le)

def HorizonTwistNormalTrace (S:Space)(Q:GlobalTwist S)(x:ℝ)(D:ℝ→ℝ):Prop:=
  ∀y∈Ioo (0:ℝ) Real.pi,
    D y*d S.μ 0 (d S.μ 0 Q.Y) (x,y)-deriv D y*d S.μ 1 Q.Y (x,y)=0

theorem horizonDisplacement_sign (S:Space)(Q:GlobalTwist S)(x:ℝ){D:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ D)(hn:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (x,y)≠0)
    (htrace:HorizonTwistNormalTrace S Q x D):
    (∀y∈Ioo (0:ℝ) Real.pi,D y=0)∨
      (∀y∈Ioo (0:ℝ) Real.pi,0<D y)∨
      (∀y∈Ioo (0:ℝ) Real.pi,D y<0):=by
  let a:=fun y=>d S.μ 0 (d S.μ 0 Q.Y) (x,y)/d S.μ 1 Q.Y (x,y)
  have A:ContDiff ℝ ∞ (fun y=>d S.μ 0 (d S.μ 0 Q.Y) (x,y)):=
    (regularVariation_d_smooth S.μ 0 (regularVariation_d_smooth S.μ 0 Q.smooth)).comp
      (contDiff_const.prodMk contDiff_id)
  have B:ContDiff ℝ ∞ (fun y=>d S.μ 1 Q.Y (x,y)):=
    (regularVariation_d_smooth S.μ 1 Q.smooth).comp (contDiff_const.prodMk contDiff_id)
  have am:Measurable a:=A.continuous.measurable.div B.continuous.measurable
  have ac:ContinuousOn a (Ioo (0:ℝ) Real.pi):=A.continuous.continuousOn.div
    B.continuous.continuousOn hn
  apply firstOrder_displacement_sign ds am ac
  intro y hy
  have H:=htrace y hy
  unfold a
  field_simp [hn y hy]
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
