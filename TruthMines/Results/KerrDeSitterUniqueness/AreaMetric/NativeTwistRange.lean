module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedHarmonicRodRange
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TwistAxisQuartic
import Mathlib.Tactic

/-! # Global interval bound for the actual harmonic twist potential. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem directional_scalar_neg (v:Plane)(f:Plane→ℝ)(p:Plane):
    directional v (fun y=>-f y) p= -directional v f p:=by
  unfold directional;rw [fderiv_fun_neg];rfl

theorem conformalDiv_scalar_neg (μ:ℝ)(w f:Plane→ℝ)(p:Plane):
    conformalDiv μ w (fun q=>-f q) p = -conformalDiv μ w f p:=by
  unfold conformalDiv dxConformal dyConformal
  simp only [directional_scalar_neg,mul_neg]
  ring

theorem conformalDiv_germ_congr (μ:ℝ)(w:Plane→ℝ){f g:Plane→ℝ}{p:Plane}(H:f=ᶠ[𝓝 p]g):
    conformalDiv μ w f p=conformalDiv μ w g p:=by
  have E(i:Fin 2):directional (directions i) f=ᶠ[𝓝 p]directional (directions i) g:=
    H.eventuallyEq_nhds.mono fun q h=>directional_congr _ h
  unfold conformalDiv dxConformal dyConformal
  have W0 : (fun q=>w q*directional (directions 0) f q)=ᶠ[𝓝 p]
      (fun q=>w q*directional (directions 0) g q):=(E 0).mono fun q e=>congrArg (w q*·) e
  have W1 : (fun q=>w q*directional (directions 1) f q)=ᶠ[𝓝 p]
      (fun q=>w q*directional (directions 1) g q):=(E 1).mono fun q e=>congrArg (w q*·) e
  rw [directional_congr _ W0,directional_congr _ W1]

theorem native_twist_range {μ Λ J:ℝ}{F:Fields}{u v:Plane→ℝ}
    (S:F.Solves μ Λ Ωπ)
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(ys:ContDiff ℝ ∞ F.twist)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)
    (up:∀q∈Dπ,0<u q)(vp:∀q∈Dπ,0<v q)
    (Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J):
    ∀q∈Dπ,|F.twist q|≤4*|J| := by
  let W:=fun q:Plane=>u q/(F.axial q)^3
  have Vs:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have pos(q:Plane)(hq:q∈Dπ)(hy:q.2∈Ioo 0 Real.pi):0<F.axial q:=by
    rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vp q hq)
  have Ws(q:Plane)(hq:q∈Dπ)(hy:q.2∈Ioo 0 Real.pi):ContDiffAt ℝ ∞ W q:=
    us.contDiffAt.div (Vs.pow 3).contDiffAt (pow_ne_zero _ (pos q hq hy).ne')
  have Wp(q:Plane)(hq:q∈Dπ)(hy:q.2∈Ioo 0 Real.pi):0<W q:=
    div_pos (up q hq) (pow_pos (pos q hq hy) _)
  have harmonic(q:Plane)(hq:q∈Ωπ):conformalDiv μ (fun z=>Real.sin z.1*W z) F.twist q=0:=by
    have E:(fun z:Plane=>Real.sin z.1*W z)=fun z=>F.lapse z/(F.axial z)^3:=by
      funext z;rw [U];unfold W;ring
    rw [E]
    exact S.equationY q hq
  have axes(x:ℝ)(hx:x∈Icc 0 Real.pi):F.twist (x,0)≤4*|J|∧F.twist (x,Real.pi)≤4*|J|:=by
    rw [(Yaxis x hx).1,(Yaxis x hx).2]
    constructor
    · linarith only [neg_le_abs J]
    · linarith only [le_abs_self J]
  have negaxes(x:ℝ)(hx:x∈Icc 0 Real.pi):-F.twist (x,0)≤4*|J|∧-F.twist (x,Real.pi)≤4*|J|:=by
    rw [(Yaxis x hx).1,(Yaxis x hx).2]
    constructor
    · linarith only [le_abs_self J]
    · linarith only [neg_le_abs J]
  have Yhi:=weighted_harmonic_rod_range ys Ws Wp harmonic axes
  have Ylo:=weighted_harmonic_rod_range ys.neg Ws Wp (fun q hq=>by rw [conformalDiv_scalar_neg,harmonic q hq,neg_zero]) negaxes
  intro q hq
  exact abs_le.mpr ⟨by linarith only [Ylo q hq],Yhi q hq⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
