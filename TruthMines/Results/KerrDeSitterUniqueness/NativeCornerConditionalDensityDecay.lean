/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0DerivativeRegime
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0InitialFloor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeDensityFirstCrossingDecay
import Mathlib.Tactic

/-! # Conditional uniform tail decay of the actual corner density

The uniform low-density derivative exclusion, the fixed-time lower
floor, and the uniform upper ceiling provide the genuine inputs to
the first-crossing argument. The independent positive-density
long-window exclusion of (7.2) is kept as an explicit hypothesis.
This theorem does not prove that exclusion. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual density moment has an exponentially decaying uniform
tail if the independent positive-density long-window exclusion
supplies a uniformly bounded crossing time for every positive level.
All class and geometry parameters are the original ones; the proof
uses a single fixed initial time before choosing the crossing level. -/
theorem nativeCornerDensityMoment_uniform_decay_of_short_windows
    {Λ J A r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)
    (hshort:∀e>0,∀T₀≥2,∃L≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∃s∈Icc T₀ (T₀+L),nativeCornerDensityMoment S T left north r0 s<e):
    ∃tmin≥2,∃C≥0,∀(S:Space)(T:GlobalTwist S)(t:ℝ),tmin≤t →
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      deriv (nativeCornerDensityMoment S T left north r0) t≤
        -nativeCornerDensityMoment S T left north r0 t∧
      nativeCornerDensityMoment S T left north r0 t≤C*Real.exp (-t):=by
  obtain ⟨dstar,hdstar,treg,htreg,Hreg⟩:=nativeCornerDensityMoment_uniform_small_derivative
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨tinit,htinit,Hinit⟩:=nativeCornerDensityMoment_uniform_initial_floor
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨tcomp,htcomp,c,hc,_,_,U,hU,Hcomp⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let Tstar:=max tinit (max treg tcomp)
  have htinitT:tinit≤Tstar:=le_max_left _ _
  have htregT:treg≤Tstar:=(le_max_left _ _).trans (le_max_right _ _)
  have htcompT:tcomp≤Tstar:=(le_max_right _ _).trans (le_max_right _ _)
  have hT2:2≤Tstar:=htinit.trans htinitT
  obtain ⟨m,hm,Hfloor⟩:=Hinit Tstar htinitT
  let e:=min dstar (m/2)
  have he:0<e:=lt_min hdstar (by positivity)
  have he_lt_m:e<m:=(min_le_right _ _).trans_lt (by linarith)
  have he_le_dstar:e≤dstar:=min_le_left _ _
  obtain ⟨L,hL,Hcross⟩:=hshort e he Tstar hT2
  refine ⟨Tstar+L,by linarith, U*Real.exp (Tstar+L),by positivity,?_⟩
  intro S T t ht hS hJt hAl hAr hrx hb hM
  let D:=nativeCornerDensityMoment S T left north r0
  have hDs:ContDiff ℝ 1 D:=(nativeCornerDensityMoment_smooth S T left north r0).of_le (by simp)
  have hp:∀u≥Tstar,0<D u:=by
    intro u hu
    obtain ⟨Hlo,_,_⟩:=Hcomp S T u (htcompT.trans hu) hS hrx hb hM
    exact (mul_pos hc (Real.exp_pos _)).trans_le Hlo
  have hi:e<D Tstar:=he_lt_m.trans_le (Hfloor S T hS hJt hAl hAr hrx hb hM)
  have hC:D Tstar≤U:=(Hcomp S T Tstar htcompT hS hrx hb hM).2.2
  have hder:∀u≥Tstar,D u≤e → D u≤|deriv D u|:=by
    intro u hu hsmall
    exact Hreg S T u (htregT.trans hu) hS hrx hb hM (hsmall.trans he_le_dstar)
  have hcross:∃s∈Icc Tstar (Tstar+L),D s<e:=Hcross S T hS hJt hAl hAr hrx hb hM
  obtain ⟨hneg,hdecay⟩:=positive_density_first_crossing_decay hL he hDs hp hi hC hder hcross t ht
  refine ⟨hneg,?_⟩
  calc
    D t≤U*Real.exp (Tstar+L-t):=hdecay
    _=(U*Real.exp (Tstar+L))*Real.exp (-t):=by rw [sub_eq_add_neg,Real.exp_add];ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
