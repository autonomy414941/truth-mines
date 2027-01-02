/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeNormalTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeBoundaryData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLongitudinalGaugeIndex
public import TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip.Dirichlet
import Mathlib.Tactic

/-! # Two-ended harmonic gauge and weighted translation orthogonality

The two area differentials determine the odd Dirichlet data. The
native two-end harmonic conjugate closes the physical Cauchy–Riemann
condition, and its free real constant realizes translation orthogonality.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem JointRegularFamily.regularVariation_s_reflect (F:JointRegularFamily)(hrefl:F.ReflectedFamily)(t x y:ℝ):
    (F.regularVariation t).s (x,-y)=(F.regularVariation t).s (x,y) ∧
    (F.regularVariation t).s (x,2*Real.pi-y)=(F.regularVariation t).s (x,y):=by
  rw [F.regularVariation_s_eq]
  let f:=F.rawQreg∘F.movingCoordinate
  have fs:ContDiff ℝ ∞ f:=F.rawQreg_smooth.comp F.movingCoordinate_smooth
  have E:∀s,f (s,(x,-y))=f (s,(x,y)) ∧ f (s,(x,2*Real.pi-y))=f (s,(x,y)):=by
    intro s
    exact ⟨(F.rawQreg_reflected hrefl s (F.scale s*x) y).2.2.1,
      (F.rawQreg_reflected hrefl s (F.scale s*x) y).2.2.2⟩
  have H:=jointSlice_time_rate (fs.differentiable (by simp) (t,(x,y)))
  constructor
  · have D:=jointSlice_time_rate (fs.differentiable (by simp) (t,(x,-y)))
    rw [show (fun s=>f (s,(x,-y)))=fun s=>f (s,(x,y)) from funext (fun s=>(E s).1)] at D
    exact D.unique H
  · have D:=jointSlice_time_rate (fs.differentiable (by simp) (t,(x,2*Real.pi-y)))
    rw [show (fun s=>f (s,(x,2*Real.pi-y)))=fun s=>f (s,(x,y)) from funext (fun s=>(E s).2)] at D
    exact D.unique H

theorem gauge_add_const_d (μ:ℝ)(i:Fin 2){f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(c:ℝ)(p:OrbitPlane):
    d μ i (fun q=>f q+c) p=d μ i f p:=by
  rw [d_sumTwo μ i (fs.differentiable (by simp) p) (differentiableAt_const c)]
  simp [d,TruthMines.Core.Geometry.Lorentzian.Ernst.directional_const]

theorem exists_nativeHarmonicGauge_selected (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily)(t:ℝ)
    (hrefl:F.ReflectedFamily)
    {Choice:(ℝ→ℝ)→(ℝ→ℝ)→Prop}
    (hchoose:∀D0 Dπ:ℝ→ℝ,ContDiff ℝ ∞ D0→ContDiff ℝ ∞ Dπ→
      ∃c:ℝ,Choice (fun y=>D0 y+c) (fun y=>Dπ y-c))
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0):
    ∃G:ConformalGauge,∃_P:PolarGaugeFactor G,
      GaugeCR S.μ G closedOrbitRect2 ∧
      (∀x,G.η (x,0)=0∧G.η (x,Real.pi)=0) ∧
      (∀x y,G.u (x,-y)=G.u (x,y)) ∧
      (∀x,Periodic (fun y=>G.u (x,y)) (2*Real.pi)) ∧
      (∀x,x=0∨x=Real.pi→∀y,HasDerivAt (fun z=>meridianDensity S (x,z)*G.η (x,z))
        (-(meridianDensity S (x,y)*(F.regularVariation t).s (x,y))) y) ∧
      Choice (gaugeHorizonDisplacement S F G t 0)
        (gaugeHorizonDisplacement S F G t Real.pi) :=by
  let L:=F.regularVariation t
  have law:=nativeFixedSpin_firstLaw S Q L hEq hAxis
  change horizonAreaDifferential S L 0=0 at hArea
  rw [hArea,mul_zero,zero_add] at law
  have areaπ:horizonAreaDifferential S L Real.pi=0:=
    (mul_eq_zero.mp law).resolve_left (surfaceGravityProfile_pos S (Real.pi,0)).ne'
  obtain ⟨f,fs,fe,ft,_,_,_,fD⟩:=exists_horizonGaugeDatum S L 0
    (fun y=>(F.regularVariation_s_reflect hrefl t 0 y).1)
    (fun y=>(F.regularVariation_s_reflect hrefl t 0 y).2) hArea
  obtain ⟨g,gs,ge,gt,_,_,_,gD⟩:=exists_horizonGaugeDatum S L Real.pi
    (fun y=>(F.regularVariation_s_reflect hrefl t Real.pi y).1)
    (fun y=>(F.regularVariation_s_reflect hrefl t Real.pi y).2) areaπ
  have periodic {f:ℝ→ℝ}(he:∀y,f (-y)= -f y)(ht:∀y,f (2*Real.pi-y)= -f y):
      Periodic f (2*Real.pi):=by
    intro y
    have H:=ht (-y)
    rw [he y,neg_neg,show 2*Real.pi- -y=y+2*Real.pi by ring] at H
    exact H
  obtain ⟨u,η,us,ηs,_,hends,haxis,hpar,hperiod,hCR⟩:=
    HarmonicStrip.exists_harmonic_conjugate_strip S.μ_pos Real.pi_pos fs gs
      (periodic fe ft) (periodic ge gt) fe ge 0
  let G₀:ConformalGauge:=⟨u,η,us,ηs⟩
  let D0:=gaugeHorizonDisplacement S F G₀ t 0
  let Dπ:=gaugeHorizonDisplacement S F G₀ t Real.pi
  have ds (x:ℝ):ContDiff ℝ ∞ (gaugeHorizonDisplacement S F G₀ t x):=
    contDiff_const.mul ((us.comp (contDiff_const.prodMk contDiff_id)).add contDiff_const)
  obtain ⟨c,horth⟩:=hchoose D0 Dπ (ds 0) (ds Real.pi)
  let G:ConformalGauge:=⟨fun p=>u p+c,η,us.add contDiff_const,ηs⟩
  obtain ⟨P⟩:=exists_polarGaugeFactor G (fun x y=>(hpar x y).2) (fun x=>(hperiod x).2)
  refine ⟨G,P,?_,haxis,?_,?_,?_,?_⟩
  · intro p hp
    have H:=hCR p hp.1
    change d S.μ 0 (fun q=>u q+c) p=d S.μ 1 η p ∧
      d S.μ 1 (fun q=>u q+c) p= -d S.μ 0 η p
    rw [gauge_add_const_d S.μ 0 us c p,gauge_add_const_d S.μ 1 us c p,d0,d1,d1,d0]
    exact ⟨H.1,H.2.1⟩
  · intro x y
    change u (x,-y)+c=u (x,y)+c
    rw [(hpar x y).1]
  · intro x y
    change u (x,y+2*Real.pi)+c=u (x,y)+c
    exact congrArg (fun a:ℝ=>a+c) ((hperiod x).1 y)
  · intro x hx y
    rcases hx with rfl|rfl
    · change HasDerivAt (fun z=>meridianDensity S (0,z)*η (0,z)) _ y
      have E:(fun z=>meridianDensity S (0,z)*η (0,z))=fun z=>meridianDensity S (0,z)*f z:=by
        funext z
        rw [(hends z).1]
      rw [E]
      exact fD y
    · change HasDerivAt (fun z=>meridianDensity S (Real.pi,z)*η (Real.pi,z)) _ y
      have E:(fun z=>meridianDensity S (Real.pi,z)*η (Real.pi,z))=fun z=>meridianDensity S (Real.pi,z)*g z:=by
        funext z
        rw [(hends z).2]
      rw [E]
      exact gD y
  · have E0:gaugeHorizonDisplacement S F G t 0=fun y=>D0 y+c:=by
      funext y
      simp [gaugeHorizonDisplacement,D0,G,G₀]
      ring
    have Eπ:gaugeHorizonDisplacement S F G t Real.pi=fun y=>Dπ y-c:=by
      funext y
      simp [gaugeHorizonDisplacement,Dπ,G,G₀]
      ring
    rw [E0,Eπ]
    exact horth

theorem exists_nativeHarmonicGauge (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily)(t:ℝ)
    (hrefl:F.ReflectedFamily)(hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0):
    ∃G:ConformalGauge,∃_P:PolarGaugeFactor G,
      GaugeCR S.μ G closedOrbitRect2 ∧
      (∀x,G.η (x,0)=0∧G.η (x,Real.pi)=0) ∧
      (∀x y,G.u (x,-y)=G.u (x,y)) ∧
      (∀x,Periodic (fun y=>G.u (x,y)) (2*Real.pi)) ∧
      (∀x,x=0∨x=Real.pi→∀y,HasDerivAt (fun z=>meridianDensity S (x,z)*G.η (x,z))
        (-(meridianDensity S (x,y)*(F.regularVariation t).s (x,y))) y) ∧
      translationIndexCross S (gaugeHorizonDisplacement S F G t 0)
        (gaugeHorizonDisplacement S F G t Real.pi)=0 :=by
  apply exists_nativeHarmonicGauge_selected S Q F t hrefl
    (Choice:=fun D0 Dπ=>translationIndexCross S D0 Dπ=0) ?_ hEq hAxis hArea
  intro D0 Dπ hs0 hsπ
  obtain ⟨c,hc,_⟩:=exists_translation_orthogonal_shift S hidx hn hs0 hsπ
  exact ⟨c,hc⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
