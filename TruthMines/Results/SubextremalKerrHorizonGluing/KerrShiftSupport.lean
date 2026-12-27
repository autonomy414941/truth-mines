module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftVariationSupport
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseSignals

/-!
# Actual supported torsion response on the Kerr pulse strip

A genuine smooth vacuum experiment at the stationary Kerr seed
admits the compact first variation of its angular shift whenever
the incident metric is trace-free and compactly supported, and its
terminal shift is fixed. The shift is integrated backwards from
the terminal cut, not artificially imposed at both ends.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness Optics ShiftVariation

def opticsFamily (F : ℝ→DoubleNullJetData4) (t : ℝ) := opticalBase (F t)

variable {F : ℝ→DoubleNullJetData4} {b : ℝ} {hb : |b|<1} {c : Bool}

lemma Experiment.opticsRegular (e : Experiment F (unitKerrVacJet b hb c)) {z : Vec4} (hz : z∈strip) :
    ShiftVariation.Regular (opticsFamily F) z :=
  ⟨e.g22 z hz,e.g23 z hz,e.g33 z hz,(e.vac.self_of_nhds.det z hz).ne'⟩

lemma Experiment.shiftRegular_x (e : Experiment F (unitKerrVacJet b hb c)) {z : Vec4} (hz : z∈strip) :
    ShiftRegular (opticsFamily F) (fun t=>stage1P2 (F t)) z := by
  have l : AtSmooth 3 (fun t => (F t).g22) z := (e.g22 z hz).of_le (by norm_num)
  have m : AtSmooth 3 (fun t => (F t).g23) z := (e.g23 z hz).of_le (by norm_num)
  have x : AtSmooth 3 (fun t => (F t).b12) z := (e.b12 z hz).of_le (by norm_num)
  have y : AtSmooth 3 (fun t => (F t).b13) z := (e.b13 z hz).of_le (by norm_num)
  refine ⟨e.opticsRegular hz,e.lapse z hz,?_,(e.vac.self_of_nhds.lapse z hz).ne'⟩
  convert (AtSmooth.const 0).minus ((l.times x).plus (m.times y)) using 1
  funext t p
  unfold stage1P2
  ring

lemma Experiment.shiftRegular_y (e : Experiment F (unitKerrVacJet b hb c)) {z : Vec4} (hz : z∈strip) :
    ShiftRegular (opticsFamily F) (fun t=>stage1P3 (F t)) z := by
  have m : AtSmooth 3 (fun t => (F t).g23) z := (e.g23 z hz).of_le (by norm_num)
  have n : AtSmooth 3 (fun t => (F t).g33) z := (e.g33 z hz).of_le (by norm_num)
  have x : AtSmooth 3 (fun t => (F t).b12) z := (e.b12 z hz).of_le (by norm_num)
  have y : AtSmooth 3 (fun t => (F t).b13) z := (e.b13 z hz).of_le (by norm_num)
  refine ⟨e.opticsRegular hz,e.lapse z hz,?_,(e.vac.self_of_nhds.lapse z hz).ne'⟩
  convert (AtSmooth.const 0).minus ((m.times x).plus (n.times y)) using 1
  funext t p
  unfold stage1P3
  ring

lemma Experiment.stationaryOptics (e : Experiment F (unitKerrVacJet b hb c)) {z : Vec4} (hz : z∈strip) :
    VelocityZero (opticsFamily F) z := by
  have h (f : Vec4→ℝ) (g : Pt2→ℝ) (he : ∀ p∈strip,f p=liftPt2_4 g p) :
      pderiv4 1 f z=0 := by
    rw [pderiv4_eq_of_eventuallyEq (by filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with p hp using he p hp),
      pderiv4_one_liftPt2_4]
  exact ⟨h (F 0).g22 (unitKerrHorG22 b) (fun p hp=>
      (e.initial p hp).2.1.trans (unitKerrVacJet_g_eq b hb c p).1),
    h (F 0).g23 (unitKerrHorG23 b) (fun p hp=>
      (e.initial p hp).2.2.1.trans (unitKerrVacJet_g_eq b hb c p).2.1),
    h (F 0).g33 (unitKerrHorG33 b) (fun p hp=>
      (e.initial p hp).2.2.2.1.trans (unitKerrVacJet_g_eq b hb c p).2.2)⟩

structure CompactSeedVariation (F : ℝ→DoubleNullJetData4) : Prop where
  tracefree : ∀ z∈strip,(F 0).g33 z*variation (fun t=>(F t).g22) z+
    (F 0).g22 z*variation (fun t=>(F t).g33) z-
    2*(F 0).g23 z*variation (fun t=>(F t).g23) z=0
  quiet : ∀ z∈strip,(1/16:ℝ) < |z 1-1| →
    variation (fun t=>(F t).Ω₀) z=0 ∧
    variation (fun t=>(F t).g22) z=0 ∧
    variation (fun t=>(F t).g23) z=0 ∧
    variation (fun t=>(F t).g33) z=0

lemma CompactSeedVariation.response_trace (h : CompactSeedVariation F) {z : Vec4} (hz : z∈strip) :
    responseXX (opticsFamily F) z+responseYY (opticsFamily F) z=0 := by
  unfold responseXX responseYY Base.x Base.y Base.w opticsFamily opticalBase Base.det
  dsimp only
  have he := h.tracefree z hz
  calc
    _=((F 0).g33 z*variation (fun t=>(F t).g22) z+
      (F 0).g22 z*variation (fun t=>(F t).g33) z-
        2*(F 0).g23 z*variation (fun t=>(F t).g23) z)/
      ((F 0).g22 z*(F 0).g33 z-((F 0).g23 z)^2)/2 := by ring
    _=0 := by rw [he,zero_div,zero_div]

lemma Experiment.primitive_x (e : Experiment F (unitKerrVacJet b hb c))
    (h : CompactSeedVariation F) {z : Vec4} (hz : z∈strip) (hz0 : z 0=0) :
    pderiv4 1 (constantReading (opticsFamily F) (fun t=>stage1P2 (F t)) 2
      (responseXX (opticsFamily F)) (responseYX (opticsFamily F))) z=0 := by
  have hr (p : Vec4) (hp : p∈strip) := e.shiftRegular_x hp
  have hv (p : Vec4) (hp : p∈strip) := e.stationaryOptics hp
  have hd := divVariation_x (isOpen_cylH4 _ _) hz (fun p hp=>e.opticsRegular hp) hv
  have he := normalized_linear (isOpen_cylH4 _ _) hz hr hv
    (fun p hp=>h.response_trace hp) 2 ((e.opticsRegular hz).blockXX 1)
    ((e.opticsRegular hz).blockYX 1) hd (by
      filter_upwards [e.vac,e.proj] with t hv hp
      exact hv.normalizedShift_x hp hz hz0)
  exact constantReading_deriv (hr z hz) 2 (responseXX_smooth (e.opticsRegular hz))
    (responseYX_smooth (e.opticsRegular hz)) he

lemma Experiment.primitive_y (e : Experiment F (unitKerrVacJet b hb c))
    (h : CompactSeedVariation F) {z : Vec4} (hz : z∈strip) (hz0 : z 0=0) :
    pderiv4 1 (constantReading (opticsFamily F) (fun t=>stage1P3 (F t)) 3
      (responseXY (opticsFamily F)) (responseYY (opticsFamily F))) z=0 := by
  have hr (p : Vec4) (hp : p∈strip) := e.shiftRegular_y hp
  have hv (p : Vec4) (hp : p∈strip) := e.stationaryOptics hp
  have hd := divVariation_y (isOpen_cylH4 _ _) hz (fun p hp=>e.opticsRegular hp) hv
  have he := normalized_linear (isOpen_cylH4 _ _) hz hr hv
    (fun p hp=>h.response_trace hp) 3 ((e.opticsRegular hz).blockXY 1)
    ((e.opticsRegular hz).blockYY 1) hd (by
      filter_upwards [e.vac,e.proj] with t hv hp
      exact hv.normalizedShift_y hp hz hz0)
  exact constantReading_deriv (hr z hz) 3 (responseXY_smooth (e.opticsRegular hz))
    (responseYY_smooth (e.opticsRegular hz)) he

lemma CompactSeedVariation.quietGerm (h : CompactSeedVariation F) {z : Vec4} (hz : z∈strip)
    (hquiet : (1/16:ℝ) < |z 1-1|) :
    (∀ᶠ p in 𝓝 z,variation (fun t=>(F t).Ω₀) p=0) ∧
    (∀ᶠ p in 𝓝 z,variation (fun t=>(F t).g22) p=0) ∧
    (∀ᶠ p in 𝓝 z,variation (fun t=>(F t).g23) p=0) ∧
    (∀ᶠ p in 𝓝 z,variation (fun t=>(F t).g33) p=0) := by
  have ht : Continuous (fun p : Vec4=> |p 1-1|) := ((coordCLM4 1).continuous.sub continuous_const).abs
  have hq : ∀ᶠ p in 𝓝 z,(1/16:ℝ) < |p 1-1| :=
    (ht.continuousAt (x:=z)).eventually (lt_mem_nhds hquiet)
  have he : ∀ᶠ p in 𝓝 z,variation (fun t=>(F t).Ω₀) p=0 ∧
    variation (fun t=>(F t).g22) p=0 ∧ variation (fun t=>(F t).g23) p=0 ∧
    variation (fun t=>(F t).g33) p=0 := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz,hq] with p hp ht
    exact h.quiet p hp ht
  exact ⟨he.mono fun _ h=>h.1,he.mono fun _ h=>h.2.1,
    he.mono fun _ h=>h.2.2.1,he.mono fun _ h=>h.2.2.2⟩

lemma Experiment.quietReading (e : Experiment F (unitKerrVacJet b hb c))
    (h : CompactSeedVariation F) {z : Vec4} (hz : z∈strip) (hquiet : (1/16:ℝ) < |z 1-1|) :
    constantReading (opticsFamily F) (fun t=>stage1P2 (F t)) 2
      (responseXX (opticsFamily F)) (responseYX (opticsFamily F)) z=
      variation (fun t=>stage1P2 (F t)) z/(4*(F 0).Ω₀ z^2) ∧
    constantReading (opticsFamily F) (fun t=>stage1P3 (F t)) 3
      (responseXY (opticsFamily F)) (responseYY (opticsFamily F)) z=
      variation (fun t=>stage1P3 (F t)) z/(4*(F 0).Ω₀ z^2) := by
  obtain ⟨hΩ,h₁,h₂,h₃⟩ := h.quietGerm hz hquiet
  obtain ⟨hx,hy⟩ := primitive_zero (A:=opticsFamily F) hz (isOpen_cylH4 _ _) h₁ h₂ h₃
  unfold constantReading
  rw [normalized_quiet hz (isOpen_cylH4 _ _) (fun _ hp=>e.shiftRegular_x hp) 2 hΩ,
    normalized_quiet hz (isOpen_cylH4 _ _) (fun _ hp=>e.shiftRegular_y hp) 3 hΩ,hx,hy]
  simp [opticsFamily,opticalBase]

theorem Experiment.compactShift (e : Experiment F (unitKerrVacJet b hb c))
    (h : CompactSeedVariation F)
    (hterm : ∀ p : Pt2,normSq2 p<4→
      variation (fun t=>stage1P2 (F t)) (mkVec4 0 (5/4) p.1 p.2)=0 ∧
      variation (fun t=>stage1P3 (F t)) (mkVec4 0 (5/4) p.1 p.2)=0)
    {z : Vec4} (hz : z∈strip) (hz0 : z 0=0) (hq : (1/8:ℝ) ≤ |z 1-1|) :
    variation (fun t=>stage1P2 (F t)) z=0 ∧
    variation (fun t=>stage1P3 (F t)) z=0 := by
  let Ax := opticsFamily F
  let Qx := constantReading Ax (fun t=>stage1P2 (F t)) 2 (responseXX Ax) (responseYX Ax)
  let Qy := constantReading Ax (fun t=>stage1P3 (F t)) 3 (responseXY Ax) (responseYY Ax)
  let p : Pt2 := (z 2,z 3)
  let w := mkVec4 0 (5/4) p.1 p.2
  have hp : normSq2 p<4 := by simpa [p,normSq2] using hz.2
  have hw : w∈strip := ⟨by norm_num [w],by simpa [w,normSq2] using hp⟩
  obtain ⟨hx,hy⟩ := e.quietReading h hw (by norm_num [w])
  have hTx : Qx w=0 := by dsimp only [Qx,Ax,w] at *; rw [hx,(hterm p hp).1,zero_div]
  have hTy : Qy w=0 := by dsimp only [Qy,Ax,w] at *; rw [hy,(hterm p hp).2,zero_div]
  have hez : mkVec4 0 (z 1) p.1 p.2=z := by ext j; fin_cases j <;> simp [p,hz0]
  have hx' := ray_constant (f:=Qx) (s:=5/4) (by norm_num) hz.1 p hp
    (fun q hq=>(constantReading_smooth (e.shiftRegular_x hq) 2
      (responseXX_smooth (e.opticsRegular hq)) (responseYX_smooth (e.opticsRegular hq))).differentiableAt (by norm_num))
    (fun q hq hq0=>e.primitive_x h hq hq0)
  have hy' := ray_constant (f:=Qy) (s:=5/4) (by norm_num) hz.1 p hp
    (fun q hq=>(constantReading_smooth (e.shiftRegular_y hq) 3
      (responseXY_smooth (e.opticsRegular hq)) (responseYY_smooth (e.opticsRegular hq))).differentiableAt (by norm_num))
    (fun q hq hq0=>e.primitive_y h hq hq0)
  rw [hez] at hx' hy'
  change Qx z=Qx w at hx'
  change Qy z=Qy w at hy'
  rw [hTx] at hx'
  rw [hTy] at hy'
  obtain ⟨qx,qy⟩ := e.quietReading h hz (lt_of_lt_of_le (by norm_num) hq)
  change Qx z=_ at qx
  change Qy z=_ at qy
  rw [qx] at hx'
  rw [qy] at hy'
  have hden : 4*(F 0).Ω₀ z^2≠0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (e.vac.self_of_nhds.lapse z hz).ne')
  exact ⟨(div_eq_zero_iff.mp hx').resolve_right hden,(div_eq_zero_iff.mp hy').resolve_right hden⟩

end TruthMines.SubextremalKerrHorizonGluing.Pulse
