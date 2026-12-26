module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseTime
public import TruthMines.Results.SubextremalKerrHorizonGluing.NullTransportIdentity
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrStationarity

/-!
# Local data for differentiating the actual vacuum hierarchy
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-- Four derivatives jointly in the controls and spacetime are sufficient:
one variation and at most three spacetime derivatives enter. -/
structure Reading (κ : ℝ) (o : Vec4) (d : ℝ) (F : Family) (f : Vec4 → ℝ) : Prop where
  reg : Regular κ o 3 F
  base : Stationary κ o d F f
  proj : Projected κ o F

lemma Reading.pair {κ d : ℝ} {o : Vec4} {F : Family} {f : Vec4 → ℝ}
    (h : Reading κ o d F f) (μ : ℝ) :
    Pair κ μ o 3 d F f (moment κ (d+μ) F) := ⟨h.reg,h.base,.rfl⟩

structure Arc (κ : ℝ) (o : Vec4) (F : ℝ → DoubleNullJetData4)
    (J : DoubleNullJetData4) : Prop where
  center : Center o
  vac : ∀ᶠ x in 𝓝 (0:ℝ), Vacuum (F x)
  lapse : Reading κ o (κ/2) (fun x => (F x).Ω₀) J.Ω₀
  g22 : Reading κ o 0 (fun x => (F x).g22) J.g22
  g23 : Reading κ o 0 (fun x => (F x).g23) J.g23
  g33 : Reading κ o 0 (fun x => (F x).g33) J.g33
  b12 : Reading κ o κ (fun x => (F x).b12) J.b12
  b13 : Reading κ o κ (fun x => (F x).b13) J.b13
  k22 : Reading κ o κ (fun x => (F x).k22) J.k22
  k23 : Reading κ o κ (fun x => (F x).k23) J.k23
  k33 : Reading κ o κ (fun x => (F x).k33) J.k33
  w1 : Reading κ o κ (fun x => (F x).w1) J.w1
  b22 : Reading κ o (2*κ) (fun x => (F x).b22) J.b22
  b23 : Reading κ o (2*κ) (fun x => (F x).b23) J.b23
  h22 : Reading κ o (2*κ) (fun x => (F x).h22) J.h22
  h23 : Reading κ o (2*κ) (fun x => (F x).h23) J.h23
  h33 : Reading κ o (2*κ) (fun x => (F x).h33) J.h33

variable {κ μ : ℝ} {o : Vec4} {F : ℝ → DoubleNullJetData4}
    {J V : DoubleNullJetData4}

lemma Arc.good (a : Arc κ o F J) : Admissible o J := by
  have hh := a.vac.self_of_nhds.good a.center.mem a.center.face
  have h1 : (F 0).Ω₀ o = J.Ω₀ o := a.lapse.base.at_zero.self_of_nhds
  have h2 : (F 0).g22 o = J.g22 o := a.g22.base.at_zero.self_of_nhds
  have h3 : (F 0).g23 o = J.g23 o := a.g23.base.at_zero.self_of_nhds
  have h4 : (F 0).g33 o = J.g33 o := a.g33.base.at_zero.self_of_nhds
  exact ⟨hh.face,h1 ▸ hh.lapse,h2 ▸ hh.xx,by rw [← h2,← h3,← h4]; exact hh.det⟩

def SmoothStrip (G : Family) :=
  ∀ w ∈ strip, ContDiffAt ℝ 4 (Function.uncurry G) (0,w)

structure Experiment (F : ℝ → DoubleNullJetData4) (J : DoubleNullJetData4) : Prop where
  vac : ∀ᶠ x in 𝓝 (0:ℝ), Vacuum (F x)
  proj : ∀ᶠ x in 𝓝 (0:ℝ), JetDataProjInvOn4 strip (F x)
  initial : JetDataEqOnStage5_4 strip (F 0) J
  lapse : SmoothStrip (fun x => (F x).Ω₀)
  g22 : SmoothStrip (fun x => (F x).g22)
  g23 : SmoothStrip (fun x => (F x).g23)
  g33 : SmoothStrip (fun x => (F x).g33)
  b12 : SmoothStrip (fun x => (F x).b12)
  b13 : SmoothStrip (fun x => (F x).b13)
  k22 : SmoothStrip (fun x => (F x).k22)
  k23 : SmoothStrip (fun x => (F x).k23)
  k33 : SmoothStrip (fun x => (F x).k33)
  w1 : SmoothStrip (fun x => (F x).w1)
  b22 : SmoothStrip (fun x => (F x).b22)
  b23 : SmoothStrip (fun x => (F x).b23)
  h22 : SmoothStrip (fun x => (F x).h22)
  h23 : SmoothStrip (fun x => (F x).h23)
  h33 : SmoothStrip (fun x => (F x).h33)

private lemma reading_of_strip {d : ℝ} {G : Family} {f : Vec4 → ℝ}
    (h : Center o) (hh : SmoothStrip G)
    (hp : ∀ᶠ x in 𝓝 (0:ℝ), ∀ w ∈ strip, G x (projH4 w) = G x w)
    (he : ∀ w ∈ strip, G 0 w = f w)
    (hs : ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT, f (boost κ t z) = Real.exp (d*t) * f z) :
    Reading κ o d G f := by
  constructor
  · intro t ht
    exact (hh _ (orbit_mem κ h.near.self_of_nhds.1 ht)).of_le (by norm_num)
  · filter_upwards [h.near,hs] with z hz hb
    intro t ht
    exact (he _ (orbit_mem κ hz.1 ht)).trans (hb t ht)
  · filter_upwards [h.near] with z hz
    intro t ht
    exact hp.mono fun _ hx => (hx _ (orbit_mem κ hz.1 ht)).symm

theorem Experiment.kerr (b : ℝ) (hb : |b| < 1) (c : Bool)
    (e : Experiment F (unitKerrVacJet b hb c)) (h : Center o) :
    Arc (unitKerrKappa b) o F (unitKerrVacJet b hb c) := by
  have hs := h.kerr b hb c
  refine ⟨h,e.vac,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact reading_of_strip h e.lapse
      (e.proj.mono fun _ hx w hw => (hx w hw).1)
      (fun w hw => (e.initial w hw).1)
      (hs.mono fun _ hz t ht => (hz t ht).lapse)
  · exact reading_of_strip h e.g22
      (e.proj.mono fun _ hx w hw => (hx w hw).2.1)
      (fun w hw => (e.initial w hw).2.1)
      (hs.mono fun _ hz t ht => (hz t ht).g22)
  · exact reading_of_strip h e.g23
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.1)
      (fun w hw => (e.initial w hw).2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).g23)
  · exact reading_of_strip h e.g33
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).g33)
  · exact reading_of_strip h e.b12
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).b12)
  · exact reading_of_strip h e.b13
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).b13)
  · exact reading_of_strip h e.k22
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).k22)
  · exact reading_of_strip h e.k23
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).k23)
  · exact reading_of_strip h e.k33
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).k33)
  · exact reading_of_strip h e.w1
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).w1)
  · exact reading_of_strip h e.b22
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).b22)
  · exact reading_of_strip h e.b23
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).b23)
  · exact reading_of_strip h e.h22
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).h22)
  · exact reading_of_strip h e.h23
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (hs.mono fun _ hz t ht => (hz t ht).h23)
  · exact reading_of_strip h e.h33
      (e.proj.mono fun _ hx w hw => (hx w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun w hw => (e.initial w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (hs.mono fun _ hz t ht => (hz t ht).h33)


end TruthMines.SubextremalKerrHorizonGluing.Pulse
