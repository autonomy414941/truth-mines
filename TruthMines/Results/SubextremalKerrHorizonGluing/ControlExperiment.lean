module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ClassicalFlow
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseArc

/-!
# Smooth experiments obtained from the actual nonlinear transport
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


open Pulse

def center (c : Bool) : Patch := ⟨c,1/2,3/2⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : Bool} {s r : ℕ} {J : X → DoubleNullJetData4}

def ray (J : X → DoubleNullJetData4) (w : X) : ℝ → DoubleNullJetData4 :=
  fun t => J (t • w)

lemma ray_zero (J : X → DoubleNullJetData4) (w : X) : ray J w 0 = J 0 := by
  simp only [ray,zero_smul]

lemma along (w : X) : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
  have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const w
  simpa only [zero_smul] using hl.continuousAt.tendsto

lemma Einstein.strip {A : DoubleNullJetData4} (h : Einstein (center c) r A)
    (hr : 3 ≤ r) : Vacuum A :=
  ⟨h.cd.of_le hr,h.lapse,h.xx,h.det,h.ricci,h.normal⟩

lemma Rep.parametric {f : Field X} (hf : Rep (center c) 2 f)
    (hp : ∀ᶠ x in 𝓝 0, ∀ z ∈ Pulse.strip, f x (projH4 z) = f x z)
    {z : Vec4} (hz : z ∈ Pulse.strip) :
    ContDiffAt ℝ 4 (Function.uncurry f) (0,z) := by
  apply (hf.joint (k := 4) (by decide) hz).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually hp,
    continuousAt_snd.eventually ((isOpen_cylH4 _ _).mem_nhds hz)] with p ha hb
  exact (ha p.2 hb).symm

lemma Rep.smoothStrip {f : Field X} (hf : Rep (center c) 2 f)
    (hp : ∀ᶠ x in 𝓝 0, ∀ z ∈ Pulse.strip, f x (projH4 z) = f x z)
    (w : X) : SmoothStrip (fun t => f (t • w)) := by
  intro z hz
  have hl : ContDiff ℝ 4 (fun p : ℝ × Vec4 => (p.1 • w,p.2)) := by fun_prop
  have hc : ContDiffAt ℝ 4 (Function.uncurry f) ((0:ℝ) • w,z) := by
    rw [zero_smul]
    exact hf.parametric hp hz
  exact hc.comp (0,z) hl.contDiffAt

theorem History.experiment (h : History (center c) s J) (hs : 6 ≤ s)
    (he : ∀ᶠ x in 𝓝 0, Einstein (center c) r (J x)) (hr : 3 ≤ r)
    {J₀ : DoubleNullJetData4} (hbase : JetDataEqOnStage5_4 Pulse.strip (J 0) J₀)
    (w : X) : Experiment (ray J w) J₀ where
  vac := (along w).eventually (he.mono fun _ hx => hx.strip hr)
  proj := (along w).eventually (he.mono fun _ hx => hx.proj)
  initial := by rw [ray_zero]; exact hbase
  lapse := (h.orders.seed.lapse.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).1) w
  g22 := (h.orders.seed.xx.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.1) w
  g23 := (h.orders.seed.xy.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.1) w
  g33 := (h.orders.seed.yy.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.1) w
  b12 := (h.orders.b12.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.1) w
  b13 := (h.orders.b13.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.1) w
  k22 := (h.orders.k22.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.1) w
  k23 := (h.orders.k23.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.1) w
  k33 := (h.orders.k33.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.2.1) w
  w1 := (h.orders.w1.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.2.2.1) w
  b22 := (h.orders.b22.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.2.2.2.1) w
  b23 := (h.orders.b23.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.2.2.2.2.1) w
  h22 := (h.orders.h22.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.1) w
  h23 := (h.orders.h23.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1) w
  h33 := (h.orders.h33.rep 2 (by omega)).smoothStrip
    (he.mono fun _ hx z hz => (hx.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w

end TruthMines.SubextremalKerrHorizonGluing.Collar
