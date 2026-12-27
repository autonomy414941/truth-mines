module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SmallMeasurements
public import TruthMines.Results.SubextremalKerrHorizonGluing.CutDerivative

/-!
# The two terminal control equations on the physical disk charts
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    {b : ℝ} {hb : |b| < 1}

def Flux (F : Signal) (M : DoubleNullJetData4 → Fin 3 → Vec4 → ℝ) :=
  fun c p => output (F c) p M

lemma Traces.records {A : Samples X} {U : X → Sym2KillingH s} {hs : 2 ≤ s}
    (h : Traces hs A U) {w : X} {F : Signal} {M : DoubleNullJetData4 → Fin 3 → Vec4 → ℝ}
    (hy : Slope A w (Flux F M)) : Records hs (fderiv ℝ U 0 w) F M :=
  fun c a d p hp hi => h.slope hy c a d p hp hi

structure Pulses (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (A B : Samples (State X s)) : Prop where
  shear : ∀ u, ∃ F, FirstShear b hb s F u ∧ Slope A (viaS X s u) (Flux F K)
  lapse : ∀ v, ∃ F, FirstSpeed b hb s F v ∧ Slope A (viaG X s v) (Flux F K)
  final : ∀ w, ∃ F, LastShear b hb s F w ∧ Slope A (viaP X s w) (Flux F K) ∧
    Slope B (viaP X s w) (Flux F Pulse.H)

lemma Pulses.response {A B : Samples (State X s)}
    {U : State X s → Sym2KillingH (s+4)} {V : State X s → Sym2KillingH (s+2)}
    (h : Pulses b hb s A B) (hu : Traces (by omega) A U) (hv : Traces (by omega) B V) :
    Response b hb s (fderiv ℝ U 0) (fderiv ℝ V 0) where
  first u := by
    obtain ⟨F,hF,h₁⟩ := h.shear u
    exact ⟨F,hF,hu.records h₁⟩
  lapse v := by
    obtain ⟨F,hF,h₁⟩ := h.lapse v
    exact ⟨F,hF,hu.records h₁⟩
  last w := by
    obtain ⟨F,hF,h₁,h₂⟩ := h.final w
    exact ⟨F,hF,hu.records h₁,hv.records h₂⟩

def PureTrace (b : ℝ) (B : Samples X) (x : X) : Prop :=
  ∀ c p, normSq2 p < 4 →
    ∃ t : ℝ, B 0 c x p = t * unitKerrHorG22 b p ∧
      B 1 c x p = t * unitKerrHorG23 b p ∧ B 2 c x p = t * unitKerrHorG33 b p

lemma Traces.first {A : Samples X} {U : X → Sym2KillingH (s+4)}
    (h : Traces (by omega) A U) (hb : |b| < 1) :
    ∀ᶠ x in 𝓝 (0:X), measureK b hb s (U x) = 0 → Vanishes A x := by
  filter_upwards [h.read] with x hx hh i c p hp
  have hm := hx.match_first hh c p hp
  fin_cases i
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2

lemma Traces.second {B : Samples X} {V : X → Sym2KillingH (s+2)}
    (h : Traces (by omega) B V) (hb : |b| < 1) :
    ∀ᶠ x in 𝓝 (0:X), measureH b hb s (V x) = 0 → PureTrace b B x := by
  filter_upwards [h.read] with x hx hh c p hp
  obtain ⟨h₁,h₂,h₃⟩ := hx.match_second hh c p hp
  exact ⟨_,sub_eq_zero.mp h₁,sub_eq_zero.mp h₂,sub_eq_zero.mp h₃⟩

theorem match_cuts {A B : Samples (State X (s+5))}
    (h₁ : OnCut (s+4) A) (h₂ : OnCut (s+2) B)
    (h₀ : Vanishes A 0) (h₀' : Vanishes B 0) (hp : Pulses b hb (s+5) A B)
    {S : Set (State X (s+5))} (hS : S ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 (0:X), ∃ q : Control (s+5), (x,q) ∈ S ∧ Vanishes A (x,q) ∧ PureTrace b B (x,q) := by
  obtain ⟨U,hu⟩ := h₁.traces
  obtain ⟨V,hv⟩ := h₂.traces
  have hU : Traces (s := s+5+4) (by omega) A U := hu
  have hV : Traces (s := s+5+2) (by omega) B V := hv
  have he := zero_measurements (s := s+5)
    (hU.smooth.contDiffAt.of_le (by simp)) (hV.smooth.contDiffAt.of_le (by simp))
    (hU.zero h₀) (hV.zero h₀') (hp.response hU hV)
    (S := {x | x ∈ S ∧ (measureK b hb (s+5) (U x) = 0 → Vanishes A x) ∧
      (measureH b hb (s+5) (V x) = 0 → PureTrace b B x)})
    ((eventually_mem_set.mpr hS).and ((hU.first (s := s+5) hb).and (hV.second (s := s+5) hb)))
  filter_upwards [he] with x hx
  obtain ⟨q,⟨hq,hA,hB⟩,ha,hb'⟩ := hx
  exact ⟨q,hq,hA ha,hB hb'⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
