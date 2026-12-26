module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalSymmetry
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalSlopes

/-!
# Simultaneous control of the first and second transverse metric jets
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open Collar Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    {J : X → Jets} {c : Bool} {x : X}

theorem endpoint {b : ℝ} {hb : |b| < 1} {A : State X (s+5) → Jets}
    (h : ∀ c, History (Collar.center c) (s+6) (fun x => A x c))
    (hc : ∀ᶠ x in 𝓝 0, Compatible (1/2) (3/2) (A x))
    (hp : PulseData b hb (s+5) A) {S : Set (State X (s+5))} (hS : S ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 (0:X), ∃ q : Control (s+5), (x,q) ∈ S ∧
      Vanishes (diffK A) (x,q) ∧ PureTrace b (diffH A) (x,q) := by
  have ha := hc.mono fun _ ht => defects_consistent ht hc.self_of_nhds
  exact match_cuts (A := diffK A) (B := diffH A)
    ⟨fun i c => local_K (h c) i,ha.mono fun _ hx => hx.1⟩
    ⟨fun i c => local_H (h c) i,ha.mono fun _ hx => hx.2⟩
    (diffK_zero A) (diffH_zero A) hp.pulses hS

end TruthMines.SubextremalKerrHorizonGluing.Correction
