module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalTensor
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalSlopes

/-!
# Symmetry and simultaneous correction of the two defects
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition
open Collar Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    {J : X → Jets} {c : Bool} {x : X}

/-! ## The two transverse defects are tensors on the sphere -/

section TerminalSymmetry

lemma terminal_sym (p : Pt2) :
    stereoJac33 (terminal p) = -stereoJac2D11 p := by
  change (p.1^2-p.2^2)/(normSq2 p)^2 = -((p.2^2-p.1^2)/(normSq2 p)^2)
  rw [← neg_div,neg_sub]

lemma Compatible.turn_at {A : Jets} (h : Compatible (1/2) (3/2) A)
    (c : Bool) {p : Pt2} (hi : normSq2 p < 4) (i : Fin 3) :
    K (A c) i (terminal (halfTurn2 p)) = K (A c) i (terminal p) ∧
    Pulse.H (A c) i (terminal (halfTurn2 p)) = Pulse.H (A c) i (terminal p) ∧
    (A c).w1 (terminal (halfTurn2 p)) = (A c).w1 (terminal p) := by
  obtain ⟨_,_,_,_,_,_,ak22,ak23,ak33,aw1,_,_,ah22,ah23,ah33,_⟩ := h.turn c _ (terminal_mem hi)
  fin_cases i
  · exact ⟨ak22.symm,ah22.symm,aw1.symm⟩
  · exact ⟨ak23.symm,ah23.symm,aw1.symm⟩
  · exact ⟨ak33.symm,ah33.symm,aw1.symm⟩

lemma Compatible.stereo_at {A : Jets} (h : Compatible (1/2) (3/2) A)
    {p : Pt2} (hp : 1/4 < normSq2 p) (hi : normSq2 p < 4) :
    let z := terminal p
    let q := terminal (stereoTransition2 p)
    let u := stereoJac2D11 p
    let v := stereoJac2D12 p
    let S := A false
    let N := A true
    (N.w1 z = S.w1 q) ∧
    (N.k22 z = u^2*S.k22 q + 2*u*v*S.k23 q + v^2*S.k33 q) ∧
    (N.k23 z = u*v*S.k22 q + (v^2-u^2)*S.k23 q - u*v*S.k33 q) ∧
    (N.k33 z = v^2*S.k22 q - 2*u*v*S.k23 q + u^2*S.k33 q) ∧
    (N.h22 z = u^2*S.h22 q + 2*u*v*S.h23 q + v^2*S.h33 q) ∧
    (N.h23 z = u*v*S.h22 q + (v^2-u^2)*S.h23 q - u*v*S.h33 q) ∧
    (N.h33 z = v^2*S.h22 q - 2*u*v*S.h23 q + u^2*S.h33 q) := by
  obtain ⟨_,_,_,_,_,_,ak22,ak23,ak33,aw1,_,_,ah22,ah23,ah33,_⟩ := h.stereo _ ⟨terminal_mem hi,hp⟩
  refine ⟨aw1,ak22,?_,?_,ah22,?_,?_⟩
  · refine ak23.trans ?_
    dsimp only [stereoPullbackJetData4,stereoPullSym23]
    rw [terminal_sym]
    simp only [show stereoJac22 (terminal p) = stereoJac2D11 p from rfl,
      show stereoJac23 (terminal p) = stereoJac2D12 p from rfl,
      show stereoTransition4 (terminal p) = terminal (stereoTransition2 p) from rfl]
    ring
  · refine ak33.trans ?_
    dsimp only [stereoPullbackJetData4,stereoPullSym33]
    rw [terminal_sym]
    simp only [show stereoJac23 (terminal p) = stereoJac2D12 p from rfl,
      show stereoTransition4 (terminal p) = terminal (stereoTransition2 p) from rfl]
    ring
  · refine ah23.trans ?_
    dsimp only [stereoPullbackJetData4,stereoPullSym23]
    rw [terminal_sym]
    simp only [show stereoJac22 (terminal p) = stereoJac2D11 p from rfl,
      show stereoJac23 (terminal p) = stereoJac2D12 p from rfl,
      show stereoTransition4 (terminal p) = terminal (stereoTransition2 p) from rfl]
    ring
  · refine ah33.trans ?_
    dsimp only [stereoPullbackJetData4,stereoPullSym33]
    rw [terminal_sym]
    simp only [show stereoJac23 (terminal p) = stereoJac2D12 p from rfl,
      show stereoTransition4 (terminal p) = terminal (stereoTransition2 p) from rfl]
    ring

omit [NormedSpace ℝ X] in
lemma defects_consistent (h : Compatible (1/2) (3/2) (J x))
    (h₀ : Compatible (1/2) (3/2) (J 0)) :
    Consistent (diffK J) x ∧ Consistent (diffH J) x := by
  constructor
  · apply Consistent.of_covariant
    · intro i c p hp
      exact congrArg₂ (· - ·) (h.turn_at c hp i).1 (h₀.turn_at c hp i).1
    · intro p hp hi
      obtain ⟨_,a,b,d,_⟩ := h.stereo_at hp hi
      obtain ⟨_,e,f,g,_⟩ := h₀.stereo_at hp hi
      dsimp [diffK,K,triple]
      rw [a,b,d,e,f,g]
      exact ⟨by ring,by ring,by ring⟩
  · apply Consistent.of_covariant
    · intro i c p hp
      obtain ⟨_,a,b⟩ := h.turn_at c hp i
      obtain ⟨d,e,f⟩ := h₀.turn_at c hp i
      rw [diffH,diffH,a,b,d,e,f]
    · intro p hp hi
      obtain ⟨a,_,_,_,d,e,f⟩ := h.stereo_at hp hi
      obtain ⟨g,i,j,k,l,m,n⟩ := h₀.stereo_at hp hi
      dsimp [diffH,Pulse.H,K,triple]
      rw [a,d,e,f,g,i,j,k,l,m,n]
      exact ⟨by ring,by ring,by ring⟩

end TerminalSymmetry

/-! ## Simultaneous control of the first and second transverse metric jets -/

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
