module

public import TruthMines.Results.OrbitReset.Connected
public import TruthMines.Results.OrbitReset.Sink
public import TruthMines.Core.Automata.Compression

/-!
# Subcubic synchronization with boundedly many permutation orbits

Fix the number of orbits and a bound on the number of predecessors
of any state under any one letter. The reset threshold is uniformly
little-o of the cube of the state count. This allows unbounded defect,
unboundedly many cycles per letter, and intransitive permutation groups.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.OrbitReset

universe u v

private lemma lift_bound {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {A : Automaton Q α} {m L : ℕ} (hs : A.IsSynchronizing)
    (hn : 2*m*(L+1) ≤ Fintype.card Q)
    (h : L ≤ Fintype.card A.SinkState →
      4*m*A.sinkAutomaton.resetThreshold ≤ 2*Fintype.card A.SinkState^3) :
    m*A.resetThreshold ≤ Fintype.card Q^3 := by
  let n := Fintype.card Q
  let s := Fintype.card A.SinkState
  have he : s ≤ n := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨x,hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hs
  let : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  have hu : 2*m*A.sinkAutomaton.resetThreshold ≤ n^3 := by
    rcases le_total L s with hl|hl
    · have h' : 4*m*A.sinkAutomaton.resetThreshold ≤ 2*s^3 := h hl
      linarith only [h',Nat.pow_le_pow_left he 3]
    have hc : A.sinkAutomaton.resetThreshold ≤ s^3 := by
      have hh := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub
        (A.sinkAutomaton_isSynchronizing hs)
      unfold s
      omega
    have hh : 2*m*s ≤ n := (Nat.mul_le_mul_left _ (hl.trans (Nat.le_succ _))).trans hn
    refine (Nat.mul_le_mul_left _ hc).trans ?_
    rw [show 2*m*s^3 = 2*m*s*s^2 by ring,show n^3 = n*n^2 by ring]
    exact Nat.mul_le_mul hh (Nat.pow_le_pow_left he _)
  have hh : 2*m ≤ n :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos L)).trans hn
  have hv : 2*m*(n - #A.sinkFinset)^2 ≤ n^3 := by
    rw [show n^3 = n*n^2 by ring]
    exact Nat.mul_le_mul hh (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have hw : A.resetThreshold ≤ (n - #A.sinkFinset)^2 + A.sinkAutomaton.resetThreshold :=
    A.resetThreshold_le_sq_add_sinkAutomaton hs
  change m*A.resetThreshold ≤ n^3
  linarith only [hu,hv,Nat.mul_le_mul_left (2*m) hw]

/-- For every fixed orbit count and fiber bound, the reset threshold
is o(n³), uniformly over all synchronizing complete deterministic
automata satisfying those bounds, with no alphabet size restriction. -/
theorem orbit_subcubic_proof (r d m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), N ≤ Fintype.card Q → FewOrbits A r → BoundedFibers A d →
        A.IsSynchronizing → m*A.resetThreshold ≤ Fintype.card Q^3 := by
  let k := 4*m
  let D := d+1
  obtain ⟨B,hB,hg⟩ := profile_gap r D (10*k)
  let L := threshold r (D^r*(D*B)) k
  refine ⟨2*m*(L+1),?_⟩
  intro Q α _ _ _ A hn ho hd hs
  have hD : BoundedFibers A D := fun a y => (hd a y).trans (Nat.le_succ _)
  obtain ⟨x,hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hs
  let : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  apply lift_bound hs hn
  exact connected A.sinkAutomaton_isStronglyConnected (A.sinkAutomaton_isSynchronizing hs)
    ho.sink hD.sink (Nat.succ_pos _) (by unfold k; positivity : 0 < k) hB hg

end TruthMines.Results.OrbitReset
