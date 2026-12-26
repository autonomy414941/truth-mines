module

public import TruthMines.Results.EulerianBinary.Lower
public import TruthMines.Results.EulerianBinary.Upper

/-!
# The binary Eulerian lower bound for all odd orders

This realizes the binary value conjectured in Szykuła and Vorel,
Conjecture 19. The formula for this construction does not assert an
upper bound on the whole class.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.EulerianBinary

/-- At every odd n ≥ 3 the explicit two-letter n-state automaton
is strongly connected and Eulerian with reset threshold (n²-5)/2. -/
theorem binary_eulerian_threshold_proof (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ho : Odd n) :
    Fintype.card (ZMod n) = n ∧
    (machine n).IsStronglyConnected ∧
    (∀ x, #((machine n).preimage {x} [false]) +
      #((machine n).preimage {x} [true]) = 2) ∧
    (machine n).IsSynchronizing ∧ 2*(machine n).resetThreshold + 5 = n^2 := by
  obtain ⟨k,hk⟩ := ho
  have h : Order n := ⟨by omega,by omega⟩
  obtain ⟨w,hw,hl⟩ := upper h
  have hs : (machine n).IsSynchronizing := ⟨w,hw⟩
  refine ⟨ZMod.card n,connected hs,indegree,hs,?_⟩
  have hu := (machine n).resetThreshold_le_of_isResetWord hw
  obtain ⟨v,hv,hr⟩ := (machine n).exists_resetWord_of_isSynchronizing hs
  have hh := lower h hr
  rw [← Int.natCast_pow] at hl hh
  omega

end TruthMines.Results.EulerianBinary
