module

public import TruthMines.Results.SubcubicSynchronization.Charge
public import TruthMines.Core.Automata.MassBalance.NoSlowBound

/-!
# Subcubic synchronization with a transitive permutation group

For every positive m, beyond an explicit cutoff depending only on m,
a synchronizing automaton whose permutation letters act transitively
has reset threshold at most n³/m. Singular letters are unrestricted.

This advances Araújo, Cameron and Steinberg, Problem 12.37.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

open TruthMines.Core.Automata.MassBalance

namespace TruthMines.Results.SubcubicSynchronization

universe u v

section

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {k : ℕ}

theorem at_onset (h : Transitive A) (hs : A.IsSynchronizing)
    (hk : 0 < k) (hn : onset k ≤ Fintype.card Q) :
    k*A.resetThreshold ≤ 2*Fintype.card Q^3 :=
  bound_of_no_slow hs (fun _ => no_charge h hs hk hn)

end

/-- Uniform little-o of n³ over all synchronizing automata whose
permutation letters generate a transitive group. -/
theorem transitive_subcubic_proof (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), N ≤ Fintype.card Q → Transitive A → A.IsSynchronizing →
        m*A.resetThreshold ≤ Fintype.card Q^3 := by
  refine ⟨onset (2*m),?_⟩
  intro Q α _ _ _ A hn h hs
  have hh := at_onset h hs (by omega : 0 < 2*m) hn
  linarith only [hh]

end TruthMines.Results.SubcubicSynchronization
