module

public import TruthMines.Results.EDSFixedAlphabet.Statement
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Statements for Linear Reset Bound for EDS Automata with Transitive Abelian Units
-/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits

open TruthMines.Core.Automata TruthMines.Results.EDSFixedAlphabet

universe u v

def HasAbelianTransitiveUnits {Q : Type u} {α : Type v} (M : Automaton Q α) : Prop :=
  ∃ G : Subgroup (Equiv.Perm Q),
    (∀ g h : G, g * h = h * g) ∧
    (∀ g : G, ((fun x : Q => g.val x) : Function.End Q) ∈ transitionMonoid M) ∧
    (∀ x y : Q, ∃ g : G, g.val x = y)

def AbelianUnitsEDSResetBound : Prop :=
  ∀ (Q : Type u) (α : Type v) [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype α]
    (M : Automaton Q α),
    IsEDS ↥(transitionMonoid M) → HasAbelianTransitiveUnits M → M.IsSynchronizing →
      M.resetThreshold ≤ 2 * Fintype.card Q - 3

def Claim.abelian_units_reset_bound : Prop := AbelianUnitsEDSResetBound.{u, v}

end TruthMines.Results.EDSAbelianUnits
