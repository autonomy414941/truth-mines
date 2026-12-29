module

public import TruthMines.Core.Automata.PermutationWords.Basic
public import TruthMines.Core.Automata.PermutationWords.Placement.Schedule

/-!
# Statement for Synchronization with Transitive Permutation Letters and Subpolynomial Defect

States the finite subcubic reset threshold bound `m * rt(A) ≤ 3 n^3` for
synchronizing automata whose permutation letters act transitively and whose
letters have defect at most `d`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.TransitiveReset

def Defect {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (d : ℕ) : Prop :=
  ∀ a : α, Fintype.card Q ≤ #(A.image univ [a]) + d

def rate (r : ℕ) := (2 ^ r) ^ 2 + 1

def threshold (r q : ℕ) :=
  cut r (rate r) q

/-! ## Claims -/

/-- A finite form of the subcubic bound with subpolynomial defect. -/
def Claim.transitive_reset_bound.{u_1, u_2} : Prop :=
  ∀ {Q : Type u_1} {α : Type u_2} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {d m : ℕ} (A : Automaton Q α),
    Transitive A → A.IsSynchronizing → Defect A d →
    0 < m → threshold (2 * m) m ≤ Fintype.card Q →
    m * (d + 3) ^ (2 * m) ≤ Fintype.card Q →
    m * A.resetThreshold ≤ 3 * Fintype.card Q ^ 3

end TruthMines.Results.TransitiveReset
