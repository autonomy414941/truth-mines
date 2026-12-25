module

public import TruthMines.Core.Automata.Basic

/-!
# Statement for Reset Thresholds of Aperiodic Automata

States the `4n²/9` reset threshold upper bound for every synchronizing complete deterministic
aperiodic automaton on `n` states.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

def act {Q α : Type*} (A : Automaton Q α) (w : List α) (x : Q) := A.eval x w

/-! ## Claims -/

/-- Aperiodic synchronizing automata, with no restriction on the
alphabet or the size of the sink component. -/
def Claim.aperiodic_reset_bound.{u_1, u_2} : Prop :=
  ∀ {Q : Type u_1} {α : Type u_2} [Fintype Q] [DecidableEq Q] {A : Automaton Q α},
    A.IsSynchronizing →
    (∀ (w : List α) (x : Q) (i : ℕ), 0 < i → (act A w)^[i] x = x → A.eval x w = x) →
    9 * A.resetThreshold ≤ 4 * (Fintype.card Q) ^ 2

end TruthMines.Results.AperiodicReset
