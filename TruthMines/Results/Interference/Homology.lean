module

public import TruthMines.Results.Interference.Faces

/-!
# Reduced mod-two homology of compatible subsets

The simplex with s vertices has chain degree s here, so the empty
set is in degree zero. Failure of `Fills K s` is nonvanishing of
reduced homology in topological dimension s−1 for a simplicial
complex K.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind pt_bind sum_bind)

variable {E : Type} [DecidableEq E] {n : ℕ} {s : Finset E}

def del (s : Finset E) : Ch (Finset E) := ∑ i ∈ s, pt (s.erase i)

def Layer (K : Finset E → Prop) (n : ℕ) (s : Finset E) := K s ∧ s.card = n

def Fills (K : Finset E → Prop) (n : ℕ) : Prop :=
  ∀ z, On (Layer K n) z → bind z del = 0 →
    ∃ w, On (Layer K (n+1)) w ∧ bind w del = z

theorem del_on {Q : Finset E → Prop} (h : ∀ i ∈ s, Q (s.erase i)) : On Q (del s) :=
  .sum fun i hi => .atom (h i hi)

theorem del_square (s : Finset E) : bind (del s) del = 0 := by
  let r : E → E → Prop := fun _ _ => False
  let inst : IsStrictOrder E r := {
    irrefl := fun _ h => h
    trans := fun _ _ _ h => h.elim
  }
  simp only [del,sum_bind,pt_bind]
  simpa only [Batch.loose_pending] using Batch.lose_twice r True s pt

end TruthMines.Results.Interference
