module

public import TruthMines.Results.CycleLibrary.Cover
public import TruthMines.Results.EqualPower.Numbers
public import TruthMines.Results.EqualPower.Race

/-!
# A family of total deterministic objects with cyclic menus
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

@[simp] theorem act_dead (S : Set ℕ) (o : Job) : act S o .dead = failed := by cases o <;> rfl

@[simp] theorem has_insert (c : Book) (r q : Reader) (t : Tag) :
    Reserved (insert (r,t) c) q ↔ q = r ∨ Reserved c q := by
  simp [Reserved,exists_or]

@[simp] theorem spent_insert (s : Trials) (a b : Pt) (j u d : Hue) (k : Bool) :
    Spent (insert ((a,j),d,k) s) b u ↔ b = a ∧ u = j ∨ Spent s b u := by
  simp [Spent,exists_or]

end TruthMines.Results.CycleLibrary
