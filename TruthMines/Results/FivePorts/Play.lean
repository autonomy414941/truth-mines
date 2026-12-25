module

public import TruthMines.Results.FivePorts.Statement
public import Mathlib.Data.Fintype.EquivFin

/-!
# Scripts and reply sequences on five named ports
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

def single (i : Actor) (x : Name) := put i x empty

variable {r : Rule} {p e : Word} {u v : Hands}

theorem Play.snoc (h : Play r p u v e) (i : Actor) (x : Name) :
    Play r p (fun j => u j ++ single i x j)
      (fun j => v j ++ single i (r (x::e)) j) (x::e) := by
  induction h with
  | done p =>
    simpa [empty,single] using Play.step i x (Play.done (r := r) (x :: p))
  | @step p u v e a b _ ih =>
    convert Play.step a b ih using 1
    all_goals funext j; by_cases eq : j = a <;> simp [put,eq]

theorem Play.length_eq (h : Play r p u v e) (i : Actor) :
    (v i).length = (u i).length := by
  induction h with
  | done => rfl
  | step a b _ ih =>
    by_cases eq : i = a
    · subst a; simp [put,ih]
    · simp [put,eq,ih]

theorem Play.idle (h : Play r p u v e) {i : Actor} (s : u i = []) : v i = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [h.length_eq,s]
  rfl

def mask (q : Hands) (s : Actor → Prop) : Hands :=
  fun i => if s i then q i else []

def Success (r : Rule) (p : Word) (q : Hands) : Prop :=
  ∃ v e, Play r p q v e ∧ ∀ i, Win r p q i (v i)

def Blocks (r : Rule) (t : Plan) := ¬ Success r t.init t.script

end TruthMines.Results.FivePorts
