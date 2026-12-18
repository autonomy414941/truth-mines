module

public import TruthMines.Core.Distributed.LinearizableObjects
public import Mathlib.Data.Fintype.EquivFin

/-!
# Scripts and reply sequences on five named ports
-/

@[expose] public noncomputable section

namespace TruthMines.FivePorts

open scoped Classical
open Finset Function

/-- The selected ports each have their own distinct, fixed proposal.
A reply is encoded by the name of the port that made the proposal. -/
abbrev Name := Fin 5
abbrev Word := List Name
abbrev Rule := Word → Name

inductive Actor
  | main
  | one
  | two
deriving DecidableEq, Repr

instance : Fintype Actor := ⟨{.main,.one,.two},by intro i; cases i <;> simp⟩

abbrev Hands := Actor → Word

/-- Within each hand, actions are listed in program order. -/
def hands (d x y : Word) : Hands
  | .main => d
  | .one => x
  | .two => y

def put (i : Actor) (x : Name) (q : Hands) : Hands :=
  fun j => if j = i then x :: q i else q j

def empty : Hands := fun _ => []

/-- Histories (unlike the scripts and the local reply sequences) have
the most recent operation at the front. The final history is recorded
to allow compositional reasoning about partial executions. -/
inductive Play (r : Rule) : Word → Hands → Hands → Word → Prop
  | done (p) : Play r p empty empty p
  | step {p u v e} (i x) : Play r (x :: p) u v e →
      Play r p (put i x u) (put i (r (x :: p)) v) e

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

def solo (r : Rule) (p : Word) : Word → Word
  | [] => []
  | x :: xs => r (x :: p) :: solo r (x :: p) xs

/-- Initialization may reuse ports. The concurrent scripts have disjoint
supports. The two shorter scripts have at most one call each. -/
structure Plan where
  init : Word
  script : Hands
  apart : ∀ i j x, x ∈ script i → x ∈ script j → i = j
  short : ∀ i, i ≠ .main → (script i).length ≤ 1

def mask (q : Hands) (s : Actor → Prop) : Hands :=
  fun i => if s i then q i else []

def trim (q : Hands) (b c : Bool) : Hands :=
  hands (q .main) (if b then q .one else []) (if c then q .two else [])

/-- Can the long script see this reply sequence with each of the
other two callers either absent or observing a changed reply? -/
def Witness (r : Rule) (p : Word) (q : Hands) (w : Word) : Prop :=
  ∃ (b c : Bool), ∃ v e, Play r p (trim q b c) v e ∧ v .main = w ∧
    (b = true → v .one ≠ solo r p (q .one)) ∧ (c = true → v .two ≠ solo r p (q .two))

def Win (r : Rule) (p : Word) (q : Hands) : Actor → Word → Prop
  | .main, w => Witness r p q w
  | .one, w => w = solo r p (q .one)
  | .two, w => w = solo r p (q .two)

def Success (r : Rule) (p : Word) (q : Hands) : Prop :=
  ∃ v e, Play r p q v e ∧ ∀ i, Win r p q i (v i)

def Blocks (r : Rule) (t : Plan) := ¬ Success r t.init t.script

end TruthMines.FivePorts
