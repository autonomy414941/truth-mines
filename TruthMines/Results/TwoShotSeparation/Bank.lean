module

public import TruthMines.Results.TwoShotSeparation.Lower

/-!
# A tournament with one gate per captain and one slot per pair
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

abbrev Id (P : Type) := P ⊕ P × P

def kit (P : Type) : Kit :=
  ⟨Id P,Sum.elim (fun _ => gate) (fun _ => pair),P × Bool,Bool⟩

abbrev Cmd (P : Type) := Call P (kit P)
abbrev Code (P : Type) := Tree P (kit P) Bool
abbrev Log (P : Type) := Tape P (kit P)

def level : Id P → P
  | .inl c => c
  | .inr (c,_) => c

def tag : Cmd P → Option P
  | .read | .post .. => none
  | .write k _ => some k.1
  | .use i _ => some (level i)

def put (c : P) (b v : Bool) : Cmd P := .write (c,b) v
def act (c : P) (z : Op) : Cmd P := .use (Sum.inl c) z
def vote (c i : P) (v : Bool) : Cmd P := .use (Sum.inr (c,i)) v

noncomputable def team (c p : P) := decide (p = c)

/-- A captain collects all pair results. A challenger needs only the
result of its own match. Skipped terms contribute true to the conjunction. -/
noncomputable def poll (c p : P) : List P → Code P
  | [] => .done true
  | i :: l => if p = c ∨ p = i then
      .ask (vote c i (team c p)) fun r =>
        (poll c p l).bind fun b => .done (r && b)
    else poll c p l

noncomputable def round (c : P) (l : List P) (p : P) (v : Bool) : Code P :=
  .ask (put c (team c p) v) fun _ =>
    .ask (act c (.mark (team c p))) fun _ =>
      (poll c p l).bind fun b =>
        .ask (act c (.probe b)) fun w =>
          .ask .read fun arr => .done (arr (c,w))

noncomputable def run (p : P) (v : Bool) : List P → Code P
  | [] => .done v
  | c :: l =>
    (if p = c then (Tree.done v : Code P) else run p v l).bind (round c l p)

def init (P : Type) : Memory P (kit P) where
  cells i := match i with
    | .inl _ => Stage.empty
    | .inr _ => Slot.free
  regs _ := false
  logs _ := []

noncomputable def contest (l : List P) : Protocol P (kit P) :=
  ⟨init P,fun p v => run p v l⟩

variable {L : Log P} {c p i : P} {k : ℕ}

def stage (L : Log P) (c : P) (k : ℕ) : Stage := (L.mem k).cells (Sum.inl c)
def slot (L : Log P) (c i : P) (k : ℕ) : Slot := (L.mem k).cells (Sum.inr (c,i))

def Start (L : Log P) := (∀ c, stage L c 0 = .empty) ∧ (∀ c i, slot L c i 0 = .free)

noncomputable def answer (L : Log P) (c i p : P) (k : ℕ) := (pairStep (team c p) (slot L c i k)).2

theorem cost_act (j : Id P) (c : P) (z : Op) :
    (act c z).cost j = if j = .inl c then 1 else 0 := by
  by_cases h : j = .inl c
  · subst j; simp [Call.cost,act]; rfl
  · simp [Call.cost,act,h]; exact Ne.symm h

theorem cost_vote (j : Id P) (c i : P) (v : Bool) :
    (vote c i v).cost j = if j = .inr (c,i) then 1 else 0 := by
  by_cases h : j = .inr (c,i)
  · subst j; simp [Call.cost,vote]; rfl
  · simp [Call.cost,vote,h]; exact Ne.symm h

end Bank

end TruthMines.Results.TwoShotSeparation
