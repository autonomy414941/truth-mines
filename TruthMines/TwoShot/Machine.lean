module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Deterministic shared objects and local decision trees

An instruction is a single atomic access. A process may inspect the entire
register array, blindly write a register, or post to a helper shared by all
processes except a designated one. Each helper records an ordered log and
returns its previous contents. An excluded caller gets a fixed empty reply
and has no effect. The remaining instructions use the specified object types.
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

/-- An operation includes its arguments. The state and response are deterministic. -/
structure Object where
  State : Type
  Op : Type
  Reply : Type
  run : Op → State → State × Reply

/-- A family of object instances, register names and message alphabet. -/
structure Kit where
  Id : Type
  obj : Id → Object
  Key : Type
  Msg : Type

variable {P : Type} {K : Kit}

structure Memory (P : Type) (K : Kit) where
  cells : ∀ i, (K.obj i).State
  regs : K.Key → K.Msg
  logs : P → List (P × K.Msg)

inductive Call (P : Type) (K : Kit)
  | read
  | write (k : K.Key) (v : K.Msg)
  | post (except : P) (v : K.Msg)
  | use (i : K.Id) (op : (K.obj i).Op)

def Call.Result : Call P K → Type
  | .read => K.Key → K.Msg
  | .write .. => Unit
  | .post .. => List (P × K.Msg)
  | .use i _ => (K.obj i).Reply

noncomputable def Call.eval (p : P) (m : Memory P K) :
    (c : Call P K) → Memory P K × c.Result := by
  classical
  exact fun
    | .read => (m, m.regs)
    | .write k v => ({m with regs := update m.regs k v}, ())
    | .post e v => if p = e then (m, []) else
        ({m with logs := update m.logs e (m.logs e ++ [(p,v)])}, m.logs e)
    | .use i a =>
        let y := (K.obj i).run a (m.cells i)
        ({m with cells := update m.cells i y.1}, y.2)

inductive Tree (P : Type) (K : Kit) (D : Type)
  | done (d : D)
  | ask (c : Call P K) (f : c.Result → Tree P K D)

variable {D E : Type}

def Tree.bind (g : D → Tree P K E) : Tree P K D → Tree P K E
  | .done d => g d
  | .ask c f => .ask c fun r => (f r).bind g

@[simp] theorem Tree.bind_done (d : D) (g : D → Tree P K E) :
    (Tree.done d).bind g = g d := rfl
@[simp] theorem Tree.bind_ask (c : Call P K) (f : c.Result → Tree P K D)
    (g : D → Tree P K E) :
    (Tree.ask c f).bind g = .ask c fun r => (f r).bind g := rfl

/-- A uniform bound on the number of calls on a local path. -/
def Tree.Short : Tree P K D → ℕ → Prop
  | .done _, _ => True
  | .ask c f, n => ∃ k < n, ∀ r : c.Result, (f r).Short k

noncomputable def Call.cost (i : K.Id) : Call P K → ℕ := by
  classical
  exact fun
    | .use j _ => if j = i then 1 else 0
    | _ => 0

/-- Per-instance quota on every branch, including unused branches. -/
def Tree.Limit (i : K.Id) : Tree P K D → ℕ → Prop
  | .done _, _ => True
  | .ask c f, n => ∃ k, k + c.cost i ≤ n ∧ ∀ r : c.Result, (f r).Limit i k

structure Config (P : Type) (K : Kit) (D : Type) where
  mem : Memory P K
  pc : P → Tree P K D

namespace Config

noncomputable def move (x : Config P K D) (p : P) : Config P K D := by
  classical
  exact match x.pc p with
    | .done _ => x
    | .ask c f =>
      let y := c.eval p x.mem
      ⟨y.1, update x.pc p (f y.2)⟩

noncomputable def run (x : Config P K D) (ps : List P) : Config P K D :=
  ps.foldl move x

variable {x y z : Config P K D} {p q : P} {d : D}

@[simp] theorem run_nil (x : Config P K D) : x.run [] = x := rfl
@[simp] theorem run_cons (x : Config P K D) (i : P) (l : List P) :
    x.run (i :: l) = (x.move i).run l := rfl
theorem run_append (x : Config P K D) (s t : List P) :
    x.run (s ++ t) = (x.run s).run t := List.foldl_append

theorem frozen (h : x.pc p = .done d) : x.move p = x := by simp [move,h]

open scoped Classical in
theorem moved {c : Call P K} {f : c.Result → Tree P K D} (h : x.pc p = .ask c f) :
    x.move p = ⟨(c.eval p x.mem).1, update x.pc p (f (c.eval p x.mem).2)⟩ := by
  simp [move,h]

open scoped Classical

theorem other (h : q ≠ p) : (x.move p).pc q = x.pc q := by
  cases e : x.pc p with
  | done => rw [frozen e]
  | ask => rw [moved e]; exact update_of_ne h _ _

theorem keep (h : x.pc p = .done d) (q : P) : (x.move q).pc p = .done d := by
  by_cases e : p = q
  · subst q; rwa [frozen h]
  · rwa [other e]

theorem retain (h : x.pc p = .done d) (l : List P) : (x.run l).pc p = .done d := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih => exact ih (keep h i)

def Possible (x : Config P K D) (d : D) : Prop :=
  ∃ (l : List P) (p : P), (x.run l).pc p = .done d

def Safe (x : Config P K D) : Prop :=
  ∀ (l : List P) (i j : P) (d e : D),
    (x.run l).pc i = .done d → (x.run l).pc j = .done e → d = e

def Bound (x : Config P K D) (n : ℕ) : Prop := ∀ p, (x.pc p).Short n

def Twice (x : Config P K D) : Prop := ∀ p i, (x.pc p).Limit i 2

end Config

end TruthMines.TwoShot
