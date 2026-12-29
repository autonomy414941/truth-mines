module

public import TruthMines.Results.CodedConsensus.Distance

/-!
# Consensus by repairing a single codeword

Each data write changes one coordinate. Before returning to the
collection loop, a writer must notify all processes individually.
The two tests of the reader's own notification flag have different
roles. One authorizes a repair and the other authorizes a decision.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

noncomputable section

inductive Phase (n : ℕ) (X : Type)
  | start
  | notify (remaining : List (Fin n))
  | scan (remaining : List X) (buf : Bits X)
  | consult (buf : Bits X)
  | store (d : Fin n) (x : X)
  | confirm (d : Fin n)
  | done (d : Fin n)

/-- Data coordinates, proposal flags and notification flags. -/
abbrev Address (n : ℕ) (X : Type) := X ⊕ Fin n ⊕ Fin n

def dataAt (x : X) : Address n X := .inl x
def presentAt (d : Fin n) : Address n X := .inr (.inl d)
def dirtyAt (i : Fin n) : Address n X := .inr (.inr i)

namespace Code

variable (C : Code n X)

def plan (u : Bits X) (d : Fin n) : Phase n X :=
  if h : ∃ x, u x ≠ C.word d x then .store d h.choose else .confirm d

omit [DecidableEq X] in
theorem plan_cases (u : Bits X) (d : Fin n) :
    (u = C.word d ∧ C.plan u d = .confirm d) ∨
    ∃ x, u x ≠ C.word d x ∧ C.plan u d = .store d x := by
  unfold plan
  split
  · rename_i h; exact .inr ⟨_,h.choose_spec,rfl⟩
  rename_i h
  exact .inl ⟨funext (fun x => not_not.mp fun e => h ⟨x,e⟩),rfl⟩

def target (d : Fin n) (u : Bits X) (b : Bool) : Fin n :=
  if b then C.decode d u else d

def protocol : Protocol n (Address n X) (Phase n X) where
  start := .start
  next i d s :=
    match s with
    | .start => .write (presentAt d) true (.notify [])
    | .notify (j :: js) => .write (dirtyAt j) true (.notify js)
    | .notify [] => .write (dirtyAt i) false (.scan univ.toList (fun _ => false))
    | .scan (x :: xs) u => .read (dataAt x) fun b => .scan xs (update u x b)
    | .scan [] u => .read (dirtyAt i) fun b => if b then .notify [] else .consult u
    | .consult u => .read (presentAt (C.decode d u)) fun b => C.plan u (C.target d u b)
    | .store v x => .write (dataAt x) (C.word v x) (.notify univ.toList)
    | .confirm v => .read (dirtyAt i) fun b => if b then .notify [] else .done v
    | .done v => .done v

end Code

/-- Separate projections of the single array of bits for reasoning. -/
structure Config (n : ℕ) (X : Type) where
  data : Bits X
  present : Bits (Fin n)
  dirty : Bits (Fin n)
  pc : Fin n → Phase n X

namespace Config

def init : Config n X :=
  ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => .start⟩

def encode (c : Config n X) : State n (Address n X) (Phase n X) :=
  ⟨Sum.elim c.data (Sum.elim c.present c.dirty),c.pc⟩

def set (c : Config n X) (i : Fin n) (s : Phase n X) : Config n X :=
  {c with pc := update c.pc i s}

def announce (c : Config n X) (i d : Fin n) : Config n X :=
  {c.set i (.notify []) with present := update c.present d true}

def notify (c : Config n X) (i j : Fin n) (js : List (Fin n)) : Config n X :=
  {c.set i (.notify js) with dirty := update c.dirty j true}

def clear (c : Config n X) (i : Fin n) : Config n X :=
  {c.set i (.scan univ.toList (fun _ => false)) with dirty := update c.dirty i false}

def store (c : Config n X) (i : Fin n) (x : X) (b : Bool) : Config n X :=
  {c.set i (.notify univ.toList) with data := update c.data x b}

def pick (c : Config n X) (C : Code n X) (d : Fin n) (u : Bits X) :=
  C.target d u (c.present (C.decode d u))

def step (c : Config n X) (C : Code n X) (a : Input n) (i : Fin n) : Config n X :=
  match c.pc i with
  | .start => c.announce i (a i)
  | .notify (j :: js) => c.notify i j js
  | .notify [] => c.clear i
  | .scan (x :: xs) u => c.set i (.scan xs (update u x (c.data x)))
  | .scan [] u => c.set i (if c.dirty i then .notify [] else .consult u)
  | .consult u => c.set i (C.plan u (c.pick C (a i) u))
  | .store v x => c.store i x (C.word v x)
  | .confirm v => c.set i (if c.dirty i then .notify [] else .done v)
  | .done _ => c

omit [Fintype X] [DecidableEq X] in
@[simp] theorem set_self (c : Config n X) (i : Fin n) (s : Phase n X) :
    (c.set i s).pc i = s := by simp [set]

omit [Fintype X] [DecidableEq X] in
@[simp] theorem set_other (c : Config n X) {i j : Fin n} (e : j ≠ i) (s : Phase n X) :
    (c.set i s).pc j = c.pc j := by simp [set,e]

theorem other (c : Config n X) (C : Code n X) (a : Input n) {i j : Fin n} (e : j ≠ i) :
    (c.step C a i).pc j = c.pc j := by
  unfold step
  split <;> simp [announce,notify,clear,store,e]

end Config

def play (C : Code n X) (a : Input n) (w : List (Fin n)) : Config n X :=
  w.foldl (fun c i => c.step C a i) Config.init

theorem append (C : Code n X) (a : Input n) (w : List (Fin n)) (i : Fin n) :
    play C a (w ++ [i]) = (play C a w).step C a i := by
  simp [play,List.foldl_append]

end

end TruthMines.Results.CodedConsensus
