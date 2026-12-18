module

public import TruthMines.TwoShot.Machine
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Nodup

/-!
# A test on a single deterministic object

Only the two actions of each process on this instance are scheduled here.
A second action may be a pass. Information about first replies is released
in an order that need not equal their physical order on the object.
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

abbrev Queries (P : Type) (T : Object) := P → Option T.Op
abbrev Replies (P : Type) (T : Object) := P → T.Reply

def _root_.TruthMines.Core.Distributed.SharedMemory.Object.probe
    (T : Object) (s : T.State) : Option T.Op → T.State × Option T.Reply
  | none => (s,none)
  | some a => ((T.run a s).1, some (T.run a s).2)

namespace Object
export Core.Distributed.SharedMemory.Object (probe)
end Object

structure Contest (P : Type) (T : Object) where
  start : T.State
  first : P → T.Op
  team : P → Bool
  onto : Surjective team

/-- Some occurrence of j is at or before some occurrence of i. -/
def Before (l : List P) (j i : P) : Prop :=
  ∃ u v, l = u ++ j :: v ∧ i ∈ j :: v

namespace Contest
variable {x : Contest P T} {r : Replies P T} {q : Queries P T}
  {v : P → Option T.Reply} {need : P → P → Prop} {b : Bool}
  {F S : Set P} {s : T.State}

/-- Legal physical histories. F and S record the first and second actions
already taken. A prerequisite j of i requires j's first action before i's
second. The first action of the whole history determines b. -/
inductive Hist (x : Contest P T) (r : Replies P T) (q : Queries P T)
    (v : P → Option T.Reply) (need : P → P → Prop) (b : Bool) :
    Set P → Set P → T.State → Prop
  | nil : Hist x r q v need b ∅ ∅ x.start
  | first {F S : Set P} {s : T.State} (h : Hist x r q v need b F S s) (i : P) (fresh : i ∉ F)
      (wins : F = ∅ → x.team i = b) (resp : (T.run (x.first i) s).2 = r i) :
      Hist x r q v need b (insert i F) S (T.run (x.first i) s).1
  | second {F S : Set P} {s : T.State} (h : Hist x r q v need b F S s) (i : P) (issued : i ∈ F)
      (fresh : i ∉ S) (req : ∀ j, need j i → j ∈ F)
      (resp : (T.probe s (q i)).2 = v i) :
      Hist x r q v need b F (insert i S) (T.probe s (q i)).1

theorem Hist.req (h : x.Hist r q v need b F S s) :
    ∀ i ∈ S, ∀ j, need j i → j ∈ F := by
  induction h with
  | nil => simp
  | first _ i _ _ _ ih => exact fun p hp j hj => .inr (ih p hp j hj)
  | second _ _ _ _ pre _ ih =>
    rintro p (rfl | hp)
    · exact pre
    · exact ih p hp

theorem Hist.weaken {w : P → P → Prop} (h : x.Hist r q v need b F S s)
    (hw : ∀ j i, i ∈ S → w j i → need j i) : x.Hist r q v w b F S s := by
  induction h with
  | nil => exact .nil
  | first _ i f l a ih => exact .first (ih hw) i f l a
  | second _ i f l d a ih =>
    exact .second (ih fun j p hp => hw j p (.inr hp)) i f l
      (fun j hj => d j (hw j i (.inl rfl) hj)) a

/-- With the advertised first replies and possible second actions, an
observer could see z as its second reply in a b-first history. Unannounced
first actions may occur anywhere. Any subset of the advertised second
actions can still be outstanding. -/
def CanSee (x : Contest P T) (A : Set P) (r : Replies P T) (q : Queries P T)
    (need : P → P → Prop) (p : P) (z : Option T.Reply) (b : Bool) : Prop :=
  ∃ F S s, ∃ (r' : Replies P T) (q' : Queries P T) (v : P → Option T.Reply), x.Hist r' q' v need b F S s ∧ A ⊆ F ∧ S ⊆ A ∧ p ∈ S ∧
    (∀ i ∈ A, r' i = r i) ∧ (∀ i ∈ S, q' i = q i) ∧ v p = z

def Clear (x : Contest P T) (A : Set P) (r : Replies P T) (q : Queries P T)
    (need : P → P → Prop) : Prop :=
  ∀ p z b c, x.CanSee A r q need p z b → x.CanSee A r q need p z c → b = c

/-- In the complete case all first actions precede every second action. -/
def Good (x : Contest P T) (r : Replies P T) (q : Queries P T) : Prop :=
  x.Clear Set.univ r q (fun _ _ => True)

/-- Each edge has a common coordinate. The others could agree on which
endpoint to use with a helper excluding that coordinate. -/
def Join (x : Contest P T) (r : Replies P T) (q q' : Queries P T) : Prop :=
  x.Good r q ∧ x.Good r q' ∧ ∃ i, q i = q' i

end Contest

/-- Entries already chosen on an ordered prefix cannot depend on the
suffix, including its replies. -/
structure Rule (P : Type) (T : Object) where
  pick : List P → Replies P T → Queries P T
  stable : ∀ {l l' : List P} {r r' : Replies P T}, l <+: l' → l'.Nodup →
    (∀ i ∈ l, r i = r' i) → ∀ i ∈ l, pick l r i = pick l' r' i

def Full (l : List P) : Prop := l.Nodup ∧ ∀ p, p ∈ l

structure Passes (x : Contest P T) (f : Rule P T) : Prop where
  early : ∀ l : List P, l.Nodup → ∀ r,
    x.Clear {i | i ∈ l} r (f.pick l r) (Before l)
  along : ∀ l m : List P, Full l → Full m → ∀ r,
    Relation.ReflTransGen (x.Join r) (f.pick l r) (f.pick m r)

def Pass (P : Type) (T : Object) : Prop := ∃ x : Contest P T, ∃ f, Passes x f

end TruthMines.TwoShot
