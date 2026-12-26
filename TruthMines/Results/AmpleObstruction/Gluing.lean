module

public import TruthMines.Results.AmpleObstruction.Gadget

/-!
# Joining two copies at a single site

The copies have disjoint triples and share bit 3. Reading that bit in
the second copy reverses it. A Boolean parameter indicates which of the
two triples is required to be nonzero in the input class.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

abbrev Site := Option (Bool × Bool × Fin 3)

def embed (a : Bool) : Point → Site
  | none => none
  | some t => some (a, t)

/-- Extract a mask, without changing its central bit. -/
def part (s : Row Site) (a : Bool) : Row Point := fun j => s (embed a j)

/-- Read labels in a copy, including the reversal at the central site. -/
def readRow (x : Row Site) (a : Bool) : Row Point :=
  fun i => x (embed a i) ^^ (a && i.isNone)

def putRow (a : Bool) (x z : Row Point) : Row Site
  | none => x none ^^ a
  | some (b, j) => if b = a then x (some j) else z (some j)

@[simp] theorem read_put (a : Bool) (x z : Row Point) :
    readRow (putRow a x z) a = x := by
  funext i
  cases i <;> simp [readRow, putRow, embed]

@[simp] theorem read_other (a : Bool) (x z : Row Point) (t : Bool × Fin 3) :
    readRow (putRow a x z) (!a) (some t) = z (some t) := by
  cases a <;> simp [readRow, putRow, embed]

theorem read_equal (x y : Row Site) (a : Bool) (i : Point) :
    readRow x a i = readRow y a i ↔ x (embed a i) = y (embed a i) :=
  Bool.xor_left_inj

theorem bool_cases (a b : Bool) : b = a ∨ b = !a := by cases a <;> cases b <;> simp

/-- On one of the two copies the opposite triple is zero. Whenever
the primary triple vanishes, both triples there must vanish and the
other copy must read as a row in `C`. -/
def joint (p : Bool) (C : Family Point) : Family Site :=
  {x | (∃ a, ¬Live (readRow x a) (!p)) ∧ ∀ a, ¬Live (readRow x (!a)) p →
    readRow x a ∈ C ∧ ¬Live (readRow x (!a)) (!p)}

theorem joint_of_row {p a : Bool} {C : Family Point} {x : Row Site}
    (hl : ∀ y ∈ C, Live y p) (hx : readRow x a ∈ C)
    (hz : ¬Live (readRow x (!a)) (!p)) : x ∈ joint p C := by
  refine ⟨⟨!a, hz⟩, ?_⟩
  intro b hb
  rcases bool_cases a b with rfl | rfl
  · exact ⟨hx, hz⟩
  · simp only [Bool.not_not] at hb
    exact (hb (hl _ hx)).elim

def inner := joint false firstClass
def outer := (joint true secondClass)ᶜ

theorem inner_subset : inner ⊆ outer := by
  intro x hx hf
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨hy, hz⟩ := hf.2 (!a) (by simpa using ha)
  exact disjoint_base (hx.2 (!a) hz).1 hy

end TruthMines.Results.AmpleObstruction
