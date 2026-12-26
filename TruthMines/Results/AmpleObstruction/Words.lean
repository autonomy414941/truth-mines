module

public import TruthMines.Results.AmpleObstruction.Binary
public import Mathlib.Tactic.FinCases

/-!
# The seven coordinates

Bit 3 is the distinguished coordinate. The two triples occupy
bits 0 through 2 and 4 through 6, respectively.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

abbrev Point := Option (Bool × Fin 3)
abbrev Word := BitVec 7

def index : Point → ℕ
  | none => 3
  | some (false, j) => j.val
  | some (true, j) => j.val + 4

def word (v : Word) : Row Point := fun i => v.getLsbD (index i)

def pack (y : Row Point) : Word :=
  BitVec.ofBoolListLE [y (some (false, 0)), y (some (false, 1)), y (some (false, 2)),
    y none, y (some (true, 0)), y (some (true, 1)), y (some (true, 2))]

@[simp] theorem word_pack (y : Row Point) : word (pack y) = y := by
  funext i
  rcases i with _ | ⟨b, j⟩
  · simp only [word, pack, BitVec.getLsbD_ofBoolListLE]
    rfl
  · cases b <;> fin_cases j <;> simp only [word, pack, BitVec.getLsbD_ofBoolListLE] <;> rfl

theorem index_lt (i : Point) : index i < 7 := by
  rcases i with _ | ⟨b, j⟩
  · decide
  · cases b <;> fin_cases j <;> decide

theorem index_onto : ∀ i : Fin 7, ∃ j, index j = i.val := by
  intro i
  fin_cases i
  · exact ⟨some (false, 0), rfl⟩
  · exact ⟨some (false, 1), rfl⟩
  · exact ⟨some (false, 2), rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some (true, 0), rfl⟩
  · exact ⟨some (true, 1), rfl⟩
  · exact ⟨some (true, 2), rfl⟩

theorem word_injective : Function.Injective word := by
  intro u v he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨j, hj⟩ := index_onto ⟨i, hi⟩
  change index j = i at hj
  rw [← hj]
  exact congrFun he j

@[simp] theorem pack_word (x : Word) : pack (word x) = x :=
  word_injective (word_pack _)

theorem agree_iff (s u v : Word) :
    Agree (word s) (word u) (word v) ↔ u &&& s = v &&& s := by
  constructor
  · intro h
    apply word_injective
    funext j
    simp only [word, BitVec.getLsbD_and]
    cases hs : s.getLsbD (index j) <;> simp
    exact h j hs
  · intro h i hi
    have e := congrArg (fun z : Word => z.getLsbD (index i)) h
    change s.getLsbD (index i) = true at hi
    simpa [word, hi] using e

theorem off_iff (s u v : Word) :
    (∀ i, word s i = false → word u i = word v i) ↔ u &&& (~~~s) = v &&& (~~~s) := by
  rw [← agree_iff]
  simp [Agree, word, index_lt]

/-- A nonzero triple in the indicated position. -/
def Live (y : Row Point) (b : Bool) : Prop := ∃ j, y (some (b, j)) = true

/-- A row of a word-coded class. -/
def encoded (m : ℕ) : Family Point := {y | m.testBit (pack y).toNat = true}

@[simp] theorem mem_encoded (m : ℕ) (u : Word) :
    word u ∈ encoded m ↔ m.testBit u.toNat = true := by
  simp [encoded]

end TruthMines.Results.AmpleObstruction
