module

public import TruthMines.AverageTrace.Unbiased

/-!
# Independent row and column deletion

A grid is a list of rows. The trace carries just the ordered submatrix.
In particular no width is provided when all the rows have been lost.
-/

@[expose] public section

namespace TruthMines.MatrixTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace

variable {p : Parameter} {n : ℕ}

abbrev Grid := List Bits
abbrev Probe := Grid → ℂ

variable {U V : Grid} {I J : List ℕ}

def Square (n : ℕ) (U : Grid) := U.length = n ∧ ∀ x ∈ U, x.length = n

def entry {ι : Type} [Inhabited ι] (l : List ι) (i : ℕ) := l[i]?.getD default

def pick (I : List ℕ) (x : Bits) : Bits := I.map (entry x)

def columns (U : Grid) (I : List ℕ) : Grid := U.map (pick I)

def width (U : Grid) := (U.headD []).length

/-- Deleting indices from the ordered list of columns gives a single mask
for the whole grid. Independent row deletion follows, with no side information. -/
def submatrix (p : Parameter) (n : ℕ) (U : Grid) : Experiment Grid :=
  (trace p (List.range n)).bind fun I => trace p (columns U I)

lemma entry_range {ι : Type} [Inhabited ι] (l : List ι) :
    (List.range l.length).map (entry l) = l := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [entry,List.getElem?_eq_getElem hj]

lemma columns_range (h : Square n U) : columns U (List.range n) = U := by
  conv_rhs => rw [← List.map_id U]
  apply List.map_congr_left
  intro x hx
  rw [← h.2 x hx]
  exact entry_range x

lemma pick_comp (x : Bits) (h : ∀ i ∈ J, i ∈ List.range I.length) :
    pick J (pick I x) = pick (J.map (entry I)) x := by
  unfold pick
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hh := List.mem_range.mp (h i hi)
  have ht : i < (I.map (entry x)).length := by simpa
  simp only [Function.comp_apply,entry,List.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem hh,Option.getD_some,List.getElem_map]

lemma columns_comp (U : Grid) (h : ∀ i ∈ J, i ∈ List.range I.length) :
    columns (columns U I) J = columns U (J.map (entry I)) := by
  unfold columns
  rw [List.map_map]
  exact List.map_congr_left fun x _ => pick_comp x h

lemma trace_mem {ι : Type} {u v : List ι} {b : ι} (h : 0 < (trace p u).mass v)
    (hb : b ∈ v) : b ∈ u := by
  obtain ⟨l,hpos,rfl⟩ := from_push h
  clear h hpos
  induction l generalizing u with
  | nil => simp [selectBits] at hb
  | cons c l ih =>
    cases u with
    | nil => simp [selectBits] at hb
    | cons a u =>
      cases c
      · exact List.mem_cons_of_mem _ (ih hb)
      simp only [selectBits,ite_true,List.mem_cons] at hb
      exact List.mem_cons.mpr (hb.imp_right ih)

lemma dimensions (h : 0 < (submatrix p n U).mass V) (hu : U.length = n) :
    V.length ≤ n ∧ width V ≤ n := by
  obtain ⟨I,hI,hV⟩ := from_bind h
  refine ⟨(trace_le hV).trans (by simp [columns,hu]),?_⟩
  have hi : I.length ≤ n := by simpa using trace_le hI
  cases V with
  | nil => simp [width]
  | cons x v =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (trace_mem hV (List.mem_cons_self ..))
    simpa [width,pick] using hi

end

end TruthMines.MatrixTrace
