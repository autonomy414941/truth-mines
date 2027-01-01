module

public import TruthMines.Core.Combinatorics.SimplicialComplex.BlockExpansion
public import TruthMines.Results.StanleyIdeal.Certificate
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# Labels that forget a prescribed symbol

A word has an independent symbol for every nonface. At a vertex v,
record only the symbols indexed by nonfaces containing v. Distinct
words then differ on a nonface. Filling all blocks of a nonface S
makes the resulting set independent of the symbol at S.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset

open Core.Combinatorics Function
open scoped Classical

variable {V : Type}

abbrev Missing (K : Set (Finset V)) := {s // s ∉ K}
abbrev Letter (K : Set (Finset V)) := Option (Missing K)
abbrev Word (K : Set (Finset V)) := Missing K → Letter K
abbrev Label (K : Set (Finset V)) := Option (Word K)
abbrev Ground (K : Set (Finset V)) := V × Label K

variable {K : Set (Finset V)} [DecidableEq V]

def label (w : Word K) (v : V) : Label K :=
  some (fun s => if v ∈ s.val then w s else none)

variable [Fintype V] [Fintype (Missing K)]

noncomputable def piece (w : Word K) := cut (label w)
noncomputable def ambient (K : Set (Finset V)) [Fintype (Missing K)] :=
  expanded (Prod.fst : Ground K → V) K

theorem piece_mem (hk : Complex K) (w : Word K) : piece w ∈ ambient K := by
  change full Prod.fst (liftSet (label w) ∅) ∈ K
  rw [full_lift]
  exact hk.1

theorem piece_nonempty [Nonempty V] (w : Word K) : (piece w).Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨(v, none), mem_cut.mpr (by simp [label])⟩

theorem incompatible (hk : Complex K) {w z : Word K} (hn : w ≠ z) :
    piece w ∪ piece z ∉ ambient K := by
  intro h
  obtain ⟨s, hs⟩ : ∃ s, w s ≠ z s := Function.ne_iff.mp hn
  apply s.property
  apply hk.2 _ h
  intro v hv
  apply mem_full.mpr
  rintro ⟨i,b⟩ rfl
  by_cases hb : b = label w i
  · apply mem_union_right
    apply mem_cut.mpr
    rw [hb]
    intro he
    have := congrFun (Option.some.inj he) s
    simp [hv, hs] at this
  exact mem_union_left _ (mem_cut.mpr hb)

theorem forget (w : Word K) (s : Missing K) (c : Letter K) :
    liftSet (label (update w s c)) s.val = liftSet (label w) s.val := by
  ext ⟨v,b⟩
  by_cases hv : v ∈ s.val
  · simp [hv]
  have he : label (update w s c) v = label w v := by
    apply congrArg some
    funext j
    by_cases hj : j = s
    · simp [hj, hv]
    simp [update_of_ne hj]
  simp [he]

end TruthMines.Results.StanleyIdeal
