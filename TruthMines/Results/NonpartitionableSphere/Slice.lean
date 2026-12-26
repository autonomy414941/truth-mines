module

public import TruthMines.Results.NonpartitionableSphere.Ridges
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Option

/-!
# A distinguished factor of a join

Use an optional row index. Holding the distinguished row fixed and
then removing it identifies a slice with the smaller join.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableSphere

open Finset

open Core.Combinatorics StanleyIdeal

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {a : Finset V} {s : Finset (I × V)} {t : Finset (Option I × V)}

def prepend (a : Finset V) (s : Finset (I × V)) :=
  pack (fun i : Option I => i.elim a (row s))

def rest (t : Finset (Option I × V)) := pack fun i => row t (some i)

@[simp] theorem first_prepend (a : Finset V) (s : Finset (I × V)) :
    row (prepend a s) none = a := row_pack _ _

@[simp] theorem some_prepend (a : Finset V) (s : Finset (I × V)) (i : I) :
    row (prepend a s) (some i) = row s i := row_pack _ _

@[simp] theorem row_rest (t : Finset (Option I × V)) (i : I) :
    row (rest t) i = row t (some i) := row_pack _ _

theorem size_split (u : Finset (Option I × V)) :
    u.card = (row u none).card + (rest u).card := by
  rw [rows_card u, rows_card (rest u), Fintype.sum_option]
  simp only [row_rest]

theorem card_prepend (a : Finset V) (s : Finset (I × V)) :
    (prepend a s).card = a.card + s.card := by
  have he : rest (prepend a s) = s := rows_ext fun i => by simp
  rw [size_split, first_prepend, he]

theorem to_prepend : t ⊆ prepend a s ↔ row t none ⊆ a ∧ rest t ⊆ s := by
  rw [rows_sub, rows_sub]
  constructor
  · intro h
    exact ⟨by simpa using h none, fun i => by simpa using h (some i)⟩
  rintro ⟨h, h'⟩ (_ | i)
  · simpa using h
  simpa using h' i

theorem from_prepend : prepend a s ⊆ t ↔ a ⊆ row t none ∧ s ⊆ rest t := by
  rw [rows_sub, rows_sub]
  constructor
  · intro h
    exact ⟨by simpa using h none, fun i => by simpa using h (some i)⟩
  rintro ⟨h, h'⟩ (_ | i)
  · simpa using h
  simpa using h' i

theorem facet_prepend (ha : Facet K a) (hs : Facet (power I K) s) :
    Facet (power (Option I) K) (prepend a s) := by
  apply facet_rows.mpr
  rintro (_ | i)
  · simpa using ha
  simpa using facet_rows.mp hs i

theorem rest_mem (ht : t ∈ power (Option I) K) : rest t ∈ power I K := by
  intro i
  rw [row_rest]
  exact ht _

end TruthMines.Results.NonpartitionableSphere
