module

public import TruthMines.Core.Combinatorics.StanleyDecomposition
public import Mathlib.Data.Fintype.Prod

/-!
# Stanley decompositions of powers of a face ring

A multi-exponent is standard if the support on each copy is a face.
In the fine multigrading every nonzero homogeneous vector is a scalar
multiple of a standard monomial. A Stanley space is given by its base
exponent and its free variables. Its entire translate of the corresponding
coordinate orthant must consist of standard monomials.
-/

@[expose] public section

namespace TruthMines.StanleyDeficit

open Finset

export TruthMines.Core.Combinatorics (Space)

variable {I V : Type} [Fintype V]

/-- Standard monomials of the join, or equivalently of the tensor power
on disjoint sets of variables. -/
def Standard (K : Set (Finset V)) (a : I × V → ℕ) : Prop :=
  ∀ i, (univ.filter fun v => 0 < a (i, v)) ∈ K

/-- Finitely many free Stanley spaces whose monomial sets partition
the set of standard monomials. -/
structure Decomposition (K : Set (Finset V)) (P : Finset (Space (I × V))) : Prop where
  free : ∀ p ∈ P, ∀ a, p.contains a → Standard K a
  partition : ∀ a, Standard K a → ∃! p, p ∈ P ∧ p.contains a

/-- The squarefree monomial indexed by a word of faces. -/
def square [DecidableEq V] {K : Set (Finset V)} (w : I → K) (z : I × V) : ℕ :=
  if z.2 ∈ (w z.1).val then 1 else 0

variable [DecidableEq V] {K : Set (Finset V)}

theorem square_standard (w : I → K) : Standard K (square w) := by
  intro i
  have he : (univ.filter fun v => 0 < square w (i, v)) = (w i).val := by
    ext v
    rw [mem_filter]
    by_cases hv : v ∈ (w i).val <;> simp [square, hv]
  rw [he]
  exact (w i).property

def Space.bottom (p : Space (I × V)) (i : I) : Finset V :=
  univ.filter fun v => 0 < p.base (i, v)

def Space.block [DecidableEq I] (p : Space (I × V)) (i : I) : Finset V :=
  Core.Combinatorics.prodRow p.free i

def Space.top [DecidableEq I] (p : Space (I × V)) (i : I) : Finset V :=
  Space.bottom p i ∪ Space.block p i

variable [DecidableEq I]

theorem Space.sandwich (p : Space (I × V)) {w : I → K} (h : p.contains (square w)) (i : I) :
    Space.bottom p i ⊆ (w i).val ∧ (w i).val ⊆ Space.top p i := by
  constructor
  · intro v hv
    have hh := (mem_filter.mp hv).2.trans_le (h (i, v)).1
    by_contra hn
    simp [square, hn] at hh
  intro v hv
  by_cases hf : (i, v) ∈ p.free
  · exact mem_union_right _ (Core.Combinatorics.mem_prodRow.mpr hf)
  apply mem_union_left
  apply mem_filter.mpr
  exact ⟨mem_univ _, by rw [← (h (i, v)).2 hf]; simp [square, hv]⟩

theorem Space.top_mem {P : Finset (Space (I × V))} (p : Space (I × V))
    (h : Decomposition K P) (hp : p ∈ P) (i : I) : Space.top p i ∈ K := by
  let a := fun z => p.base z + if z ∈ p.free then 1 else 0
  have hu : p.contains a := fun z => ⟨Nat.le_add_right _ _, fun hz => by simp [a, hz]⟩
  have he : Space.top p i = univ.filter fun v => 0 < a (i, v) := by
    ext v
    by_cases hv : (i, v) ∈ p.free <;>
      simp [Space.top, Space.block, Core.Combinatorics.prodRow, Space.bottom, a, hv]
  rw [he]
  exact h.free _ hp a hu i

end TruthMines.StanleyDeficit
