module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# Partitioning a weighted graph

Minimize total monochromatic weight. In the resulting partition each vertex
sends at most a (1/p) fraction of its incident weight to its own class.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

open Finset

variable {V : Type} [DecidableEq V] {p : ℕ}

private def cost (s : Finset V) (E : V → V → ℕ) (f : V → Fin p) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, if f x = f y then E x y else 0

private def load (s : Finset V) (E : V → V → ℕ) (f : V → Fin p) (x : V) (i : Fin p) :=
  ∑ y ∈ s, if i = f y then E x y else 0

private lemma recolor (s : Finset V) (E : V → V → ℕ)
    (sym : ∀ x y, E x y = E y x) (loop : ∀ x, E x x = 0)
    (f : V → Fin p) (x : V) (hx : x ∈ s) (i : Fin p) :
    cost s E (Function.update f x i) + 2 * load s E f x (f x) =
      cost s E f + 2 * load s E f x i := by
  let row (j : Fin p) (y : V) := if j = f y then E x y else 0
  let delta (j : Fin p) (y z : V) :=
    (if y = x then row j z else 0) + (if z = x then row j y else 0)
  have total (j : Fin p) : ∑ y ∈ s, ∑ z ∈ s, delta j y z = 2 * load s E f x j := by
    simp only [delta, sum_add_distrib]
    rw [sum_comm (s := s) (t := s) (f := fun y z => if y = x then row j z else 0)]
    simp [hx, two_mul, load, row]
  rw [← total, ← total]
  unfold cost
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hy : y = x <;> by_cases hz : z = x
  · subst y z
    simp [delta, row, loop]
  · subst y
    simp [delta, row, hz, add_comm]
  · subst z
    simp [delta, row, hy, sym y x, loop, eq_comm, add_comm]
  · simp [delta, hy, hz]

/-- A large class with small internal weighted degree at every one of its vertices. -/
theorem exists_sparse_class [Fintype V] (s : Finset V) (E : V → V → ℕ)
    (sym : ∀ x y, E x y = E y x) (loop : ∀ x, E x x = 0) (hp : 0 < p) :
    ∃ t ⊆ s, s.card ≤ p * t.card ∧
      ∀ x ∈ t, p * (∑ y ∈ t, E x y) ≤ ∑ y ∈ s, E x y := by
  let _ : NeZero p := ⟨hp.ne'⟩
  obtain ⟨f, -, hf⟩ := exists_min_image univ (cost s E (p := p)) univ_nonempty
  have least (x : V) (hx : x ∈ s) (i : Fin p) : load s E f x (f x) ≤ load s E f x i := by
    have := hf (Function.update f x i) (mem_univ _)
    have := recolor s E sym loop f x hx i
    omega
  let cell (i : Fin p) := s.filter (fun y => f y = i)
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => (cell j).card) univ_nonempty
  refine ⟨cell i, filter_subset _ _, ?_, ?_⟩
  · have H := sum_le_sum (s := univ) (f := fun j => (cell j).card) (g := fun _ => (cell i).card) hi
    have hcard : ∑ j, (cell j).card = s.card := by
      simpa [cell] using s.sum_fiberwise f (fun _ => (1 : ℕ))
    simpa [hcard] using H
  · intro x hx
    obtain ⟨hxs, hxi⟩ := mem_filter.mp hx
    have H := sum_le_sum (s := univ) (fun j _ => least x hxs j)
    have heq (j : Fin p) : load s E f x j = ∑ y ∈ cell j, E x y := by
      simp only [cell, sum_filter, load, eq_comm]
    simp only [heq, hxi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    exact H.trans_eq (s.sum_fiberwise f (E x))

end TruthMines.Results.PairCoveringBounds
