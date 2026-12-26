module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.MetricTSPOneTwoGap.Statement

/-!
# Metric TSP and Subtour-Elimination LP Foundations

Standard symmetric Metric TSP and Held–Karp / Dantzig–Fulkerson–Johnson subtour-elimination
linear program (`subtourLP n`, `IsMetric`, `lpCost`, `tourCost`, matching the Mathlib
`SimpleGraph.Walk.IsHamiltonianCycle` interface), together with cut-edge incidence lemmas
and list-to-`Finset` multiplicity summation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- Nonnegative symmetric edge costs satisfying the triangle inequality. -/
def IsMetric {n : ℕ} (c : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ e, 0 ≤ c e) ∧ ∀ u v w : Fin n, c s(u, w) ≤ c s(u, v) + c s(v, w)

lemma mem_edgeFinset_iff {n : ℕ} {u v : Fin n} :
    s(u, v) ∈ edgeFinset n ↔ u ≠ v := by
  simp [edgeFinset, Sym2.mk_isDiag_iff]

lemma mem_cutEdges_iff {n : ℕ} (S : Finset (Fin n)) {u v : Fin n} :
    s(u, v) ∈ cutEdges S ↔ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [cutEdges, mem_filter, mem_univ, true_and, mem_compl, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

lemma cutEdges_subset_edgeFinset {n : ℕ} (S : Finset (Fin n)) :
    cutEdges S ⊆ edgeFinset n := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cutEdges_iff] at he
    rw [mem_edgeFinset_iff]
    intro h
    subst h
    rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact hv hu

lemma mem_cutEdges_singleton_iff {n : ℕ} (w : Fin n) {u v : Fin n} (huv : u ≠ v) :
    s(u, v) ∈ cutEdges ({w} : Finset (Fin n)) ↔ (w = u ∨ w = v) := by
  rw [mem_cutEdges_iff]
  simp only [mem_singleton]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, huv.symm⟩
    · exact Or.inr ⟨rfl, huv⟩

lemma sum_singleton_cut_potentials {n : ℕ} (π : Fin n → ℝ) {e : Sym2 (Fin n)}
    (he : e ∈ edgeFinset n) :
    (∑ w : Fin n, if e ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) =
      Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mem_edgeFinset_iff.mp he
    have hcongr :
        (∑ w : Fin n, if s(u, v) ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) =
          ∑ w : Fin n, if (w = u ∨ w = v) then π w else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [mem_cutEdges_singleton_iff w huv]
    rw [hcongr]
    have hpair : (Finset.univ.filter fun w : Fin n => w = u ∨ w = v) = {u, v} := by
      ext w; simp
    rw [← Finset.sum_filter, hpair, Finset.sum_pair huv]
    rfl

lemma list_map_sum_eq_finset_count {α : Type*} [DecidableEq α] (f : α → ℝ)
    (S : Finset α) (L : List α) (hL : ∀ a ∈ L, a ∈ S) :
    (L.map f).sum = ∑ e ∈ S, f e * (L.count e : ℝ) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : a ∈ S := hL a List.mem_cons_self
    have htl : ∀ b ∈ tl, b ∈ S := fun b hb => hL b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons, ih htl]
    have hsplit :
        (∑ e ∈ S, f e * ((a :: tl).count e : ℝ)) =
          f a + ∑ e ∈ S, f e * (tl.count e : ℝ) := by
      have hterm :
          (∑ e ∈ S, f e * ((a :: tl).count e : ℝ)) =
            ∑ e ∈ S, (f e * (tl.count e : ℝ) + if e = a then f a else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hea : e = a
        · subst hea
          simp [List.count_cons_self]
          ring
        · have hne : a ≠ e := Ne.symm hea
          simp [List.count_cons_of_ne hne, hea]
      rw [hterm, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', ha, add_comm]
    linarith

end TruthMines.Results.MetricTSPOneTwoGap
