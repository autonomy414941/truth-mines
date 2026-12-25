module

public import TruthMines.Results.TriangulatedCycle.Statement
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unoriented triangulations with prescribed boundary

The sides of each face are read in either order. The incidence condition
is per pair of vertices. It counts boundary occurrences once, and
interior edges twice. The parity argument does not require the surface
to be orientable or the vertex links to be connected.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

variable {V F : Type*} [Fintype F] {m : ℕ}

/-- Edge stars. -/
def Filling.star (K : Filling V F m) (x y : V) : Finset F :=
  univ.filter fun f ↦ 0 < (K.face f).value (unitEdge x y)

theorem Filling.star_le (K : Filling V F m) (x y : V) : #(K.star x y) ≤ 2 := by
  apply le_trans _ (K.incidence x y).1
  unfold star
  rw [card_filter]
  exact sum_le_sum fun f _ ↦ by split <;> omega

theorem Filling.mem_star (K : Filling V F m) (f : F) {x y : V}
    (h : let t := K.face f;
         (x = t.a ∧ y = t.b) ∨ (x = t.b ∧ y = t.c) ∨ (x = t.c ∧ y = t.a) ∨
         (y = t.a ∧ x = t.b) ∨ (y = t.b ∧ x = t.c) ∨ (y = t.c ∧ x = t.a)) :
    f ∈ K.star x y := by
  simp only [star, Triangle.value, edge, unitEdge]
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

section Parity

variable [Fintype V]

private theorem weighted (w : V → V → ℕ) (a b : V) :
    (∑ x, ∑ y, w x y * edge (unitEdge x y) a b) = edge w a b := by
  simp only [edge, unitEdge, mul_add, sum_add_distrib, ite_and, mul_ite, mul_one, mul_zero]
  simp

private theorem incidence_sum {α : Type*} (s : Finset α) (w : V → V → ℕ)
    (a b : α → V) : (∑ x, ∑ y, w x y * ∑ i ∈ s, edge (unitEdge x y) (a i) (b i)) =
      ∑ i ∈ s, edge w (a i) (b i) := by
  simp_rw [mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [weighted]

theorem Filling.weighted_incidence (K : Filling V F m) (w : V → V → ℕ) :
    ∃ d : ℕ, (∑ f, (K.face f).value w) = rimSum K.rim m w + 2*d := by
  choose d hd using fun x y ↦ (K.incidence x y).2
  refine ⟨∑ x, ∑ y, w x y * d x y, ?_⟩
  have he := congrArg (fun g : V → V → ℕ ↦ ∑ x, ∑ y, w x y * g x y)
    (funext fun x ↦ funext (hd x))
  dsimp only [Triangle.value, rimSum] at he ⊢
  simp only [sum_add_distrib, mul_add, mul_left_comm _ 2, incidence_sum,
    ← mul_sum (a := 2)] at he
  simpa only [sum_add_distrib] using he

inductive Color
  | low | high | tip
  deriving DecidableEq

open Color

def mark (x y : Color) : ℕ := if x = high ∧ y = tip then 1 else 0

def Rainbow (a b c : Color) : Prop :=
  ((a = low ∧ b = high) ∨ (a = high ∧ b = low)) ∧ c = tip

private theorem color_check (a b c : Color)
    (h : (Triangle.value mark ⟨a,b,c⟩) % 2 = 1) :
    Rainbow a b c ∨ Rainbow b c a ∨ Rainbow c a b := by
  cases a <;> cases b <;> cases c <;>
    simp [Triangle.value, mark, edge, Rainbow] at h ⊢

theorem Filling.rainbow (K : Filling V F m) (c : V → Color)
    (h : rimSum K.rim m (fun x y ↦ mark (c x) (c y)) = 1) :
    ∃ f, let t := K.face f;
         Rainbow (c t.a) (c t.b) (c t.c) ∨ Rainbow (c t.b) (c t.c) (c t.a) ∨
           Rainbow (c t.c) (c t.a) (c t.b) := by
  let w := fun x y ↦ mark (c x) (c y)
  obtain ⟨d,hd⟩ := K.weighted_incidence w
  change rimSum K.rim m w = 1 at h
  rw [h] at hd
  suffices ∃ f, (K.face f).value w % 2 = 1 by
    obtain ⟨f,hf⟩ := this
    exact ⟨f, color_check _ _ _ hf⟩
  by_contra! hnone
  have he : (∑ f, (K.face f).value w) = 2 * ∑ f, (K.face f).value w / 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun f _ ↦ by have := hnone f; omega
  omega

end Parity
end TruthMines.Results.TriangulatedCycle
