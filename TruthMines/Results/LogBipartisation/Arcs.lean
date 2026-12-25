module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TruthMines.Results.LogBipartisation.Reach

/-!
# Unit capacity flows and integer potentials

A flow is recorded by its used arcs. Conservation will be expressed
on all cuts separating the two terminal sets.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*}

abbrev Arcs (V : Type*) := Finset (V × V)

def exits (A : Arcs V) (U : Set V) : Arcs V :=
  A.filter fun e => e.1 ∈ U ∧ e.2 ∉ U

def endpoints (A : Arcs V) : Finset V :=
  A.image Prod.fst ∪ A.image Prod.snd

def Separates (S T U : Set V) : Prop :=
  S ⊆ U ∧ ∀ v ∈ T, v ∉ U

def side (U : Set V) (v : V) : ℤ := if v ∈ U then 1 else 0

def flux (U : Set V) (e : V × V) : ℤ := side U e.1 - side U e.2

def net (A : Arcs V) (U : Set V) : ℤ := ∑ e ∈ A, flux U e

def Balanced (A : Arcs V) (S T : Set V) (r : ℕ) : Prop :=
  ∀ U, Separates S T U → net A U = r

/-- Arcs rise in potential. Every rise of at least two must be used. -/
structure Compatible (B A : Arcs V) (p : V → ℕ) : Prop where
  used : ∀ ⦃u v⦄, (u,v) ∈ A → (u,v) ∈ B ∧ p u < p v
  free : ∀ ⦃u v⦄, (u,v) ∈ B → (u,v) ∉ A → p v ≤ p u + 1

structure Pinned (S T : Set V) (p : V → ℕ) (L : ℕ) : Prop where
  bound : ∀ v, p v ≤ L
  low : ∀ v ∈ S, p v = 0
  high : ∀ v ∈ T, p v = L

/-- A forward unit increase can be inserted or the reverse of a used
unit increase can be followed to cancel that arc. -/
def Residual (B A : Arcs V) (p : V → ℕ) (u v : V) : Prop :=
  ((u,v) ∈ B ∧ (u,v) ∉ A ∧ p v = p u + 1) ∨ ((v,u) ∈ A ∧ p u = p v + 1)

variable {A B : Arcs V} {U S T : Set V} {x y : V} {e : V × V} {p : V → ℕ}

@[simp] lemma mem_exits :
    e ∈ exits A U ↔ e ∈ A ∧ e.1 ∈ U ∧ e.2 ∉ U :=
  mem_filter

lemma in_endpoints (he : e ∈ A) :
    e.1 ∈ endpoints A ∧ e.2 ∈ endpoints A :=
  ⟨mem_union_left _ (mem_image.mpr ⟨e, he, rfl⟩),
   mem_union_right _ (mem_image.mpr ⟨e, he, rfl⟩)⟩

lemma endpoints_card (A : Arcs V) : (endpoints A).card ≤ 2 * A.card := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

lemma net_le (A : Arcs V) (U : Set V) : net A U ≤ (exits A U).card := by
  unfold net exits
  rw [← sum_boole]
  apply sum_le_sum
  intro e _
  unfold flux side
  split_ifs <;> first | omega | tauto

lemma net_eq (h : ∀ e ∈ A, e.2 ∈ U → e.1 ∈ U) :
    net A U = (exits A U).card := by
  unfold net exits
  rw [← sum_boole]
  apply sum_congr rfl
  intro e he
  specialize h e he
  unfold flux side
  split_ifs <;> first | omega | tauto

lemma Compatible.insert (h : Compatible B A p) (e : (x,y) ∈ B) (hxy : p x < p y) :
    Compatible B (insert (x,y) A) p where
  used := by
    intro u v huv
    rcases mem_insert.mp huv with eq | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨e, hxy⟩
    · exact h.used he
  free := by
    intro u v he ha
    exact h.free he fun h' => ha (mem_insert_of_mem h')

lemma Compatible.erase (h : Compatible B A p) (hxy : p y = p x+1) :
    Compatible B (A.erase (x,y)) p where
  used := fun _ _ he => h.used (mem_of_mem_erase he)
  free := by
    intro u v he ha
    by_cases eq : (u,v) = (x,y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact hxy.le
    · exact h.free he fun h' => ha (mem_erase.mpr ⟨eq, h'⟩)

end TruthMines.Results.LogBipartisation
