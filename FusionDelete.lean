module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-!
# Directed deletion for the fused Wilson pair

An A pin (two raw links) feeds at most four Q pairs and four E
links. A Q pair feeds at most four G links. The routed lower bound
survives after removing the forward closure. This file proves the
closure and its entropy count on arbitrary incidence structures,
allowing arbitrary overlap. The lattice incidences are external.
-/

@[expose] public section
namespace FusionDelete
open Finset

variable {A B Q E G : Type*}

theorem image_bound [DecidableEq B] (s : Finset A) (f : A → Finset B) {k : ℕ}
    (h : ∀ i, (f i).card ≤ k) :
    (s.biUnion f).card ≤ s.card * k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have eq : (insert i s).biUnion f = f i ∪ s.biUnion f := by
      ext j
      simp
    rw [eq,card_insert_of_notMem hi]
    have u := card_union_le (f i) (s.biUnion f)
    rw [add_mul,one_mul]
    have v := h i
    omega

structure Network (A Q E G : Type*) where
  q : A → Finset Q
  e : A → Finset E
  g : Q → Finset G
  hq : ∀ i, (q i).card ≤ 4
  he : ∀ i, (e i).card ≤ 4
  hg : ∀ i, (g i).card ≤ 4

variable [DecidableEq Q] [DecidableEq E] [DecidableEq G]
namespace Network

variable (d : Network A Q E G)

def first (a : Finset A) (q₀ : Finset Q) := q₀ ∪ a.biUnion d.q
def side (a : Finset A) (e₀ : Finset E) := e₀ ∪ a.biUnion d.e
def last (a : Finset A) (q₀ : Finset Q) (g₀ : Finset G) :=
  g₀ ∪ (d.first a q₀).biUnion d.g

variable {a : Finset A} {q₀ : Finset Q} {e₀ : Finset E} {g₀ : Finset G}

omit [DecidableEq E] [DecidableEq G] in
theorem surviveQ {i : Q} (hi : i ∉ d.first a q₀) :
    i ∉ q₀ ∧ ∀ j, i ∈ d.q j → j ∉ a := by
  simp only [first, mem_union, mem_biUnion, not_or] at hi
  exact ⟨hi.1,fun j t s => hi.2 ⟨j,s,t⟩⟩

omit [DecidableEq Q] [DecidableEq G] in
theorem surviveE {i : E} (hi : i ∉ d.side a e₀) :
    i ∉ e₀ ∧ ∀ j, i ∈ d.e j → j ∉ a := by
  simp only [side, mem_union, mem_biUnion, not_or] at hi
  exact ⟨hi.1,fun j t s => hi.2 ⟨j,s,t⟩⟩

omit [DecidableEq E] in
theorem surviveG {i : G} (hi : i ∉ d.last a q₀ g₀) :
    i ∉ g₀ ∧ ∀ j, i ∈ d.g j → j ∉ d.first a q₀ := by
  simp only [last, mem_union, mem_biUnion, not_or] at hi
  exact ⟨hi.1,fun j t s => hi.2 ⟨j,s,t⟩⟩

theorem cost (a : Finset A) (q₀ : Finset Q) (e₀ : Finset E) (g₀ : Finset G) :
    2*a.card + 2*(d.first a q₀).card + (d.side a e₀).card + (d.last a q₀ g₀).card ≤
    30*a.card + 6*q₀.card + e₀.card + g₀.card := by
  have v : (d.first a q₀).card ≤ q₀.card + a.card*4 :=
    (card_union_le _ _).trans (Nat.add_le_add_left (image_bound a d.q d.hq) _)
  have w : (d.side a e₀).card ≤ e₀.card + a.card*4 :=
    (card_union_le _ _).trans (Nat.add_le_add_left (image_bound a d.e d.he) _)
  have z : (d.last a q₀ g₀).card ≤ g₀.card + (d.first a q₀).card*4 :=
    (card_union_le _ _).trans
      (Nat.add_le_add_left (image_bound (d.first a q₀) d.g d.hg) _)
  omega
end Network
end FusionDelete
