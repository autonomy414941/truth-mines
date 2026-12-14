import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log

/-!
# The ordinary vertex deck

A bijection matches deletions with multiplicity. Each card isomorphism may
relabel the surviving vertices independently. It is convenient to put both
graphs on one vertex type and extend the card isomorphisms by the missing pair.
-/

open SimpleGraph

namespace GraphReconstruction

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- Equality of the multisets of isomorphism classes of vertex-deleted cards. -/
def SameDeck : Prop :=
  ∃ e : V ≃ W, ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {e v}ᶜ)

/-- The conclusion of the Kelly–Ulam conjecture at a given graph. -/
def Reconstructible : Prop :=
  ∀ (U : Type) [Fintype U] (K : SimpleGraph U), SameDeck G K → Nonempty (G ≃g K)

/-- The card isomorphisms after using the deck matching to identify the two
vertex sets. Only the missing point is required to stay fixed. -/
def Matched (J : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ f : Equiv.Perm V, f v = v ∧
    ∀ x, x ≠ v → ∀ y, y ≠ v → (J.Adj (f x) (f y) ↔ G.Adj x y)

variable {G H}

theorem SameDeck.matched (h : SameDeck G H) :
    ∃ e : V ≃ W, Matched G (H.comap e) := by
  classical
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun v => ?_⟩
  obtain ⟨i⟩ := he v
  let c : {x : V // x ≠ v} ≃ {y : W // y ≠ e v} := i.toEquiv
  let a : {x : V // x = v} ≃ {y : W // y = e v} :=
    e.subtypeEquiv fun _ => e.injective.eq_iff.symm
  let f := (Equiv.sumCompl (· = v)).symm.trans <|
    (a.sumCongr c).trans (Equiv.sumCompl (· = e v))
  have hf (x : V) (hx : x ≠ v) : f x = (c ⟨x, hx⟩).val := by
    simp [f, Equiv.sumCompl_symm_apply_of_neg (p := (· = v)) hx]
  have hfv : f v = e v := by
    simp [f, a]
  refine ⟨f.trans e.symm, by simp [hfv], fun x hx y hy => ?_⟩
  simp only [comap_adj, Equiv.trans_apply, Equiv.apply_symm_apply, hf x hx, hf y hy]
  exact i.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

/-- The number of binary digits, with one digit reserved for zero. -/
def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem le_two_pow_bits (n : ℕ) : n ≤ 2 ^ bits n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

theorem bits_pos (n : ℕ) : 0 < bits n := Nat.succ_pos _

end GraphReconstruction
