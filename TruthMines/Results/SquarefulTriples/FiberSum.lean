module

public import TruthMines.Results.SquarefulTriples.Parity

/-!
# Counting by finite fibers
-/

@[expose] public section

open Finset

namespace SquarefulTriples

variable {α β : Type*} {S : Set α} {g : α → β} {t : Finset β}

def slice (S : Set α) (g : α → β) (y : β) := {x | x ∈ S ∧ g x = y}

lemma sum_slices (hm : ∀ x ∈ S, g x ∈ t) (hf : ∀ y ∈ t, (slice S g y).Finite) :
    S.Finite ∧ S.ncard = ∑ y ∈ t, (slice S g y).ncard := by
  classical
  have hi : g '' S ⊆ t := by rintro _ ⟨x,hx,rfl⟩; exact hm x hx
  have hs : S.Finite := Set.Finite.of_finite_fibers g (t.finite_toSet.subset hi)
    (fun y hy => hf y (hi hy))
  refine ⟨hs,?_⟩
  have he : ∀ y, slice S g y = ↑(hs.toFinset.filter (fun x => g x = y)) := by
    intro y
    ext x
    simp [slice]
  simp_rw [he,Set.ncard_coe_finset]
  rw [sum_card_fiberwise_eq_card_filter hs.toFinset t g,filter_true_of_mem (fun x hx => hm x (hs.mem_toFinset.mp hx)),
    Set.ncard_eq_toFinset_card S hs]

lemma two_slices (hm : ∀ x ∈ S, g x ∈ t)
    (he : ∀ y ∈ t, ∃ x z, x ≠ z ∧ slice S g y = {x,z}) :
    S.Finite ∧ S.ncard = 2 * #t := by
  have hh (y) (hy : y ∈ t) := Set.ncard_eq_two.mpr (he y hy)
  obtain ⟨hf,hs⟩ := sum_slices hm (fun y hy =>
    Set.finite_of_ncard_ne_zero (by rw [hh y hy]; decide))
  refine ⟨hf,hs.trans ?_⟩
  rw [sum_congr rfl hh,sum_const,smul_eq_mul,mul_comm]

end SquarefulTriples
