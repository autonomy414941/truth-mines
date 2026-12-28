module

public import TruthMines.Results.ZetaMultiplicity.Cosets

/-!
# A parity identity from reflections

If the outside coset of a dihedral subgroup consists of elements in
one ambient conjugacy class, its contribution is independent of the
rotation subgroup. Comparing two rotation subgroups thus yields a
multiple of two in the integral character ring.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type*} [Group G] [Fintype G]

theorem reflection_extension {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) (hc : ∀ c ∈ C, IsConj (c*j) j) :
    ∃ D : Subgroup G, j ∈ D ∧ C ≤ D ∧ 2 * Nat.card C = Nat.card D ∧
      ∀ x : G, 2 * fixed x D = fixed x C + transporters x j := by
  let D : Subgroup G :=
    { carrier := {g | g ∈ C ∨ ∃ c ∈ C, c*j = g}
      one_mem' := Or.inl C.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨a, ha, rfl⟩) (hb | ⟨b, hb, rfl⟩)
        · exact .inl (C.mul_mem ha hb)
        · exact .inr ⟨a*b, C.mul_mem ha hb, mul_assoc ..⟩
        · exact .inr ⟨a*b⁻¹, C.mul_mem ha (C.inv_mem hb), by
            rw [mul_assoc, mul_assoc, hi b hb]⟩
        · left
          rw [← mul_assoc, mul_assoc a j b, hi b hb, ← mul_assoc, mul_assoc _ j j, hj, mul_one]
          exact C.mul_mem ha (C.inv_mem hb)
      inv_mem' := by
        rintro a (ha | ⟨a, ha, rfl⟩)
        · exact .inl (C.inv_mem ha)
        · exact .inr ⟨a, ha, by
            rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right hj, hi _ (C.inv_mem ha), inv_inv]⟩ }
  let e : C ⊕ C ≃ D := Equiv.ofBijective
    (Sum.elim (fun a : C => (⟨a.val, Or.inl a.property⟩ : D))
      (fun a : C => (⟨a.val*j, Or.inr ⟨a.val, a.property, rfl⟩⟩ : D))) (by
    constructor
    · have h (a b : C) : a.val ≠ b.val * j :=
        fun he => hn ((C.mul_mem_cancel_left b.property).mp (he ▸ a.property))
      rintro (a | a) (b | b) he
      all_goals replace he := congrArg Subtype.val he
      all_goals
        first
        | exact congrArg Sum.inl (Subtype.ext he)
        | exact (h a b he).elim
        | exact (h b a he.symm).elim
        | exact congrArg Sum.inr (Subtype.ext (mul_right_cancel he))
    · rintro ⟨a, ha | ⟨b, hb, rfl⟩⟩
      · exact ⟨.inl ⟨a, ha⟩, rfl⟩
      · exact ⟨.inr ⟨b, hb⟩, rfl⟩)
  refine ⟨D, Or.inr ⟨1, C.one_mem, one_mul j⟩, fun _ h => Or.inl h, ?_, fun x => ?_⟩
  · rw [← Nat.card_congr e, Nat.card_sum, two_mul]
  have he := sum_transporters x D
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Nat.card_congr e, Nat.card_sum] at he
  change (∑ a : C, transporters x a.val) + (∑ b : C, transporters x (b.val*j)) = _ at he
  simp only [fun b : C => transporters_conj x (hc b b.property), sum_const, card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, sum_transporters] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := C))
  rw [mul_add, he, ← mul_assoc, mul_two]

theorem reflection_coset {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) (hc : ∀ c ∈ C, IsConj (c*j) j) :
    ∃ D : Subgroup G, ∀ x : G, 2 * fixed x D = fixed x C + transporters x j := by
  obtain ⟨D, _, _, _, h⟩ := reflection_extension hj C hn hi hc
  exact ⟨D, h⟩

end TruthMines.ZetaMultiplicity
