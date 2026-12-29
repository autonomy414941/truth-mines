module

public import TruthMines.Results.ZetaMultiplicity.Cosets
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.Tactic.Group

/-!
# A permutation identity from a Frobenius subgroup

Work inside a possibly larger group G. A subgroup C acts on U by
conjugation and each nonidentity element acts without fixed points
outside the identity. Neither group needs to be abelian.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical Pointwise

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type*} [Group G] {C U : Subgroup G}

structure FrobeniusPair (C U : Subgroup G) : Prop where
  normalizes : C ≤ Subgroup.normalizer U
  free : ∀ ⦃c u : G⦄, c ∈ C → c ≠ 1 → u ∈ U → c * u = u * c → u = 1

namespace FrobeniusPair

variable (h : FrobeniusPair C U)

include h in
theorem disjoint {c : G} (hc : c ∈ C) (hu : c ∈ U) : c = 1 := by
  by_contra hn
  exact hn (h.free hc hn hu rfl)

def equiv (h : FrobeniusPair C U) : C × U ≃ ↥(C ⊔ U) :=
  Equiv.ofBijective (fun p => ⟨p.1.val * p.2.val, Subgroup.mul_mem_sup p.1.property p.2.property⟩)
    (by
      constructor
      · rintro ⟨c, u⟩ ⟨d, v⟩ he
        replace he : c.val * u.val = d.val * v.val := congrArg Subtype.val he
        have h₁ : d.val⁻¹ * c.val = v.val * u.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
        have h₂ := h.disjoint (C.mul_mem (C.inv_mem d.property) c.property)
          (h₁.symm ▸ U.mul_mem v.property (U.inv_mem u.property))
        obtain rfl : d = c := Subtype.ext (inv_mul_eq_one.mp h₂)
        exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
      · rintro ⟨g, hg⟩
        rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ h.normalizes] at hg
        obtain ⟨c, hc, u, hu, rfl⟩ := hg
        exact ⟨(⟨c, hc⟩, ⟨u, hu⟩), rfl⟩)

variable [Finite G]

include h in
theorem conjugate {c u : G} (hc : c ∈ C) (hn : c ≠ 1) (hu : u ∈ U) :
    IsConj (c * u) c := by
  let φ : U →* U :=
    { toFun := fun v => ⟨c * v.val * c⁻¹, ((Subgroup.mem_normalizer_iff.mp
        (h.normalizes hc)) v.val).mp v.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hf : MonoidHom.FixedPointFree φ := fun v he => Subtype.ext
    (h.free hc hn v.property (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he)))
  obtain ⟨v, hv⟩ := hf.commutatorMap_surjective ⟨u, hu⟩
  have he : v.val * (c * v.val * c⁻¹)⁻¹ = u := by
    simpa only [MonoidHom.commutatorMap_apply, div_eq_mul_inv] using
      (show v.val / (c * v.val * c⁻¹) = u from congrArg Subtype.val hv)
  refine IsConj.symm (isConj_iff.mpr ⟨c * v.val, ?_⟩)
  rw [← he]
  group

include h in
theorem relation (x : G) :
    Nat.card C * fixed x C + fixed x U =
      1 * fixed x ⊥ + Nat.card C * fixed x (C ⊔ U) := by
  let : Fintype C := Fintype.ofFinite _
  let : Fintype U := Fintype.ofFinite _
  let : Fintype ↥(C ⊔ U) := Fintype.ofFinite _
  have he := sum_transporters x (C ⊔ U)
  rw [← Nat.card_congr h.equiv, Nat.card_prod, ← Equiv.sum_comp h.equiv, Fintype.sum_prod_type] at he
  change (∑ c : C, ∑ u : U, transporters x (c.val * u.val)) = _ at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := U))
  rw [mul_add, mul_add, mul_left_comm (Nat.card U) (Nat.card C) (fixed x (C ⊔ U)),
    ← mul_assoc (Nat.card C), ← he, ← sum_transporters, ← sum_transporters, mul_sum,
    ← add_sum_erase _ _ (mem_univ (1 : C)),
    ← add_sum_erase _ (fun c : C => ∑ u : U, transporters x (c.val * u.val))
      (mem_univ (1 : C)), Subgroup.coe_one, transporters_one, one_mul]
  have hs : ∑ c ∈ univ.erase (1 : C), ∑ u : U, transporters x (c.val * u.val) =
      ∑ c ∈ univ.erase (1 : C), Nat.card U * transporters x c.val := by
    refine sum_congr rfl fun c hc => ?_
    have hn : c.val ≠ 1 := fun e => (mem_erase.mp hc).1 (Subtype.ext e)
    simp [fun u : U => transporters_conj x (h.conjugate c.property hn u.property),
      Nat.card_eq_fintype_card]
  simp only [hs, one_mul]
  omega

end FrobeniusPair

end TruthMines.ZetaMultiplicity
