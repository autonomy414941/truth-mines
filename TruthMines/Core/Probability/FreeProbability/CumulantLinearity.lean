/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.OrderedWord

/-! # Multilinearity of actual free cumulants

The ordinary moment product is linear in the value at one index:
exactly one partition block contains it. The Möbius transform preserves
this multilinearity, with no linearity assumption on the cumulants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem momentPart_congr (φ : A→ₗ[ℂ] ℂ) {x y : α→A} (P : NCPartition s)
    (h : ∀ a∈s, x a=y a) :
    momentPart φ x P=momentPart φ y P := by
  apply Finset.prod_congr rfl
  intro B hB
  rw [wordProd_congr (fun a ha => h a (P.val.subset hB ha))]

theorem freeCum_congr (φ : A→ₗ[ℂ] ℂ) {x y : α→A} (h : ∀ a∈s, x a=y a) :
    freeCum φ x s=freeCum φ y s := by
  unfold freeCum cumulantPart
  apply Finset.sum_congr rfl
  intro P _
  rw [momentPart_congr φ P h]

private theorem momentPart_update_split (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : NCPartition s)
    (a : α) (ha : a∈s) (v : A) :
    momentPart φ (Function.update x a v) P =
      φ (wordProd (P.val.part a) (Function.update x a v)) *
      ∏ B∈P.val.parts.erase (P.val.part a),φ (wordProd B x) := by
  unfold momentPart
  rw [← Finset.mul_prod_erase _ _ (P.val.part_mem.mpr ha)]
  congr 1
  apply Finset.prod_congr rfl
  intro B hB
  have hBa : a∉B := fun h => (mem_erase.mp hB).1
    (P.val.part_eq_of_mem (mem_erase.mp hB).2 h).symm
  congr 1
  apply wordProd_congr
  intro t ht
  exact Function.update_of_ne (fun h : t=a => hBa (h ▸ ht)) _ _

private theorem wordProd_update_add (x : α→A) (a : α) (ha : a∈s) (u v : A) :
    wordProd s (Function.update x a (u+v))=
      wordProd s (Function.update x a u)+wordProd s (Function.update x a v) := by
  rw [wordProd_update x a _ ha,wordProd_update x a _ ha,wordProd_update x a _ ha,
    mul_add,add_mul]

private theorem wordProd_update_smul (x : α→A) (a : α) (ha : a∈s) (c : ℂ) (v : A) :
    wordProd s (Function.update x a (c • v))=
      c • wordProd s (Function.update x a v) := by
  rw [wordProd_update x a _ ha,wordProd_update x a _ ha,Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc]

theorem momentPart_update_add (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : NCPartition s)
    (a : α) (ha : a∈s) (u v : A) :
    momentPart φ (Function.update x a (u+v)) P=
      momentPart φ (Function.update x a u) P+momentPart φ (Function.update x a v) P := by
  rw [momentPart_update_split φ x P a ha, momentPart_update_split φ x P a ha,
    momentPart_update_split φ x P a ha,wordProd_update_add x a (P.val.mem_part ha),
    map_add,add_mul]

theorem momentPart_update_smul (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : NCPartition s)
    (a : α) (ha : a∈s) (c : ℂ) (v : A) :
    momentPart φ (Function.update x a (c • v)) P=
      c*momentPart φ (Function.update x a v) P := by
  rw [momentPart_update_split φ x P a ha,momentPart_update_split φ x P a ha,
    wordProd_update_smul x a (P.val.mem_part ha),map_smul,smul_eq_mul,mul_assoc]

/-- Actual recursively determined free cumulants are additive in each
argument. -/
theorem freeCum_update_add (φ : A→ₗ[ℂ] ℂ) (x : α→A) (a : α) (ha : a∈s) (u v : A) :
    freeCum φ (Function.update x a (u+v)) s=
      freeCum φ (Function.update x a u) s+freeCum φ (Function.update x a v) s := by
  unfold freeCum cumulantPart
  simp_rw [momentPart_update_add φ x _ a ha,mul_add,Finset.sum_add_distrib]

/-- Actual free cumulants are complex-linear in each argument. -/
theorem freeCum_update_smul (φ : A→ₗ[ℂ] ℂ) (x : α→A) (a : α) (ha : a∈s) (c : ℂ) (v : A) :
    freeCum φ (Function.update x a (c • v)) s=c*freeCum φ (Function.update x a v) s := by
  unfold freeCum cumulantPart
  simp_rw [momentPart_update_smul φ x _ a ha]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  ring

end TruthMines.Core.Probability.FreeProbability
