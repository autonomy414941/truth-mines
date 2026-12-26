/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Singleton
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Centering invariance of all higher free cumulants -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

def centerValue (φ : A→ₗ[ℂ] ℂ) (x : A) : A :=
  x-φ x • 1

theorem centerValue_mean (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (x : A) :
    φ (centerValue φ x)=0 := by
  rw [centerValue,map_sub,map_smul,smul_eq_mul,hφ,mul_one,sub_self]

theorem centerValue_mem (φ : A→ₗ[ℂ] ℂ) (S : Subalgebra ℂ A) {x : A}
    (hx : x∈S) : centerValue φ x∈S := by
  apply S.sub_mem hx
  rw [Algebra.smul_def,mul_one]
  exact S.algebraMap_mem _

theorem freeCum_update_center (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (x : α→A) (a : α) (ha : a∈s) (hs : 1<s.card) :
    freeCum φ (Function.update x a (centerValue φ (x a))) s=freeCum φ x s := by
  rw [centerValue,sub_eq_add_neg,← neg_smul,freeCum_update_add φ x a ha,
    freeCum_update_smul φ x a ha]
  have hu := freeCum_unit φ hφ (Function.update x a 1) a ha (by simp) hs
  rw [hu,mul_zero,add_zero,Function.update_eq_self]

private def centeredOn (φ : A→ₗ[ℂ] ℂ) (t : Finset α) (x : α→A) : α→A :=
  fun a => if a∈t then centerValue φ (x a) else x a

theorem freeCum_centered (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (x : α→A) (hs : 1<s.card) :
    freeCum φ (fun a => centerValue φ (x a)) s=freeCum φ x s := by
  have h (t : Finset α) (ht : t⊆s) : freeCum φ (centeredOn φ t x) s=freeCum φ x s := by
    induction t using Finset.induction_on with
    | empty =>
      have he : centeredOn φ (∅:Finset α) x=x := by funext a; simp [centeredOn]
      rw [he]
    | insert a t ha ih =>
      have haS : a∈s := ht (mem_insert_self _ _)
      have htS : t⊆s := (subset_insert _ _).trans ht
      have he : centeredOn φ (insert a t) x =
          Function.update (centeredOn φ t x) a (centerValue φ ((centeredOn φ t x) a)) := by
        funext b
        by_cases hh : b=a
        · subst b
          simp [centeredOn,ha]
        · simp [centeredOn,hh,Function.update_of_ne hh]
      rw [he,freeCum_update_center φ hφ _ a haS hs,ih htS]
  have he : freeCum φ (fun a => centerValue φ (x a)) s=freeCum φ (centeredOn φ s x) s :=
    freeCum_congr φ (fun a ha => by simp [centeredOn,ha])
  exact he.trans (h s (subset_refl s))

end TruthMines.Core.Probability.FreeProbability
