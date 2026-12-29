-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.Index

/-! # Counting the dual subgroups of a finite perfect pairing

Orthogonality of finite additive characters is applied twice to the
same double sum. This gives exact annihilator cardinalities, including
for the actual finite conductor quotient of the completed order. -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

section
variable {A : Type*} [AddCommGroup A] (χ : A → AddChar A ℂ)
variable (hcomm : ∀ x y, χ x y = χ y x)

/-- The annihilator subgroup under a symmetric pairing of actual
additive characters. -/
def conductorAnnihilator4 (H : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∀ y ∈ H, χ x y = 1}
  zero_mem' y _ := by rw [hcomm,AddChar.map_zero_eq_one]
  add_mem' {x z} hx hz y hy := by
    rw [hcomm,AddChar.map_add_eq_mul,hcomm y x,hcomm y z,hx y hy,hz y hy,mul_one]
  neg_mem' {x} hx y hy := by
    rw [hcomm,AddChar.map_neg_eq_inv,hcomm y x,hx y hy,inv_one]

theorem conductorAnnihilator4_iff (H : AddSubgroup A) (x : A) :
    x ∈ conductorAnnihilator4 χ hcomm H ↔ ∀ y ∈ H, χ x y = 1 := Iff.rfl

variable [Fintype A] (hne : ∀ x, χ x = 0 ↔ x = 0)
include hne

local instance subgroupFintype4 (H : AddSubgroup A) : Fintype H := Fintype.ofFinite H

/-- Exact finite duality, obtained from the two orders of summation. -/
theorem conductorAnnihilator4_card (H : AddSubgroup A) :
    Fintype.card (conductorAnnihilator4 χ hcomm H) * Fintype.card H = Fintype.card A := by
  let K := conductorAnnihilator4 χ hcomm H
  have hsum (x : A) : (∑ y : H, χ x y.val) =
      if x∈K then (Fintype.card H : ℂ) else 0 := by
    let ψ := (χ x).compAddMonoidHom H.subtype
    have hψ : ψ=0 ↔ x∈K := by
      rw [AddChar.eq_zero_iff]
      change (∀ y : H, χ x y.val = 1) ↔ ∀ y ∈ H, χ x y = 1
      exact Subtype.forall
    change ∑ y : H, ψ y = _
    simp only [AddChar.sum_eq_ite, hψ]
  have hs₁ : (∑ x : A, ∑ y : H, χ x y.val) =
      (Fintype.card K : ℂ) * Fintype.card H := by
    simp_rw [hsum]
    simp [Finset.sum_ite,Fintype.card_subtype,K]
  have hs₂ : (∑ x : A, ∑ y : H, χ x y.val) = (Fintype.card A : ℂ) := by
    rw [Finset.sum_comm]
    have he (y : H) : ∑ x : A, χ x y.val =
        if y=0 then (Fintype.card A : ℂ) else 0 := by
      simp_rw [hcomm _ y.val]
      have hh : χ y.val = 0 ↔ y=0 := (hne _).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      simp only [AddChar.sum_eq_ite,hh]
    simp_rw [he]
    simp
  change Fintype.card K * Fintype.card H = Fintype.card A
  exact_mod_cast hs₁.symm.trans hs₂

/-- The double annihilator is exactly the original subgroup. -/
theorem conductorAnnihilator4_involution (H : AddSubgroup A) :
    conductorAnnihilator4 χ hcomm (conductorAnnihilator4 χ hcomm H) = H := by
  let K := conductorAnnihilator4 χ hcomm H
  let J := conductorAnnihilator4 χ hcomm K
  have hle : H ≤ J := by
    intro x hx y hy
    rw [hcomm]
    exact hy x hx
  have hc₁ := conductorAnnihilator4_card χ hcomm hne H
  have hc₂ := conductorAnnihilator4_card χ hcomm hne K
  change Fintype.card K * Fintype.card H = Fintype.card A at hc₁
  change Fintype.card J * Fintype.card K = Fintype.card A at hc₂
  have he : Fintype.card J = Fintype.card H := Nat.eq_of_mul_eq_mul_right
    (Fintype.card_pos_iff.mpr ⟨(0 : K)⟩) (hc₂.trans (by rw [mul_comm]; exact hc₁.symm))
  have hh : H = J := AddSubgroup.eq_of_le_of_card_ge hle (by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact he.le)
  exact hh.symm

end

end TruthMines.Results.GL4BeyondEndoscopy
