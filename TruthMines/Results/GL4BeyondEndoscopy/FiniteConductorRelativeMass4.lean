-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.FiniteConductorAnnihilator4

/-! # The exact relative mass of a finite dual subgroup -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

section
variable {A : Type*} [AddCommGroup A]
variable (χ : A → AddChar A ℂ) (hcomm : ∀ x y, χ x y = χ y x)

theorem conductorAnnihilator4_sup (H K : AddSubgroup A) :
    conductorAnnihilator4 χ hcomm (H⊔K) =
      conductorAnnihilator4 χ hcomm H ⊓ conductorAnnihilator4 χ hcomm K := by
  ext x
  constructor
  · intro hx
    exact ⟨fun y hy => hx y (AddSubgroup.mem_sup_left hy),
      fun y hy => hx y (AddSubgroup.mem_sup_right hy)⟩
  · intro hx y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hy
    rw [AddChar.map_add_eq_mul,hx.1 a ha,hx.2 b hb,mul_one]

private theorem finiteSubgroupCard4 (H K : AddSubgroup A) :
    Nat.card ↥(H⊔K) * Nat.card ↥(H⊓K) = Nat.card H * Nat.card K := by
  have hs := H.relIndex_mul_card (H⊔K)
  rw [AddSubgroup.relIndex_sup_left,inf_of_le_left le_sup_left] at hs
  have ht := H.relIndex_mul_card K
  rw [←hs,←ht]
  ring

variable [Fintype A] (hne : ∀ x, χ x=0 ↔ x=0)
include hne

omit hne in
private theorem subgroup_natCard_pos4 (H : AddSubgroup A) : 0 < Nat.card H := by
  let : Nonempty H := ⟨⟨0,H.zero_mem⟩⟩
  let : Finite H := Finite.of_injective Subtype.val Subtype.val_injective
  exact Nat.card_pos

private theorem annihilatorNatCard4 (H : AddSubgroup A) :
    Nat.card (conductorAnnihilator4 χ hcomm H) * Nat.card H = Nat.card A := by
  have h := conductorAnnihilator4_card χ hcomm hne H
  simpa only [← Nat.card_eq_fintype_card] using h

/-- Duality interchanges the relative sizes of genuine finite
intersections. It has no limiting or regularity hypothesis. -/
theorem conductorAnnihilator4_relativeMass (H K : AddSubgroup A) :
    (Nat.card ↥(conductorAnnihilator4 χ hcomm H ⊓ conductorAnnihilator4 χ hcomm K) : ℝ) /
      Nat.card (conductorAnnihilator4 χ hcomm K) =
      (Nat.card ↥(H⊓K) : ℝ) / Nat.card H := by
  rw [← conductorAnnihilator4_sup]
  let Ann := conductorAnnihilator4 χ hcomm
  have hS := annihilatorNatCard4 χ hcomm hne (H⊔K)
  have hK := annihilatorNatCard4 χ hcomm hne K
  have hcard : Nat.card (Ann (H⊔K)) * Nat.card H =
      Nat.card (Ann K) * Nat.card ↥(H⊓K) := by
    apply Nat.eq_of_mul_eq_mul_right (subgroup_natCard_pos4 (H⊔K))
    calc
      _ = Nat.card H * (Nat.card (Ann (H⊔K)) * Nat.card ↥(H⊔K)) := by ring
      _ = Nat.card H * Nat.card A := by rw [hS]
      _ = Nat.card H * (Nat.card (Ann K) * Nat.card K) := by rw [hK]
      _ = Nat.card (Ann K) * (Nat.card H * Nat.card K) := by ring
      _ = _ := by rw [← finiteSubgroupCard4 H K]; ring
  have hH : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (subgroup_natCard_pos4 H).ne'
  have hD : (Nat.card (Ann K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subgroup_natCard_pos4 (Ann K)).ne'
  apply (div_eq_div_iff hD hH).mpr
  exact_mod_cast hcard.trans (mul_comm _ _)

end
end TruthMines.Results.GL4BeyondEndoscopy
