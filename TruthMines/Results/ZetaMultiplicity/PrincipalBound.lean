module

public import TruthMines.Results.ZetaMultiplicity.BorelCharacters
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# An inequality for the principal series

All linear-character coefficients are nonnegative. Keeping just the
nontrivial twists of the Borel in the regular-character identity gives
a bound that is compatible with taking products of groups.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

open Heilbronn

namespace Heilbronn

variable {X : Type} [CommGroup X] [Finite X]

theorem dual_sum (x : X) :
    (∑ χ : Dual X, (χ x⁻¹ : qbar)) = if x = 1 then (Nat.card X : qbar) else 0 := by
  have he : x ∈ common (MonoidHom.id (Dual X)) ↔ x = 1 := by
    rw [mem_common]
    constructor
    · intro h
      by_contra hn
      obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity X qbar hn
      exact hχ (h χ)
    · rintro rfl χ; exact map_one _
  simpa only [MonoidHom.id_apply, he, card_dual] using
    orthogonal (MonoidHom.id (Dual X)) x

end Heilbronn

namespace Split

variable {F : Type} [Field F]

def lift (F : Type) [Field F] : Dual Fˣ →* Dual (borel F) where
  toFun χ := χ.comp (projection F)
  map_one' := rfl
  map_mul' _ _ := rfl

def parity (g : SL(2,F)) : qbar := if g ∈ torus F then 1 else -1

private theorem parity_upper (a : Fˣ) : parity (upper a 0) = 1 :=
  ite_eq_left (show upper a 0 ∈ torus F from ⟨a,rfl⟩)

private theorem parity_anti (a : Fˣ) : parity (anti a) = -1 := by
  apply ite_eq_right
  rintro ⟨x, hx⟩
  exact upper_ne_anti x a hx

def reflection (F : Type) [Field F] : dihedral F →* qbar where
  toFun g := parity g.val
  map_one' := ite_eq_left (torus F).one_mem
  map_mul' := by
    rintro ⟨_, (⟨a,rfl⟩|⟨a,rfl⟩)⟩ ⟨_, (⟨b,rfl⟩|⟨b,rfl⟩)⟩ <;>
      simp only [Subgroup.coe_mul, upper_mul, mul_zero, zero_mul, add_zero, upper_anti,
        anti_upper, anti_mul, parity_upper, parity_anti] <;> simp

variable [Fintype F] (v : SL(2,F) → qbar)

def principal (χ : Dual Fˣ) : qbar :=
  coeff (v ∘ (borel F).subtype) ((Units.coeHom qbar).comp (lift F χ))

theorem principal_sum (χ : Dual Fˣ) :
    (Nat.card (borel F) : qbar) * principal v χ =
      ∑ a : Fˣ, ∑ b : F, v (upper a b) * (χ a⁻¹ : qbar) := by
  have h : (Nat.card (borel F) : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [principal, coeff, mul_inv_cancel_left₀ h, ← Equiv.sum_comp borelEquiv,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change v (upper a b) * (χ (projection F (⟨upper a b,a,b,rfl⟩ : borel F)⁻¹) : qbar) = _
  rw [map_inv, projection_upper]

theorem principal_total :
    (Fintype.card F : qbar) * (∑ χ, principal v χ) = ∑ b : F, v (upper 1 b) := by
  have ht : (Fintype.card Fˣ : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ ht
  rw [← mul_assoc, ← Nat.cast_mul, ← card_borel, mul_sum]
  simp_rw [principal_sum]
  rw [sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Dual Fˣ))) (t := (univ : Finset F))]
  simp_rw [← mul_sum, dual_sum]
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [Nat.card_eq_fintype_card, mul_comm, mul_sum]
  · intro a _ ha; simp [ha]

theorem reflection_sum :
    (2 * Fintype.card Fˣ : qbar) * coeff (v ∘ (dihedral F).subtype) (reflection F) =
      (∑ a : Fˣ, v (upper a 0)) - ∑ a : Fˣ, v (anti a) := by
  have h : (Nat.card (dihedral F) : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [show (2 * Fintype.card Fˣ : qbar) = Nat.card (dihedral F) by
    rw [card_dihedral]; push_cast; rfl, coeff, mul_inv_cancel_left₀ h,
    ← Equiv.sum_comp dihedralEquiv, Fintype.sum_sum_type]
  have hs (g : dihedral F) : reflection F g⁻¹ = parity g.val := by
    change parity g.val⁻¹ = _
    simp [parity]
  simp_rw [hs]
  change (∑ a : Fˣ, v (upper a 0) * parity (upper a 0)) +
    (∑ a : Fˣ, v (anti a) * parity (anti a)) = _
  simp [parity_upper, parity_anti, sub_eq_add_neg]

end Split
end TruthMines.ZetaMultiplicity

namespace TruthMines.ZetaMultiplicity.Split

open Heilbronn

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    (v : SL(2,F) → qbar) (h : ∀ ⦃x y⦄, IsConj x y → v x = v y)

include h

theorem regular_expansion :
    2 * v 1 = ((Fintype.card F : qbar) + 1) * (∑ χ ∈ univ.erase 1, principal v χ) +
      2 * principal v 1 + (2 * Fintype.card Fˣ : qbar) *
        coeff (v ∘ (dihedral F).subtype) (reflection F) := by
  have ha := principal_total v
  rw [← add_sum_erase _ _ (mem_univ 1), unipotent_sum v (fun a => h a)] at ha
  have hb : (Fintype.card Fˣ : qbar) * Fintype.card F * principal v 1 =
      ∑ g : borel F, v g := by
    rw [← Nat.cast_mul, ← card_borel, principal, map_one, coeff,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    simp
  have hc := class_sum v (fun a => h a)
  rw [← hb, ← Equiv.sum_comp dihedralEquiv, ← Equiv.sum_comp torusEquiv,
    Fintype.sum_sum_type] at hc
  change _ + _ = (∑ a : Fˣ, v (upper a 0)) + (∑ a : Fˣ, v (anti a)) +
    _ * (∑ a : Fˣ, v (upper a 0)) at hc
  rw [reflection_sum]
  have hq : (Fintype.card F : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  rw [card_field F] at ha hc ⊢
  push_cast at ha hc ⊢
  linear_combination -(Fintype.card Fˣ + 2 : qbar) * ha + hc

theorem principal_bound (hv : Positive v) {m : ℤ} (hm : v 1 = (m : qbar)) :
    ((Fintype.card F : ℤ) + 1) * (∑ χ ∈ univ.erase 1,
      Heilbronn.weight (v ∘ (borel F).subtype) (lift F χ)) ≤ 2*m := by
  obtain ⟨n, hn⟩ := hv _ (dihedral F).subtype_injective (reflection F)
  obtain ⟨a, ha⟩ := hv _ (borel F).subtype_injective ((Units.coeHom qbar).comp (lift F 1))
  have he : 2*m = ((Fintype.card F : ℤ)+1) * (∑ χ ∈ univ.erase 1,
      Heilbronn.weight (v ∘ (borel F).subtype) (lift F χ)) + 2*a + (2 * Fintype.card Fˣ : ℤ) * n := by
    apply Int.cast_injective (α := qbar)
    push_cast
    rw [← hm, regular_expansion v h, hn, ← ha]
    simp only [principal, weight_cast hv (borel F).subtype_injective]
  rw [he]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end TruthMines.ZetaMultiplicity.Split
