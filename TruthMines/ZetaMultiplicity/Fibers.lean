module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # A four-to-one estimate for a squared Laurent polynomial -/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem two_to_one {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ x ∈ S, f x ∈ T)
    (he : ∀ x y z, f x = f y → f x = f z → x ≠ y → x ≠ z → y = z) :
    S.card ≤ 2 * T.card := by
  apply card_le_mul_card_image_of_maps_to hf
  intro b _
  let U := S.filter (fun x => f x = b)
  change U.card ≤ 2
  obtain h | ⟨x, hx⟩ := U.eq_empty_or_nonempty
  · simp [h]
  obtain h | ⟨y, hy⟩ := (U.erase x).eq_empty_or_nonempty
  · have := card_erase_add_one hx
    rw [h, card_empty] at this
    omega
  have hh (z) (hz : z ∈ U.erase x) : f x = f z ∧ x ≠ z := by
    obtain ⟨hne, hz'⟩ := mem_erase.mp hz
    exact ⟨(mem_filter.mp hx).2.trans (mem_filter.mp hz').2.symm, hne.symm⟩
  have hs : U.erase x ⊆ {y} := by
    intro z hz
    exact mem_singleton.mpr (he _ _ _ (hh z hz).1 (hh y hy).1 (hh z hz).2 (hh y hy).2)
  have hc := card_le_card hs
  rw [card_singleton] at hc
  have := card_erase_add_one hx
  omega

variable {F : Type*} [Field F] [Fintype F]

/-- At most four nonzero inputs can give each value of this expression. -/
theorem four_to_one {a d m : F} (ha : a ≠ 0) (hm : m ≠ 0) (T : Finset F)
    (h : ∀ t : Fˣ, m * (a * t + d * ↑t⁻¹)^2 ∈ T) :
    Fintype.card Fˣ ≤ 4 * T.card := by
  let f (x : Fˣ) := a * x + d * ↑x⁻¹
  have hf (x y : Fˣ) (he : f x = f y) (hn : x ≠ y) : a * (x : F) * y = d := by
    have hu : (x : F) - y ≠ 0 := sub_ne_zero.mpr (fun e => hn (Units.ext e))
    dsimp only [f] at he
    have ex : (x : F) * ↑x⁻¹ = 1 := Units.mul_inv x
    have ey : (y : F) * ↑y⁻¹ = 1 := Units.mul_inv y
    apply mul_right_cancel₀ hu
    linear_combination (x : F) * y * he - d * y * ex + d * x * ey
  let S := univ.image f
  have h₁ : Fintype.card Fˣ ≤ 2 * S.card := by
    rw [← card_univ]
    apply two_to_one _ _ f (fun x hx => mem_image_of_mem f hx)
    intro x y z hxy hxz hny hnz
    apply Units.ext
    apply mul_left_cancel₀ (mul_ne_zero ha x.ne_zero)
    exact (hf x y hxy hny).trans (hf x z hxz hnz).symm
  have h₂ : S.card ≤ 2 * T.card := by
    apply two_to_one _ _ (fun x => m * x^2)
    · intro x hx
      obtain ⟨t, _, rfl⟩ := mem_image.mp hx
      exact h t
    · intro x y z hxy hxz hny hnz
      have hy := (eq_or_eq_neg_of_sq_eq_sq x y (mul_left_cancel₀ hm hxy)).resolve_left hny
      have hz := (eq_or_eq_neg_of_sq_eq_sq x z (mul_left_cancel₀ hm hxz)).resolve_left hnz
      exact neg_injective (hy.symm.trans hz)
  omega

end TruthMines.ZetaMultiplicity.Odd
