module

public import TruthMines.Results.PlaneDiscriminants.Statement
import TruthMines.Results.PlaneDiscriminants.Counting
import TruthMines.Results.PlaneDiscriminants.Ratios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two values cover the field and separate the parameters. -/

public section

namespace TruthMines.Results.PlaneDiscriminants

open Finset

variable {K : Type*} [Field K]

variable {n : ℕ}

/-- On the open chart the polynomial is a unit times an affine
function of the sum of the two values. -/
theorem factor (b : K) {x y : K} (hx : x ≠ -1) (hy : y ≠ -1) :
    poly n b x y = (1 + x) * (1 + y) * (1 - b * (value n x + value n y)) := by
  have h := denominator hx
  have g := denominator hy
  unfold poly value
  field_simp

variable [Fintype K]

theorem two_values (hn : 0 < n) (ho : Odd (Fintype.card K)) (a : K) :
    ∃ x y, x ≠ -1 ∧ y ≠ -1 ∧ value n x + value n y = a := by
  classical
  let D : Finset K := univ.erase (-1)
  let s := D.image (value n)
  let f := fun y => a - y
  have hs : Fintype.card K ≤ 2 * s.card := half hn
  have hf : Function.Injective f := fun _ _ e => sub_right_injective e
  have h : ¬ Disjoint s (s.image f) := by
    intro hd
    have hc := card_le_univ (s ∪ s.image f)
    rw [card_union_of_disjoint hd, card_image_of_injective s hf] at hc
    obtain ⟨q, hq⟩ := ho
    omega
  obtain ⟨v, hv, h'⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  obtain ⟨u, hu, he⟩ := mem_image.mp h'
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  exact ⟨x, y, (mem_erase.mp hx).1, (mem_erase.mp hy).1, eq_sub_iff_add_eq.mp he.symm⟩

/-- A point separating two parameters. The exceptional input -1 is
needed for the zero parameter. -/
theorem distinguish (hn : 0 < n) (ho : Odd (Fintype.card K))
    {b c : K} (h : b ≠ c) :
    ∃ x y, poly n b x y ≠ 0 ∧ poly n c x y = 0 := by
  by_cases hc : c = 0
  · subst c
    refine ⟨-1, 0, ?_, ?_⟩ <;> simp [poly, h]
  · obtain ⟨x, y, hx, hy, he⟩ := two_values hn ho c⁻¹
    have hb : 1 - b * c⁻¹ ≠ 0 := by
      intro ha
      have h' : b / c = 1 := by rw [div_eq_mul_inv, (sub_eq_zero.mp ha).symm]
      exact h ((div_eq_one_iff_eq hc).mp h')
    refine ⟨x, y, ?_, ?_⟩
    · rw [factor b hx hy, he]
      exact mul_ne_zero (mul_ne_zero (denominator hx) (denominator hy)) hb
    · rw [factor c hx hy, he, mul_inv_cancel₀ hc, sub_self, mul_zero]

end TruthMines.Results.PlaneDiscriminants
