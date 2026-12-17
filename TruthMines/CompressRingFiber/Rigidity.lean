import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card

/-! # Equality in the cyclic rotation counting step -/

namespace TruthMines.CompressRingFiber

open Finset

/-- If the differences of a nonempty fiber fit into a set no larger than that
fiber, they are an additive subgroup and the fiber is one of its cosets. -/
theorem fiber_difference_rigidity {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C D : Finset G) {p : G} (hp : p ∈ C) (hcard : D.card ≤ C.card)
    (hsub : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ D) :
    ∃ H : AddSubgroup G, (∀ x, x ∈ H ↔ x ∈ D) ∧
      (∀ x, x ∈ C ↔ x - p ∈ H) := by
  have hEq (y : G) (hy : y ∈ C) : C.image (fun x => x - y) = D := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact hsub x hx y hy
    · rw [Finset.card_image_of_injective _ (sub_left_injective : Function.Injective (fun x : G => x - y))]
      exact hcard
  have hclosed (x y : G) (hx : x ∈ D) (hy : y ∈ D) : x - y ∈ D := by
    rw [← hEq p hp] at hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simpa only [sub_sub_sub_cancel_right] using hsub i hi j hj
  have hzero : (0 : G) ∈ D := by simpa using hsub p hp p hp
  let H : AddSubgroup G :=
    { carrier := {x | x ∈ D}
      zero_mem' := hzero
      neg_mem' := fun {x} hx => by
        change -x ∈ D
        simpa using hclosed 0 x hzero hx
      add_mem' := fun {x y} hx hy => by
        change x + y ∈ D
        have hy' : -y ∈ D := by simpa using hclosed 0 y hzero hy
        simpa using hclosed x (-y) hx hy' }
  refine ⟨H, fun _ => Iff.rfl, fun x => ?_⟩
  change x ∈ C ↔ x - p ∈ D
  rw [← hEq p hp]
  constructor
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    exact sub_left_injective hxy ▸ hy

end TruthMines.CompressRingFiber
