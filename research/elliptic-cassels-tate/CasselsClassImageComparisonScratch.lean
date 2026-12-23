import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Exact.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsClassImageComparisonScratch

variable {A B C J : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup J]

/-- An element of maximal degree in the kernel, supplied by a cyclic
idèle class of an auxiliary stage, spans the whole kernel. This is
used inside the native degree-two idèle-class comparison, not as
a characterization of the arithmetic inputs. -/
theorem image_in_second_range_of_full_order
    (f : A →+ B) (g : B →+ C) (j : J →+ B)
    (hf : Function.Injective f) (he : Function.Exact f g)
    [Finite A] (z : B) (hz : z ∈ g.ker) (hj : z ∈ j.range)
    (hSize : Nat.card A ≤ addOrderOf z) :
    f.range ≤ j.range := by
  have hker : f.range = g.ker := by
    ext b
    exact (he b).symm
  let e : A ≃ f.range := Equiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (congrArg Subtype.val h), by
      rintro ⟨x,h⟩
      obtain ⟨a,rfl⟩ := h
      exact ⟨a,rfl⟩⟩
  letI : Finite f.range := Finite.of_equiv _ e
  have hn : AddSubgroup.zmultiples z ≤ f.range := by
    rw [hker,AddSubgroup.zmultiples_le]
    exact hz
  have hEq : AddSubgroup.zmultiples z = f.range :=
    AddSubgroup.eq_of_le_of_card_ge hn
      (by rw [← Nat.card_congr e,Nat.card_zmultiples]; exact hSize)
  rw [← hEq,AddSubgroup.zmultiples_le]
  exact hj

#print axioms image_in_second_range_of_full_order

end CasselsClassImageComparisonScratch
