import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

set_option autoImplicit false
noncomputable section

namespace CasselsTwoInflationImagesScratch

variable {A B Y Z : Type} [AddCommGroup A] [AddCommGroup B]
variable [AddCommGroup Y] [AddCommGroup Z]

/-- The finite-cardinality argument identifying the two relative
Brauer images inside a common stage. It suffices to check vanishing of
the oriented generator of the cyclic image under actual restriction. -/
theorem two_inflation_images_eq [Finite A] [Finite B]
    (i : A →+ Y) (j : B →+ Y) (r : Y →+ Z)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hexact : Function.Exact i r) (hcard : Nat.card A ≤ Nat.card B)
    (b : B) (hgen : ∀ x : B, ∃ m : ℤ, m • b = x) (hz : r (j b) = 0) :
    j.range = i.range := by
  have hle : j.range ≤ i.range := by
    rintro y ⟨x,rfl⟩
    obtain ⟨m,rfl⟩ := hgen x
    exact (hexact (j (m • b))).1 (by simp only [map_zsmul,hz,zsmul_zero])
  let ei : A ≃ i.range := Equiv.ofBijective i.rangeRestrict
    ⟨AddMonoidHom.rangeRestrict_injective_iff.2 hi,i.rangeRestrict_surjective⟩
  let ej : B ≃ j.range := Equiv.ofBijective j.rangeRestrict
    ⟨AddMonoidHom.rangeRestrict_injective_iff.2 hj,j.rangeRestrict_surjective⟩
  let : Finite i.range := Finite.of_equiv _ ei
  apply AddSubgroup.eq_of_le_of_card_ge hle
  rwa [← Nat.card_congr ei,← Nat.card_congr ej]

/-- The finite-cardinality argument identifying the two relative
Brauer images inside a common stage. Images are equal if the second image dies under actual restriction
and has cardinality at least that of the kernel. -/
theorem two_inflation_images_eq_of_zero [Finite A] [Finite B]
    (i : A →+ Y) (j : B →+ Y) (r : Y →+ Z)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hexact : Function.Exact i r) (hcard : Nat.card A ≤ Nat.card B)
    (hz : ∀ x, r (j x) = 0) :
    j.range = i.range := by
  have hle : j.range ≤ i.range := by
    rintro y ⟨x,rfl⟩
    exact (hexact (j x)).1 (hz x)
  let ei : A ≃ i.range := Equiv.ofBijective i.rangeRestrict
    ⟨AddMonoidHom.rangeRestrict_injective_iff.2 hi,i.rangeRestrict_surjective⟩
  let ej : B ≃ j.range := Equiv.ofBijective j.rangeRestrict
    ⟨AddMonoidHom.rangeRestrict_injective_iff.2 hj,j.rangeRestrict_surjective⟩
  let : Finite i.range := Finite.of_equiv _ ei
  apply AddSubgroup.eq_of_le_of_card_ge hle
  rwa [← Nat.card_congr ei,← Nat.card_congr ej]

#print axioms two_inflation_images_eq_of_zero

end CasselsTwoInflationImagesScratch
