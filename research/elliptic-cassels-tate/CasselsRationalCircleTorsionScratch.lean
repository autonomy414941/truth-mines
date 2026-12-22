import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

open Function

noncomputable section
set_option autoImplicit false

namespace CasselsRationalCircleTorsionScratch

abbrev rationalModIntegers := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

abbrev rationalClass : ℚ →+ rationalModIntegers :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

private def integerFractionClass (n : ℕ) : ℤ →+ rationalModIntegers :=
  rationalClass.comp
    { toFun := fun a => (a : ℚ) / (n : ℚ)
      map_zero' := by simp
      map_add' := by intro x y; simp only [Int.cast_add,add_div] }

private theorem integerFractionClass_at_denominator (n : ℕ) [NeZero n] :
    integerFractionClass n (n : ℤ) = 0 := by
  change rationalClass (((n : ℤ) : ℚ) / (n : ℚ)) = 0
  rw [Int.cast_natCast,div_self (Nat.cast_ne_zero.2 (NeZero.ne n))]
  exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).2 (AddSubgroup.mem_zmultiples _)

/-- The cyclic subgroup of rationals modulo the integers with this
denominator. -/
def finiteInvariantIntoRationalModIntegers (n : ℕ) [NeZero n] : ZMod n →+ rationalModIntegers :=
  ZMod.lift n ⟨integerFractionClass n,integerFractionClass_at_denominator n⟩

theorem finiteInvariantIntoRationalModIntegers_intCast (n : ℕ) [NeZero n] (a : ℤ) :
    finiteInvariantIntoRationalModIntegers n (a : ZMod n) =
      rationalClass ((a : ℚ) / (n : ℚ)) :=
  ZMod.lift_coe n _ a

theorem finiteInvariantIntoRationalModIntegers_injective (n : ℕ) [NeZero n] :
    Injective (finiteInvariantIntoRationalModIntegers n) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).1
  apply eq_bot_iff.2
  intro z hz
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z
  have h := AddMonoidHom.mem_ker.1 hz
  rw [finiteInvariantIntoRationalModIntegers_intCast] at h
  obtain ⟨b,hb⟩ := AddSubgroup.mem_zmultiples_iff.1
    ((QuotientAddGroup.eq_zero_iff ((a : ℚ) / (n : ℚ))).1 h)
  have h' : (b : ℚ) = (a : ℚ) / (n : ℚ) := by simpa only [zsmul_one] using hb
  have h'' : ((n : ℤ) : ℚ) * (b : ℚ) = (a : ℚ) := by
    rw [Int.cast_natCast,mul_comm,h',div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n))]
  have hInt : (n : ℤ)*b = a := by exact_mod_cast h''
  exact AddSubgroup.mem_bot.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd a n).2 ⟨b,hInt.symm⟩)

/-- Enlarging a denominator multiplies the integer coordinate by the
same factor and does not change the rational class. -/
theorem finiteInvariantIntoRationalModIntegers_scale (n d : ℕ) [NeZero n] [NeZero d]
    (a : ℤ) :
    finiteInvariantIntoRationalModIntegers (n*d) (((d : ℤ)*a : ℤ) : ZMod (n*d)) =
      finiteInvariantIntoRationalModIntegers n (a : ZMod n) := by
  rw [finiteInvariantIntoRationalModIntegers_intCast,finiteInvariantIntoRationalModIntegers_intCast]
  apply congrArg rationalClass
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [mul_comm (n : ℚ) (d : ℚ),mul_div_mul_left _ _ hd]

/-- Every rational class occurs at a finite denominator. -/
theorem rationalModIntegers_exists_finite (x : rationalModIntegers) :
    ∃ (n : ℕ) (_ : NeZero n) (a : ℤ),
      finiteInvariantIntoRationalModIntegers n (a : ZMod n) = x := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  let : NeZero r.den := ⟨Rat.den_nz r⟩
  refine ⟨r.den,inferInstance,r.num,?_⟩
  rw [finiteInvariantIntoRationalModIntegers_intCast,Rat.num_div_den]

#print axioms finiteInvariantIntoRationalModIntegers_injective
#print axioms finiteInvariantIntoRationalModIntegers_scale
#print axioms rationalModIntegers_exists_finite

end CasselsRationalCircleTorsionScratch
