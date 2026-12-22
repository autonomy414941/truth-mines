import CasselsCyclicBarNormScratch
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Abel

open CasselsCyclicBarNormScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicCarryScratch

variable {n : ℕ} [NeZero n]

/-- The carry produced by adding the canonical representatives of two
elements of a finite cyclic group. -/
def exponentCarry (x y : ZMod n) : ℤ := ((x.val + y.val) / n : ℕ)

theorem exponentCarry_scaled (x y : ZMod n) :
    (n : ℤ) * exponentCarry x y = x.val + (y.val : ℤ) - (x+y).val := by
  have h := Nat.mod_add_div (x.val+y.val) n
  rw [← ZMod.val_add] at h
  have h' : ((x+y).val : ℤ) + (n : ℤ) * exponentCarry x y = (x.val : ℤ) + y.val := by
    simpa only [exponentCarry,Nat.cast_add,Nat.cast_mul] using congrArg (fun a : ℕ => (a : ℤ)) h
  omega

/-- The standard carry cocycle identity, with positive carry convention. -/
theorem exponentCarry_cocycle (x y z : ZMod n) :
    exponentCarry (x+y) z + exponentCarry x y =
      exponentCarry y z + exponentCarry x (y+z) := by
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 from Nat.cast_ne_zero.2 (NeZero.ne n))
  simp only [mul_add,exponentCarry_scaled,add_assoc]
  abel

theorem exponentCarry_sum :
    (∑ j ∈ Finset.range n, exponentCarry (j : ZMod n) 1) = ((1 : ZMod n).val : ℤ) := by
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 from Nat.cast_ne_zero.2 (NeZero.ne n))
  rw [Finset.mul_sum]
  simp only [exponentCarry_scaled,← Nat.cast_succ,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  let a : ℕ → ℤ := fun j => ((j : ZMod n).val : ℤ)
  have h : a n = a 0 := by simp [a]
  change (∑ j ∈ Finset.range n, a j) + _ - (∑ j ∈ Finset.range n, a (j+1)) = _
  rw [sum_shift_period a n h]
  simp

section Exponent

variable {G : Type} [Group G] (g : G) (hg : g^n = 1)
variable (hgen : ∀ a : G, a ∈ Subgroup.zpowers g)

private def intExponents : ℤ →+ Additive G where
  toFun j := Additive.ofMul (g^j)
  map_zero' := congrArg Additive.ofMul (zpow_zero _)
  map_add' i j := congrArg Additive.ofMul (zpow_add g i j)

private def finiteExponents : ZMod n →+ Additive G :=
  ZMod.lift n ⟨intExponents g,by exact congrArg Additive.ofMul ((zpow_natCast g n).trans hg)⟩

omit [NeZero n] in
private theorem finiteExponents_apply (j : ℤ) :
    finiteExponents g hg (j : ZMod n) = Additive.ofMul (g^j) :=
  ZMod.lift_coe n _ j

include hgen in
omit [NeZero n] in
private theorem finiteExponents_surjective : Function.Surjective (finiteExponents g hg) := by
  intro y
  obtain ⟨j,hj⟩ := hgen y.toMul
  exact ⟨(j : ZMod n),(finiteExponents_apply g hg j).trans (congrArg Additive.ofMul hj)⟩

variable [Finite G] (hcard : Nat.card G = n)

/-- The exponent of a cyclic element with respect to the specified
generator, not an unspecified isomorphism of cyclic groups. -/
def cyclicExponent : G →* Multiplicative (ZMod n) :=
  (AddEquiv.ofBijective (finiteExponents g hg)
    ((finiteExponents_surjective g hg hgen).bijective_of_nat_card_le
      (by rw [Nat.card_zmod]; change n ≤ Nat.card G; exact hcard.ge))).symm.toAddMonoidHom.toMultiplicative

omit [Finite G] in
theorem cyclicExponent_at_generator :
    cyclicExponent g hg hgen hcard g = Multiplicative.ofAdd (1 : ZMod n) := by
  let e := AddEquiv.ofBijective (finiteExponents g hg)
    ((finiteExponents_surjective g hg hgen).bijective_of_nat_card_le
      (by rw [Nat.card_zmod]; change n ≤ Nat.card G; exact hcard.ge))
  apply congrArg Multiplicative.ofAdd
  change e.symm (Additive.ofMul g) = 1
  apply e.injective
  rw [e.apply_symm_apply]
  change Additive.ofMul g = finiteExponents g hg 1
  rw [← Int.cast_one,finiteExponents_apply,zpow_one]

end Exponent

#print axioms exponentCarry_cocycle
#print axioms exponentCarry_sum
#print axioms cyclicExponent_at_generator

end CasselsCyclicCarryScratch
