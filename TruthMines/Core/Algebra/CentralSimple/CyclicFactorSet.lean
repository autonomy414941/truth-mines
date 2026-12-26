/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductCohomology
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# The actual cyclic crossed-product factor set

Use the generator's native finite power coordinates. The carry in
cyclic addition is a genuine integer-valued cocycle, and a
ground-field unit raised to that carry gives the standard cyclic
algebra factor set with coefficients in the actual Galois field.
-/

@[expose] public noncomputable section

open CategoryTheory groupCohomology
open scoped BigOperators

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {G : Type*} [Group G] [Finite G]
variable (s : G) (hs : ∀ g : G, g ∈ Subgroup.zpowers s)

/-- The native power enumeration of a finite cyclic group by the
chosen generator. -/
def cyclicPowerEquiv : Fin (orderOf s) ≃ G :=
  Equiv.ofBijective (fun i : Fin (orderOf s) => s^(i:ℕ)) ⟨by
    intro i j hij
    apply Fin.ext
    have h := (pow_inj_mod (x := s)).1 hij
    simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h,
    fun g => ⟨(finEquivZPowers (isOfFinOrder_of_finite s)).symm ⟨g,hs g⟩,
      pow_finEquivZPowers_symm_apply _ _⟩⟩

/-- The least nonnegative power index of an actual group element. -/
def cyclicExponent (g : G) : ℕ := ((cyclicPowerEquiv s hs).symm g : Fin (orderOf s)).val

theorem cyclicExponent_lt (g : G) : cyclicExponent s hs g < orderOf s :=
  ((cyclicPowerEquiv s hs).symm g).isLt

theorem cyclicExponent_pow (g : G) : s ^ cyclicExponent s hs g = g :=
  (cyclicPowerEquiv s hs).apply_symm_apply g

theorem cyclicExponent_of_pow (n : ℕ) : cyclicExponent s hs (s^n) = n % orderOf s := by
  have h := (pow_inj_mod (x := s)).1 (cyclicExponent_pow s hs (s^n))
  simpa only [Nat.mod_eq_of_lt (cyclicExponent_lt s hs (s^n))] using h

theorem cyclicExponent_one : cyclicExponent s hs (1 : G) = 0 := by
  simpa using cyclicExponent_of_pow s hs 0

theorem cyclicExponent_mul (g h : G) :
    cyclicExponent s hs (g*h) = (cyclicExponent s hs g + cyclicExponent s hs h) % orderOf s := by
  have hh : s^(cyclicExponent s hs g + cyclicExponent s hs h) = g*h := by
    rw [pow_add,cyclicExponent_pow,cyclicExponent_pow]
  rw [← hh,cyclicExponent_of_pow]

/-- The ordinary carry in multiplication of the power coordinates. -/
def cyclicCarry (g h : G) : ℕ := (cyclicExponent s hs g + cyclicExponent s hs h) / orderOf s

theorem cyclicCarry_add (g h : G) :
    orderOf s * cyclicCarry s hs g h + cyclicExponent s hs (g*h) =
      cyclicExponent s hs g + cyclicExponent s hs h := by
  rw [cyclicCarry,cyclicExponent_mul]
  exact Nat.div_add_mod _ _

theorem cyclicCarry_one_left (g : G) : cyclicCarry s hs 1 g = 0 := by
  rw [cyclicCarry,cyclicExponent_one,zero_add,Nat.div_eq_of_lt (cyclicExponent_lt s hs g)]

theorem cyclicCarry_one_right (g : G) : cyclicCarry s hs g 1 = 0 := by
  rw [cyclicCarry,cyclicExponent_one,add_zero,Nat.div_eq_of_lt (cyclicExponent_lt s hs g)]

/-- The carry identity for three group elements. -/
theorem cyclicCarry_assoc (g h k : G) :
    cyclicCarry s hs g h + cyclicCarry s hs (g*h) k =
      cyclicCarry s hs h k + cyclicCarry s hs g (h*k) := by
  apply Nat.eq_of_mul_eq_mul_left (isOfFinOrder_of_finite s).orderOf_pos
  rw [Nat.mul_add,Nat.mul_add]
  have a := cyclicCarry_add s hs g h
  have b := cyclicCarry_add s hs (g*h) k
  have c := cyclicCarry_add s hs h k
  have d := cyclicCarry_add s hs g (h*k)
  rw [mul_assoc] at b
  omega

theorem cyclicCarry_of_pow (i j : ℕ) :
    i / orderOf s + j / orderOf s + cyclicCarry s hs (s^i) (s^j) =
      (i+j) / orderOf s := by
  apply Nat.eq_of_mul_eq_mul_left (isOfFinOrder_of_finite s).orderOf_pos
  rw [Nat.mul_add,Nat.mul_add]
  have a := Nat.div_add_mod i (orderOf s)
  have b := Nat.div_add_mod j (orderOf s)
  have c := Nat.div_add_mod (i+j) (orderOf s)
  have d := cyclicCarry_add s hs (s^i) (s^j)
  rw [← pow_add,cyclicExponent_of_pow,cyclicExponent_of_pow,cyclicExponent_of_pow] at d
  omega

section Field
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]
variable (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)
variable (a : Kˣ)

/-- The actual cyclic-algebra factor set, using the usual carry
and the image of the base-field parameter in the Galois field. -/
def cyclicFactorSet : FactorSet K L := by
  let u := Units.map (algebraMap K L).toMonoidHom a
  refine ⟨fun p => Additive.ofMul (u ^ cyclicCarry σ hσ p.1 p.2),?_⟩
  apply (mem_cocycles₂_iff _).2
  intro g h k
  apply congrArg Additive.ofMul
  apply Units.ext
  change (u : L)^cyclicCarry σ hσ (g*h) k * (u : L)^cyclicCarry σ hσ g h =
    g ((u : L)^cyclicCarry σ hσ h k) * (u : L)^cyclicCarry σ hσ g (h*k)
  rw [map_pow]
  change (algebraMap K L (a:K))^_ * (algebraMap K L (a:K))^_ =
    (g (algebraMap K L (a:K)))^_ * (algebraMap K L (a:K))^_
  rw [AlgEquiv.commutes,← pow_add,← pow_add,add_comm (cyclicCarry σ hσ (g*h) k)]
  rw [cyclicCarry_assoc]

@[simp] theorem cyclicFactorSet_factor (g h : Gal(L/K)) :
    factor (cyclicFactorSet σ hσ a) g h = (algebraMap K L (a:K)) ^ cyclicCarry σ hσ g h := rfl

theorem cyclicFactorSet_normalized_left (g : Gal(L/K)) :
    factor (cyclicFactorSet σ hσ a) 1 g = 1 := by simp [cyclicCarry_one_left]

theorem cyclicFactorSet_normalized_right (g : Gal(L/K)) :
    factor (cyclicFactorSet σ hσ a) g 1 = 1 := by simp [cyclicCarry_one_right]

theorem cyclicFactorSet_mul (b : Kˣ) :
    cyclicFactorSet σ hσ (a*b) = cyclicFactorSet σ hσ a + cyclicFactorSet σ hσ b := by
  apply Subtype.ext
  funext p
  obtain ⟨g,h⟩ := p
  apply congrArg Additive.ofMul
  apply Units.ext
  change (algebraMap K L ((a:K)*(b:K)))^cyclicCarry σ hσ g h =
    (algebraMap K L (a:K))^_ * (algebraMap K L (b:K))^_
  rw [map_mul,mul_pow]

end Field

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
