/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CyclicFactorSet

/-!
# The classical generator of the cyclic algebra

The carry factor set makes the powers of the actual homogeneous
generator satisfy the classical relation with the ground-field
parameter, including the degree-one extension. The existing crossed
product field and left homogeneous basis are used directly.
-/

@[expose] public noncomputable section

open scoped BigOperators
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]
local instance cyclicAlgebraPowersLocal1 : Fintype Gal(L/K) := Fintype.ofFinite _
local instance cyclicAlgebraPowersLocal2 : DecidableEq Gal(L/K) := Classical.decEq _
variable (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)
variable (a : Kˣ)
local notation "z" => cyclicFactorSet σ hσ a
local notation "n" => orderOf σ

/-- The actual homogeneous element representing a nonnegative power
of the cyclic generator, with the number of wraps as its coefficient. -/
def cyclicPowerElement (m : ℕ) : algebra z :=
  mono z (σ^m) ((algebraMap K L (a:K))^(m/n))

theorem cyclicPowerElement_zero : cyclicPowerElement σ hσ a 0 = 1 := by
  simp only [cyclicPowerElement,pow_zero,Nat.zero_div]
  rw [← (fieldEmbedding z).map_one]
  change mono z 1 1 = fieldEmbedding z (1:L)
  rw [fieldEmbedding_eq_mono,cyclicFactorSet_normalized_left,div_one]

theorem cyclicPowerElement_mul (i j : ℕ) :
    cyclicPowerElement σ hσ a i * cyclicPowerElement σ hσ a j =
      cyclicPowerElement σ hσ a (i+j) := by
  rw [cyclicPowerElement,cyclicPowerElement,cyclicPowerElement,mono_mul,cyclicFactorSet_factor,pow_add]
  simp only [map_pow,AlgEquiv.commutes,← pow_add]
  rw [cyclicCarry_of_pow]

/-- The classical single cyclic generator. -/
def cyclicGenerator : algebra z := cyclicPowerElement σ hσ a 1

theorem cyclicGenerator_powers (m : ℕ) : cyclicGenerator σ hσ a ^ m = cyclicPowerElement σ hσ a m := by
  induction m with
  | zero => rw [pow_zero,cyclicPowerElement_zero]
  | succ m ih =>
    rw [pow_succ,ih,cyclicGenerator,cyclicPowerElement_mul]

/-- The genuine generator unit, expressed in the existing field and
homogeneous basis units. -/
def cyclicGeneratorUnit : (algebra z)ˣ :=
  Units.map (fieldEmbedding z).toMonoidHom
    ((Units.map (algebraMap K L).toMonoidHom a)^(1/n)) * basisUnit z σ

@[simp] theorem cyclicGeneratorUnit_val :
    (cyclicGeneratorUnit σ hσ a : algebra z) = cyclicGenerator σ hσ a := by
  change fieldEmbedding z ((algebraMap K L (a:K))^(1/n)) * (basisUnit z σ : algebra z) =
    mono z (σ^1) ((algebraMap K L (a:K))^(1/n))
  rw [basisUnit_val,fieldEmbedding_mul_mono,mul_one,pow_one]

/-- The classical power relation in the true cyclic algebra. -/
theorem cyclicGenerator_pow_order :
    cyclicGenerator σ hσ a ^ n = fieldEmbedding z (algebraMap K L (a:K)) := by
  rw [cyclicGenerator_powers,cyclicPowerElement,pow_orderOf_eq_one,
    Nat.div_self (isOfFinOrder_of_finite σ).orderOf_pos,pow_one,
    fieldEmbedding_eq_mono,cyclicFactorSet_normalized_left,div_one]

/-- The generator implements exactly the original Galois automorphism
on the genuine copy of the field. -/
theorem cyclicGenerator_twists (b : L) :
    cyclicGenerator σ hσ a * fieldEmbedding z b =
      fieldEmbedding z (σ b) * cyclicGenerator σ hσ a := by
  simp only [cyclicGenerator,cyclicPowerElement,pow_one,mono_mul_fieldEmbedding,fieldEmbedding_mul_mono,mul_comm]

/-- The actual powers below the degree are the homogeneous basis
elements, including the ordinary identity term. -/
theorem cyclicGenerator_power_lt (i : Fin n) :
    cyclicGenerator σ hσ a ^ (i:ℕ) = mono z (σ^(i:ℕ)) 1 := by
  rw [cyclicGenerator_powers,cyclicPowerElement,Nat.div_eq_of_lt i.isLt,pow_zero]


/-- The actual left-field basis is precisely the generator powers in
the native power enumeration. -/
theorem cyclicGenerator_leftFieldBasis (i : Fin n) :
    cyclicGenerator σ hσ a ^ (i:ℕ) = leftFieldBasis z (cyclicPowerEquiv σ hσ i) := by
  rw [cyclicGenerator_power_lt,leftFieldBasis_apply]
  rfl

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
