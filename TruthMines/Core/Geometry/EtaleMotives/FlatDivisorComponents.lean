/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.DivisorAssociativity
public import TruthMines.Core.Geometry.EtaleMotives.FlatOrderOfVanishing

/-! # Flat pullback at a possibly reducible or nonreduced divisor stalk

The fiber length occurs only on the base side. On the other side each genuine
minimal component contributes its generic local length times the order in
that component's reduced local ring.
-/

@[expose] public noncomputable section
open IsLocalRing Module
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Ring.KrullDimLE 1 A] [Ring.KrullDimLE 1 B]
local instance : Fintype (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).fintype

/-- Flat pullback of a regular equation, computed at the complete possibly
nonintegral target stalk. This applies to singular and inseparable products. -/
theorem flat_equation_component_formula (a : A) (ha : a ∈ nonZeroDivisors A) :
    ((Ring.ord A a).toNat : ℤ) *
      ((length B (B ⧸ (maximalIdeal A).map (algebraMap A B))).toNat : ℤ) =
      ∑ p : minimalPrimes B, ((localRingMultiplicity ⟨p.1,p.2.isPrime⟩).toNat : ℤ) *
        ((Ring.ord (B ⧸ p.1) (Ideal.Quotient.mk p.1 (algebraMap A B a))).toNat : ℤ) := by
  have hreg : algebraMap A B a ∈ nonZeroDivisors B := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro b hb
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ha
    simpa [Algebra.smul_def] using hb
  rw [← ord_associativity _ hreg,ord_flat_algebraMap,ENat.toNat_mul,Nat.cast_mul]

/-- Passing to a rational function by subtracting the denominator's equation.
The formula uses the same actual lengths on both sides and allows singular
component domains. It makes no flatness assumption on an individual component. -/
theorem flat_fraction_component_formula (a b : A) (ha : a ∈ nonZeroDivisors A) (hb : b ∈ nonZeroDivisors A) :
    (((Ring.ord A a).toNat : ℤ) - (Ring.ord A b).toNat) *
      ((length B (B ⧸ (maximalIdeal A).map (algebraMap A B))).toNat : ℤ) =
      ∑ p : minimalPrimes B, ((localRingMultiplicity ⟨p.1,p.2.isPrime⟩).toNat : ℤ) *
        (((Ring.ord (B ⧸ p.1) (Ideal.Quotient.mk p.1 (algebraMap A B a))).toNat : ℤ) -
          (Ring.ord (B ⧸ p.1) (Ideal.Quotient.mk p.1 (algebraMap A B b))).toNat) := by
  rw [sub_mul,flat_equation_component_formula a ha,flat_equation_component_formula b hb,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p _ ↦ (mul_sub _ _ _).symm)

end TruthMines.Core.Geometry.EtaleMotives
