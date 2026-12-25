/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.SingularTameBoundary

/-! # The second boundary on a possibly nonnormal local surface

Compute a signed residue order downstairs at a prime divisor as the sum of the
orders on its actual normalized branches above the closed point. -/

@[expose] public noncomputable section

open WithZero IsLocalRing
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives.SingularTame

universe u v
variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
  [IsNoetherianRing A] [IsNoetherianRing B] [IsIntegrallyClosed B]
  [IsLocalRing A] (hd : ringKrullDim A = 2) (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)

def second (x : p.asIdeal.ResidueFieldˣ) : ℤ :=
  letI := surfacePrimeQuotient_krullDimLE hd p hp
  WithZero.log (Ring.ordFrac (A ⧸ p.asIdeal) (x : p.asIdeal.ResidueField))

private theorem second_mul (x y : p.asIdeal.ResidueFieldˣ) :
    second hd p hp (x * y) = second hd p hp x + second hd p hp y := by
  letI := surfacePrimeQuotient_krullDimLE hd p hp
  unfold second
  rw [Units.val_mul, map_mul, WithZero.log_mul ((map_ne_zero _).mpr x.ne_zero) ((map_ne_zero _).mpr y.ne_zero)]

/-- Weighted sum of orders over all closed points on a branch component.
The curve itself need not be normal or unibranch at those points. -/
def upperSecond (hd : ringKrullDim A = 2) (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1) (q : p.asIdeal.primesOver B)
    (x : (⟨q.1,q.property.1⟩ : PrimeSpectrum B).asIdeal.ResidueFieldˣ) : ℤ := by
  letI := Ideal.primesOver.isPrime p.asIdeal q
  letI := Ideal.primesOver.liesOver p.asIdeal q
  letI := surfacePrimeQuotient_krullDimLE hd p hp
  letI : IsLocalRing (A ⧸ p.asIdeal) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact ∑ᶠ m : MaximalSpectrum (B ⧸ q.1), (ChowPush.branchDegree (A := A ⧸ p.asIdeal) m : ℤ) *
    WithZero.log (ChowPush.branchOrder (R := A ⧸ p.asIdeal) m
      ((FractionRing.algEquiv (B ⧸ q.1) q.1.ResidueField).symm (x : q.1.ResidueField)))

theorem second_of_branchNorm (q : p.asIdeal.primesOver B)
    (x : (⟨q.1,q.property.1⟩ : PrimeSpectrum B).asIdeal.ResidueFieldˣ) :
    second hd p hp (branchNorm p q x) = upperSecond hd p hp q x := by
  letI := Ideal.primesOver.isPrime p.asIdeal q
  letI := Ideal.primesOver.liesOver p.asIdeal q
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.1
  letI := surfacePrimeQuotient_krullDimLE hd p hp
  letI : IsLocalRing (A ⧸ p.asIdeal) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  letI : Algebra (A ⧸ p.asIdeal) q.1.ResidueField := ((algebraMap (B ⧸ q.1) q.1.ResidueField).comp
    (algebraMap (A ⧸ p.asIdeal) (B ⧸ q.1))).toAlgebra
  letI : IsScalarTower (A ⧸ p.asIdeal) (B ⧸ q.1) q.1.ResidueField :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower (A ⧸ p.asIdeal) p.asIdeal.ResidueField q.1.ResidueField := by
    apply IsScalarTower.of_algebraMap_eq
    intro t
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
    change algebraMap B q.1.ResidueField (algebraMap A B a) =
      algebraMap p.asIdeal.ResidueField q.1.ResidueField (algebraMap A p.asIdeal.ResidueField a)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact ChowPush.norm_order_additive (R := A ⧸ p.asIdeal) (B := B ⧸ q.1)
    (K := p.asIdeal.ResidueField) (x : q.1.ResidueField) x.ne_zero

variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]

theorem second_symbol (x y : Fˣ) :
    second hd p hp (symbol (B := B) p hp x y) =
      ∑ᶠ q : p.asIdeal.primesOver B, upperSecond hd p hp q
        (DivisorTame.symbol ⟨q.1,q.property.1⟩ (branchHeight p hp q) x y) := by
  classical
  letI : Finite (p.asIdeal.primesOver B) := (Algebra.QuasiFinite.finite_primesOver (R := A) (S := B) p.asIdeal).to_subtype
  letI := Fintype.ofFinite (p.asIdeal.primesOver B)
  simp only [symbol, finsum_eq_sum_of_fintype, ← second_of_branchNorm]
  generalize (Finset.univ : Finset (p.asIdeal.primesOver B)) = t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    letI := surfacePrimeQuotient_krullDimLE hd p hp
    simp [second]
  | insert i t hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, second_mul, ih]

end TruthMines.Core.Geometry.EtaleMotives.SingularTame
