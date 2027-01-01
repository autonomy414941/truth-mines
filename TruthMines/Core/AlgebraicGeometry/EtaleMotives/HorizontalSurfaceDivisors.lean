/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSurfaceTameReciprocity

/-! # The horizontal component of a principal Cartier intersection

On a height-one prime which does not contain the Cartier equation, its native
normalized tame boundary is just a power of the ordinary restriction of that
equation. The equation need not be a global unit. -/

@[expose] public noncomputable section
open scoped Classical
open IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
  [IsNoetherianRing B] [IsIntegrallyClosed B]
variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]
variable (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)

def equationResidue (a : A) (ha : a ∉ p.asIdeal) : p.asIdeal.ResidueFieldˣ :=
  Units.mk0 (algebraMap A p.asIdeal.ResidueField a)
    (fun h ↦ ha (Ideal.algebraMap_residueField_eq_zero.mp h))

theorem equationResidue_val (a : A) (ha : a ∉ p.asIdeal) :
    (equationResidue p a ha : p.asIdeal.ResidueField) = algebraMap A p.asIdeal.ResidueField a := rfl

private theorem equation_branch (q : p.asIdeal.primesOver B) (a : A) (ha : a ∉ p.asIdeal)
    (g x : Fˣ) (hg : (g : F) = algebraMap B F (algebraMap A B a)) :
    branchNorm p q (DivisorTame.symbol ⟨q.1,q.property.1⟩ (branchHeight p hp q) g x) =
      (equationResidue p a ha)^((q.1.inertiaDeg A : ℤ) * valuation p hp q x) := by
  let r : PrimeSpectrum B := ⟨q.1,q.property.1⟩
  let R := Localization.AtPrime r.asIdeal
  letI := Ideal.primesOver.isPrime p.asIdeal q
  letI := Ideal.primesOver.liesOver p.asIdeal q
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.1
  letI : Algebra R F := DivisorTame.fieldAlgebra (F := F) r
  letI : IsScalarTower B R F := DivisorTame.tameTower (F := F) r
  letI : IsFractionRing R F := DivisorTame.tameFraction (F := F) r
  letI := DivisorTame.discreteValuationRing r (branchHeight p hp q)
  have hqa : algebraMap A B a ∉ q.1 := by
    intro h
    apply ha
    rw [(Ideal.primesOver.liesOver p.asIdeal q).over]
    exact h
  let hu := (IsLocalization.AtPrime.isUnit_to_map_iff R r.asIdeal (algebraMap A B a)).mpr hqa
  let u : Rˣ := hu.unit
  have eu : (u : R) = algebraMap B R (algebraMap A B a) := hu.unit_spec
  have eg : Units.map (algebraMap R F).toMonoidHom u = g := by
    apply Units.ext
    change algebraMap R F (u : R) = (g : F)
    rw [eu, ← IsScalarTower.algebraMap_apply B R F, hg]
  have e : DivisorTame.symbol r (branchHeight p hp q) g x =
      (Units.map (residue R).toMonoidHom u) ^ valuation p hp q x := by
    rw [← eg]
    exact DiscreteTame.symbol_unit_left R u x
  have hn : branchNorm p q (Units.map (residue R).toMonoidHom u) =
      (equationResidue p a ha) ^ q.1.inertiaDeg A := by
    apply Units.ext
    change Algebra.norm p.asIdeal.ResidueField (residue R (u : R)) =
      (equationResidue p a ha : p.asIdeal.ResidueField) ^ q.1.inertiaDeg A
    rw [eu,equationResidue_val]
    change Algebra.norm p.asIdeal.ResidueField (algebraMap B q.1.ResidueField (algebraMap A B a)) = _
    rw [← IsScalarTower.algebraMap_apply A B q.1.ResidueField,
      IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField q.1.ResidueField,
      Algebra.norm_algebraMap, Ideal.inertiaDeg_eq p.asIdeal q.1]
  rw [e, map_zpow, hn, zpow_mul, zpow_natCast]

/-- On every horizontal prime the restriction of the equation is raised to
the divisor multiplicity, summed over all branches with their full residue degrees. -/
theorem symbol_horizontal (a : A) (ha : a ∉ p.asIdeal)
    (g x : Fˣ) (hg : (g : F) = algebraMap B F (algebraMap A B a)) :
    symbol (B := B) p hp g x = (equationResidue p a ha) ^
      (∑ᶠ q : p.asIdeal.primesOver B, (q.1.inertiaDeg A : ℤ) * valuation p hp q x) := by
  classical
  letI : Finite (p.asIdeal.primesOver B) := (Algebra.QuasiFinite.finite_primesOver
    (R := A) (S := B) p.asIdeal).to_subtype
  letI := Fintype.ofFinite (p.asIdeal.primesOver B)
  simp only [symbol, finsum_eq_sum_of_fintype, equation_branch p hp _ a ha g x hg]
  generalize (Finset.univ : Finset (p.asIdeal.primesOver B)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih, zpow_add]


open _root_.AlgebraicGeometry
attribute [local instance] FractionRing.liftAlgebra

/-- The horizontal symbol uses the ordinary scheme-theoretic divisor multiplicity of the
other fraction. In particular no regularity or unibranch condition on the base is needed. -/
theorem symbol_horizontal_norm_order [IsNoetherianRing A] (a : A) (ha : a ∉ p.asIdeal)
    (g x : (FractionRing B)ˣ) (hg : (g : FractionRing B) = algebraMap B (FractionRing B) (algebraMap A B a)) :
    symbol (B := B) p hp g x = (equationResidue p a ha) ^
      ((Spec (CommRingCat.of A)).ord (ChowPush.affineRatFunction (CommRingCat.of A)
        (Algebra.norm (FractionRing A) (x : FractionRing B))) p) := by
  rw [symbol_horizontal p hp a ha g x hg, ChowPush.finite_norm_principal_coefficient p.asIdeal hp _ x.ne_zero]
  congr 1
  apply finsum_congr
  intro q
  rw [valuation_eq_geometric,ChowPush.spec_residueDegree_eq_inertiaDeg]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
