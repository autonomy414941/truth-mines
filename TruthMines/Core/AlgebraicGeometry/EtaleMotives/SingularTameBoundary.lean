/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TameFlagCompatibility
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteNormAtPrime

/-! # The residue-norm tame symbol over a singular prime divisor

The normal source may have several branches, with arbitrary residue extensions.
Take their genuine DVR symbols and use the full field norms, not just the
separable degrees or a selection of one of the branches. -/

@[expose] public noncomputable section

open scoped Classical
attribute [local instance] Localization.AtPrime.liftAlgebra
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

universe u v
variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
  [IsNoetherianRing B] [IsIntegrallyClosed B]
variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]
variable (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)

include hp in
/-- All actual branches in the finite fibre have height one. -/
theorem branchHeight (q : p.asIdeal.primesOver B) : q.1.height = 1 := by
  obtain ⟨m, rfl⟩ := (ChowPush.finiteFiberEquiv (B := B) p.asIdeal).surjective q
  exact ChowPush.finiteFiber_height_one p.asIdeal hp m

/-- The field norm of the residue extension, on the full unit group. -/
def branchNorm (q : p.asIdeal.primesOver B) :
    (⟨q.1, q.property.1⟩ : PrimeSpectrum B).asIdeal.ResidueFieldˣ →* p.asIdeal.ResidueFieldˣ := by
  letI := Ideal.primesOver.isPrime p.asIdeal q
  letI := Ideal.primesOver.liesOver p.asIdeal q
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.1
  exact Units.map (Algebra.norm p.asIdeal.ResidueField : q.1.ResidueField →* p.asIdeal.ResidueField)

/-- Product of the field norms of the actual signed DVR boundary values. -/
def symbol (x y : Fˣ) : p.asIdeal.ResidueFieldˣ := by
  letI : Finite (p.asIdeal.primesOver B) := (Algebra.QuasiFinite.finite_primesOver (R := A) (S := B) p.asIdeal).to_subtype
  letI := Fintype.ofFinite (p.asIdeal.primesOver B)
  exact ∏ q : p.asIdeal.primesOver B, branchNorm p q
    (DivisorTame.symbol ⟨q.1, q.property.1⟩ (branchHeight p hp q) x y)

theorem symbol_mul_left (x y z : Fˣ) :
    symbol (B := B) p hp (x * y) z = symbol (B := B) p hp x z * symbol (B := B) p hp y z := by
  simp only [symbol, DivisorTame.symbol_mul_left, map_mul, Finset.prod_mul_distrib]

theorem symbol_mul_right (x y z : Fˣ) :
    symbol (B := B) p hp x (y * z) = symbol (B := B) p hp x y * symbol (B := B) p hp x z := by
  simp only [symbol, DivisorTame.symbol_mul_right, map_mul, Finset.prod_mul_distrib]

theorem symbol_skew (x y : Fˣ) :
    symbol (B := B) p hp x y * symbol (B := B) p hp y x = 1 := by
  unfold symbol
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro q _
  rw [← map_mul, DivisorTame.symbol_skew, map_one]

theorem symbol_steinberg (x y : Fˣ) (h : (x : F) + (y : F) = 1) :
    symbol (B := B) p hp x y = 1 := by
  simp only [symbol, DivisorTame.symbol_steinberg _ _ _ _ h, map_one, Finset.prod_const_one]

attribute [local instance] DivisorTame.fieldAlgebra DivisorTame.tameTower DivisorTame.tameFraction

/-- A scalar unit contributes its actual (inseparable degrees included) residue degree. -/
theorem branchNorm_baseUnit (q : p.asIdeal.primesOver B) (u : Aˣ) :
    branchNorm p q (Units.map (algebraMap B (⟨q.1,q.property.1⟩ : PrimeSpectrum B).asIdeal.ResidueField).toMonoidHom
      (Units.map (algebraMap A B).toMonoidHom u)) =
      (Units.map (algebraMap A p.asIdeal.ResidueField).toMonoidHom u) ^ (q.1.inertiaDeg A) := by
  letI := Ideal.primesOver.isPrime p.asIdeal q
  letI := Ideal.primesOver.liesOver p.asIdeal q
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.1
  apply Units.ext
  change Algebra.norm p.asIdeal.ResidueField (algebraMap B q.1.ResidueField (algebraMap A B (u : A))) =
    (algebraMap A p.asIdeal.ResidueField (u : A)) ^ q.1.inertiaDeg A
  rw [← IsScalarTower.algebraMap_apply A B q.1.ResidueField,
    IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField q.1.ResidueField,
    Algebra.norm_algebraMap, Ideal.inertiaDeg_eq p.asIdeal q.1]

/-- Integer DVR order on a branch of a possibly singular divisor. -/
def valuation (q : p.asIdeal.primesOver B) (x : Fˣ) : ℤ :=
  let r : PrimeSpectrum B := ⟨q.1,q.property.1⟩
  letI := DivisorTame.fieldAlgebra (F := F) r
  letI := DivisorTame.tameFraction (F := F) r
  letI := DivisorTame.discreteValuationRing r (branchHeight p hp q)
  DiscreteTame.order (Localization.AtPrime r.asIdeal) x

private theorem upper_unit (q : p.asIdeal.primesOver B) (u : Bˣ) (x : Fˣ) :
    DivisorTame.symbol (⟨q.1,q.property.1⟩ : PrimeSpectrum B) (branchHeight p hp q)
      (Units.map (algebraMap B F).toMonoidHom u) x =
      (Units.map (algebraMap B (⟨q.1,q.property.1⟩ : PrimeSpectrum B).asIdeal.ResidueField).toMonoidHom u)
        ^ valuation p hp q x := by
  let r : PrimeSpectrum B := ⟨q.1,q.property.1⟩
  let R := Localization.AtPrime r.asIdeal
  letI : Algebra R F := DivisorTame.fieldAlgebra (F := F) r
  letI : IsScalarTower B R F := DivisorTame.tameTower (F := F) r
  letI : IsFractionRing R F := DivisorTame.tameFraction (F := F) r
  letI := DivisorTame.discreteValuationRing r (branchHeight p hp q)
  let v := Units.map (algebraMap B R).toMonoidHom u
  have hv : Units.map (algebraMap R F).toMonoidHom v = Units.map (algebraMap B F).toMonoidHom u :=
    Units.ext ((IsScalarTower.algebraMap_apply B R F (u : B)).symm)
  rw [← hv]
  exact DiscreteTame.symbol_unit_left R v x

/-- When one input is a scalar unit, the tame symbol is its residue raised to
the sum of all (signed) branch orders weighted by the residue degrees. -/
theorem symbol_baseUnit_left (u : Aˣ) (x : Fˣ) :
    symbol (B := B) p hp
      (Units.map (algebraMap B F).toMonoidHom (Units.map (algebraMap A B).toMonoidHom u)) x =
      (Units.map (algebraMap A p.asIdeal.ResidueField).toMonoidHom u) ^
        (∑ᶠ q : p.asIdeal.primesOver B, (q.1.inertiaDeg A : ℤ) * valuation p hp q x) := by
  classical
  letI : Finite (p.asIdeal.primesOver B) := (Algebra.QuasiFinite.finite_primesOver (R := A) (S := B) p.asIdeal).to_subtype
  letI := Fintype.ofFinite (p.asIdeal.primesOver B)
  simp only [symbol, finsum_eq_sum_of_fintype]
  let v := Units.map (algebraMap A p.asIdeal.ResidueField).toMonoidHom u
  let n (q : p.asIdeal.primesOver B) : ℤ := (q.1.inertiaDeg A : ℤ) * valuation p hp q x
  calc
    _ = ∏ q, v ^ n q := by
      apply Finset.prod_congr rfl
      intro q _
      rw [upper_unit p hp q (Units.map (algebraMap A B).toMonoidHom u) x, map_zpow,
        branchNorm_baseUnit p q u]
      dsimp only [v,n]
      rw [zpow_mul, zpow_natCast]
    _ = _ := by
      change ∏ q, v ^ n q = v ^ ∑ q, n q
      generalize (Finset.univ : Finset (p.asIdeal.primesOver B)) = t
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih => simp [hi, ih, zpow_add]

private theorem upper_eq_one_of_units (q : p.asIdeal.primesOver B) (x y : Fˣ)
    (hx : isLocalFractionUnit (⟨q.1,q.property.1⟩ : PrimeSpectrum B) (x : F))
    (hy : isLocalFractionUnit (⟨q.1,q.property.1⟩ : PrimeSpectrum B) (y : F)) :
    DivisorTame.symbol ⟨q.1,q.property.1⟩ (branchHeight p hp q) x y = 1 := by
  let r : PrimeSpectrum B := ⟨q.1,q.property.1⟩
  let R := Localization.AtPrime r.asIdeal
  letI : Algebra R F := DivisorTame.fieldAlgebra (F := F) r
  letI : IsFractionRing R F := DivisorTame.tameFraction (F := F) r
  letI := DivisorTame.discreteValuationRing r (branchHeight p hp q)
  obtain ⟨a,ea,_⟩ := DivisorTame.unit_representative r x hx
  obtain ⟨b,eb,_⟩ := DivisorTame.unit_representative r y hy
  apply DiscreteTame.symbol_of_orders_zero R
  · rw [← ea]; exact DiscreteTame.order_of_unit R a
  · rw [← eb]; exact DiscreteTame.order_of_unit R b

/-- Only finitely many prime divisors of the singular base have nontrivial
boundary for a pair of rational functions; the actual downstairs divisors
are obtained by contracting the possible poles and zeros upstairs. -/
theorem finite_support (x y : Fˣ) :
    {p : PrimeSpectrum A | ∃ hp : p.asIdeal.height = 1, symbol (B := B) p hp x y ≠ 1}.Finite := by
  classical
  let c := PrimeSpectrum.comap (algebraMap A B)
  apply (((finite_heightOne_nonunit (R := B) (x : F) x.ne_zero).union
    (finite_heightOne_nonunit (R := B) (y : F) y.ne_zero)).image c).subset
  intro p h
  obtain ⟨hp,hn⟩ := h
  by_contra H
  apply hn
  unfold symbol
  apply Finset.prod_eq_one
  intro q _
  let r : PrimeSpectrum B := ⟨q.1,q.property.1⟩
  have hc : c r = p := PrimeSpectrum.ext (Ideal.primesOver.liesOver p.asIdeal q).over.symm
  have hf := branchHeight p hp q
  have hx : isLocalFractionUnit r (x : F) := by
    by_contra n
    exact H ⟨r, Or.inl ⟨hf,n⟩, hc⟩
  have hy : isLocalFractionUnit r (y : F) := by
    by_contra n
    exact H ⟨r, Or.inr ⟨hf,n⟩, hc⟩
  rw [upper_eq_one_of_units p hp q x y hx hy, map_one]

open _root_.AlgebraicGeometry
attribute [local instance] FractionRing.liftAlgebra

theorem valuation_eq_geometric (q : p.asIdeal.primesOver B) (x : (FractionRing B)ˣ) :
    valuation p hp q x = (Spec (CommRingCat.of B)).ord
      (ChowPush.affineRatFunction (CommRingCat.of B) (x : FractionRing B))
      (⟨q.1,q.property.1⟩ : PrimeSpectrum B) := by
  let r : PrimeSpectrum B := ⟨q.1,q.property.1⟩
  have h : r.asIdeal.height = 1 := branchHeight p hp q
  have hc : Order.coheight (show Spec (CommRingCat.of B) from r) = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of B) r).symm.trans h
  apply Eq.trans ?_ (ChowPush.affine_ord (A := CommRingCat.of B) r hc (x : FractionRing B) x.ne_zero).symm
  rfl

variable [IsNoetherianRing A]

/-- On a scalar unit, the downstairs symbol is its actual residue raised
to the order of the field norm of the other argument. In the birational
case this gives the order on the singular local ring itself. -/
theorem symbol_baseUnit_norm_order (u : Aˣ) (x : (FractionRing B)ˣ) :
    symbol (B := B) p hp (Units.map (algebraMap B (FractionRing B)).toMonoidHom
        (Units.map (algebraMap A B).toMonoidHom u)) x =
      (Units.map (algebraMap A p.asIdeal.ResidueField).toMonoidHom u) ^
        ((Spec (CommRingCat.of A)).ord (ChowPush.affineRatFunction (CommRingCat.of A)
          (Algebra.norm (FractionRing A) (x : FractionRing B))) p) := by
  rw [symbol_baseUnit_left, ChowPush.finite_norm_principal_coefficient p.asIdeal hp _ x.ne_zero]
  congr 1
  apply finsum_congr
  intro q
  rw [valuation_eq_geometric, ChowPush.spec_residueDegree_eq_inertiaDeg]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
