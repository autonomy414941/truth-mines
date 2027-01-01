/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineNormOrder
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFiberDegree
public import Mathlib.RingTheory.DedekindDomain.Instances

/-! # Finite morphisms: norm and principal cycle coefficients

Localize an arbitrary finite dominant extension of Noetherian domains at
a height-one point of its target. No normality is assumed. The branches,
the ordinary fraction fields, and their complete residue degrees are all
those of the original rings.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Module Algebra Ideal IsLocalRing Order
open scoped nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra Localization.AtPrime.liftAlgebra

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Module.Finite A B] [IsNoetherianRing A]
  (p : Ideal A) [p.IsPrime] (hp : p.height = 1)

include hp

omit [IsDomain A] [IsNoetherianRing A] in
private theorem primeBase_dim : Ring.KrullDimLE 1 (Localization.AtPrime p) := by
  apply Ring.krullDimLE_iff.mpr
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,hp]
  exact le_rfl

omit [IsNoetherianRing A] in
/-- A prime branch of a finite dominant map above a height-one point has
height one, without any going-down or normality assumption. -/
theorem finiteFiber_height_one (m : MaximalSpectrum (finiteFiberOrder B p)) :
    (finiteFiberPoint p m).1.height = 1 := by
  let R := Localization.AtPrime p
  let T := finiteFiberOrder B p
  let : Ring.KrullDimLE 1 R := primeBase_dim p hp
  let : Ring.DimensionLEOne R := ⟨fun h hP ↦ hP.isMaximal_of_ne_bot h⟩
  let : Ring.DimensionLEOne T := Ring.DimensionLEOne.of_isIntegral R T
  let : Ring.KrullDimLE 1 T := inferInstance
  let q := finiteFiberPoint p m
  have hq : q.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (Ideal.ne_bot_of_height_eq_one hp) q.property
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hq))
  change (m.asIdeal.under B).height ≤ 1
  rw [IsLocalization.height_under (algebraMapSubmonoid B p.primeCompl)]
  have hh := (Ideal.height_le_ringKrullDim_of_isPrime (I := m.asIdeal)).trans
    (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 T))
  exact_mod_cast hh

private theorem local_branch_value (m : MaximalSpectrum (finiteFiberOrder B p))
    (z : FractionRing B) :
    let R := Localization.AtPrime p
    let T := finiteFiberOrder B p
    letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
    letI : Ring.KrullDimLE 1 R := primeBase_dim p hp
    letI : Ring.KrullDimLE 1 (Localization.AtPrime (finiteFiberPoint p m).1) :=
      Ring.krullDimLE_iff.mpr (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height (finiteFiberPoint p m).1,
        finiteFiber_height_one p hp m]; exact le_rfl)
    branchOrder (R := R) m ((FractionRing.algEquiv T (FractionRing B)).symm z) =
      Ring.ordFrac (Localization.AtPrime (finiteFiberPoint p m).1) z := by
  let R := Localization.AtPrime p
  let T := finiteFiberOrder B p
  let : Ring.KrullDimLE 1 R := primeBase_dim p hp
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  let : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  let q := m.asIdeal.under B
  let : Ring.KrullDimLE 1 (Localization.AtPrime q) :=
    Ring.krullDimLE_iff.mpr (by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height q,show q.height = 1 from finiteFiber_height_one p hp m]
      exact le_rfl)
  let : Ring.KrullDimLE 1 (Localization.AtPrime m.asIdeal) := branchDim (R := R) m
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (algebraMapSubmonoid B p.primeCompl) m.asIdeal
  let φ := (FractionRing.algEquiv T (FractionRing B)).symm
  change Ring.ordFrac (Localization.AtPrime m.asIdeal) (φ z) =
    Ring.ordFrac (Localization.AtPrime q) z
  apply order_fraction_map e.toRingEquiv φ.toRingHom _ z
  have h : φ.toRingHom.comp (algebraMap (Localization.AtPrime q) (FractionRing B)) =
      (algebraMap (Localization.AtPrime m.asIdeal) (FractionRing T)).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext q.primeCompl
    ext a
    change φ (algebraMap (Localization.AtPrime q) (FractionRing B) (algebraMap B _ a)) =
      algebraMap (Localization.AtPrime m.asIdeal) (FractionRing T) (e (algebraMap B _ a))
    rw [← IsScalarTower.algebraMap_apply,e.commutes]
    rw [IsScalarTower.algebraMap_apply B T (FractionRing B),φ.commutes,
      IsScalarTower.algebraMap_apply B T (Localization.AtPrime m.asIdeal),
      ← IsScalarTower.algebraMap_apply T (Localization.AtPrime m.asIdeal) (FractionRing T)]
  exact RingHom.congr_fun h

/-- Coefficientwise norm and proper pushforward for finite dominant affine
maps: the order of the norm at an arbitrary codimension-one point is the
sum of the genuine geometric orders over its entire fibre, multiplied by
the native scheme residue degrees. The rational function need not be regular. -/
theorem finite_norm_principal_coefficient (z : FractionRing B) (hz : z ≠ 0) :
    letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
    (Spec (CommRingCat.of A)).ord
      (affineRatFunction (CommRingCat.of A) (Algebra.norm (FractionRing A) z)) ⟨p,inferInstance⟩ =
      ∑ᶠ q : p.primesOver B,
        ((Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree
          (⟨q.1,q.property.1⟩ : PrimeSpectrum B) : ℤ) *
        (Spec (CommRingCat.of B)).ord
          (affineRatFunction (CommRingCat.of B) z)
            (⟨q.1,q.property.1⟩ : PrimeSpectrum B) := by
  let R := Localization.AtPrime p
  let T := finiteFiberOrder B p
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  let : Ring.KrullDimLE 1 R := primeBase_dim p hp
  let x : PrimeSpectrum A := ⟨p,inferInstance⟩
  have hx : coheight (show Spec (CommRingCat.of A) from x) = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of A) x).symm.trans hp
  have hn : Algebra.norm (FractionRing A) z ≠ 0 :=
    (IsUnit.map (Algebra.norm (FractionRing A)) (isUnit_iff_ne_zero.mpr hz)).ne_zero
  rw [affine_ord (A := CommRingCat.of A) x hx _ hn]
  refine (norm_order_additive (R := R) (B := T) (K := FractionRing A) z hz).trans ?_
  apply finsum_eq_of_bijective (finiteFiberEquiv (B := B) p) (finiteFiberEquiv p).bijective
  intro m
  let q := finiteFiberPoint p m
  let y : PrimeSpectrum B := ⟨q.1,q.property.1⟩
  have hy : coheight (show Spec (CommRingCat.of B) from y) = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of B) y).symm.trans (finiteFiber_height_one p hp m)
  change (branchDegree (A := R) m : ℤ) * _ =
    ((Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree y : ℤ) *
      (Spec (CommRingCat.of B)).ord _ y
  rw [finiteFiber_branchDegree p m,spec_residueDegree_eq_inertiaDeg,
    affine_ord (A := CommRingCat.of B) y hy z hz,local_branch_value p hp m z]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
