/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTameBoundary
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTameTransport
public import Mathlib.RingTheory.Norm.Basic

/-! # Geometric fraction-field models of normalized first boundaries -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame
variable {R K L : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra R L] [IsFractionRing R L]

/-- A field-model isomorphism over the original ring does not change the
divisorial tame function in its actual residue field. -/
theorem symbol_fraction_model (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1)
    (j : K ≃ₐ[R] L) (x y : Kˣ) :
    symbol p hp (Units.map j.toMonoidHom x) (Units.map j.toMonoidHom y) = symbol p hp x y := by
  let T := Localization.AtPrime p.asIdeal
  letI : Algebra T K := fieldAlgebra (F := K) p
  letI : IsFractionRing T K := tameFraction (F := K) p
  letI : IsScalarTower R T K := tameTower (F := K) p
  letI : Algebra T L := fieldAlgebra (F := L) p
  letI : IsFractionRing T L := tameFraction (F := L) p
  letI : IsScalarTower R T L := tameTower (F := L) p
  letI := discreteValuationRing p hp
  have he : j.toRingHom.comp (algebraMap T K) = algebraMap T L := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext a
    change j (algebraMap T K (algebraMap R T a)) = algebraMap T L (algebraMap R T a)
    rw [← IsScalarTower.algebraMap_apply R T K, ← IsScalarTower.algebraMap_apply R T L,j.commutes]
  have hr : ResidueField.mapEquiv (RingEquiv.refl T) = RingEquiv.refl (ResidueField T) := by
    ext z
    obtain ⟨a,rfl⟩ := residue_surjective z
    exact ResidueField.map_residue (RingEquiv.refl T : T →+* T) a
  have H := DiscreteTame.map_symbol_models (RingEquiv.refl T) j.toRingHom (RingHom.congr_fun he) x y
  rw [hr] at H
  exact H.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
attribute [local instance] FractionRing.liftAlgebra
universe u
variable {A B K : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Field K] [Algebra A K] [IsFractionRing A K]
  [Algebra B K] [IsFractionRing B K] [IsScalarTower A B K]

/-- A finite birational map has field norm equal to the identity when both
function fields are identified with their given common model. -/
theorem norm_in_common_fraction_field (x : K) :
    Algebra.norm (FractionRing A) ((FractionRing.algEquiv B K).symm x) =
      (FractionRing.algEquiv A K).symm x := by
  let e := (FractionRing.algEquiv A K).toRingEquiv
  let f := (FractionRing.algEquiv B K).toRingEquiv
  have h : (algebraMap K K).comp e.toRingHom =
      f.toRingHom.comp (algebraMap (FractionRing A) (FractionRing B)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change e (algebraMap A (FractionRing A) a) =
      f (algebraMap (FractionRing A) (FractionRing B) (algebraMap A (FractionRing A) a))
    rw [← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
      IsScalarTower.algebraMap_apply A B (FractionRing B)]
    exact ((FractionRing.algEquiv A K).commutes a).trans
      ((IsScalarTower.algebraMap_apply A B K a).trans ((FractionRing.algEquiv B K).commutes _).symm)
  have H := Algebra.norm_eq_of_equiv_equiv e f h (f.symm x)
  simpa [f,e,Algebra.norm_self] using H

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
