/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.DiscreteTameTransport
public import TruthMines.Core.Geometry.EtaleMotives.HeightOneTameSymbol
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Restricting the height-one tame value to an open localization -/
@[expose] public noncomputable section
open IsLocalRing
namespace TruthMines.Core.Geometry.EtaleMotives.DivisorTame

variable {B : Type*} [CommRing B] (M : Submonoid B)


/-- The induced identification of the two actual residue fields. -/
def localizationResidueEquiv (r : PrimeSpectrum (Localization M)) :
    (r.comap (algebraMap B (Localization M))).asIdeal.ResidueField ≃+* r.asIdeal.ResidueField :=
  ResidueField.mapEquiv (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M r.asIdeal).toRingEquiv

theorem localizationResidueEquiv_map (r : PrimeSpectrum (Localization M)) (b : B) :
    localizationResidueEquiv M r (algebraMap B (r.comap (algebraMap B (Localization M))).asIdeal.ResidueField b) =
      algebraMap (Localization M) r.asIdeal.ResidueField (algebraMap B (Localization M) b) := by
  let q := r.comap (algebraMap B (Localization M))
  let R := Localization.AtPrime q.asIdeal
  let T := Localization.AtPrime r.asIdeal
  let e : R ≃ₐ[B] T := IsLocalization.localizationLocalizationAtPrimeIsoLocalization M r.asIdeal
  change ResidueField.map (e.toRingEquiv : R →+* T) (residue R (algebraMap B R b)) =
    residue T (algebraMap (Localization M) T (algebraMap B (Localization M) b))
  rw [ResidueField.map_residue]
  change residue T (e (algebraMap B R b)) = _
  rw [e.commutes, IsScalarTower.algebraMap_apply B (Localization M) T]

variable [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
variable [ds : IsDomain (Localization M)] [ns : IsNoetherianRing (Localization M)] [cs : IsIntegrallyClosed (Localization M)]
variable {F : Type*} [Field F] [Algebra B F] [IsFractionRing B F]
  [asf : Algebra (Localization M) F] [tsf : IsScalarTower B (Localization M) F] [fsf : IsFractionRing (Localization M) F]
include ds ns cs asf tsf fsf

/-- The height-one symbol is unchanged on localization, after the genuine
residue-field identification. This compares its value before taking any
second-boundary order, not merely an ambient Chow class. -/
theorem localization_symbol (r : PrimeSpectrum (Localization M)) (hr : r.asIdeal.height = 1) (x y : Fˣ) :
    let q := r.comap (algebraMap B (Localization M))
    let hq : q.asIdeal.height = 1 := (IsLocalization.height_under M r.asIdeal).trans hr
    Units.map (localizationResidueEquiv M r).toMonoidHom (symbol q hq x y) = symbol r hr x y := by
  let q := r.comap (algebraMap B (Localization M))
  have hq : q.asIdeal.height = 1 := (IsLocalization.height_under M r.asIdeal).trans hr
  let R := Localization.AtPrime q.asIdeal
  let T := Localization.AtPrime r.asIdeal
  let e : R ≃ₐ[B] T := IsLocalization.localizationLocalizationAtPrimeIsoLocalization M r.asIdeal
  letI : Algebra R F := fieldAlgebra (F := F) q
  letI : IsFractionRing R F := tameFraction (F := F) q
  letI : IsScalarTower B R F := tameTower (F := F) q
  letI : Algebra T F := fieldAlgebra (F := F) r
  letI : IsFractionRing T F := tameFraction (F := F) r
  letI : IsScalarTower (Localization M) T F := tameTower (F := F) r
  letI : IsDiscreteValuationRing R := discreteValuationRing q hq
  letI : IsDiscreteValuationRing T := discreteValuationRing r hr
  apply DiscreteTame.map_symbol_equiv e.toRingEquiv
  have he : algebraMap R F = (algebraMap T F).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ext b
    change algebraMap R F (algebraMap B R b) = algebraMap T F (e (algebraMap B R b))
    rw [← IsScalarTower.algebraMap_apply B R F, e.commutes, IsScalarTower.algebraMap_apply B (Localization M) T,
      ← IsScalarTower.algebraMap_apply (Localization M) T F, ← IsScalarTower.algebraMap_apply B (Localization M) F]
  exact RingHom.congr_fun he

end TruthMines.Core.Geometry.EtaleMotives.DivisorTame
