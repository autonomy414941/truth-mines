/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTameTransport
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HeightOneTameSymbol
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # The height-one DVR and residue in an arbitrary geometric localization model -/
@[expose] public noncomputable section
open IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame
universe u v
variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
variable (M : Submonoid A) [IsLocalization M S]

/-- Transitivity of localization, retaining the actual ring identification when the
first localization is a scheme stalk or an integral closure, not a quotient model. -/
def modelPrimeEquiv (p : PrimeSpectrum S) :
    Localization.AtPrime (p.comap (algebraMap A S)).asIdeal ≃+* Localization.AtPrime p.asIdeal := by
  let T := Localization.AtPrime p.asIdeal
  letI : Algebra A T := inferInstance
  letI : IsScalarTower A S T := inferInstance
  letI : IsLocalization.AtPrime T (p.comap (algebraMap A S)).asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T p.asIdeal
  exact (IsLocalization.algEquiv (p.comap (algebraMap A S)).asIdeal.primeCompl _ T).toRingEquiv

theorem modelPrimeEquiv_map (p : PrimeSpectrum S) (a : A) :
    modelPrimeEquiv M p (algebraMap A _ a) =
      algebraMap S (Localization.AtPrime p.asIdeal) (algebraMap A S a) := by
  let T := Localization.AtPrime p.asIdeal
  letI : Algebra A T := inferInstance
  letI : IsScalarTower A S T := inferInstance
  letI : IsLocalization.AtPrime T (p.comap (algebraMap A S)).asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T p.asIdeal
  exact (IsLocalization.algEquiv (p.comap (algebraMap A S)).asIdeal.primeCompl
    (Localization.AtPrime (p.comap (algebraMap A S)).asIdeal) T).commutes a

def modelResidueEquiv (p : PrimeSpectrum S) :
    (p.comap (algebraMap A S)).asIdeal.ResidueField ≃+* p.asIdeal.ResidueField :=
  ResidueField.mapEquiv (modelPrimeEquiv M p)

theorem modelResidueEquiv_map (p : PrimeSpectrum S) (a : A) :
    modelResidueEquiv M p (algebraMap A (p.comap (algebraMap A S)).asIdeal.ResidueField a) =
      algebraMap S p.asIdeal.ResidueField (algebraMap A S a) := by
  let R := Localization.AtPrime (p.comap (algebraMap A S)).asIdeal
  let T := Localization.AtPrime p.asIdeal
  change ResidueField.map ((modelPrimeEquiv M p) : R →+* T) (residue R (algebraMap A R a)) =
    residue T (algebraMap S T (algebraMap A S a))
  rw [ResidueField.map_residue]
  exact congrArg (residue T) (modelPrimeEquiv_map M p a)

variable [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S]
  {F : Type v} [Field F] [Algebra A F] [IsFractionRing A F]
  [Algebra S F] [IsScalarTower A S F] [IsFractionRing S F]

/-- The normalized height-one boundary is natural in an arbitrarily presented base localization. -/
theorem model_localization_symbol (p : PrimeSpectrum S) (hp : p.asIdeal.height = 1) (x y : Fˣ) :
    let q := p.comap (algebraMap A S)
    let hq : q.asIdeal.height = 1 := (IsLocalization.height_under M p.asIdeal).trans hp
    Units.map (modelResidueEquiv M p).toMonoidHom (symbol q hq x y) = symbol p hp x y := by
  let q := p.comap (algebraMap A S)
  have hq : q.asIdeal.height = 1 := (IsLocalization.height_under M p.asIdeal).trans hp
  let R := Localization.AtPrime q.asIdeal
  let T := Localization.AtPrime p.asIdeal
  let e := modelPrimeEquiv M p
  letI : Algebra R F := fieldAlgebra (F := F) q
  letI : IsFractionRing R F := tameFraction (F := F) q
  letI : IsScalarTower A R F := tameTower (F := F) q
  letI : Algebra T F := fieldAlgebra (F := F) p
  letI : IsFractionRing T F := tameFraction (F := F) p
  letI : IsScalarTower S T F := tameTower (F := F) p
  letI : IsDiscreteValuationRing R := discreteValuationRing q hq
  letI : IsDiscreteValuationRing T := discreteValuationRing p hp
  apply DiscreteTame.map_symbol_equiv e
  have he : algebraMap R F = (algebraMap T F).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ext a
    change algebraMap R F (algebraMap A R a) = algebraMap T F (e (algebraMap A R a))
    rw [show e (algebraMap A R a) = _ from modelPrimeEquiv_map M p a,
      ← IsScalarTower.algebraMap_apply A R F, ← IsScalarTower.algebraMap_apply S T F,
      ← IsScalarTower.algebraMap_apply A S F]
  exact RingHom.congr_fun he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame
