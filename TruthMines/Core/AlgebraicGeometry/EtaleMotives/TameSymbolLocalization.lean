/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorRestrictionModels

/-! # Restricting the height-one tame value to an open localization -/
@[expose] public noncomputable section
open IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame

variable {B : Type*} [CommRing B] (M : Submonoid B)


/-- The induced identification of the two actual residue fields. -/
def localizationResidueEquiv (r : PrimeSpectrum (Localization M)) :
    (r.comap (algebraMap B (Localization M))).asIdeal.ResidueField ≃+* r.asIdeal.ResidueField :=
  modelResidueEquiv M r

theorem localizationResidueEquiv_map (r : PrimeSpectrum (Localization M)) (b : B) :
    localizationResidueEquiv M r (algebraMap B (r.comap (algebraMap B (Localization M))).asIdeal.ResidueField b) =
      algebraMap (Localization M) r.asIdeal.ResidueField (algebraMap B (Localization M) b) :=
  modelResidueEquiv_map M r b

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
    Units.map (localizationResidueEquiv M r).toMonoidHom (symbol q hq x y) = symbol r hr x y :=
  model_localization_symbol M r hr x y

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame
