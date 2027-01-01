/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveFlagLocalization

/-! # Intrinsic orders commute with passage between the two ends of a surface flag -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
attribute [local instance] Localization.AtPrime.liftAlgebra FractionRing.liftAlgebra

variable {B : Type*} [CommRing B] (q : PrimeSpectrum B) (m : MaximalSpectrum (B ⧸ q.asIdeal))

abbrev flagSurface := Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal
abbrev flagCurve := flagSurface q m ⧸ (onLocalSurface q m).asIdeal

def flagFractionMap : FractionRing (B ⧸ q.asIdeal) →+* (onLocalSurface q m).asIdeal.ResidueField :=
  (curveResidueEquiv q m).toRingHom.comp (FractionRing.algEquiv _ q.asIdeal.ResidueField).toRingHom

private theorem flagFraction_base (u : B ⧸ q.asIdeal) :
    flagFractionMap q m (algebraMap _ (FractionRing (B ⧸ q.asIdeal)) u) =
      algebraMap (flagCurve q m) (onLocalSurface q m).asIdeal.ResidueField
        (algebraMap (B ⧸ q.asIdeal) (flagCurve q m) u) := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective u
  change curveResidueEquiv q m ((FractionRing.algEquiv _ q.asIdeal.ResidueField)
    (algebraMap _ (FractionRing (B ⧸ q.asIdeal)) (Ideal.Quotient.mk q.asIdeal b))) = _
  rw [AlgEquiv.commutes]
  exact curveResidueEquiv_map q m b

variable [IsNoetherianRing B] [IsNoetherianRing (flagSurface q m)]

/-- For a signed rational element on a curve, compute the order either on
the localized curve or on the prime quotient of the localized ambient ring. -/
theorem flagCurve_order [Ring.KrullDimLE 1 (Localization.AtPrime m.asIdeal)]
    [Ring.KrullDimLE 1 (flagCurve q m)] (z : q.asIdeal.ResidueField) :
    Ring.ordFrac (flagCurve q m) (curveResidueEquiv q m z) =
      Ring.ordFrac (Localization.AtPrime m.asIdeal)
        ((FractionRing.algEquiv (B ⧸ q.asIdeal) q.asIdeal.ResidueField).symm z) := by
  let D := B ⧸ q.asIdeal
  let T := Localization.AtPrime m.asIdeal
  let J := flagCurve q m
  let K := FractionRing D
  let L := (onLocalSurface q m).asIdeal.ResidueField
  let e : T ≃ₐ[D] J := curveLocalEquiv q m
  let φ : K →+* L := flagFractionMap q m
  have hφ : φ.comp (algebraMap T K) = (algebraMap J L).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext m.asIdeal.primeCompl
    ext b
    change φ (algebraMap T K (algebraMap D T b)) = algebraMap J L (e (algebraMap D T b))
    rw [← IsScalarTower.algebraMap_apply D T K, e.commutes]
    exact flagFraction_base q m b
  let w := (FractionRing.algEquiv D q.asIdeal.ResidueField).symm z
  have h := order_fraction_map e.toRingEquiv φ (RingHom.congr_fun hφ) w
  have he : φ w = curveResidueEquiv q m z := by
    dsimp only [φ, w, flagFractionMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_ringHom_commutes]
    exact congrArg _ ((FractionRing.algEquiv D q.asIdeal.ResidueField).apply_symm_apply z)
  rw [he] at h
  exact h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
