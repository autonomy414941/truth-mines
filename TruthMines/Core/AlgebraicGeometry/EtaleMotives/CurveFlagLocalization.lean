/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSurfaceClosedFlags
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TameSymbolLocalization

/-! # Quotient and localization along an actual prime flag -/
@[expose] public noncomputable section
open IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
universe u
variable {B : Type u} [CommRing B] (q : PrimeSpectrum B) (m : MaximalSpectrum (B ⧸ q.asIdeal))




theorem flagDisjoint : Disjoint ((closedPointsOn q.asIdeal m).1.asIdeal.primeCompl : Set B) (q.asIdeal : Set B) :=
  Set.disjoint_left.mpr fun _ hx hq ↦ hx ((closedPointsOn q.asIdeal m).2 hq)

/-- The intermediate point in the local surface at the upper end of the flag. -/
def onLocalSurface : PrimeSpectrum (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal) :=
  ⟨q.asIdeal.map (algebraMap B (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal)), IsLocalization.isPrime_of_isPrime_disjoint (closedPointsOn q.asIdeal m).1.asIdeal.primeCompl (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal) q.asIdeal
    q.isPrime (flagDisjoint q m)⟩

theorem onLocalSurface_under : (onLocalSurface q m).comap (algebraMap B (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal)) = q :=
  PrimeSpectrum.ext <| IsLocalization.under_map_of_isPrime_disjoint (closedPointsOn q.asIdeal m).1.asIdeal.primeCompl (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal)
    q.isPrime (flagDisjoint q m)

instance onLocalSurface_liesOver : (onLocalSurface q m).asIdeal.LiesOver q.asIdeal :=
  ⟨(congrArg PrimeSpectrum.asIdeal (onLocalSurface_under q m)).symm⟩

theorem onLocalSurface_height : (onLocalSurface q m).asIdeal.height = q.asIdeal.height := by
  rw [←IsLocalization.height_under (closedPointsOn q.asIdeal m).1.asIdeal.primeCompl (onLocalSurface q m).asIdeal]
  exact congrArg (fun r : PrimeSpectrum B ↦ r.asIdeal.height) (onLocalSurface_under q m)

/-- The local curve at its closed point really is the prime quotient in the
localized surface, including singular curve branches. -/
def curveLocalEquiv :
    Localization.AtPrime m.asIdeal ≃ₐ[B ⧸ q.asIdeal] (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal) ⧸ (onLocalSurface q m).asIdeal := by
  have hm : Algebra.algebraMapSubmonoid (B ⧸ q.asIdeal) (closedPointsOn q.asIdeal m).1.asIdeal.primeCompl = m.asIdeal.primeCompl := by
    change ((m.asIdeal.primeCompl.comap (Ideal.Quotient.mk q.asIdeal).toMonoidHom).map
      (Ideal.Quotient.mk q.asIdeal).toMonoidHom) = m.asIdeal.primeCompl
    exact Submonoid.map_comap_eq_of_surjective Ideal.Quotient.mk_surjective _
  letI : IsLocalization m.asIdeal.primeCompl ((Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal) ⧸ (onLocalSurface q m).asIdeal) := by
    rw [← hm]
    exact inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (B ⧸ q.asIdeal) (closedPointsOn q.asIdeal m).1.asIdeal.primeCompl)
      ((Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal) ⧸ q.asIdeal.map (algebraMap B (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal))))
  exact IsLocalization.algEquiv m.asIdeal.primeCompl _ _

/-- Transport of the actual residue-field model across equality of the marked points. -/
def samePointResidue {x y : PrimeSpectrum B} (h : x = y) : x.asIdeal.ResidueField ≃+* y.asIdeal.ResidueField := by
  subst y
  exact RingEquiv.refl _

@[simp] theorem samePointResidue_map {x y : PrimeSpectrum B} (h : x = y) (b : B) :
    samePointResidue h (algebraMap B x.asIdeal.ResidueField b) = algebraMap B y.asIdeal.ResidueField b := by
  subst y; rfl

/-- Restriction of the residue-field element along the flag (the field of
the original divisor is unchanged on its nonempty local surface chart). -/
def curveResidueEquiv : q.asIdeal.ResidueField ≃+* (onLocalSurface q m).asIdeal.ResidueField :=
  (samePointResidue (onLocalSurface_under q m).symm).trans
    (DivisorTame.localizationResidueEquiv (closedPointsOn q.asIdeal m).1.asIdeal.primeCompl (onLocalSurface q m))

theorem curveResidueEquiv_map (b : B) :
    curveResidueEquiv q m (algebraMap B q.asIdeal.ResidueField b) =
      algebraMap _ (onLocalSurface q m).asIdeal.ResidueField
        (algebraMap B (Localization.AtPrime (closedPointsOn q.asIdeal m).1.asIdeal) b) := by
  simp only [curveResidueEquiv, RingEquiv.trans_apply, samePointResidue_map, DivisorTame.localizationResidueEquiv_map]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
