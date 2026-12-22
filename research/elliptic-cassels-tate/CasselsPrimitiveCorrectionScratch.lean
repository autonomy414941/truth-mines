import CasselsFixedLevelInvariantSumScratch
import CasselsNativeTwoCochainNaturalityScratch
import CasselsNativeTwoClassAddScratch

open CategoryTheory TopRep
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CasselsActualLocalizationScratch CasselsCartierTransportScratch
open CasselsCofiniteResidualScratch CasselsLocalResidualScratch CasselsPlaceNativeScratch
open CasselsCoefficientScratch (evalPair unitRep_locallyConstant)
open CasselsNativeResidualScratch CasselsNativeTwoClassAddScratch
open CasselsNativeTwoCochainNaturalityScratch
open CasselsFixedLevelInvariantSumScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPrimitiveCorrectionScratch

variable (F : IntermediateField ℚ ℂ) [NumberField F]

abbrev GlobalUnitTwo := GK F → GK F → coreUnits F

variable (z : GlobalUnitTwo F)
variable (hz : IsLocallyConstant (fun p : GK F × GK F => z p.1 p.2))
variable (hZ : ∀ a b c, d₂ z a b c = 0)

abbrev globalPrimitiveDifferenceClass :
    continuousCohomology 2 (discreteTopRep (coreUnits F)) :=
  nativeTwoClass (discreteTopRep (coreUnits F)) z hz (coreUnit_locallyConstant F) hZ

local instance placeGalCompact (v : Place F) :
    CompactSpace (Field.absoluteGaloisGroup v.Completion) :=
  let : IsGalois v.Completion (AlgebraicClosure v.Completion) := ⟨⟩
  inferInstanceAs (CompactSpace (AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion))

variable (v : Place F)

include hz in
private theorem placeDifferenceLocallyConstant :
    IsLocallyConstant (fun p : Field.absoluteGaloisGroup v.Completion ×
      Field.absoluteGaloisGroup v.Completion => placeUnitTwo F v z p.1 p.2) := by
  let ρ := gkPlaceRestriction F v
  exact (hz.comp_continuous ((ρ.continuous.comp continuous_fst).prodMk
    (ρ.continuous.comp continuous_snd))).comp (placeUnitsCoeff F v).hom

include hZ in
private theorem placeDifferenceIsCocycle (a b c : Field.absoluteGaloisGroup v.Completion) :
    d₂ (placeUnitTwo F v z) a b c = 0 := by
  rw [placeUnitTwo_commutes_d₂,hZ,map_zero]

/-- A change of the global primitive is localized by the existing native
map on the actual global and completion field-unit H² groups. -/
theorem globalPrimitiveDifference_localize :
    placeUnitH2 F v (globalPrimitiveDifferenceClass F z hz hZ) =
      nativeTwoClass (discreteTopRep (placeUnits F v)) (placeUnitTwo F v z)
        (placeDifferenceLocallyConstant F z hz v) (unitRep_locallyConstant v.Completion)
        (placeDifferenceIsCocycle F z hZ v) := by
  exact nativeTwoClass_natural (gkPlaceRestriction F v) (discreteTopHom (placeUnitsCoeff F v))
    z (placeUnitTwo F v z) hz (placeDifferenceLocallyConstant F z hz v)
    (coreUnit_locallyConstant F) (unitRep_locallyConstant v.Completion) hZ
    (placeDifferenceIsCocycle F z hZ v) (fun _ _ => rfl)

variable (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)
variable {n : ℕ} {hn : n ≠ 0} (d : ResidualInput F W m n)

include hZ in
/-- Only the global primitive is changed; the global lifts and the
boundary from the torsion sequence do not change. -/
def shiftCorrection : ResidualInput F W m n where
  __ := d
  correction s t := d.correction s t + z s t
  correctionLC := d.correctionLC.add hz
  correctionDiff s t u := by
    have hh : d₂ (fun a b => d.correction a b + z a b) s t u =
        d₂ d.correction s t u + d₂ z s t u := by
      simp only [d₂,map_add]
      abel
    exact hh.trans (by rw [d.correctionDiff,hZ,add_zero])

def shiftLocalInput (u : ResidualLocal F W m hn d v) :
    ResidualLocal F W m hn (shiftCorrection F z hz hZ W m d) v where
  point := u.point
  y := u.y
  kummer := u.kummer
  diff := u.diff
  diffLC := u.diffLC
  diffVal := u.diffVal
  diffBoundary := u.diffBoundary

/-- The only change in the genuine local residual cohomology class is the
negative of the localization of the global difference cocycle. -/
theorem arithmeticResidual_shiftCorrection (u : ResidualLocal F W m hn d v) :
    arithmeticResidual F W m d v u =
      arithmeticResidual F W m (shiftCorrection F z hz hZ W m d) v
          (shiftLocalInput F z hz hZ v W m d u) +
        placeUnitH2 F v (globalPrimitiveDifferenceClass F z hz hZ) := by
  rw [globalPrimitiveDifference_localize]
  unfold arithmeticResidual localizedActualResidualClass placeNativeResidualClass
  refine nativeTwoClass_of_add _ _ _ _ _ _ _ _ _ _ _ ?_
  intro a b
  simp only [CasselsLocalResidualScratch.residual,shiftCorrection,shiftLocalInput,placeUnitTwo,map_add]
  abel

/-- For the actual localization map, global reciprocity is exactly
what removes the choice of a global primitive from the finite sum. -/
theorem fixedLevelInvariantSum_shiftCorrection
    (inv : ∀ v : Place F, PlaceH2 F v →+ rationalModIntegers)
    (u : ∀ v, ResidualLocal F W m hn d v)
    (hReciprocity :
      (∑ᶠ v, inv v (placeUnitH2 F v (globalPrimitiveDifferenceClass F z hz hZ))) = 0) :
    fixedLevelInvariantSum F W m inv (shiftCorrection F z hz hZ W m d)
        (fun v => shiftLocalInput F z hz hZ v W m d (u v)) =
      fixedLevelInvariantSum F W m inv d u := by
  apply fixedLevelInvariantSum_eq_of_difference F W m inv d _ u _
    (fun v => -inv v (placeUnitH2 F v (globalPrimitiveDifferenceClass F z hz hZ)))
  · intro v
    have hh := congrArg (inv v) (arithmeticResidual_shiftCorrection F z hz hZ v W m d (u v))
    rw [map_add] at hh
    change _ - inv v (arithmeticResidual F W m d v (u v)) = _
    rw [hh]
    abel
  · rw [finsum_neg_distrib,hReciprocity,neg_zero]

#print axioms globalPrimitiveDifference_localize
#print axioms arithmeticResidual_shiftCorrection
#print axioms fixedLevelInvariantSum_shiftCorrection

end CasselsPrimitiveCorrectionScratch
