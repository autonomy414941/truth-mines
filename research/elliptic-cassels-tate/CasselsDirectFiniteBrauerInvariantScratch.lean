import CasselsDirectPadicBrauerTowersScratch
import CasselsPadicRelativeModelInvariantScratch
import CasselsFiniteModelInvariantNaturalityScratch
import CasselsPAdicAbsoluteUnramifiedCoverScratch

set_option autoImplicit false
noncomputable section

namespace CasselsDirectFiniteBrauerInvariantScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsDirectPadicBrauerLocalizationScratch CasselsDirectPadicBrauerTowersScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsRelativeLocalCharacterScratch
open CasselsPadicRelativeModelInvariantScratch CasselsRationalCircleTorsionScratch
open CasselsUnramifiedResidueLiftsScratch CasselsCanonicalPadicBrauerInvariantScratch
open CasselsAbsoluteH2ClosureModelScratch CasselsPAdicAbsoluteBrauerExistenceScratch
open CasselsH2ActualGaloisTowerScratch CasselsPAdicAbsoluteUnramifiedCoverScratch
open CategoryTheory groupCohomology
open CasselsFiniteModelInvariantNaturalityScratch CasselsPackedPadicChartSplittingScratch

variable {K C W : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField W]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
variable (hKC : K ≤ C) (hKW : K ≤ W) (hCW : C ≤ W)
variable [(GKrel K C).Normal] [(GKrel K W).Normal] [(GKrel C W).Normal]

/-- The canonical finite-place invariant of a genuine scalar Brauer
class, obtained by localization into the pointed p-adic field model
and then ordinary continuous absolute inflation. -/
def finiteScalarInvariant :
    letI := incAlg hKC
    relativeH2 K C →+ rationalModIntegers :=
  letI := incAlg hKC
  letI := iAlg ι hKC
  let F := localField K ι
  let E := localField C ι
  letI : CharZero F := TruthMines.Core.NumberTheory.Arith.Local.charZero p F
  letI : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  letI : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  (finiteModelInvariant p F E (localField_monotone ι hKC) (pointed_isGalois ι hKC)).comp
    (directPadicLocalization ι hKC).hom.toAddMonoidHom

set_option maxHeartbeats 115000 in
/-- Enlarging the finite global representative leaves the pointed
finite-place invariant unchanged. Both actual tower maps are present. -/
theorem finiteScalarInvariant_towerInflation (x : letI := incAlg hKC; relativeH2 K C) :
    letI := incAlg hKC
    letI := incAlg hKW
    letI := incAlg hCW
    letI := tower_inc hKC hCW
    letI := galoisRel hKC
    finiteScalarInvariant ι hKW (towerInflation K C W x) = finiteScalarInvariant ι hKC x := by
  let aKC := incAlg hKC
  let aKW := incAlg hKW
  let aCW := incAlg hCW
  let tKCW := tower_inc hKC hCW
  let gKC := galoisRel hKC
  let F := localField K ι
  let E := localField C ι
  let T := localField W ι
  let hFE := localField_monotone ι hKC
  let hFT := localField_monotone ι hKW
  let hET := localField_monotone ι hCW
  let gFE := pointed_isGalois ι hKC
  let gFT := pointed_isGalois ι hKW
  let cF : CharZero F := Local.charZero p F
  let fp : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let fF : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let I := stageInflate hFE hET hFT gFE
  let i := towerInflation K C W
  let locC := directPadicLocalization ι hKC
  let locW := directPadicLocalization ι hKW
  let invE := finiteModelInvariant p F E hFE gFE
  let invT := finiteModelInvariant p F T hFT gFT
  have hi : locW (i x) = I (locC x) :=
    congrArg (fun f : relativeH2 K C ⟶ stageCohomology hFT => f x)
      (directPadicLocalization_inflation ι hKC hKW hCW)
  calc
    _ = invT (locW (i x)) := rfl
    _ = invT (I (locC x)) := congrArg invT hi
    _ = invE (locC x) := finiteModelInvariant_stageInflate F E T hFE hFT hET gFE gFT (locC x)
    _ = _ := rfl

#print axioms finiteScalarInvariant_towerInflation

end CasselsDirectFiniteBrauerInvariantScratch
