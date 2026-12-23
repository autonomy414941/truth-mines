import CasselsDirectPadicBrauerTowersScratch
import CasselsDirectPadicBrauerZeroScratch
import CasselsPackedPadicChartSplittingScratch
import CasselsBrauerGlobalAuxiliaryScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedLocalizedBrauerSplittingScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeBrauerDetectionScratch CasselsRelativeBrauerSemilinearScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsBrauerLocalizationCompositeScratch
open CasselsDirectPadicBrauerLocalizationScratch CasselsDirectPadicBrauerTowersScratch
open CasselsDirectPadicBrauerZeroScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsPackedPadicChartSplittingScratch
open CasselsPAdicAbsoluteUnramifiedCoverScratch CasselsUnramifiedResidueLiftsScratch
open CasselsSimultaneousGlobalSplittingScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsPAdicCanonicalComparisonStageScratch CasselsRawPadicChartRepresentativeScratch
open CasselsH2ActualGaloisTowerScratch CasselsRelativeLocalCharacterScratch
open CategoryTheory

abbrev pointedPlace {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (K : IntermediateField ℚ ℂ) [NumberField K] : Place K :=
  Place.fin (finPlace K ι)

theorem canonical_pointed_chart_le {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    {K L C : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField C]
    (hKL : K ≤ L) (hKC : K ≤ C)
    (hd : relativeDegree p (localField K ι) (localField L ι) (localField_monotone ι hKL) ∣
      (finPlace C ι).relF (inc hKC)) :
    localField K ι ⊔ residueLift p (comparisonResidueStage p (localField K ι) (localField L ι)
       (localField_monotone ι hKL)) ≤ localField C ι := by
  let u : FrobPoint := ⟨⟨p,Fact.out⟩,ι⟩
  let F := localField K ι
  let L₀ := localField L ι
  let h := localField_monotone ι hKL
  let n := relativeDegree p F L₀ h
  letI : NeZero n := ⟨(relativeDegree_pos p F L₀ h).ne'⟩
  exact unramifiedChart_le_of_residueDegree_dvd hKC u n hd

variable {K L C W : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable [NumberField C] [NumberField W]
variable (hKL : K ≤ L) (hKC : K ≤ C) (hKW : K ≤ W) (hLW : L ≤ W) (hCW : C ≤ W)
variable [(GKrel K L).Normal] [(GKrel K C).Normal] [(GKrel K W).Normal]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "F" => localField K ι
local notation "A₀" => localField L ι
local notation "B₀" => localField C ι
local notation "D₀" => localField W ι

private theorem composeTwoSquares {U V Z U' V' Z' : ModuleCat ℤ}
    (i : U ⟶ V) (r : V ⟶ Z) (a : U ⟶ U') (b : V ⟶ V') (c : Z ⟶ Z')
    (I : U' ⟶ V') (R : V' ⟶ Z')
    (hi : i ≫ b = a ≫ I) (hr : r ≫ c = b ≫ R) :
    i ≫ r ≫ c = a ≫ I ≫ R := by rw [hr,← Category.assoc,hi,Category.assoc]

set_option maxHeartbeats 70000 in
private theorem pointed_model_inflate_restrict_split_of_degree
    (hd : relativeDegree p (localField K ι) (localField L ι) (localField_monotone ι hKL) ∣
      (finPlace C ι).relF (inc hKC)) :
    letI : Algebra F A₀ := iAlg ι hKL
    letI : Algebra F B₀ := iAlg ι hKC
    letI : Algebra F D₀ := iAlg ι hKW
    letI : Algebra A₀ D₀ := iAlg ι hLW
    letI : Algebra B₀ D₀ := iAlg ι hCW
    letI : IsScalarTower F A₀ D₀ := iTower ι hKL hKW hLW
    letI : IsScalarTower F B₀ D₀ := iTower ι hKC hKW hCW
    letI : IsGalois F A₀ := pointed_isGalois ι hKL
    ∀ x : relativeH2 F A₀, towerRestriction F B₀ D₀ (towerInflation F A₀ D₀ x) = 0 := by
  letI : Algebra F A₀ := iAlg ι hKL
  letI : Algebra F B₀ := iAlg ι hKC
  letI : Algebra F D₀ := iAlg ι hKW
  letI : Algebra A₀ D₀ := iAlg ι hLW
  letI : Algebra B₀ D₀ := iAlg ι hCW
  letI : IsScalarTower F A₀ D₀ := iTower ι hKL hKW hLW
  letI : IsScalarTower F B₀ D₀ := iTower ι hKC hKW hCW
  letI : IsGalois F A₀ := pointed_isGalois ι hKL
  change ∀ x : relativeH2 F A₀, towerRestriction F B₀ D₀ (towerInflation F A₀ D₀ x) = 0
  intro x
  let hFA := localField_monotone ι hKL
  let hFB := localField_monotone ι hKC
  let hAD := localField_monotone ι hLW
  let hBD := localField_monotone ι hCW
  let gFA := pointed_isGalois ι hKL
  have hc : comparisonChart F A₀ hFA ≤ B₀ := canonical_pointed_chart_le ι hKL hKC hd
  have hz := splitMap_eq_zero hFA hFB hAD hBD gFA hc
  exact congrArg (fun f : stageCohomology hFA ⟶ stageCohomology hBD => f x) hz

set_option maxHeartbeats 130000 in
private theorem pointed_inflate_restrict_model_square :
    letI : Algebra K L := incAlg hKL
    letI : Algebra K C := incAlg hKC
    letI : Algebra K W := incAlg hKW
    letI : Algebra L W := incAlg hLW
    letI : Algebra C W := incAlg hCW
    letI := tower_inc hKL hLW
    letI := tower_inc hKC hCW
    letI : IsGalois K L := galoisRel hKL
    letI : IsGalois K W := galoisRel hKW
    letI : IsGalois C W := IsGalois.tower_top_of_isGalois K C W
    letI : (GKrel C W).Normal := (normal_GKrel_iff hCW).mpr (inferInstance : IsGalois C W)
    letI : Algebra F A₀ := iAlg ι hKL
    letI : Algebra F B₀ := iAlg ι hKC
    letI : Algebra F D₀ := iAlg ι hKW
    letI : Algebra A₀ D₀ := iAlg ι hLW
    letI : Algebra B₀ D₀ := iAlg ι hCW
    letI : IsScalarTower F A₀ D₀ := iTower ι hKL hKW hLW
    letI : IsScalarTower F B₀ D₀ := iTower ι hKC hKW hCW
    letI : IsGalois F A₀ := pointed_isGalois ι hKL
    towerInflation K L W ≫ towerRestriction K C W ≫ directPadicLocalization ι hCW =
      directPadicLocalization ι hKL ≫ towerInflation F A₀ D₀ ≫ towerRestriction F B₀ D₀ := by
  let a1 := incAlg hKL
  let a2 := incAlg hKC
  let a3 := incAlg hKW
  let a4 := incAlg hLW
  let a5 := incAlg hCW
  let := tower_inc hKL hLW
  let := tower_inc hKC hCW
  let a6 := galoisRel hKL
  let a7 := galoisRel hKC
  let a8 := galoisRel hKW
  let a9 := IsGalois.tower_top_of_isGalois K L W
  let a10 := IsGalois.tower_top_of_isGalois K C W
  let a11 : (GKrel L W).Normal := (normal_GKrel_iff hLW).mpr (inferInstance : IsGalois L W)
  let a12 : (GKrel C W).Normal := (normal_GKrel_iff hCW).mpr (inferInstance : IsGalois C W)
  let a13 := iAlg ι hKL
  let a14 := iAlg ι hKC
  let a15 := iAlg ι hKW
  let a16 := iAlg ι hLW
  let a17 := iAlg ι hCW
  let a18 := iTower ι hKL hKW hLW
  let a19 := iTower ι hKC hKW hCW
  let a20 := pointed_isGalois ι hKL
  let i := towerInflation K L W
  let r := towerRestriction K C W
  let I := towerInflation F A₀ D₀
  let R := towerRestriction F B₀ D₀
  let dL := directPadicLocalization ι hKL
  let dW := directPadicLocalization ι hKW
  let dC := directPadicLocalization ι hCW
  have hI : i ≫ dW = dL ≫ I := directPadicLocalization_inflation ι hKL hKW hLW
  have hR : r ≫ dC = dW ≫ R := directPadicLocalization_restriction ι hKC hKW hCW
  change i ≫ r ≫ dC = dL ≫ I ≫ R
  exact composeTwoSquares i r dL dW dC I R hI hR

private theorem maps_eq_zero_of {X Y Z : ModuleCat ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)
    {P : Prop} {x : X} (h : x = 0 ∨ P) (hP : P → g (f x) = 0) : g (f x) = 0 := by
  rcases h with hx|hp
  · rw [hx,map_zero,map_zero]
  · exact hP hp

set_option maxHeartbeats 130000 in
/-- A localized restriction of an inflated global scalar class
vanishes at an actual finite place if it already vanished below,
or if the prescribed residue degree contains its local chart. -/
theorem pointed_localized_inflate_restrict_zero
    (x : letI := incAlg hKL; relativeH2 K L)
    (h : (letI := incAlg hKL; letI := galoisRel hKL
      relativeLocalizationAt (pointedPlace ι L) (pointedPlace ι K)
        (completionsOver ι hKL) x = 0) ∨
      relativeDegree p (localField K ι) (localField L ι) (localField_monotone ι hKL) ∣
        (finPlace C ι).relF (inc hKC)) :
    letI : Algebra K L := incAlg hKL
    letI : Algebra K C := incAlg hKC
    letI : Algebra K W := incAlg hKW
    letI : Algebra L W := incAlg hLW
    letI : Algebra C W := incAlg hCW
    letI := tower_inc hKL hLW
    letI := tower_inc hKC hCW
    letI : IsGalois K L := galoisRel hKL
    letI : IsGalois K W := galoisRel hKW
    letI : IsGalois C W := IsGalois.tower_top_of_isGalois K C W
    relativeLocalizationAt (pointedPlace ι W) (pointedPlace ι C) (completionsOver ι hCW)
      (towerRestriction K C W (towerInflation K L W x)) = 0 := by
  let a1 := incAlg hKL
  let a2 := incAlg hKC
  let a3 := incAlg hKW
  let a4 := incAlg hLW
  let a5 := incAlg hCW
  let := tower_inc hKL hLW
  let := tower_inc hKC hCW
  let a6 := galoisRel hKL
  let a7 := galoisRel hKC
  let a8 := galoisRel hKW
  let a9 := IsGalois.tower_top_of_isGalois K C W
  let a10 : (GKrel C W).Normal := (normal_GKrel_iff hCW).mpr (inferInstance : IsGalois C W)
  let a11 := iAlg ι hKL
  let a12 := iAlg ι hKC
  let a13 := iAlg ι hKW
  let a14 := iAlg ι hLW
  let a15 := iAlg ι hCW
  let a16 := iTower ι hKL hKW hLW
  let a17 := iTower ι hKC hKW hCW
  let a18 := pointed_isGalois ι hKL
  let i := towerInflation K L W
  let r := towerRestriction K C W
  let I := towerInflation F A₀ D₀
  let R := towerRestriction F B₀ D₀
  let dL := directPadicLocalization ι hKL
  let dC := directPadicLocalization ι hCW
  let cW := completionsOver ι hCW
  change relativeLocalizationAt (pointedPlace ι W) (pointedPlace ι C) cW (r (i x)) = 0
  apply (directPadicLocalizationAt_eq_zero_iff ι hCW (r (i x))).1
  have he : dC (r (i x)) = R (I (dL x)) :=
    congrArg (fun f => f x) (pointed_inflate_restrict_model_square hKL hKC hKW hLW hCW ι)
  have hz := (directPadicLocalizationAt_eq_zero_iff ι hKL x).2
  have h' := h.imp hz (fun d => d)
  exact he.trans (maps_eq_zero_of I R h'
    (fun hd => pointed_model_inflate_restrict_split_of_degree hKL hKC hKW hLW hCW ι hd (dL x)))

#print axioms pointed_model_inflate_restrict_split_of_degree
#print axioms pointed_inflate_restrict_model_square
#print axioms pointed_localized_inflate_restrict_zero

end CasselsPointedLocalizedBrauerSplittingScratch
