import CasselsCyclicLocalScalarHomScratch
import CasselsPointedUnramifiedCyclicValueScratch
import CasselsScalarBocksteinNaturalityScratch
import CasselsFiniteModelInvariantNaturalityScratch
import CasselsDirectPadicBrauerTowersScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicLocalCommonStageScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open CasselsFiniteTateCharacterScratch CasselsFiniteModelInvariantNaturalityScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsDirectPadicBrauerLocalizationScratch
open CasselsPointedUnramifiedCyclicValueScratch CasselsRelativeBrauerSemilinearScratch
open CasselsDirectPadicBrauerTowersScratch CasselsPadicRelativeModelInvariantScratch
open CasselsCyclicLocalScalarHomScratch CasselsScalarBocksteinNaturalityScratch
open CasselsPointedCyclicBrauerKernelScratch
open CasselsScalarBocksteinBilinearityScratch CasselsCanonicalBrauerKernelScratch
open CasselsPackedPadicChartSplittingScratch CasselsUnramifiedResidueLiftsScratch

variable {K W : IntermediateField ℚ ℂ} [NumberField K] [NumberField W]
variable [nKW : (GKrel K W).Normal] (hKW : K ≤ W)
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "F" => localField K ι
local notation "T" => localField W ι
local notation "v" => Place.fin (finPlace K ι)
local notation "B" => Place.Completion v

def cutoutOnStage (χ : GalChar K) (hχ : χ.H ≤ W) :
    letI := incAlg hKW
    Gal(W/K) →* qbarˣ := (χ.onRel hKW hχ).toHomUnits

def cutoutOnModelStage (χ : GalChar K) (hχ : χ.H ≤ W) :
    letI := iAlg ι hKW
    Gal(T/F) →* qbarˣ :=
  let aKW := incAlg hKW
  let aFT := iAlg ι hKW
  (cutoutOnStage hKW χ hχ).comp (modelDecomposition ι hKW)

private theorem cutoutOnStage_restrict (χ : GalChar K) (hχ : χ.H ≤ W) (g : GK K) :
    cutoutOnStage hKW χ hχ (restrictRel hKW g) = χ.toUnits g :=
  Units.ext (Char.onRel_restrictRel χ hKW hχ g)

private theorem restrictRel_tower (χ : GalChar K) (hχ : χ.H ≤ W) (g : GK K) :
    letI := incAlg hKW
    letI := incAlg hχ
    letI := tower_inc χ.le_H hχ
    AlgEquiv.restrictNormalHom χ.H (restrictRel hKW g) = restrictRel χ.le_H g := by
  let aKW := incAlg hKW
  let aCW := incAlg hχ
  let tKCW := tower_inc χ.le_H hχ
  let f := (restrictRel hKW g).restrictNormal χ.H
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have ha := (restrictRel hKW g).restrictNormal_commutes χ.H x
  have hb := congrArg (fun t : W => (t : ℂ)) ha
  change ((f x : χ.H) : ℂ) = ((restrictRel χ.le_H g x : χ.H) : ℂ)
  change ((f x : χ.H) : ℂ) = ((restrictRel hKW g (inc hχ x) : W) : ℂ) at hb
  rw [hb,coe_restrictRel,coe_restrictRel]
  rfl

private theorem cutoutOnStage_eq_comp (χ : GalChar K) (hχ : χ.H ≤ W) :
    letI := incAlg hKW
    letI := incAlg hχ
    letI := tower_inc χ.le_H hχ
    cutoutOnStage hKW χ hχ = (characterOnCutout χ).comp (AlgEquiv.restrictNormalHom χ.H) := by
  let aKW := incAlg hKW
  let aCW := incAlg hχ
  let tKCW := tower_inc χ.le_H hχ
  apply MonoidHom.ext
  intro s
  obtain ⟨g,rfl⟩ := restrictRel_surjective hKW s
  change cutoutOnStage hKW χ hχ (restrictRel hKW g) =
    characterOnCutout χ (AlgEquiv.restrictNormalHom χ.H (restrictRel hKW g))
  rw [restrictRel_tower hKW χ hχ,characterOnCutout_apply]
  exact cutoutOnStage_restrict hKW χ hχ g

private theorem cutoutOnModelStage_eq_comp (χ : GalChar K) (hχ : χ.H ≤ W) :
    letI := iAlg ι χ.le_H
    letI := iAlg ι hχ
    letI := iAlg ι hKW
    letI := iTower ι χ.le_H hKW hχ
    letI := pointed_isGalois ι χ.le_H
    cutoutOnModelStage hKW ι χ hχ =
      (modelCutoutCharacter χ ι).comp (AlgEquiv.restrictNormalHom (localField χ.H ι)) := by
  let aKW := incAlg hKW
  let aCW := incAlg hχ
  let tKCW := tower_inc χ.le_H hχ
  let aFE := iAlg ι χ.le_H
  let aET := iAlg ι hχ
  let aFT := iAlg ι hKW
  let tFET := iTower ι χ.le_H hKW hχ
  let gFE := pointed_isGalois ι χ.le_H
  let gKW := galoisRel hKW
  let gCW := IsGalois.tower_top_of_isGalois K χ.H W
  let nCW := (normal_GKrel_iff hχ).mpr gCW
  let E := localField χ.H ι
  let dW := modelDecomposition ι hKW
  let dE := modelDecomposition ι χ.le_H
  let rG : Gal(W/K) →* Gal(χ.H/K) := AlgEquiv.restrictNormalHom χ.H
  let rL : Gal(T/F) →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  have ht : rG.comp dW = dE.comp rL :=
    modelDecomposition_normalRestriction ι χ.le_H hKW hχ
  apply MonoidHom.ext
  intro s
  have hs := congrArg (fun t => t (dW s)) (cutoutOnStage_eq_comp hKW χ hχ)
  have hr := congrArg (fun t => t s) ht
  exact hs.trans (congrArg (characterOnCutout χ) hr)

set_option maxHeartbeats 130000 in
/-- Evaluate the same genuine finite local scalar class in the
pointed completion of any common global representative stage. -/
theorem scalarValue_common_stage (χ : GalChar K) (hχ : χ.H ≤ W) (a : Bˣ) :
    letI := iAlg ι hKW
    letI : CharZero F := Local.charZero p F
    letI : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
    letI : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
    letI : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := FiniteDimensional.right ℚ_[p] F T
    letI := pointed_isGalois ι hKW
    pointedCyclicScalarValue χ ι a =
      finiteModelInvariant p F T (localField_monotone ι hKW) (pointed_isGalois ι hKW)
        (scalarCyclicClass F T (cutoutOnModelStage hKW ι χ hχ)
          (Units.map (completionEquiv K ι).toRingEquiv.toRingHom.toMonoidHom a)) := by
  let E := localField χ.H ι
  let aFT := iAlg ι hKW
  let aFE := iAlg ι χ.le_H
  let aET := iAlg ι hχ
  let tFET := iTower ι χ.le_H hKW hχ
  let gFE := pointed_isGalois ι χ.le_H
  let gFT := pointed_isGalois ι hKW
  let cF : CharZero F := Local.charZero p F
  let fp : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let fF : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let tFE : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fFE := FiniteDimensional.right ℚ_[p] F E
  let fFT := FiniteDimensional.right ℚ_[p] F T
  let hFE := localField_monotone ι χ.le_H
  let hET := localField_monotone ι hχ
  let hFT := localField_monotone ι hKW
  let u : Fˣ := Units.map (completionEquiv K ι).toRingEquiv.toRingHom.toMonoidHom a
  let η := modelCutoutCharacter χ ι
  let y := scalarCyclicClass F E η u
  let I := stageInflate hFE hET hFT gFE
  let vE := finiteModelInvariant p F E hFE gFE
  let vT := finiteModelInvariant p F T hFT gFT
  have hη := cutoutOnModelStage_eq_comp hKW ι χ hχ
  have he : I y = scalarCyclicClass F T (η.comp (AlgEquiv.restrictNormalHom E)) u :=
    scalarCyclicClass_towerInflation F E T η u
  have he' : I y = scalarCyclicClass F T (cutoutOnModelStage hKW ι χ hχ) u :=
    he.trans (congrArg (fun ψ => scalarCyclicClass F T ψ u) hη.symm)
  calc
    _ = vE y := pointedCyclicScalarValue_on_model χ ι a
    _ = vT (I y) := (finiteModelInvariant_stageInflate F E T hFE hFT hET gFE gFT y).symm
    _ = _ := congrArg vT he'

#print axioms cutoutOnModelStage_eq_comp
#print axioms scalarValue_common_stage

end CasselsCyclicLocalCommonStageScratch
