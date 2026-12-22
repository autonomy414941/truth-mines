import CasselsAbsoluteH2ClosureModelScratch
import CasselsPAdicCanonicalComparisonStageScratch

open CategoryTheory IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsPAdicUnramifiedClassPullbackScratch
open CasselsPAdicInflatedUniformizerScratch CasselsPAdicRelativeInflationImagesScratch
open CasselsPAdicCanonicalComparisonStageScratch CasselsRelativeLocalCharacterScratch
open CasselsFiniteNativeGlueScratch CasselsAbsoluteH2ClosureModelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicAbsoluteUnramifiedCoverScratch

variable (p : ℕ) [Fact p.Prime]

def unramifiedModelStage (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (R : RStage p) [Finite R] : FiniteGaloisIntermediateField F (Qpbar p) where
  toIntermediateField := relativeResidueLiftStage p F R
  finiteDimensional := relativeLift_finiteDimensional p F R
  isGalois := relativeResidueLiftStage_isGalois p F R

def givenModelStage (F L : QStage p) [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L)
    (hG : letI := inclusionAlgebra hFL; IsGalois F L) :
    FiniteGaloisIntermediateField F (Qpbar p) where
  toIntermediateField := IntermediateField.extendScalars hFL
  finiteDimensional := by
    let := inclusionAlgebra hFL
    let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact FiniteDimensional.right ℚ_[p] F L
  isGalois := hG

def commonModelStage (F L : QStage p) [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (hG : letI := inclusionAlgebra hFL; IsGalois F L) :
    FiniteGaloisIntermediateField F (Qpbar p) where
  toIntermediateField := IntermediateField.extendScalars (F := F)
    (E := L ⊔ residueLift p R) (hFL.trans le_sup_left)
  finiteDimensional := by
    let W := relativeResidueLiftStage p L R
    let := inclusionAlgebra hFL
    let := liftCompositumBaseAlgebra p F L hFL R
    let := liftCompositumBaseTower p F L hFL R
    let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let : FiniteDimensional F L := FiniteDimensional.right ℚ_[p] F L
    let : FiniteDimensional L W := relativeLift_finiteDimensional p L R
    exact FiniteDimensional.trans F L W
  isGalois := liftCompositum_isGalois p F L hFL R hG

variable (F : QStage p) [FiniteDimensional ℚ_[p] F] [CharZero F]
variable (e : Qpbar p ≃ₐ[F] AlgebraicClosure F)

/-- A class from any given finite local Galois stage can be represented
on the canonical degree-matched unramified stage in genuine absolute H². -/
theorem canonicalComparison_covers_modelStage (L : QStage p)
    [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L) (hG : letI := inclusionAlgebra hFL; IsGalois F L)
    (a : relativeH2 F (givenModelStage p F L hFL hG)) :
    ∃ b : relativeH2 F (unramifiedModelStage p F (comparisonResidueStage p F L hFL)),
      modelStageInflation e (unramifiedModelStage p F (comparisonResidueStage p F L hFL)) b =
        modelStageInflation e (givenModelStage p F L hFL hG) a := by
  let R := comparisonResidueStage p F L hFL
  let E := givenModelStage p F L hFL hG
  let U := unramifiedModelStage p F R
  let W := commonModelStage p F L hFL R hG
  let : Algebra F L := (inclusionAlgebra hFL).toAlgebra
  let i := givenStageInflation p F L hFL R hG
  let j := lowerUnramifiedInflation p F L hFL R
  have hL : E.toIntermediateField ≤ W.toIntermediateField := by
    change L ≤ L ⊔ residueLift p R
    exact le_sup_left
  have hU : U.toIntermediateField ≤ W.toIntermediateField := by
    change F ⊔ residueLift p R ≤ L ⊔ residueLift p R
    exact sup_le_sup hFL le_rfl
  have hz : i a ∈ j.range := by
    change i a ∈ (lowerUnramifiedInflation p F L hFL R).range
    rw [canonical_comparison_images_eq p F L hFL hG]
    exact ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := hz
  have hEq : modelStageTransition hU b = modelStageTransition hL a := hb
  refine ⟨b,?_⟩
  change modelStageInflation e U b = modelStageInflation e E a
  calc
    _ = modelStageInflation e W (modelStageTransition hU b) :=
      (modelStageInflation_natural e hU b).symm
    _ = modelStageInflation e W (modelStageTransition hL a) := congrArg _ hEq
    _ = _ := modelStageInflation_natural e hL a

/-- The unramified charts cover the genuine continuous absolute Brauer
cohomology group, rather than a separately defined colimit. -/
theorem absoluteH2_unramified_cover (x : continuousCohomology 2 (AbsoluteUnitTop F)) :
    ∃ (n : ℕ) (_ : NeZero n) (a : relativeH2 F (unramifiedModelStage p F (residueStageFor p F n))),
      modelStageInflation e (unramifiedModelStage p F (residueStageFor p F n)) a = x := by
  obtain ⟨E,a,ha⟩ := modelStageInflation_cover e x
  let L : QStage p := E.toIntermediateField.restrictScalars ℚ_[p]
  have hFL : F ≤ L := by
    intro y hy
    exact E.toIntermediateField.algebraMap_mem ⟨y,hy⟩
  let := inclusionAlgebra hFL
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F L := E.finiteDimensional
  let : FiniteDimensional ℚ_[p] L := FiniteDimensional.trans ℚ_[p] F L
  let hG : IsGalois F L := E.isGalois
  have hE : givenModelStage p F L hFL hG = E :=
    FiniteGaloisIntermediateField.val_injective rfl
  have ha' : ∃ a' : relativeH2 F (givenModelStage p F L hFL hG),
      modelStageInflation e (givenModelStage p F L hFL hG) a' = x := by
    rw [hE]
    exact ⟨a,ha⟩
  obtain ⟨a',haEq⟩ := ha'
  obtain ⟨b,hb⟩ := canonicalComparison_covers_modelStage p F e L hFL hG a'
  exact ⟨relativeDegree p F L hFL,⟨(relativeDegree_pos p F L hFL).ne'⟩,b,hb.trans haEq⟩

#print axioms canonicalComparison_covers_modelStage
#print axioms absoluteH2_unramified_cover

end CasselsPAdicAbsoluteUnramifiedCoverScratch
