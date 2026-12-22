import CasselsPAdicUnramifiedClassPullbackScratch
import CasselsH2ActualGaloisTowerScratch
import Mathlib.FieldTheory.Galois.GaloisClosure

open CategoryTheory Rep groupCohomology IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsUnramifiedFrobeniusRestrictionScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsH2ActualGaloisTowerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicInflatedUniformizerScratch

variable (p : ℕ) [Fact p.Prime]

abbrev liftCompositumBaseAlgebra (F L : QStage p) (hFL : F ≤ L) (R : RStage p) :
    NormedAlgebra F (relativeResidueLiftStage p L R) :=
  inclusionAlgebra (show F ≤ L ⊔ residueLift p R from hFL.trans le_sup_left)

abbrev liftCompositumStageAlgebra (F L : QStage p) (hFL : F ≤ L) (R : RStage p) :
    Algebra (relativeResidueLiftStage p F R) (relativeResidueLiftStage p L R) :=
  (liftCoefficientInclusion p F L hFL R).toAlgebra

abbrev liftCompositumBaseTower (F L : QStage p) (hFL : F ≤ L) (R : RStage p) :
    letI := inclusionAlgebra hFL
    letI := liftCompositumBaseAlgebra p F L hFL R
    IsScalarTower F L (relativeResidueLiftStage p L R) := by
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

abbrev liftCompositumStageTower (F L : QStage p) (hFL : F ≤ L) (R : RStage p) :
    letI := liftCompositumBaseAlgebra p F L hFL R
    letI := liftCompositumStageAlgebra p F L hFL R
    IsScalarTower F (relativeResidueLiftStage p F R) (relativeResidueLiftStage p L R) := by
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumStageAlgebra p F L hFL R
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The true compositum of the given finite normal extension and its
unramified comparison stage is finite Galois over the original base. -/
theorem liftCompositum_isGalois (F L : QStage p) (hFL : F ≤ L) (R : RStage p) [Finite R] :
    letI := inclusionAlgebra hFL
    letI := liftCompositumBaseAlgebra p F L hFL R
    IsGalois F L → IsGalois F (relativeResidueLiftStage p L R) := by
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  intro hG
  let C := IntermediateField.extendScalars hFL
  let U := relativeResidueLiftStage p F R
  let M := IntermediateField.extendScalars (F := F)
    (E := L ⊔ residueLift p R) (hFL.trans le_sup_left)
  let : IsGalois F C := hG
  let : IsGalois F U := relativeResidueLiftStage_isGalois p F R
  have hEq : M = C ⊔ U := by
    change M = IntermediateField.extendScalars hFL ⊔
      IntermediateField.extendScalars (F := F) (E := F ⊔ residueLift p R) le_sup_left
    rw [IntermediateField.extendScalars_sup]
    apply IntermediateField.restrictScalars_injective ℚ_[p]
    simp only [IntermediateField.extendScalars_restrictScalars,M,← sup_assoc,sup_eq_left.2 hFL]
  have hM : IsGalois F M := hEq.symm ▸ inferInstanceAs (IsGalois F ↥(C ⊔ U : IntermediateField F (Qpbar p)))
  exact hM

/-- Ordinary H² inflation of the lower unramified stage, followed by
ordinary restriction, is the map computed using actual Frobenius. -/
theorem liftCompositum_inflation_restriction (F L : QStage p) (hFL : F ≤ L)
    (R : RStage p) [Finite R] :
    letI := inclusionAlgebra hFL
    letI := liftCompositumBaseAlgebra p F L hFL R
    letI := liftCompositumStageAlgebra p F L hFL R
    letI := liftCompositumBaseTower p F L hFL R
    letI := liftCompositumStageTower p F L hFL R
    letI := relativeResidueLiftStage_isGalois p F R
    towerInflation F (relativeResidueLiftStage p F R) (relativeResidueLiftStage p L R) ≫
      towerRestriction F L (relativeResidueLiftStage p L R) =
        liftRelativeH2Restriction p F L hFL R := by
  let U := relativeResidueLiftStage p F R
  let W := relativeResidueLiftStage p L R
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumStageAlgebra p F L hFL R
  let := liftCompositumBaseTower p F L hFL R
  let := liftCompositumStageTower p F L hFL R
  let := relativeResidueLiftStage_isGalois p F R
  exact inflation_restriction_square F L W U (restrictRelativeLiftBaseChange p F L hFL R)
    (restrictRelativeLiftBaseChange_commutes p F L hFL R)

/-- In the actual compositum the inflated generator of the degree-[L:F]
unramified stage restricts to zero on the upper field. -/
theorem liftCompositum_uniformizer_vanishes (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    [Finite (res F)] [Finite (res L)] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (n : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hn : letI := inclusionAlgebra hFL; n = Module.finrank F L)
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L))
    (π : integers F) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ) :
    letI := inclusionAlgebra hFL
    letI := liftCompositumBaseAlgebra p F L hFL R
    letI := liftCompositumStageAlgebra p F L hFL R
    letI := liftCompositumBaseTower p F L hFL R
    letI := liftCompositumStageTower p F L hFL R
    letI := relativeResidueLiftStage_isGalois p F R
    towerRestriction F L (relativeResidueLiftStage p L R)
      (towerInflation F (relativeResidueLiftStage p F R) (relativeResidueLiftStage p L R)
        (arithmeticLiftBaseClass p F R gF hgF
          (Units.mk0 (π : F) (fun h => hπ.ne_zero (Subtype.ext h))))) = 0 := by
  let U := relativeResidueLiftStage p F R
  let W := relativeResidueLiftStage p L R
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumStageAlgebra p F L hFL R
  let := liftCompositumBaseTower p F L hFL R
  let := liftCompositumStageTower p F L hFL R
  let := relativeResidueLiftStage_isGalois p F R
  let c := arithmeticLiftBaseClass p F R gF hgF
    (Units.mk0 (π : F) (fun h => hπ.ne_zero (Subtype.ext h)))
  change (towerInflation F U W ≫ towerRestriction F L W) c = 0
  rw [liftCompositum_inflation_restriction p F L hFL R]
  exact unramified_degree_base_uniformizer_restrict_zero p F L hFL R n hr hn gF gL hgF hgL π τ hπ hτ

/-- The entire inflated image of the degree-[L:F] unramified stage
restricts to zero on the upper field. -/
theorem liftCompositum_baseClass_vanishes (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    [Finite (res F)] [Finite (res L)] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (n : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hn : letI := inclusionAlgebra hFL; n = Module.finrank F L)
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L))
    (π : integers F) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ) (a : Fˣ) :
    letI := inclusionAlgebra hFL
    letI := liftCompositumBaseAlgebra p F L hFL R
    letI := liftCompositumStageAlgebra p F L hFL R
    letI := liftCompositumBaseTower p F L hFL R
    letI := liftCompositumStageTower p F L hFL R
    letI := relativeResidueLiftStage_isGalois p F R
    towerRestriction F L (relativeResidueLiftStage p L R)
      (towerInflation F (relativeResidueLiftStage p F R) (relativeResidueLiftStage p L R)
        (arithmeticLiftBaseClass p F R gF hgF a)) = 0 := by
  let U := relativeResidueLiftStage p F R
  let W := relativeResidueLiftStage p L R
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumStageAlgebra p F L hFL R
  let := liftCompositumBaseTower p F L hFL R
  let := liftCompositumStageTower p F L hFL R
  let := relativeResidueLiftStage_isGalois p F R
  let c := arithmeticLiftBaseClass p F R gF hgF a
  change (towerInflation F U W ≫ towerRestriction F L W) c = 0
  rw [liftCompositum_inflation_restriction p F L hFL R]
  exact unramified_degree_base_class_restrict_zero p F L hFL R n hr hn gF gL hgF hgL π τ hπ hτ a

#print axioms liftCompositum_isGalois
#print axioms liftCompositum_inflation_restriction
#print axioms liftCompositum_uniformizer_vanishes
#print axioms liftCompositum_baseClass_vanishes

end CasselsPAdicInflatedUniformizerScratch
