import CasselsPAdicInflatedUniformizerScratch
import CasselsPadicRelativeH2SizeScratch
import CasselsTwoInflationImagesScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsUnramifiedCyclicStagesScratch
open CasselsUnramifiedStageDegreesScratch CasselsRelativeLocalCharacterScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsPAdicInflatedUniformizerScratch
open CasselsH2ActualGaloisTowerScratch CasselsPadicRelativeH2SizeScratch
open CasselsPadicCyclicH2SizeScratch
open CasselsTwoInflationImagesScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicRelativeInflationImagesScratch

variable (p : ℕ) [Fact p.Prime]

abbrev lowerUnramifiedInflation (F L : QStage p) (hFL : F ≤ L) (R : RStage p) [Finite R] :
    letI := liftCompositumBaseAlgebra p F L hFL R
    relativeH2 F (relativeResidueLiftStage p F R) →+
      relativeH2 F (relativeResidueLiftStage p L R) := by
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumStageAlgebra p F L hFL R
  let := liftCompositumStageTower p F L hFL R
  let := relativeResidueLiftStage_isGalois p F R
  exact (towerInflation F (relativeResidueLiftStage p F R)
    (relativeResidueLiftStage p L R)).hom.toAddMonoidHom

abbrev givenStageInflation (F L : QStage p) (hFL : F ≤ L) (R : RStage p)
    (hG : letI := inclusionAlgebra hFL; IsGalois F L) :
    letI := inclusionAlgebra hFL
    letI := liftCompositumBaseAlgebra p F L hFL R
    relativeH2 F L →+ relativeH2 F (relativeResidueLiftStage p L R) := by
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumBaseTower p F L hFL R
  let := hG
  exact (towerInflation F L (relativeResidueLiftStage p L R)).hom.toAddMonoidHom

abbrev givenStageRestriction (F L : QStage p) (hFL : F ≤ L) (R : RStage p) :
    letI := liftCompositumBaseAlgebra p F L hFL R
    relativeH2 F (relativeResidueLiftStage p L R) →+
      relativeH2 L (relativeResidueLiftStage p L R) := by
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumBaseTower p F L hFL R
  exact (towerRestriction F L (relativeResidueLiftStage p L R)).hom.toAddMonoidHom

theorem givenStage_injective_exact (F L : QStage p) [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (hG : letI := inclusionAlgebra hFL; IsGalois F L) :
    Function.Injective (givenStageInflation p F L hFL R hG) ∧
      Function.Exact (givenStageInflation p F L hFL R hG) (givenStageRestriction p F L hFL R) := by
  let W := relativeResidueLiftStage p L R
  let := inclusionAlgebra hFL
  let := liftCompositumBaseAlgebra p F L hFL R
  let := liftCompositumBaseTower p F L hFL R
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ_[p] F L
  let : FiniteDimensional L W := relativeLift_finiteDimensional p L R
  let : FiniteDimensional F W := FiniteDimensional.trans F L W
  let : IsGalois F L := hG
  let : IsGalois L W := relativeResidueLiftStage_isGalois p L R
  let : IsGalois F W := liftCompositum_isGalois p F L hFL R hG
  exact actual_tower_H2_inflation_restriction F L W

theorem finiteDimensional_lift_ambient (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (R : RStage p) [Finite R] :
    FiniteDimensional ℚ_[p] ↥(F ⊔ residueLift p R) := by
  let : FiniteDimensional (res ℚ_[p]) R := Module.Finite.of_finite
  let : FiniteDimensional ℚ_[p] (residueLift p R) := residueLift_finite p R
  exact IntermediateField.finiteDimensional_sup _ _

theorem lowerUnramified_injective (F L : QStage p) [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (hG : letI := inclusionAlgebra hFL; IsGalois F L) :
    Function.Injective (lowerUnramifiedInflation p F L hFL R) := by
  let U : QStage p := F ⊔ residueLift p R
  let W : QStage p := L ⊔ residueLift p R
  let hFU : F ≤ U := le_sup_left
  let hFW : F ≤ W := hFL.trans le_sup_left
  let hUW : U ≤ W := sup_le_sup hFL le_rfl
  let := inclusionAlgebra hFL
  let := inclusionAlgebra hFU
  let := inclusionAlgebra hFW
  let := inclusionAlgebra hUW
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℚ_[p] F W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℚ_[p] U W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower F U W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional ℚ_[p] F := FiniteDimensional.left ℚ_[p] F L
  let : FiniteDimensional ℚ_[p] W := finiteDimensional_lift_ambient p L R
  let : FiniteDimensional F W := FiniteDimensional.right ℚ_[p] F W
  let : FiniteDimensional U W := FiniteDimensional.right ℚ_[p] U W
  let : IsGalois F U := relativeResidueLiftStage_isGalois p F R
  let : IsGalois F W := liftCompositum_isGalois p F L hFL R hG
  let : IsGalois U W := IsGalois.tower_top_of_isGalois F U W
  have h := (actual_tower_H2_inflation_restriction F U W).1
  exact h

theorem givenStage_cohomology_size (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L)
    (hG : letI := inclusionAlgebra hFL; IsGalois F L) :
    letI := inclusionAlgebra hFL
    Finite (relativeH2 F L) ∧ Nat.card (relativeH2 F L) ≤ Module.finrank F L := by
  let := inclusionAlgebra hFL
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ_[p] F L
  let : IsGalois F L := hG
  exact padic_relative_H2_size_le_degree p F L

theorem relativeLift_cohomology_size (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (R : RStage p) [Finite R] :
    Finite (relativeH2 F (relativeResidueLiftStage p F R)) ∧
      Nat.card (relativeH2 F (relativeResidueLiftStage p F R)) =
        Module.finrank F (relativeResidueLiftStage p F R) := by
  let U := relativeResidueLiftStage p F R
  let : NormedAlgebra F U := inferInstanceAs (NormedAlgebra F (relativeResidueLiftStage p F R))
  let : NormedAlgebra ℚ_[p] U := inferInstanceAs (NormedAlgebra ℚ_[p] ↥(F ⊔ residueLift p R))
  let : IsScalarTower ℚ_[p] F U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F U := relativeLift_finiteDimensional p F R
  let : IsGalois F U := relativeResidueLiftStage_isGalois p F R
  let : IsCyclic Gal(U/F) := relativeLift_isCyclic p F R
  exact cyclic_padic_H2_size p F U

theorem arithmeticLiftBaseClass_surjective (F : QStage p)
    [FiniteDimensional ℚ_[p] F] [Finite (res F)] (R : RStage p) [Finite R]
    (gF : F.fixingSubgroup) (hgF : IsGeoFrob gF.val (localResCard F)) :
    Function.Surjective (arithmeticLiftBaseClass p F R gF hgF) := by
  let U := relativeResidueLiftStage p F R
  let : FiniteDimensional F U := relativeLift_finiteDimensional p F R
  let : IsGalois F U := relativeResidueLiftStage_isGalois p F R
  let : IsCyclic Gal(U/F) := relativeLift_isCyclic p F R
  intro x
  obtain ⟨a,ha⟩ := relativeClassMul_surjective F U (arithmeticLiftGenerator p F R gF)
    (arithmeticLiftGenerator_gen p F R gF hgF) (Multiplicative.ofAdd x)
  exact ⟨a,congrArg Multiplicative.toAdd ha⟩

/-- The two actual relative Brauer groups (given Galois extension and
degree-matched unramified extension) have the same inflated image in
the ordinary H² of their true compositum. -/
theorem stage_inflation_images_eq (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    [Finite (res F)] [Finite (res L)] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (n : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hn : letI := inclusionAlgebra hFL; n = Module.finrank F L)
    (hG : letI := inclusionAlgebra hFL; IsGalois F L)
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L))
    (π : integers F) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ) :
    (lowerUnramifiedInflation p F L hFL R).range = (givenStageInflation p F L hFL R hG).range := by

  let := inclusionAlgebra hFL
  let i := givenStageInflation p F L hFL R hG
  let j := lowerUnramifiedInflation p F L hFL R
  let r := givenStageRestriction p F L hFL R
  have hi := givenStage_injective_exact p F L hFL R hG
  have hj := lowerUnramified_injective p F L hFL R hG
  have hiSize := givenStage_cohomology_size p F L hFL hG
  have hjSize := relativeLift_cohomology_size p F R
  let : Finite (relativeH2 F L) := hiSize.1
  let : Finite (relativeH2 F (relativeResidueLiftStage p F R)) := hjSize.1
  have hRankU := lift_degree_from_residue_rank p F R n hr
  have hCard : Nat.card (relativeH2 F L) ≤ Nat.card (relativeH2 F (relativeResidueLiftStage p F R)) :=
    hiSize.2.trans_eq (hn.symm.trans (hRankU.symm.trans hjSize.2.symm))
  have hz (x : relativeH2 F (relativeResidueLiftStage p F R)) : r (j x) = 0 := by
    obtain ⟨a,rfl⟩ := arithmeticLiftBaseClass_surjective p F R gF hgF x
    exact liftCompositum_baseClass_vanishes p F L hFL R n hr hn gF gL hgF hgL π τ hπ hτ a
  exact two_inflation_images_eq_of_zero i j r hi.1 hj hi.2 hCard hz

#print axioms stage_inflation_images_eq

end CasselsPAdicRelativeInflationImagesScratch
