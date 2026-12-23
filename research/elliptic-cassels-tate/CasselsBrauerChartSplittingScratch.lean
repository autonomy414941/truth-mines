import CasselsAbsoluteH2ClosureModelScratch
import CasselsNativeCyclicBaseChangeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBrauerChartSplittingScratch

open CategoryTheory groupCohomology
open CasselsAbsoluteH2ClosureModelScratch CasselsH2ActualGaloisTowerScratch
open CasselsRelativeLocalCharacterScratch CasselsNativeCyclicBaseChangeScratch

section Tower

variable (B C L W : Type) [Field B] [Field C] [Field L] [Field W]
variable [Algebra B C] [Algebra B L] [Algebra C L] [Algebra B W] [Algebra C W] [Algebra L W]
variable [IsScalarTower B C W] [IsScalarTower B L W] [IsScalarTower C L W]

/-- Restricting the genuine field-unit H² down two base levels agrees
with restriction to the final level. -/
theorem towerRestriction_comp_middle :
    towerRestriction B C W ≫ towerRestriction C L W = towerRestriction B L W := by
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext s a
    rfl
  · apply LinearMap.ext
    intro x
    rfl

variable [Normal B C] [Normal B W] [IsGalois C W]
variable [FiniteDimensional C W] [FiniteDimensional B W]

/-- A class inflated from the bottom finite field therefore restricts
to zero after any further base extension containing that field. -/
theorem towerRestriction_inflation_zero_of_middle (x : relativeH2 B C) :
    towerRestriction B L W (towerInflation B C W x) = 0 := by
  have hz : towerRestriction B C W (towerInflation B C W x) = 0 :=
    (actual_tower_H2_inflation_restriction B C W).2 _ |>.2 ⟨x,rfl⟩
  have he := congrArg (fun f : relativeH2 B W ⟶ relativeH2 L W => f (towerInflation B C W x))
    (towerRestriction_comp_middle B C L W)
  change towerRestriction C L W (towerRestriction B C W (towerInflation B C W x)) = _ at he
  rw [hz,map_zero] at he
  exact he.symm

end Tower

variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
variable (e : Ω ≃ₐ[K] AlgebraicClosure K)
variable {D E L W : FiniteGaloisIntermediateField K Ω}

/-- If two actual finite cocycles give the same absolute class and
the field for one of them lies in the new base, then the restriction
of the other to a common upper field is already zero at that finite
stage. This is the field-theoretic step for unramified chart splitting. -/
theorem relative_restriction_zero_of_absolute_chart
    (hE : E.toIntermediateField ≤ W.toIntermediateField)
    (hD : D.toIntermediateField ≤ L.toIntermediateField)
    (hL : L.toIntermediateField ≤ W.toIntermediateField)
    (x : relativeH2 K E) (y : relativeH2 K D)
    (heq : modelStageInflation e E x = modelStageInflation e D y) :
    letI := (IntermediateField.inclusion hL).toAlgebra
    letI : IsScalarTower K L W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    towerRestriction K L W (modelStageTransition hE x) = 0 := by
  let hDW := hD.trans hL
  have hn : modelStageTransition hE x = modelStageTransition hDW y :=
    (modelStageInflation_injective e W)
      ((modelStageInflation_natural e hE x).trans (heq.trans (modelStageInflation_natural e hDW y).symm))
  letI := (IntermediateField.inclusion hD).toAlgebra
  letI := (IntermediateField.inclusion hDW).toAlgebra
  letI := (IntermediateField.inclusion hL).toAlgebra
  letI : IsScalarTower K D W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K L W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower D L W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsGalois D W := IsGalois.tower_top_of_isGalois K D W
  letI : FiniteDimensional D W := FiniteDimensional.right K D W
  have hz := towerRestriction_inflation_zero_of_middle K D L W y
  exact (congrArg (fun z => towerRestriction K L W z) hn).trans hz

#print axioms relative_restriction_zero_of_absolute_chart

end CasselsBrauerChartSplittingScratch
