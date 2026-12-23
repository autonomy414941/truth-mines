import CasselsBrauerChartSplittingScratch

set_option autoImplicit false
noncomputable section

namespace CasselsActualTowerInflationCompositionScratch

open CategoryTheory groupCohomology
open CasselsRelativeLocalCharacterScratch CasselsH2ActualGaloisTowerScratch
open CasselsBrauerChartSplittingScratch

variable (B E M W : Type) [Field B] [Field E] [Field M] [Field W]
variable [Algebra B E] [Algebra B M] [Algebra B W] [Algebra E M] [Algebra E W] [Algebra M W]
variable [IsScalarTower B E M] [IsScalarTower B E W] [IsScalarTower B M W] [IsScalarTower E M W]
variable [Normal B E] [Normal B M]

private theorem top_restriction_comp :
    (AlgEquiv.restrictNormalHom E : Gal(M/B) →* Gal(E/B)).comp
      (AlgEquiv.restrictNormalHom M : Gal(W/B) →* Gal(M/B)) =
      (AlgEquiv.restrictNormalHom E : Gal(W/B) →* Gal(E/B)) := by
  ext s a
  apply (algebraMap E W).injective
  change algebraMap E W (((s.restrictNormal M).restrictNormal E) a) =
    algebraMap E W ((s.restrictNormal E) a)
  calc
    _ = algebraMap M W (algebraMap E M (((s.restrictNormal M).restrictNormal E) a)) :=
      IsScalarTower.algebraMap_apply E M W _
    _ = algebraMap M W ((s.restrictNormal M) (algebraMap E M a)) :=
      congrArg (algebraMap M W) ((s.restrictNormal M).restrictNormal_commutes E a)
    _ = s (algebraMap M W (algebraMap E M a)) :=
      s.restrictNormal_commutes M _
    _ = s (algebraMap E W a) := congrArg s (IsScalarTower.algebraMap_apply E M W a).symm
    _ = _ := (s.restrictNormal_commutes E a).symm

/-- Genuine relative field-unit inflation is transitive across
actual included fields. -/
theorem towerInflation_comp :
    towerInflation B E M ≫ towerInflation B M W = towerInflation B E W := by
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr (top_restriction_comp B E M W)
  apply LinearMap.ext
  intro x
  apply congrArg Additive.ofMul
  apply Units.ext
  exact (IsScalarTower.algebraMap_apply E M W (show Additive Eˣ from x).toMul.val).symm

theorem towerInflation_comp_value (x : relativeH2 B E) :
    towerInflation B M W (towerInflation B E M x) = towerInflation B E W x :=
  congrArg (fun f : relativeH2 B E ⟶ relativeH2 B W => f x) (towerInflation_comp B E M W)

section FixedChart

variable (U C : Type) [Field U] [Field C]
variable [Algebra B U] [Algebra U W] [Algebra B C] [Algebra U C] [Algebra C W]
variable [IsScalarTower B U W] [IsScalarTower B C W] [IsScalarTower U C W] [Normal B U]

include B in
/-- Restriction to a group which fixes the smaller coefficient field
kills its inflation, directly by trivial restriction of the group.
No finite degree or normality assumption on the top field is needed. -/
theorem towerRestriction_inflation_fixed_zero (y : relativeH2 B U) :
    towerRestriction B C W (towerInflation B U W y) = 0 := by
  let f : Gal(W/C) →* Gal(U/B) := 1
  have h (s : Gal(W/C)) (a : U) : algebraMap U W (f s a) = s (algebraMap U W a) := by
    change algebraMap U W a = s (algebraMap U W a)
    rw [IsScalarTower.algebraMap_apply U C W,AlgEquiv.commutes]
  have he : towerInflation B U W ≫ towerRestriction B C W = 0 :=
    (inflation_restriction_square B C W U f h).trans (groupCohomology.map_eq_zero f _ 2 rfl)
  exact congrArg (fun m : relativeH2 B U ⟶ relativeH2 C W => m y) he

end FixedChart

section Splitting
variable (U C : Type) [Field U] [Field C]
variable [Algebra B U] [Algebra U M] [Algebra U W] [Algebra B C] [Algebra U C] [Algebra C W]
variable [IsScalarTower B U M] [IsScalarTower B U W] [IsScalarTower U M W]
variable [IsScalarTower B C W] [IsScalarTower U C W]
variable [Normal B U]

/-- If a class has a representative on a chart inside the new base,
equality already on an intermediate compositum is sufficient. -/
theorem restriction_zero_of_middle_chart (x : relativeH2 B E) (y : relativeH2 B U)
    (h : towerInflation B E M x = towerInflation B U M y) :
    towerRestriction B C W (towerInflation B E W x) = 0 := by
  have he : towerInflation B E W x = towerInflation B U W y := calc
    _ = towerInflation B M W (towerInflation B E M x) :=
      (towerInflation_comp_value B E M W x).symm
    _ = towerInflation B M W (towerInflation B U M y) := congrArg (towerInflation B M W) h
    _ = _ := towerInflation_comp_value B U M W y
  exact (congrArg (towerRestriction B C W) he).trans
    (towerRestriction_inflation_fixed_zero B W U C y)

end Splitting

#print axioms towerInflation_comp
#print axioms towerRestriction_inflation_fixed_zero
#print axioms restriction_zero_of_middle_chart

end CasselsActualTowerInflationCompositionScratch
