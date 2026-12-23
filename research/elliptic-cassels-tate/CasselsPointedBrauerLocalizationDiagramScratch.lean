import CasselsDirectPadicBrauerTowersScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedBrauerLocalizationDiagramScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsDirectPadicBrauerTowersScratch CasselsDirectPadicBrauerLocalizationScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsH2ActualGaloisTowerScratch
open CasselsRelativeLocalCharacterScratch
open CategoryTheory

/-- A localization arrow, retaining its exact source and coefficient
field model as genuine module objects. -/
structure LocalizationArrow where
  source : ModuleCat ℤ
  target : ModuleCat ℤ
  localize : source ⟶ target

structure LocalizationSquare (A B : LocalizationArrow) where
  globalMap : A.source ⟶ B.source
  localMap : A.target ⟶ B.target
  commutes : globalMap ≫ B.localize = A.localize ≫ localMap

def LocalizationSquare.chain {A B C : LocalizationArrow} (f : LocalizationSquare A B)
    (g : LocalizationSquare B C) : LocalizationSquare A C where
  globalMap := f.globalMap ≫ g.globalMap
  localMap := f.localMap ≫ g.localMap
  commutes := by rw [Category.assoc,g.commutes,← Category.assoc,f.commutes,Category.assoc]

theorem LocalizationSquare.value {A B : LocalizationArrow} (f : LocalizationSquare A B)
    (x : A.source) : B.localize (f.globalMap x) = f.localMap (A.localize x) :=
  congrArg (fun (s : A.source ⟶ B.target) => s x) f.commutes

section Fields

variable {K C W : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField W]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
variable (hKC : K ≤ C) (hKW : K ≤ W) (hCW : C ≤ W)
variable [(GKrel K C).Normal] [(GKrel K W).Normal] [(GKrel C W).Normal]

/-- The localization arrow for the actual field-unit Brauer classes
and the genuine pointed p-adic fields. -/
def pointedLocalArrow : LocalizationArrow :=
  letI := incAlg hKC
  letI := iAlg ι hKC
  ⟨relativeH2 K C, relativeH2 (localField K ι) (localField C ι), directPadicLocalization ι hKC⟩

set_option maxHeartbeats 75000 in
/-- Actual inflation is a morphism of localization arrows. -/
def pointedInflationSquare :
    LocalizationSquare (pointedLocalArrow ι hKC) (pointedLocalArrow ι hKW) := by
  letI : Algebra K C := incAlg hKC
  letI : Algebra K W := incAlg hKW
  letI : Algebra C W := incAlg hCW
  letI := tower_inc hKC hCW
  letI : IsGalois K C := galoisRel hKC
  let F := localField K ι
  let E := localField C ι
  let V := localField W ι
  letI : Algebra F E := iAlg ι hKC
  letI : Algebra F V := iAlg ι hKW
  letI : Algebra E V := iAlg ι hCW
  letI : IsScalarTower F E V := iTower ι hKC hKW hCW
  letI : IsGalois F E := pointed_isGalois ι hKC
  exact ⟨towerInflation K C W,towerInflation F E V,directPadicLocalization_inflation ι hKC hKW hCW⟩

set_option maxHeartbeats 75000 in
/-- Actual restriction is a morphism of the same localization arrows. -/
def pointedRestrictionSquare :
    LocalizationSquare (pointedLocalArrow ι hKW) (pointedLocalArrow ι hCW) := by
  letI : Algebra K C := incAlg hKC
  letI : Algebra K W := incAlg hKW
  letI : Algebra C W := incAlg hCW
  letI := tower_inc hKC hCW
  let F := localField K ι
  let E := localField C ι
  let V := localField W ι
  letI : Algebra F E := iAlg ι hKC
  letI : Algebra F V := iAlg ι hKW
  letI : Algebra E V := iAlg ι hCW
  letI : IsScalarTower F E V := iTower ι hKC hKW hCW
  exact ⟨towerRestriction K C W,towerRestriction F E V,
    directPadicLocalization_restriction ι hKC hKW hCW⟩

end Fields

#print axioms pointedInflationSquare
#print axioms pointedRestrictionSquare

end CasselsPointedBrauerLocalizationDiagramScratch
