import CasselsDirectPadicBrauerLocalizationScratch
import CasselsPointedFiniteBrauerInvariantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsDirectPadicBrauerTowersScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsDirectPadicBrauerLocalizationScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsRelativeLocalCharacterScratch CasselsH2ActualGaloisTowerScratch
open CategoryTheory Rep groupCohomology

private theorem inclusion_tower {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω]
    {B C W : IntermediateField A Ω} (hBC : B ≤ C) (hBW : B ≤ W) (hCW : C ≤ W) :
    letI := (IntermediateField.inclusion hBC).toRingHom.toAlgebra
    letI := (IntermediateField.inclusion hBW).toRingHom.toAlgebra
    letI := (IntermediateField.inclusion hCW).toRingHom.toAlgebra
    IsScalarTower B C W :=
  let := (IntermediateField.inclusion hBC).toRingHom.toAlgebra
  let := (IntermediateField.inclusion hBW).toRingHom.toAlgebra
  let := (IntermediateField.inclusion hCW).toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq (fun x => Subtype.ext (show x.val = x.val from rfl))

section Generic

structure FieldActionEmbedding (B E B' E' : Type) [Field B] [Field E] [Field B'] [Field E']
    [Algebra B E] [Algebra B' E'] where
  autHom : Gal(E'/B') →* Gal(E/B)
  coefficient : E →+* E'
  commutes : ∀ t x, coefficient (autHom t x) = t (coefficient x)

variable {K C W B₁ C₁ W₁ : Type} [Field K] [Field C] [Field W]
variable [Field B₁] [Field C₁] [Field W₁]
variable [Algebra K C] [Algebra K W] [Algebra C W] [IsScalarTower K C W]
variable [Algebra B₁ C₁] [Algebra B₁ W₁] [Algebra C₁ W₁] [IsScalarTower B₁ C₁ W₁]
variable [Normal K C] [Normal B₁ C₁]

/-- Compatibility on elements forces the true automorphism
restriction square, with no comparison of normed-field structures. -/
private theorem normalRestriction_of_ringSquares (f : FieldActionEmbedding K W B₁ W₁)
    (g : FieldActionEmbedding K C B₁ C₁)
    (h : ∀ x, f.coefficient (algebraMap C W x) = algebraMap C₁ W₁ (g.coefficient x)) :
    (AlgEquiv.restrictNormalHom C).comp f.autHom =
      g.autHom.comp (AlgEquiv.restrictNormalHom C₁) := by
  apply MonoidHom.ext
  intro t
  apply AlgEquiv.ext
  intro x
  change ((f.autHom t).restrictNormal C) x = g.autHom (t.restrictNormal C₁) x
  apply (algebraMap C W).injective
  apply f.coefficient.injective
  calc
    _ = f.coefficient (f.autHom t (algebraMap C W x)) :=
      congrArg f.coefficient ((f.autHom t).restrictNormal_commutes C x)
    _ = t (f.coefficient (algebraMap C W x)) := f.commutes t _
    _ = t (algebraMap C₁ W₁ (g.coefficient x)) := congrArg t (h x)
    _ = algebraMap C₁ W₁ ((t.restrictNormal C₁) (g.coefficient x)) :=
      (t.restrictNormal_commutes C₁ _).symm
    _ = algebraMap C₁ W₁ (g.coefficient (g.autHom (t.restrictNormal C₁) x)) :=
      congrArg (algebraMap C₁ W₁) (g.commutes (t.restrictNormal C₁) x).symm
    _ = _ := (h _).symm

end Generic

section PointedData

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ L)
variable [(GKrel K L).Normal]

def pointedActionEmbedding :
    letI := incAlg h
    letI := iAlg ι h
    FieldActionEmbedding K L (localField K ι) (localField L ι) :=
  letI := incAlg h
  letI := iAlg ι h
  ⟨modelDecomposition ι h, toLocal L ι, modelDecomposition_commutes ι h⟩

end PointedData

variable {K C W : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField W]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
variable (hKC : K ≤ C) (hKW : K ≤ W) (hCW : C ≤ W)
variable [(GKrel K C).Normal] [(GKrel K W).Normal] [(GKrel C W).Normal]

local notation "F" => localField K ι
local notation "E" => localField C ι
local notation "V" => localField W ι

abbrev iTower :
    letI := iAlg ι hKC
    letI := iAlg ι hKW
    letI := iAlg ι hCW
    IsScalarTower F E V :=
  inclusion_tower (localField_monotone ι hKC) (localField_monotone ι hKW) (localField_monotone ι hCW)

private theorem toLocal_map (x : C) :
    letI := incAlg hCW
    letI := iAlg ι hCW
    toLocal W ι (algebraMap C W x) = algebraMap E V (toLocal C ι x) :=
  Subtype.ext rfl

set_option maxHeartbeats 65000 in
theorem modelDecomposition_normalRestriction :
    letI := incAlg hKC
    letI := incAlg hKW
    letI := incAlg hCW
    letI := tower_inc hKC hCW
    letI := iAlg ι hKC
    letI := iAlg ι hKW
    letI := iAlg ι hCW
    letI := iTower ι hKC hKW hCW
    letI := galoisRel hKC
    letI := pointed_isGalois ι hKC
    (AlgEquiv.restrictNormalHom C : Gal(W/K) →* Gal(C/K)).comp (modelDecomposition ι hKW) =
      (modelDecomposition ι hKC).comp (AlgEquiv.restrictNormalHom E : Gal(V/F) →* Gal(E/F)) := by
  letI : Algebra K C := incAlg hKC
  letI : Algebra K W := incAlg hKW
  letI : Algebra C W := incAlg hCW
  let := tower_inc hKC hCW
  letI : Algebra F E := iAlg ι hKC
  letI : Algebra F V := iAlg ι hKW
  letI : Algebra E V := iAlg ι hCW
  let := iTower ι hKC hKW hCW
  letI : IsGalois K C := galoisRel hKC
  letI : IsGalois F E := pointed_isGalois ι hKC
  let f : FieldActionEmbedding K W F V := pointedActionEmbedding ι hKW
  let g : FieldActionEmbedding K C F E := pointedActionEmbedding ι hKC
  have h (x : C) : f.coefficient (algebraMap C W x) = algebraMap E V (g.coefficient x) :=
    toLocal_map ι hCW x
  have hSquare := normalRestriction_of_ringSquares (K := ↥K) (C := ↥C) (W := ↥W)
    (B₁ := ↥F) (C₁ := ↥E) (W₁ := ↥V) f g h
  exact hSquare

set_option maxHeartbeats 85000 in
theorem directPadicLocalization_inflation :
    letI := incAlg hKC
    letI := incAlg hKW
    letI := incAlg hCW
    letI := tower_inc hKC hCW
    letI := iAlg ι hKC
    letI := iAlg ι hKW
    letI := iAlg ι hCW
    letI := iTower ι hKC hKW hCW
    letI := galoisRel hKC
    letI := pointed_isGalois ι hKC
    towerInflation K C W ≫ directPadicLocalization ι hKW =
      directPadicLocalization ι hKC ≫ towerInflation F E V := by
  letI : Algebra K C := incAlg hKC
  letI : Algebra K W := incAlg hKW
  letI : Algebra C W := incAlg hCW
  let := tower_inc hKC hCW
  letI : Algebra F E := iAlg ι hKC
  letI : Algebra F V := iAlg ι hKW
  letI : Algebra E V := iAlg ι hCW
  let := iTower ι hKC hKW hCW
  letI : IsGalois K C := galoisRel hKC
  letI : IsGalois F E := pointed_isGalois ι hKC
  dsimp only [towerInflation,directPadicLocalization]
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · exact modelDecomposition_normalRestriction ι hKC hKW hCW
  · apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    exact toLocal_map ι hCW (show Additive Cˣ from x).toMul.val

set_option maxHeartbeats 70000 in
theorem directPadicLocalization_restriction :
    letI := incAlg hKC
    letI := incAlg hKW
    letI := incAlg hCW
    letI := tower_inc hKC hCW
    letI := iAlg ι hKC
    letI := iAlg ι hKW
    letI := iAlg ι hCW
    letI := iTower ι hKC hKW hCW
    towerRestriction K C W ≫ directPadicLocalization ι hCW =
      directPadicLocalization ι hKW ≫ towerRestriction F E V := by
  letI : Algebra K C := incAlg hKC
  letI : Algebra K W := incAlg hKW
  letI : Algebra C W := incAlg hCW
  let := tower_inc hKC hCW
  letI : Algebra F E := iAlg ι hKC
  letI : Algebra F V := iAlg ι hKW
  letI : Algebra E V := iAlg ι hCW
  let := iTower ι hKC hKW hCW
  dsimp only [towerRestriction,directPadicLocalization]
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro s
    apply AlgEquiv.ext
    intro x
    apply (toLocal W ι).injective
    refine (modelDecomposition_commutes ι hCW s x).trans ?_
    exact (modelDecomposition_commutes ι hKW (s.restrictScalars F) x).symm
  · apply LinearMap.ext
    intro x
    rfl

#print axioms modelDecomposition_normalRestriction
#print axioms directPadicLocalization_inflation
#print axioms directPadicLocalization_restriction

end CasselsDirectPadicBrauerTowersScratch
