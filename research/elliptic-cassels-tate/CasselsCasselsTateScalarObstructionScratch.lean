import CasselsClassInflationIdeleImageScratch
import CasselsScalarInflationNativeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCasselsTateScalarObstructionScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open CasselsActualIdeleSequenceScratch CasselsNativeScalarLiftScratch
open CasselsClassInflationIdeleImageScratch CasselsScalarInflationNativeScratch
open CasselsScalarObstructionLiftScratch CasselsIdeleClassTowerScratch

section FiniteTower

variable (B D W : Type) [Field B] [Field D] [Field W]
variable [NumberField B] [NumberField D] [NumberField W]
variable [Algebra B D] [Algebra B W] [Algebra D W] [IsScalarTower B D W]
variable [IsGalois B D] [IsGalois B W] [IsGalois D W]

def ScalarInflationIsExact
    (U : Gal(D/B) → Gal(D/B) → Gal(D/B) → Rep.ofAlgebraAutOnUnits B D) : Prop :=
  ∃ t : Gal(W/B) → Gal(W/B) → Rep.ofAlgebraAutOnUnits B W,
    ∀ g h k, d₂ (action (Rep.ofAlgebraAutOnUnits B W)) t g h k =
      (principalInflationCoeff B D W).hom
        (U (quotientOnAut B D W g) (quotientOnAut B D W h) (quotientOnAut B D W k))

private theorem scalarInflationIsExact_of_idelic
    (h : ClassInflationIsIdelic B D W)
    (U : Gal(D/B) → Gal(D/B) → Gal(D/B) → Rep.ofAlgebraAutOnUnits B D)
    (J : Gal(D/B) → Gal(D/B) → ideleRep B D)
    (hJ : ∀ g h k, d₂ (action (ideleRep B D)) J g h k =
      (principalRepMap (K := B) (L := D)).hom (U g h k)) :
    ScalarInflationIsExact B D W U := by
  obtain ⟨v,hv⟩ := h (H2π (classRep B D) (projectedPrimitive B D U J hJ))
  exact scalar_lift_after_inflation_of_class_image B D W U J hJ v hv

end FiniteTower

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]

/-- The compatible relative normality instance for the cyclic
auxiliary compositum, needed for the native finite Galois group. -/
abbrev auxiliaryNormal (h : K ≤ C) [(GKrel K C).Normal] (χ : GalChar K) :
    (GKrel K (χ.baseChange h).H).Normal := by
  rw [χ.baseChange_H h,GKrel_sup]
  infer_instance

/-- The scalar degree-three obstruction represented by an actual
idèle primitive vanishes after one finite cyclic compositum. Neither
global H³ vanishing nor an abstract class-field axiom is an input. -/
theorem scalar_primitive_after_cyclic_compositum
    (h : K ≤ C) [(GKrel K C).Normal] :
    letI := incAlg h
    letI := galoisRel h
    ∀ (U : Gal(C/K) → Gal(C/K) → Gal(C/K) → Rep.ofAlgebraAutOnUnits K C)
      (J : Gal(C/K) → Gal(C/K) → ideleRep K C),
      (∀ g h k, d₂ (action (ideleRep K C)) J g h k =
        (principalRepMap (K := K) (L := C)).hom (U g h k)) →
      ∃ χ : GalChar K,
        let W := (χ.baseChange h).H
        letI := incAlg (h.trans (χ.baseChange h).le_H)
        letI := tower_inc h (χ.baseChange h).le_H
        letI := auxiliaryNormal h χ
        letI := galoisRel (h.trans (χ.baseChange h).le_H)
        ScalarInflationIsExact K C W U := by
  letI := incAlg h
  letI := galoisRel h
  intro U J hJ
  obtain ⟨χ,_,hχ⟩ := exists_classInflation_idele_on_compositum h
  refine ⟨χ,?_⟩
  let W := (χ.baseChange h).H
  letI := incAlg (h.trans (χ.baseChange h).le_H)
  letI := tower_inc h (χ.baseChange h).le_H
  letI := auxiliaryNormal h χ
  letI := galoisRel (h.trans (χ.baseChange h).le_H)
  exact scalarInflationIsExact_of_idelic K C W hχ U J hJ

#print axioms scalar_primitive_after_cyclic_compositum

end CasselsCasselsTateScalarObstructionScratch
