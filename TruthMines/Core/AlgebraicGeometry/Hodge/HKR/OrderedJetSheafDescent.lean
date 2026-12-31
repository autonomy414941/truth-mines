module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrdinaryTensorJetSequence
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedJetAtiyah
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorSheafCoefficientDuality

/-! # Descent of the entire principal-parts tower

The ordered tensors of cotangents preserve the sheaf condition on the
affine basis.  This permits taking the next jet of the true ordinary
tensor, without mistaking arbitrary presheaf sections for sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

theorem cotangentPreservesSheaves :
    TensorPreservesSheaves (siteCommRingSheaf X) (siteDifferentials f) := by
  intro P
  let e : siteDifferentials f ≅ siteFormsPresheaf f 1 :=
    basisDifferentialSections f ≪≫ ((SheafOfModules.forget (siteRingSheaf X)).mapIso
      ((ordinaryModuleEquiv X).unitIso.app (formsZariskiSheaf f 1))).symm
  exact (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso
    ((tensorRight (basisSections P)).mapIso e))).mpr (formSheafPreserves f 1 P)

theorem orderedPreservesSheaves : (n : ℕ) → TensorPreservesSheaves (siteCommRingSheaf X) (siteOrderedForms f n)
  | 0, P => (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso (λ_ (basisSections P)))).mpr P.isSheaf
  | n+1, P => by
    let T := (chartSheafTensor (siteCommRingSheaf X) _ (orderedPreservesSheaves n)).obj P
    exact (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso
      (α_ (siteDifferentials f) (siteOrderedForms f n) (basisSections P)))).mpr (cotangentPreservesSheaves f T)

variable (P : PresheafOfModulesOfCommRing.{u} (siteRings X))
  (hp : TensorPreservesSheaves (siteCommRingSheaf X) P)

def sectionsAfterTensor :
    ordinaryChartSections X ⋙ tensorLeft P ≅ sectionTensorAction P ⋙ ordinaryChartSections X := by
  let E := ordinaryModuleEquiv X
  let T := chartSheafTensor (siteCommRingSheaf X) P hp
  let F := SheafOfModules.forget (siteRingSheaf X)
  let H := E.inverse ⋙ T
  let e : sectionTensorAction P ≅ H ⋙ E.functor :=
    NatIso.ofComponents (fun A => ordinaryAlreadySheafIso (H.obj A))
      (fun g => ordinaryAlreadySheafIso_naturality (H.map g))
  exact isoWhiskerLeft H (isoWhiskerRight E.unitIso F) ≪≫ isoWhiskerRight e.symm (ordinaryChartSections X)

variable (M : CochainComplex X.Modules ℤ)

/-- Native principal parts of the ordinary tensor and those formed
from the ordered presheaf tensor agree as short complexes. -/
def tensorSectionJetsIso (n : ℕ) :
    ordinaryJetsAtTensor f M (siteOrderedForms f n) ≅
      complexJetSequence f (((sectionTensorAction (siteOrderedForms f n)).mapHomologicalComplex upZ).obj M) := by
  let Pn := siteOrderedForms f n
  let e := sectionsAfterTensor Pn (orderedPreservesSheaves f n)
  let A := ordinaryChartSections X
  let B := tensorLeft Pn
  let T := sectionTensorAction Pn
  let J := standardJetsFunctor f
  let h₁ := (mapHomologicalComplexCompIso (F := A) (G := B) e upZ).app M
  let h₂ := (mapHomologicalComplexCompIso (F := T) (G := A) (Iso.refl (T ⋙ A)) upZ).app M
  let h₃ := (mapHomologicalComplexCompIso (F := B) (G := J) (Iso.refl (B ⋙ J)) upZ).app (complexChartCoefficient M)
  let k := h₃.symm ≪≫ (J.mapHomologicalComplex upZ).mapIso (h₁ ≪≫ h₂.symm)
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  exact V.mapShortComplex.mapIso (totalShortRowsFunctor.mapIso k)

abbrev orderedTensorValue (n : ℕ) :=
  ((sectionTensorAction (siteOrderedForms f n)).mapHomologicalComplex upZ).obj M

def intrinsicJetSequenceIso (n : ℕ) : actedJetSequence f M n ≅ complexJetSequence f (orderedTensorValue f M n) :=
  (ordinaryJetsAtTensorIso f M (siteOrderedForms f n)).symm ≪≫ tensorSectionJetsIso f M n

/-- These are the true two-ended jet boundaries of the original
ordinary tensor coefficients, not arbitrary extension classes with
isomorphic end terms. -/
theorem intrinsicJetBoundary (n : ℕ) :
    triangleOfSESδ (actedJetSequence_exact f M n) ≫
      (Q.map (intrinsicJetSequenceIso f M n).hom.τ₁)⟦(1 : ℤ)⟧' =
    Q.map ((intrinsicJetSequenceIso f M n).hom.τ₃ ≫ (complexChartCounit (orderedTensorValue f M n)).hom) ≫
      sheafComplexAtiyah f (orderedTensorValue f M n) := by
  let j := (intrinsicJetSequenceIso f M n).hom
  let T := orderedTensorValue f M n
  have h := triangleOfSESδ_naturality (actedJetSequence_exact f M n) (complexJetSequence_shortExact f T) j
  rw [h]
  simp only [sheafComplexAtiyah, Q.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
