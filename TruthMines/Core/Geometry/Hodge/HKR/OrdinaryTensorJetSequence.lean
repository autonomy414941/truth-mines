module

public import TruthMines.Core.Geometry.Hodge.HKR.UnboundedJetIdentification

/-! # Native connecting classes after identifying the entire jet sequence

Regrouping the short exact sequence and taking the cochain complex in
the coefficient direction commutes with all three arrows, including
the nilpotent middle term. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u v
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def totalShortRowsFunctor {C : Type u} [Category.{v} C] [Abelian C] :
    CochainComplex (ShortComplex C) ℤ ⥤ ShortComplex (CochainComplex C ℤ) where
  obj := totalShortRows
  map := totalShortRowsMap
  map_id A := by apply ShortComplex.Hom.ext <;> ext i : 1 <;> rfl
  map_comp g h := by apply ShortComplex.Hom.ext <;> ext i : 1 <;> rfl

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)
variable (N : PresheafOfModulesOfCommRing.{u} (siteRings X))

abbrev ordinaryJetsAtTensor :=
  (totalShortRows (((tensorLeft N ⋙ standardJetsFunctor f).mapHomologicalComplex upZ).obj (complexChartCoefficient M))).map
    ((ordinaryModuleSheafification X).mapHomologicalComplex upZ)

def ordinaryJetsAtTensorIso : ordinaryJetsAtTensor f M N ≅ (siteCoefficientSequence f N).map (actedEnvelopeKernel f M) :=
  let h := (NatIso.mapHomologicalComplex (jetsOfTensorNatIso f N) upZ).app (complexChartCoefficient M)
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  let e := V.mapShortComplex.mapIso (totalShortRowsFunctor.mapIso h)
  let c : (totalShortRows (((actedJetFunctor f N).mapHomologicalComplex upZ).obj
      (complexChartCoefficient M))).map V ≅ (siteCoefficientSequence f N).map (actedEnvelopeKernel f M) :=
    ShortComplex.isoMk
      (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
        (fun i j _ => by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl))
      (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
        (fun i j _ => by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl))
      (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
        (fun i j _ => by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl))
      (by ext i : 1; simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
        Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
      (by ext i : 1; simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
        Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
  e ≪≫ c

theorem ordinaryJetsAtTensor_shortExact : (ordinaryJetsAtTensor f M N).ShortExact := by
  let A := ((tensorLeft N ⋙ standardJetsFunctor f).mapHomologicalComplex upZ).obj (complexChartCoefficient M)
  have h : (totalShortRows A).ShortExact :=
    totalShortRows_shortExact A (fun i => standardJets_shortExact f (N ⊗ (complexChartCoefficient M).X i))
  exact h.map_of_exact _

theorem ordinaryJetBoundary_identification (n : ℕ) :
    triangleOfSESδ (ordinaryJetsAtTensor_shortExact f M (siteOrderedForms f n)) ≫
        (Q.map ((ordinaryJetsAtTensorIso f M (siteOrderedForms f n)).hom.τ₁))⟦(1 : ℤ)⟧' =
      Q.map ((ordinaryJetsAtTensorIso f M (siteOrderedForms f n)).hom.τ₃) ≫
        triangleOfSESδ (actedJetSequence_exact f M n) :=
  triangleOfSESδ_naturality _ _ _

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
