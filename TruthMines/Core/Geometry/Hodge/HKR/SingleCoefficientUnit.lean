module

public import TruthMines.Core.Geometry.Hodge.HKR.SingleCoefficientKernel

/-! # Reduction of the unbounded diagonal unit to the ordinary sheaf unit -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S) (P : X.Modules)

abbrev unreducedKernelF := coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)
abbrev reducedKernelF := reducedActionBifunctor (siteFoldRings f)
abbrev fixedDiagonalUnit := coefficientDiagonalUnit (siteEnvelopeLeft f) (siteEnvelopeRight f)
  (siteFoldRings f) (envelopeLeft_fold f) (envelopeRight_fold f) ((ordinaryChartSections X).obj P)

theorem singleCoefficient_diagonalUnit
    (T : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) ℤ) :
    (kernelAtSingleIso f P (unreducedKernelF f) T).hom ≫
        coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ T (singleSite P) =
      ((fixedDiagonalUnit f P).mapHomologicalComplex upZ).app T ≫
        (kernelAtSingleIso f P (reducedKernelF f) T).hom := by
  ext i : 1
  simp only [HomologicalComplex.comp_f, kernelAtSingleIso_hom_f, coefficientTotalUnit,
    Category.assoc, HomologicalComplex₂.ιTotal_map, NatTrans.mapHomologicalComplex_app_f]
  have hn := coefficientDiagonalUnit_natural_coefficient _ _ _ (envelopeLeft_fold f)
    (envelopeRight_fold f) (atZeroCoeffIso P).inv (T.X i)
  exact (reassoc_of% hn) _

/-- Extension by zero commutes with a transformation of additive functors;
this is naturality in the functor rather than the chain complex. -/
theorem pointedExtendNat {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (t : F ⟶ G) (B : ChainComplex C ℕ) :
    (t.mapHomologicalComplex upZ).app (B.extend ComplexShape.embeddingDownNat) ≫
        (ResolvedCap.mapExtendIso G ComplexShape.embeddingDownNat B).hom =
      (ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat B).hom ≫
        extendMap ((t.mapHomologicalComplex (.down ℕ)).app B) ComplexShape.embeddingDownNat := by
  let e := ComplexShape.embeddingDownNat
  ext j : 1
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n,hn⟩ := hj
    change t.app _ ≫ (ResolvedCap.mapExtendIso G e B).hom.f j =
      (ResolvedCap.mapExtendIso F e B).hom.f j ≫ (extendMap _ e).f j
    rw [ResolvedCap.mapExtendIso_at G e B hn, ResolvedCap.mapExtendIso_at F e B hn, extendMap_f _ e hn]
    simp only [Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
      NatTrans.mapHomologicalComplex_app_f]
    have ht := (t.naturality (B.extendXIso e hn).hom).symm
    exact (reassoc_of% ht) _
  · exact (F.map_isZero (B.isZero_extend_X e j (fun n h => hj ⟨n,h⟩))).eq_of_src _ _

variable (F : PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤
    PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f) ⥤
      PresheafOfModulesOfCommRing.{u} (siteRings X))
  [F.PreservesZeroMorphisms] [∀ A, (F.obj A).Additive] [∀ B, (F.flip.obj B).PreservesZeroMorphisms]

/-- On the scheme, the single-supported total of a kernel is the extension
of the old single-sheaf coefficient action, via the actual surviving column. -/
def singleSheafKernelIso (B : ChainComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) ℕ) :
    (((F.obj ((ordinaryChartSections X).obj P) ⋙ ordinaryModuleSheafification X).mapHomologicalComplex
      (.down ℕ)).obj B).extend ComplexShape.embeddingDownNat ≅
      ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
        ((singleKernelDouble f P F (B.extend ComplexShape.embeddingDownNat)).total upZ) :=
  (ResolvedCap.mapExtendIso (F.obj ((ordinaryChartSections X).obj P) ⋙ ordinaryModuleSheafification X)
    ComplexShape.embeddingDownNat B).symm ≪≫
      ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).mapIso
        (kernelAtSingleIso f P F (B.extend ComplexShape.embeddingDownNat))

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
