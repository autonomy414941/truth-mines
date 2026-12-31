module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RightEndpointContraction
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RightEndpointProjection
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahHochschildAction
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramBarExact

/-! # The actual coefficient bar roof

The augmentation remains a quasi-isomorphism for nonflat coefficients.
Its contraction is used only after forgetting the retained left endpoint;
it is the right endpoint which acts on the contracted bar. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open AlgebraicTopology AlgebraicGeometry Opposite
open scoped Simplicial
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open SignedBar ZariskiHKR GlobalHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem augMap_quasiIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [HasZeroObject C] [Abelian D] (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject.Augmented C)
    (e : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering _ _).obj F).obj X)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (AlternatingFaceMapComplex.ε.app X)) := by
  let b := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.left
  let j := (singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app X.right
  have eqn : (F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫ j.hom =
      b.hom ≫ e.homotopyEquiv.hom := by
    apply HomologicalComplex.to_single_hom_ext
    simp [b, j, SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv]
    change _ = _ ≫ 𝟙 _
    simp
  have h : QuasiIso (b.hom ≫ e.homotopyEquiv.hom) := inferInstance
  rw [← eqn] at h
  exact quasiIso_of_comp_right (hφφ' := h)

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
variable (l : A →+* envelopeRing A) (M : ModuleCat.{u} A)

abbrev kernelForget :=
  coefficientKernel l (rightInclusion A) M ⋙ forget₂ (ModuleCat.{u} A) Ab.{u}

/-- The two endpoint augmentation becomes a genuine contraction after
forgetting the left scalar structure, without a flatness hypothesis. -/
def coefficientBarForgetExtra :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering _ _).obj (kernelForget A l M)).obj
        (barBimoduleAugmented A)) := by
  let w := SimplicialObject.Augmented.whiskering (ModuleCat.{u} (envelopeRing A)) Ab.{u}
  let t := (w.mapIso (forgetKernelNatIso l (rightInclusion A) M)).app (barBimoduleAugmented A)
  apply SimplicialObject.Augmented.ExtraDegeneracy.ofIso t.symm
  let e := SimplicialObject.Augmented.ExtraDegeneracy.ofIso (rightBarAugmentedIso A).symm
    ((rightUnderExtra A).map (underModuleFunctor A))
  exact (e.map (tensorRight M)).map (forget₂ (ModuleCat.{u} A) Ab.{u})

/-- Quasi-isomorphism for the genuine kernel action on the original
bar augmentation, not just exactness of an isomorphic list of terms. -/
theorem coefficientBarEpsilon_chart_quasiIso :
    QuasiIso (((coefficientKernel l (rightInclusion A) M).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (barEpsilon A)) := by
  rw [← quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat.{u} A) Ab.{u})]
  exact augMap_quasiIso (kernelForget A l M) (barBimoduleAugmented A)
    (coefficientBarForgetExtra A l M)

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The left leg of the independent characteristic roof is a
quasi-isomorphism on the whole affine Zariski site, including for a
coefficient presheaf with nonflat sections. Chartwise contractions
need not be assembled into an unjustified left-linear global one. -/
theorem coefficientBarEpsilon_quasiIso (T : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    QuasiIso (((diagramCoefficientKernel (siteEnvelopeLeft f) (siteEnvelopeRight f) T).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (diagramBarEpsilon (siteChartDiagram f))) := by
  apply presheafQuasiIsoOfEvaluations
  intro U
  let D := siteChartDiagram f
  let E := PresheafOfModules.evaluation.{u}
    ((D ⋙ tensorEnvelopeFunctor ⋙ forget₂ _ CommRingCat.{u}) ⋙ forget₂ _ RingCat) U
  let K := coefficientKernel ((siteEnvelopeLeft f).app U).hom (rightInclusion (D.obj U)) (T.obj U)
  let H := K.mapHomologicalComplex (ComplexShape.down ℕ)
  change QuasiIso (H.map ((E.mapHomologicalComplex _).map (diagramBarEpsilon D)))
  let j := (singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).app (diagramBimoduleAugmented D).right
  have : QuasiIso (H.map (barEpsilon (D.obj U))) := coefficientBarEpsilon_chart_quasiIso _ _ _
  have h : QuasiIso (H.map (diagramBarEvaluation D U).hom ≫ H.map (barEpsilon (D.obj U))) := inferInstance
  have eqn := congrArg (fun t => H.map t) (diagramBarEvaluation_epsilon D U)
  simp only [Functor.map_comp] at eqn
  rw [← eqn] at h
  exact quasiIso_of_comp_right (hφφ' := h)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
