module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Embedding.Basic
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UnboundedKernelChart
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientBarResolution
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapComparison

/-! # Homotopy-invertibility of the actual evaluated bar augmentation

The extra-degeneracy contraction is right-linear, not envelope-linear.
Transport its actual augmentation through evaluation and extension into
negative degrees before inserting the second complex. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open AlgebraicTopology AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR SignedBar
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def augmentationWithExtra {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
    [Abelian D] (F : C ⥤ D) [F.Additive] (A : SimplicialObject.Augmented C)
    (e : SimplicialObject.Augmented.ExtraDegeneracy (((SimplicialObject.Augmented.whiskering _ _).obj F).obj A)) :
    HomotopyEquiv ((F.mapHomologicalComplex (.down ℕ)).obj (AlternatingFaceMapComplex.obj A.left))
      ((F.mapHomologicalComplex (.down ℕ)).obj ((ChainComplex.single₀ C).obj A.right)) :=
  ((HomotopyEquiv.ofIso ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).app A.left)).trans
    e.homotopyEquiv).trans (HomotopyEquiv.ofIso ((singleMapHomologicalComplex F (.down ℕ) 0).app A.right).symm)

theorem augmentationWithExtra_hom {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
    [Abelian D] (F : C ⥤ D) [F.Additive] (A : SimplicialObject.Augmented C)
    (e : SimplicialObject.Augmented.ExtraDegeneracy (((SimplicialObject.Augmented.whiskering _ _).obj F).obj A)) :
    (augmentationWithExtra F A e).hom = (F.mapHomologicalComplex (.down ℕ)).map (AlternatingFaceMapComplex.ε.app A) := by
  let b := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app A.left
  let j := (singleMapHomologicalComplex F (.down ℕ) 0).app A.right
  change (b.hom ≫ e.homotopyEquiv.hom) ≫ j.inv = _
  rw [← cancel_mono j.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  symm
  apply HomologicalComplex.to_single_hom_ext
  simp [b,j,SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv]
  change _ = _ ≫ 𝟙 _
  simp

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  {K L : ChainComplex C ℕ} (a : K ⟶ L)
  (H : HomotopyEquiv ((F.mapHomologicalComplex (.down ℕ)).obj K) ((F.mapHomologicalComplex (.down ℕ)).obj L))

def extendHomotopyEquiv (K' L' : ChainComplex D ℕ) (J : HomotopyEquiv K' L') :
    HomotopyEquiv (K'.extend ComplexShape.embeddingDownNat) (L'.extend ComplexShape.embeddingDownNat) where
  hom := extendMap J.hom ComplexShape.embeddingDownNat
  inv := extendMap J.inv ComplexShape.embeddingDownNat
  homotopyHomInvId := by simpa using J.homotopyHomInvId.extend ComplexShape.embeddingDownNat
  homotopyInvHomId := by simpa using J.homotopyInvHomId.extend ComplexShape.embeddingDownNat

def mappedExtendedEquiv :
    HomotopyEquiv ((F.mapHomologicalComplex upZ).obj (K.extend ComplexShape.embeddingDownNat))
      ((F.mapHomologicalComplex upZ).obj (L.extend ComplexShape.embeddingDownNat)) :=
  ((HomotopyEquiv.ofIso (ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat K)).trans
    (extendHomotopyEquiv _ _ H)).trans (HomotopyEquiv.ofIso (ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat L).symm)

theorem mappedExtendedEquiv_hom (ha : H.hom = (F.mapHomologicalComplex (.down ℕ)).map a) :
    (mappedExtendedEquiv F H).hom = (F.mapHomologicalComplex upZ).map (extendMap a ComplexShape.embeddingDownNat) := by
  let e := ComplexShape.embeddingDownNat
  change ((ResolvedCap.mapExtendIso F e K).hom ≫ extendMap H.hom e) ≫ (ResolvedCap.mapExtendIso F e L).inv = _
  rw [ha, ← ResolvedCap.mapExtendIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : X.AffineZariskiSiteᵒᵖ)
abbrev siteBarKernel := (diagramBarComplex (siteChartDiagram f)).extend ComplexShape.embeddingDownNat
abbrev sitePointKernel :=
  ((ChainComplex.single₀ _).obj (diagramBimoduleAugmented (siteChartDiagram f)).right).extend ComplexShape.embeddingDownNat
abbrev siteBarKernelEpsilon : siteBarKernel f ⟶ sitePointKernel f :=
  extendMap (diagramBarEpsilon (siteChartDiagram f)) ComplexShape.embeddingDownNat
abbrev siteRightBarEquiv := augmentationWithExtra (rightKernelSections (siteEnvelopeRight f) U)
  (diagramBimoduleAugmented (siteChartDiagram f)) (SimplicialObject.Augmented.ExtraDegeneracy.ofIso
    (rightBarAugmentedIso ((siteChartDiagram f).obj U)).symm
    ((rightUnderExtra ((siteChartDiagram f).obj U)).map (underModuleFunctor ((siteChartDiagram f).obj U))))

/-- On every chart the *actual* augmentation after right restriction,
before inserting any coefficient or taking homology. -/
theorem rightEvalBarHomotopy :
    ∃ z : HomotopyEquiv (((rightKernelSections (siteEnvelopeRight f) U).mapHomologicalComplex upZ).obj (siteBarKernel f))
      (((rightKernelSections (siteEnvelopeRight f) U).mapHomologicalComplex upZ).obj (sitePointKernel f)),
      z.hom = ((rightKernelSections (siteEnvelopeRight f) U).mapHomologicalComplex upZ).map (siteBarKernelEpsilon f) :=
  ⟨mappedExtendedEquiv _ (siteRightBarEquiv f U), mappedExtendedEquiv_hom _ _ _ (augmentationWithExtra_hom _ _ _)⟩

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
