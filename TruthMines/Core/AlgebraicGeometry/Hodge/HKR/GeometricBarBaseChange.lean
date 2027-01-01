module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramBarHochschild
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrdinarySignedBarHKR

/-! # Genuine affine-basis projective resolutions compute the signed ordinary HKR complex

The comparison is one diagram map, not a choice of unrelated resolutions on
individual opens. The argument does not assert projectivity after sheafification.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex Opposite

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

local instance groundField [h : Fact (IsField (baseGlobalSections S))] :
    Field (baseGlobalSections S) := h.out.toField

abbrev siteEnvelopeResolution := ProjectiveResolution (diagramBimoduleAugmented (siteChartDiagram f)).right

abbrev extendSiteDiagonal :=
  (diagramExtension (siteFoldRings f)).mapHomologicalComplex (ComplexShape.down ℕ)

variable [Fact (IsField (baseGlobalSections S))]

/-- A single global comparison from any genuine projective resolution of
the multiplication presheaf to the two-sided bar stays a quasi-isomorphism
after base change along the actual multiplication of section algebras. -/
theorem projectiveToSiteScalarBar (P : siteEnvelopeResolution f) :
    ∃ g : P.complex ⟶ diagramBarComplex (siteChartDiagram f),
      Nonempty (Homotopy (g ≫ diagramBarEpsilon (siteChartDiagram f)) P.π) ∧
        QuasiIso ((extendSiteDiagonal f).map g) := by
  obtain ⟨g, h, hg⟩ := projectiveToDiagramBar (siteChartDiagram f) P
  refine ⟨g, h, presheafQuasiIsoOfEvaluations _ (fun U => ?_)⟩
  exact hg U ((siteRings X).obj U) ((siteFoldRings f).app U).hom

variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

/-- The extended projective complex, sheafified on the ordinary site, maps
by a quasi-isomorphism to the actual zero-differential exterior sheaves.
No local-to-global statement about Ext is inferred merely from this fact. -/
theorem projectiveResolutionToOrdinaryExterior (P : siteEnvelopeResolution f) :
    ∃ g : P.complex ⟶ diagramBarComplex (siteChartDiagram f),
      Nonempty (Homotopy (g ≫ diagramBarEpsilon (siteChartDiagram f)) P.π) ∧
        QuasiIso (((ordinaryModuleSheafification X).mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((extendSiteDiagonal f).map g ≫ (siteScalarBarChainIso f).hom) ≫
            ordinarySignedBarHKR f) := by
  obtain ⟨g, h, hg⟩ := projectiveToSiteScalarBar f P
  refine ⟨g, h, ?_⟩
  have : QuasiIso ((extendSiteDiagonal f).map g ≫ (siteScalarBarChainIso f).hom) := inferInstance
  have := HomologicalComplex.quasiIso_map_of_preservesHomology
    ((extendSiteDiagonal f).map g ≫ (siteScalarBarChainIso f).hom) (ordinaryModuleSheafification X)
  have := ordinarySignedBarHKR_quasiIso f
  infer_instance

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
