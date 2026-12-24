module

public import TruthMines.Core.Geometry.Hodge.HKR.UnboundedBarUnit
public import TruthMines.Core.Geometry.Hodge.HKR.DiagramBarHochschild
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-! # The normalized comparison is a chartwise homotopy equivalence

Tensoring an arbitrary complex with an arbitrary quasi-isomorphism is
invalid. Here the actual source and target are bounded above complexes
of projectives on affine charts. Thus the actual normalized comparison
is homotopy invertible there, and remains so after tensoring with an
arbitrary complex. The homotopy inverse is not asserted to glue. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR SignedBar
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem classicalBarTermProjective {k : Type u} [Field k] (A : CommAlgCat.{u} k) (n : ℕ) :
    Projective ((classicalHochschildComplex A).X n) := by
  let G := SignedBar.envelopeExtension A
  letI : (ModuleCat.restrictScalars.{u} (envelopeMultiplication A)).PreservesEpimorphisms :=
    { preserves := fun f h => by rw [ModuleCat.epi_iff_surjective] at h ⊢; exact h }
  letI : G.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms (ModuleCat.extendRestrictScalarsAdj _)
  exact Projective.of_iso (scalarBarLevelIso A n) (G.projective_obj_of_projective (barDegreeProjective A n))

variable {X S : Scheme.{u}} (f : X ⟶ S) [h : Fact (IsField (baseGlobalSections S))]
local instance groundField : Field (baseGlobalSections S) := h.out.toField
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

/-- The precise local statement needed before forming a total tensor:
the map whose inverse is certified is the geometrically defined HKR map. -/
theorem chartHKRHomotopy (U : X.AffineZariskiSite) :
    homotopyEquivalences _ (.down ℕ) (((signedChartEvaluation U).mapHomologicalComplex (.down ℕ)).map
      ((siteScalarBarChainIso f).hom ≫ siteSignedComparison f)) := by
  let E := (signedChartEvaluation U).mapHomologicalComplex (.down ℕ)
  let P := E.obj (siteScalarBar f)
  let D := E.obj (siteExteriorComplex f)
  let A := barChartAlgebra f U
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let s := E.mapIso (siteScalarBarChainIso f) ≪≫ siteSignedBarEvaluation f U
  let d := siteExteriorEvaluation f U
  let t := E.map ((siteScalarBarChainIso f).hom ≫ siteSignedComparison f)
  have (n : ℕ) : Projective (P.X n) := Projective.of_iso (HomologicalComplex.Hom.isoApp s n).symm (classicalBarTermProjective A n)
  have (n : ℕ) : Projective (D.X n) := Projective.of_iso (HomologicalComplex.Hom.isoApp d n).symm (affineFormProjective A n)
  apply (ChainComplex.quasiIso_iff_of_projective (K := P) (L := D) t).mp
  have : QuasiIso (E.map (siteSignedComparison f)) := siteSignedComparison_evaluation_quasiIso f U
  dsimp only [t]
  rw [Functor.map_comp]
  infer_instance

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
