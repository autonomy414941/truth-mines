module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahNeighborhood
public import TruthMines.Core.Geometry.Hodge.HKR.DenseModuleSite
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! # Exactness of the geometric augmentation onto the diagonal

This uses surjectivity on the affine opens of the ambient fiber square;
surjectivity on arbitrary nonaffine section modules is not assumed.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X Y Z S : Scheme.{u}}

/-- The structure morphism as a morphism of actual module sheaves. -/
abbrev ambientToStructure (s : X ⟶ Y) :
    SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward s).obj (SheafOfModules.unit X.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit s.toRingCatSheafHom

private theorem structureTriangle (s : X ⟶ Z) (i : Z ⟶ Y) (d : X ⟶ Y) (h : s ≫ i = d) :
    ambientToStructure i ≫ (Scheme.Modules.pushforward i).map (ambientToStructure s) ≫
      (Scheme.Modules.pushforwardComp s i).hom.app _ ≫
      eqToHom (congrArg (fun t : X ⟶ Y =>
        (Scheme.Modules.pushforward t).obj (SheafOfModules.unit X.ringCatSheaf)) h) =
      ambientToStructure d := by
  subst d
  ext U
  rfl

/-- Reduction from ambient sections through jets is the given diagonal restriction. -/
@[reassoc] theorem geometricJetAugmentation_triangle (f : X ⟶ S) :
    ambientToStructure (firstNeighborhoodι f) ≫ geometricJetAugmentation f =
      ambientToStructure (pullback.diagonal f) :=
  structureTriangle _ _ _ (diagonalToFirstNeighborhood_ι f)

set_option backward.isDefEq.respectTransparency false in
private theorem epiOfAffineSurjective {M N : Y.Modules} (g : M ⟶ N)
    (h : ∀ U : Y.AffineZariskiSite, Function.Surjective (g.val.app (op U.toOpens))) : Epi g where
  left_cancellation a b hab := by
    apply (DenseModuleSite.restrictionFullyFaithful
      (J := Scheme.AffineZariskiSite.grothendieckTopology Y)
      (Scheme.AffineZariskiSite.toOpensFunctor Y) Y.ringCatSheaf).map_injective
    apply SheafOfModules.Hom.ext
    ext U x
    obtain ⟨y, hy⟩ := h U.unop x
    change a.val.app (op U.unop.toOpens) x = b.val.app (op U.unop.toOpens) x
    rw [← hy]
    exact congrArg (fun t : M ⟶ _ => t.val.app (op U.unop.toOpens) y) hab

/-- A closed immersion induces an epimorphism of the ambient structure module
onto the direct image of its structure sheaf. -/
theorem ambientToStructure_epi (d : X ⟶ Y) [IsClosedImmersion d] : Epi (ambientToStructure d) :=
  epiOfAffineSurjective _ (fun U => d.app_surjective U.toOpens U.2)

/-- Native exactness on the right of the first jet sequence on the fiber square. -/
instance geometricJetAugmentation_epi (f : X ⟶ S) [IsSeparated f] : Epi (geometricJetAugmentation f) := by
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (ambientToStructure_epi (pullback.diagonal f))
    (geometricJetAugmentation_triangle f)

/-- The kernel extension of the actual square-zero neighborhood on the product.
Identifying its kernel with pushed-forward one-forms is a separate comparison. -/
def geometricJetKernelSequence (f : X ⟶ S) : ShortComplex (pullback f f).Modules :=
  ShortComplex.mk (kernel.ι (geometricJetAugmentation f)) (geometricJetAugmentation f)
    (kernel.condition _)

theorem geometricJetKernelSequence_shortExact (f : X ⟶ S) [IsSeparated f] :
    (geometricJetKernelSequence f).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := inferInstanceAs (Mono (kernel.ι (geometricJetAugmentation f)))
  epi_g := geometricJetAugmentation_epi f

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
