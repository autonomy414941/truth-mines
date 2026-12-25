/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Kernels of scheme modules evaluated on opens

The canonical kernel comparison for the evaluation functor, shared by the
geometric jet sequence and the ideal sheaf of a closed immersion.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
universe u
variable {X : Scheme.{u}}

abbrev sectionEval (X : Scheme.{u}) (U : X.Opens) :
    X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.obj.obj (op U)) :=
  Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)

instance sectionEval_zero (X : Scheme.{u}) (U : X.Opens) :
    (sectionEval X U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance sectionEval_limits (X : Scheme.{u}) (U : X.Opens) :
    PreservesFiniteLimits (sectionEval X U) :=
  comp_preservesFiniteLimits (Scheme.Modules.toPresheafOfModules X) _

/-- Kernel sections of a morphism of scheme modules are the kernel of the
actual linear map on sections. This comparison is used on X and on its square. -/
def moduleKernelSections {M N : X.Modules} (g : M ⟶ N) (U : X.Opens) :
    (sectionEval X U).obj (kernel g) ≅
      ModuleCat.of (X.ringCatSheaf.obj.obj (op U)) (((sectionEval X U).map g).hom.ker) :=
  PreservesKernel.iso (sectionEval X U) g ≪≫ ModuleCat.kernelIsoKer ((sectionEval X U).map g)

theorem moduleKernelSections_ι {M N : X.Modules} (g : M ⟶ N) (U : X.Opens) :
    (moduleKernelSections g U).hom ≫
      ModuleCat.ofHom (((sectionEval X U).map g).hom.ker.subtype) =
      (sectionEval X U).map (kernel.ι g) := by
  let Q := sectionEval X U
  change ((PreservesKernel.iso Q g).hom ≫ (ModuleCat.kernelIsoKer (Q.map g)).hom) ≫
    ModuleCat.ofHom (Q.map g).hom.ker.subtype = Q.map (kernel.ι g)
  rw [Category.assoc]
  exact (congrArg ((PreservesKernel.iso Q g).hom ≫ ·)
    (ModuleCat.kernelIsoKer_hom_ker_subtype (Q.map g))).trans
    ((congrArg (· ≫ kernel.ι (Q.map g)) (PreservesKernel.iso_hom Q g)).trans
      (kernelComparison_comp_ι g Q))

end TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
end
