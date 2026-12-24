module

public import TruthMines.Core.Geometry.Hodge.HKR.DiagramKernelAction
public import TruthMines.Core.Geometry.Hodge.HKR.DiagramBarExact
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! # Descent of quasi-isomorphisms under the action on a flat coefficient

The pointwise base change of a flat module is again flat over the actual
envelope. This is used only on the coefficient side, not as a flatness
assumption on the bar augmentation or the original smooth scheme.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped ChangeOfRings TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
variable {C : Type u} [Category.{u} C] {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (l r : R ⟶ E)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Exactness of the action itself is required to transport extensions,
not just to transport their terms. It is checked on the actual modules
on every chart and then reflected on global presheaf homology. -/
theorem flatCoefficientKernel_preservesHomology (M : PresheafOfModulesOfCommRing.{u} R)
    [∀ U, Module.Flat (R.obj U) (M.obj U)] :
    (diagramCoefficientKernel l r M).PreservesHomology := by
  let K := diagramCoefficientKernel l r M
  apply (K.exact_tfae.out 2 3).mp
  intro S hS
  let T := S.map K
  change T.Exact
  rw [T.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply PresheafOfModules.hom_ext
  intro U
  let L := (l.app U).hom
  let F := (r.app U).hom
  let : Algebra (R.obj U) (E.obj U) := F.toAlgebra
  let B := (ModuleCat.extendScalars F).obj (M.obj U)
  let : Module.Flat (E.obj U) B := by
    change Module.Flat (E.obj U) ((E.obj U) ⊗[R.obj U] (M.obj U))
    infer_instance
  let V := PresheafOfModules.evaluation.{u} (R ⋙ forget₂ CommRingCat RingCat) U
  let W := PresheafOfModules.evaluation.{u} (E ⋙ forget₂ CommRingCat RingCat) U
  let raw := S.map W
  have hraw := hS.map W
  let S₀ : ShortComplex (ModuleCat.{u} (E.obj U)) := raw
  have e₀ : S₀.Exact := hraw
  have e₁ := Module.Flat.rTensor_shortComplex_exact B S₀ e₀
  have he := e₁.map (ModuleCat.restrictScalars L)
  have hU : (T.map V).Exact := he
  have hZ := ((T.map V).exact_iff_isZero_homology.mp hU).of_iso (T.mapHomologyIso V).symm
  exact (IsZero.iff_id_eq_zero _).mp hZ

/-- Applying a two-ended kernel to a chartwise flat coefficient preserves
quasi-isomorphisms of presheaf kernel complexes. No finite generation
of the kernel and no flatness of the endpoint maps are needed. -/
theorem flatCoefficientKernel_quasiIso (M : PresheafOfModulesOfCommRing.{u} R)
    [∀ U, Module.Flat (R.obj U) (M.obj U)]
    {P Q : ChainComplex (PresheafOfModulesOfCommRing.{u} E) ℕ}
    (t : P ⟶ Q) [QuasiIso t] :
    QuasiIso (((diagramCoefficientKernel l r M).mapHomologicalComplex (ComplexShape.down ℕ)).map t) := by
  let := flatCoefficientKernel_preservesHomology l r M
  exact HomologicalComplex.quasiIso_map_of_preservesHomology t _

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
