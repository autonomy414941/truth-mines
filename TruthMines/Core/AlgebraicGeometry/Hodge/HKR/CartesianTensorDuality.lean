module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiHKRCohomology
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.LinearAlgebra.Contraction

/-! # Relative tensor / dual-tensor adjunction on a module site

Evaluation on a restricted chart is tested on scalar-extension generators
of the finite projective factor. The other two modules are unrestricted.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

universe u
variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (P : PresheafOfModulesOfCommRing.{u} R)
  (h : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison P e))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev tObj := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R)

private abbrev chartEval (B : PresheafOfModulesOfCommRing R) (U : Cᵒᵖ) :=
  dualTensorHom (R.obj U) (P.obj U) (B.obj U)

private lemma chartEval_res (B : PresheafOfModulesOfCommRing R) {U V : Cᵒᵖ}
    (e : U ⟶ V) (z : (tObj (dualPresheaf P h) B).obj U) (p : P.obj U) :
    chartEval P B V ((tObj (dualPresheaf P h) B).map e z) (P.map e p) =
      B.map e (chartEval P B U z p) := by
  let : IsIso (comparison P e) := h e
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y =>
    change Module.Dual (R.obj U) (P.obj U) at x
    change dualMove P e x (P.map e p) • B.map e y = B.map e (x p • y)
    rw [dualMove_on_image]
    exact (B.map_smul e (x p) y).symm

variable [∀ U, Module.Finite (R.obj U) (P.obj U)]
  [∀ U, Module.Projective (R.obj U) (P.obj U)]

private abbrev chartContract (B : PresheafOfModulesOfCommRing R) (U : Cᵒᵖ) :=
  dualTensorHomEquiv (R.obj U) (P.obj U) (B.obj U)

private def transposeOnChart {N B : PresheafOfModulesOfCommRing R}
    (s : tObj P N ⟶ B) (U : Cᵒᵖ) :
    N.obj U →ₗ[R.obj U] (tObj (dualPresheaf P h) B).obj U :=
  (chartContract P B U).symm.toLinearMap.comp (TensorProduct.curry (s.app U).hom).flip

private lemma eval_transpose {N B : PresheafOfModulesOfCommRing R}
    (s : tObj P N ⟶ B) (U : Cᵒᵖ) (x : N.obj U) (p : P.obj U) :
    chartEval P B U (transposeOnChart P h s U x) p = s.app U (p ⊗ₜ[R.obj U] x) := by
  change (chartContract P B U) ((chartContract P B U).symm _) p = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def presheafTranspose {N B : PresheafOfModulesOfCommRing R}
    (s : tObj P N ⟶ B) : N ⟶ tObj (dualPresheaf P h) B where
  app U := ModuleCat.ofHom (X := N.obj U) (Y := (tObj (dualPresheaf P h) B).obj U)
    (transposeOnChart P h s U)
  naturality := by
    intro U V e
    let : IsIso (comparison P e) := h e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change transposeOnChart P h s V (N.map e x) =
      (tObj (dualPresheaf P h) B).map e (transposeOnChart P h s U x)
    apply (chartContract P B V).injective
    apply linear_eq_of_image P e (B.obj V)
    intro p
    change chartEval P B V _ _ = chartEval P B V _ _
    rw [eval_transpose, chartEval_res, eval_transpose]
    exact PresheafOfModules.naturality_apply s e (p ⊗ₜ[R.obj U] x)

private def untransposeOnChart {N B : PresheafOfModulesOfCommRing R}
    (g : N ⟶ tObj (dualPresheaf P h) B) (U : Cᵒᵖ) :
    (tObj P N).obj U →ₗ[R.obj U] B.obj U :=
  TensorProduct.lift ((chartEval P B U).comp (g.app U).hom).flip

private def presheafUntranspose {N B : PresheafOfModulesOfCommRing R}
    (g : N ⟶ tObj (dualPresheaf P h) B) : tObj P N ⟶ B where
  app U := ModuleCat.ofHom (X := (tObj P N).obj U) (Y := B.obj U) (untransposeOnChart P h g U)
  naturality := by
    intro U V e
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p x
    change chartEval P B V (g.app V (N.map e x)) (P.map e p) =
      B.map e (chartEval P B U (g.app U x) p)
    exact (congrArg (fun z : (tObj (dualPresheaf P h) B).obj V => chartEval P B V z (P.map e p))
      (PresheafOfModules.naturality_apply g e x)).trans (chartEval_res P h B e (g.app U x) p)

/-- Natural tensor-Hom transposition in the category of presheaves of modules
for a cartesian finite projective factor, using its actual chart dual. -/
@[no_expose] def cartesianTensorHomEquiv (N B : PresheafOfModulesOfCommRing R) :
    ((tensorLeft P).obj N ⟶ B) ≃ (N ⟶ (tensorLeft (dualPresheaf P h)).obj B) where
  toFun := presheafTranspose P h
  invFun := presheafUntranspose P h
  left_inv s := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p x
    exact eval_transpose P h s U x p
  right_inv g := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (chartContract P B U).injective
    apply LinearMap.ext
    intro p
    exact eval_transpose P h (presheafUntranspose P h g) U x p

omit [∀ U, Module.Finite (R.obj U) (P.obj U)] [∀ U, Module.Projective (R.obj U) (P.obj U)] in
private lemma chartEval_post {B D : PresheafOfModulesOfCommRing R} (g : B ⟶ D)
    (U : Cᵒᵖ) (z : (tObj (dualPresheaf P h) B).obj U) (p : P.obj U) :
    chartEval P D U (((tensorLeft (dualPresheaf P h)).map g).app U z) p =
      g.app U (chartEval P B U z p) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y =>
    change Module.Dual (R.obj U) (P.obj U) at x
    change x p • (g.app U y) = g.app U (x p • y)
    exact ((g.app U).hom.map_smul (x p) y).symm

/-- The chartwise perfect pairing makes tensor by a finite projective
cartesian module left adjoint to tensor by its chartwise dual. -/
@[no_expose] def cartesianTensorAdjunction :
    tensorLeft P ⊣ tensorLeft (dualPresheaf P h) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := cartesianTensorHomEquiv P h
    homEquiv_naturality_left_symm := by
      intro A B D f g
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro p x
      rfl
    homEquiv_naturality_right := by
      intro N B D s g
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (chartContract P D U).injective
      apply LinearMap.ext
      intro p
      change chartEval P D U (transposeOnChart P h (s ≫ g) U x) p =
        chartEval P D U (((tensorLeft (dualPresheaf P h)).map g).app U (transposeOnChart P h s U x)) p
      rw [eval_transpose, chartEval_post, eval_transpose]
      rfl }

/-- Evaluation of the canonical tensor transpose on restricted charts.
This fixes the unit tensor used for the Hattori–Stallings trace of a
finite projective diagram. -/
theorem cartesianTranspose_apply {N B : PresheafOfModulesOfCommRing.{u} R}
    (s : (tensorLeft P).obj N ⟶ B) (U : Cᵒᵖ) (x : N.obj U) (p : P.obj U) :
    dualTensorHom (R.obj U) (P.obj U) (B.obj U)
        (((cartesianTensorHomEquiv P h N B s).app U) x) p =
      s.app U (p ⊗ₜ[R.obj U] x) :=
  eval_transpose P h s U x p

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
