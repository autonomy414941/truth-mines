module

public import TruthMines.Core.Geometry.Hodge.HKR.CartesianTensorDuality
public import Mathlib.LinearAlgebra.Trace

/-! # The geometric trace for locally free coefficients

The trace uses the identity tensor of a finite projective module and
the actual evaluation of covectors, not a choice of frame or of
bases on the entire scheme. -/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open ZariskiHKR
universe u
variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (P : PresheafOfModulesOfCommRing.{u} R)
variable (h : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison P e))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The evaluation on the actual dual presheaf. -/
def coefficientEvaluation :
    dualPresheaf P h ⊗ P ⟶ 𝟙_ (PresheafOfModulesOfCommRing.{u} R) where
  app U := ModuleCat.ofHom (X := (dualPresheaf P h ⊗ P).obj U)
    (Y := (𝟙_ (PresheafOfModulesOfCommRing R)).obj U) (contractLeft (R.obj U) (P.obj U))
  naturality {U V} e := by
    let := h e
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro φ p
    exact dualMove_on_image P e φ p

variable [∀ U, Module.Finite (R.obj U) (P.obj U)]
  [∀ U, Module.Projective (R.obj U) (P.obj U)]

/-- Coevaluation is the transpose of the right unit isomorphism.
In a chart the section at one represents the identity on the bundle. -/
def coefficientCoevaluation :
    𝟙_ (PresheafOfModulesOfCommRing.{u} R) ⟶ dualPresheaf P h ⊗ P :=
  cartesianTensorHomEquiv P h _ _ (ρ_ P).hom

theorem coefficientCoevaluation_one (U : Cᵒᵖ) :
    dualTensorHomEquiv (R.obj U) (P.obj U) (P.obj U)
      ((coefficientCoevaluation P h).app U (1 : R.obj U)) = LinearMap.id := by
  ext p
  have hp := cartesianTranspose_apply P h (ρ_ P).hom U (1 : R.obj U) p
  exact hp.trans (one_smul (R.obj U) p)

/-- Contract the two coefficient factors in a kernel-valued endomorphism
after interchanging the value sheaf with the dual factor. -/
def coefficientContraction (N : PresheafOfModulesOfCommRing.{u} R) :
    dualPresheaf P h ⊗ (N ⊗ P) ⟶ N :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ P) ≫ (α_ _ _ _).hom ≫
    (N ◁ coefficientEvaluation P h) ≫ (ρ_ N).hom

/-- The coefficient-valued trace of an actual bundle morphism. -/
def coefficientTrace {N : PresheafOfModulesOfCommRing.{u} R} (t : P ⟶ N ⊗ P) :
    𝟙_ (PresheafOfModulesOfCommRing.{u} R) ⟶ N :=
  coefficientCoevaluation P h ≫ (dualPresheaf P h ◁ t) ≫ coefficientContraction P h N

/-- On an arbitrary finite projective chart the scalar-valued
categorical trace is the contraction of the tensor representing the
endomorphism. This remains valid even if the module has no basis. -/
theorem coefficientTrace_projectiveChart (t : P ⟶ P) (U : Cᵒᵖ) :
    (coefficientTrace P h (t ≫ (λ_ P).inv)).app U (1 : R.obj U) =
      contractLeft (R.obj U) (P.obj U)
        ((dualTensorHomEquiv (R.obj U) (P.obj U) (P.obj U)).symm (t.app U).hom) := by
  let O := R.obj U
  let V := P.obj U
  let u : Module.Dual O V ⊗[O] V := (coefficientCoevaluation P h).app U (1 : O)
  let v := (t.app U).hom
  have idu : dualTensorHom O V V u = LinearMap.id := coefficientCoevaluation_one P h U
  have hv : v.lTensor (Module.Dual O V) u = (dualTensorHomEquiv O V V).symm v := by
    apply (dualTensorHomEquiv O V V).injective
    rw [LinearEquiv.apply_symm_apply]
    change dualTensorHom O V V (v.lTensor _ u) = v
    have z := DFunLike.congr_fun (dualTensorHom_comp_lTensor (R := O) (M := V) v) u
    change dualTensorHom O V V (v.lTensor _ u) = v.comp (dualTensorHom O V V u) at z
    rw [idu, LinearMap.comp_id] at z
    exact z
  rw [← hv]
  change (coefficientContraction P h _).app U
    (((dualPresheaf P h ◁ (t ≫ (λ_ P).inv)).app U) u) = _
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul φ p =>
    change φ (v p) • (1 : O) = φ (v p)
    exact mul_one _

/-- On each free chart the preceding projective trace is literally
the standard linear trace; freeness is needed only for this Mathlib
identification and is not an assumption on the entire bundle. -/
theorem coefficientTrace_freeChart (t : P ⟶ P) (U : Cᵒᵖ)
    [Module.Free (R.obj U) (P.obj U)] :
    (coefficientTrace P h (t ≫ (λ_ P).inv)).app U (1 : R.obj U) =
      LinearMap.trace (R.obj U) (P.obj U) (t.app U).hom := by
  rw [coefficientTrace_projectiveChart, LinearMap.trace_eq_contract']
  rfl

omit [∀ U, Module.Finite (R.obj U) (P.obj U)] [∀ U, Module.Projective (R.obj U) (P.obj U)] in
/-- The trace contraction commutes with all morphisms of value
presheaves; this allows its application to complexes of values. -/
theorem coefficientContraction_naturality {N N' : PresheafOfModulesOfCommRing.{u} R}
    (t : N ⟶ N') :
    (dualPresheaf P h ◁ (t ▷ P)) ≫ coefficientContraction P h N' =
      coefficientContraction P h N ≫ t := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro φ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul n p =>
    change (show Module.Dual (R.obj U) (P.obj U) from φ) p • t.app U n =
      t.app U ((show Module.Dual (R.obj U) (P.obj U) from φ) p • n)
    exact ((t.app U).hom.map_smul _ _).symm

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
