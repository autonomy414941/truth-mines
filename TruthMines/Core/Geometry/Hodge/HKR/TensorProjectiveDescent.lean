module

public import TruthMines.Core.Geometry.Hodge.HKR.ZariskiHKRSheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Descent for a finite projective chart module tensored with arbitrary coefficients

The coefficient sheaf is not assumed quasi-coherent. Only the first factor
has finite projective fibers and invertible scalar-extension comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR

universe u
variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (P Q T : PresheafOfModulesOfCommRing.{u} R)

private abbrev tens := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def tensMove {A U : Cᵒᵖ} (e : A ⟶ U) [IsIso (comparison P e)]
    (a : P.obj A ⟶ Q.obj A) :
    (tens P T).obj U →ₗ[R.obj U] (tens Q T).obj U :=
  (extensionAt P Q e a).hom.rTensor _

private lemma tensMove_tmul {A U : Cᵒᵖ} (e : A ⟶ U) [IsIso (comparison P e)]
    (a : P.obj A ⟶ Q.obj A) (x : P.obj U) (t : T.obj U) :
    tensMove P Q T e a (x ⊗ₜ[R.obj U] t) = (extensionAt P Q e a x) ⊗ₜ[R.obj U] t := rfl

private lemma tensMove_natural {A U V : Cᵒᵖ} (e : A ⟶ U) (g : U ⟶ V)
    [IsIso (comparison P e)] [IsIso (comparison P (e ≫ g))]
    (a : P.obj A ⟶ Q.obj A) (z : (tens P T).obj U) :
    (tens Q T).map g (tensMove P Q T e a z) =
      tensMove P Q T (e ≫ g) a ((tens P T).map g z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change (Q.map g (extensionAt P Q e a x)) ⊗ₜ[R.obj V] (T.map g y) =
      (extensionAt P Q (e ≫ g) a (P.map g x)) ⊗ₜ[R.obj V] (T.map g y)
    rw [extensionAt_natural P Q e g a x]

private lemma tensMove_split {A U : Cᵒᵖ} (e : A ⟶ U)
    [IsIso (comparison P e)] [IsIso (comparison Q e)]
    (a : P.obj A ⟶ Q.obj A) (b : Q.obj A ⟶ P.obj A) (h : a ≫ b = 𝟙 _)
    (z : (tens P T).obj U) : tensMove Q P T e b (tensMove P Q T e a z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rw [tensMove_tmul, tensMove_tmul, extensionAt_split P Q e a b h x]

private def powerTensorIso (n : ℕ) (U : Cᵒᵖ) :
    (tens (powerModules n) T).obj U ≃ₗ[R.obj U] (Fin n → T.obj U) :=
  (TensorProduct.comm (R.obj U) (Fin n → R.obj U) (T.obj U)).trans
    (TensorProduct.piScalarRight (R.obj U) (R.obj U) (T.obj U) (Fin n))

private lemma powerTensorIso_tmul (n : ℕ) (U : Cᵒᵖ) (a : (powerModules (R := R) n).obj U)
    (t : T.obj U) (j : Fin n) : powerTensorIso T n U (a ⊗ₜ[R.obj U] t) j = a j • t := by
  change TensorProduct.piScalarRight (R.obj U) (R.obj U) (T.obj U) (Fin n)
    (t ⊗ₜ[R.obj U] (a : Fin n → R.obj U)) j = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

private lemma powerTensorIso_natural (n : ℕ) {U V : Cᵒᵖ} (g : U ⟶ V)
    (z : (tens (powerModules n) T).obj U) (j : Fin n) :
    powerTensorIso T n V ((tens (powerModules n) T).map g z) j =
      T.map g (powerTensorIso T n U z j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y =>
    change powerTensorIso T n V ((powerModules n).map g x ⊗ₜ[R.obj V] T.map g y) j = _
    rw [powerTensorIso_tmul, powerTensorIso_tmul]
    exact (T.map_smul g (x j) y).symm

/-- Tensoring by a cartesian finite projective chart diagram preserves the
sheaf condition, even for coefficients without any scalar-extension property. -/
theorem tensor_isSheaf_of_projective (J : GrothendieckTopology C)
    (hP : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison P e))
    (hp : ∀ U, Module.Finite (R.obj U) (P.obj U))
    (hp' : ∀ U, Module.Projective (R.obj U) (P.obj U))
    (hT : Presheaf.IsSheaf J T.presheaf) :
    Presheaf.IsSheaf J (PresheafOfModulesOfCommRing.Monoidal.tensorObj P T).presheaf := by
  let TP := (tens P T).presheaf ⋙ forget AddCommGrpCat
  let N := T.presheaf ⋙ forget AddCommGrpCat
  have hN : Presheaf.IsSheaf J N :=
    Presheaf.isSheaf_comp_of_isSheaf J T.presheaf (forget AddCommGrpCat) hT
  apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat)).mpr
  apply (isSheaf_iff_isSheaf_of_type J TP).mpr
  intro X S hS
  let := hp (op X)
  let := hp' (op X)
  obtain ⟨n, a, b, hab⟩ := exists_chartPowerRetract P (op X)
  let Q : PresheafOfModulesOfCommRing R := powerModules n
  letI (U V : Cᵒᵖ) (e : U ⟶ V) : IsIso (comparison P e) := hP e
  letI (U V : Cᵒᵖ) (e : U ⟶ V) : IsIso (comparison Q e) := powerModules_comparison_iso n e
  refine isSheafFor_ofOverRetract (isSheafFor_pointwisePower (hN.isSheafFor S hS) (Fin n))
    (fun {_} e z => powerTensorIso T n _ (tensMove P Q T e.op a z))
    (fun {_} e z => tensMove Q P T e.op b ((powerTensorIso T n _).symm z)) ?_ ?_ ?_
  · intro U V e g z
    funext j
    change powerTensorIso T n _ (tensMove P Q T (e.op ≫ g.op) a ((tens P T).map g.op z)) j = _
    rw [← tensMove_natural, powerTensorIso_natural]
    rfl
  · intro U V e g z
    change tensMove Q P T (e.op ≫ g.op) b ((powerTensorIso T n _).symm (fun j => T.map g.op (z j))) =
      (tens P T).map g.op (tensMove Q P T e.op b ((powerTensorIso T n _).symm z))
    rw [tensMove_natural]
    congr 1
    apply (powerTensorIso T n _).injective
    ext j
    rw [LinearEquiv.apply_symm_apply, powerTensorIso_natural, LinearEquiv.apply_symm_apply]
  · intro U e z
    change tensMove Q P T e.op b ((powerTensorIso T n _).symm
      (powerTensorIso T n _ (tensMove P Q T e.op a z))) = z
    exact (congrArg (tensMove Q P T e.op b) ((powerTensorIso T n _).symm_apply_apply _)).trans
      (tensMove_split P Q T e.op a b hab z)

end TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR
