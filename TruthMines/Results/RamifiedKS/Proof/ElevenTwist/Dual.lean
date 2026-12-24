module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Uniform

/-!
# Transpose and the dual weight-one complex structure

The Tate twist on the dual puts the negative transpose on its
realification. Base change is the natural map given by evaluation.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open scoped TensorProduct

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)} {K : Module.End ℝ (ℝ ⊗[ℚ] Y)}


open Module

def Compatible (J : End ℝ (ℝ ⊗[ℚ] X)) (K : End ℝ (ℝ ⊗[ℚ] Y)) (f : X →ₗ[ℚ] Y) : Prop :=
  ∀ u, f.baseChange ℝ (J u) = K (f.baseChange ℝ u)

theorem Compatible.comp {Z : Type} [AddCommGroup Z] [Module ℚ Z]
    {L : End ℝ (ℝ ⊗[ℚ] Z)} {f : X →ₗ[ℚ] Y} {g : Y →ₗ[ℚ] Z}
    (hg : Compatible K L g) (hf : Compatible J K f) :
    Compatible J L (g ∘ₗ f) := by
  intro x
  rw [LinearMap.baseChange_comp,LinearMap.comp_apply,hf,hg,LinearMap.comp_apply]

theorem Compatible.add {f g : X →ₗ[ℚ] Y} (hf : Compatible J K f) (hg : Compatible J K g) :
    Compatible J K (f+g) := by
  intro x
  rw [LinearMap.baseChange_add,LinearMap.add_apply,hf,hg,LinearMap.add_apply,map_add]

theorem Compatible.smul {f : X →ₗ[ℚ] Y} (hf : Compatible J K f) (a : ℚ) :
    Compatible J K (a • f) := by
  intro x
  rw [LinearMap.baseChange_smul,LinearMap.smul_apply,hf,LinearMap.smul_apply,map_rat_smul]

theorem realify (X : Type) [AddCommGroup X] [Module ℚ X] :
    IsBaseChange ℝ (TensorProduct.mk ℚ ℝ X 1) :=
  IsBaseChange.of_equiv (LinearEquiv.refl ℝ _) (fun _ => rfl)

variable [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]

def dualReal (X : Type) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X] :
    (ℝ ⊗[ℚ] Dual ℚ X) ≃ₗ[ℝ] Dual ℝ (ℝ ⊗[ℚ] X) :=
  (realify X).toDualBaseChange

theorem dualReal_map (f : X →ₗ[ℚ] Y) (u : ℝ ⊗[ℚ] Dual ℚ Y) (v : ℝ ⊗[ℚ] X) :
    dualReal X (f.dualMap.baseChange ℝ u) v =
      dualReal Y u (f.baseChange ℝ v) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply,hx,hy]
  | tmul c y =>
    apply LinearMap.congr_fun (show dualReal X (f.dualMap.baseChange ℝ (c ⊗ₜ[ℚ] y)) =
      (dualReal Y (c ⊗ₜ[ℚ] y)).comp (f.baseChange ℝ) from ?_)
    apply (realify X).algHom_ext
    intro x
    change dualReal X _ ((1 : ℝ) ⊗ₜ[ℚ] x) =
      dualReal Y (c ⊗ₜ[ℚ] y) (f.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x))
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    exact ((realify X).toDualBaseChange_tmul c (f.dualMap y) x).trans
      ((realify Y).toDualBaseChange_tmul c y (f x)).symm

def dualJ (J : End ℝ (ℝ ⊗[ℚ] X)) : End ℝ (ℝ ⊗[ℚ] Dual ℚ X) :=
  (dualReal X).symm.toLinearMap ∘ₗ (-J.dualMap) ∘ₗ (dualReal X).toLinearMap

theorem dualJ_apply (J : End ℝ (ℝ ⊗[ℚ] X))
    (u : ℝ ⊗[ℚ] Dual ℚ X) (x : ℝ ⊗[ℚ] X) :
    dualReal X (dualJ J u) x = -dualReal X u (J x) := by
  change dualReal X ((dualReal X).symm _) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem dualJ_sq (h : ∀ x, J (J x) = -x) (u : ℝ ⊗[ℚ] Dual ℚ X) :
    dualJ J (dualJ J u) = -u := by
  apply (dualReal X).injective
  apply LinearMap.ext
  intro x
  rw [dualJ_apply,dualJ_apply,h,map_neg,map_neg,LinearMap.neg_apply,neg_neg]

theorem Compatible.dual {f : X →ₗ[ℚ] Y} (hf : Compatible J K f) :
    Compatible (dualJ K) (dualJ J) f.dualMap := by
  intro u
  apply (dualReal X).injective
  apply LinearMap.ext
  intro x
  rw [dualReal_map,dualJ_apply,dualJ_apply,dualReal_map,hf]

end

end TruthMines.ElevenTwist
