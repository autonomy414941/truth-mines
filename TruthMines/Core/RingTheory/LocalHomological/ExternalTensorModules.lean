module

public import TruthMines.Core.RingTheory.LocalHomological.ExternalTensor
public import TruthMines.Core.RingTheory.LocalHomological.RationalCanonicalModule
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Contraction

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open _root_.CategoryTheory ModuleCat Module IsLocalRing AugAlg
open scoped TensorProduct

section Free

variable (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

/-- External tensor products of finite free modules are the actual free
modules on the product of the index sets. -/
def extFreeIso (ι κ : Type) :
    extObj A B (ModuleCat.of A (ι →₀ A)) (ModuleCat.of B (κ →₀ B)) ≅
      ModuleCat.of (A ⊗[ℚ] B) (ι × κ →₀ A ⊗[ℚ] B) := by
  let e := (TensorProduct.congr (restrictionLinearEquiv A (ι →₀ A))
    (restrictionLinearEquiv B (κ →₀ B))).trans
      (finsuppTensorFinsupp ℚ ℚ A B ι κ)
  refine LinearEquiv.toModuleIso (?_ : extObj A B (ModuleCat.of A (ι →₀ A))
    (ModuleCat.of B (κ →₀ B)) ≃ₗ[A ⊗[ℚ] B] (ι × κ →₀ A ⊗[ℚ] B))
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c z
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [extS_mul]
      ext ⟨i,j⟩
      change e ((a • x) ⊗ₜ[ℚ] (b • y)) (i,j) = (a ⊗ₜ[ℚ] b) * e (x ⊗ₜ[ℚ] y) (i,j)
      simp [e,restrictionLinearEquiv,Algebra.TensorProduct.tmul_mul_tmul]
      rfl
    | add x y hx hy =>
      simp only [Equiv.toFun_as_coe,LinearEquiv.coe_toEquiv,RingHom.id_apply] at hx hy
      simp [smul_add,map_add,hx,hy]
  | add a b ha hb =>
    simp only [Equiv.toFun_as_coe,LinearEquiv.coe_toEquiv,RingHom.id_apply] at ha hb
    simp [add_smul,map_add,ha,hb]

end Free

variable (A B : AugAlg)

/-- The ordinary dual of a finite-dimensional tensor product, with its
standard multiplication action, is the external tensor of the duals. -/
def extCanonicalIso : extObj A B (rationalDualModule A) (rationalDualModule B) ≅
    rationalDualModule (A.tensor B) := by
  let e := (TensorProduct.congr (canonicalQEquiv A) (canonicalQEquiv B)).trans
    ((TensorProduct.dualDistribEquiv ℚ A B).trans (canonicalQEquiv (A.tensor B)).symm)
  refine LinearEquiv.toModuleIso (?_ : extObj A B (rationalDualModule A) (rationalDualModule B) ≃ₗ[A ⊗[ℚ] B]
    rationalDualModule (A.tensor B))
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c z
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [extS_mul]
      apply canonical_ext (A.tensor B)
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp [canEval]
      | tmul u v =>
        rw [canEval_smul]
        let D := canonicalQEquiv (A.tensor B)
        let f' : Module.Dual ℚ (A.tensor B) := TensorProduct.dualDistribEquiv ℚ A B
          (canonicalQEquiv A (a • x) ⊗ₜ[ℚ] canonicalQEquiv B (b • y))
        let g' : Module.Dual ℚ (A.tensor B) := TensorProduct.dualDistribEquiv ℚ A B
          (canonicalQEquiv A x ⊗ₜ[ℚ] canonicalQEquiv B y)
        change (D (D.symm f')) (show A.tensor B from u ⊗ₜ[ℚ] v) =
          (D (D.symm g')) (show A.tensor B from (u ⊗ₜ[ℚ] v) * (a ⊗ₜ[ℚ] b))
        rw [D.apply_symm_apply,D.apply_symm_apply]
        have ht : (show A.tensor B from (u ⊗ₜ[ℚ] v) * (a ⊗ₜ[ℚ] b)) =
            (show A.tensor B from (u*a) ⊗ₜ[ℚ] (v*b)) := Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
        rw [ht]
        rfl
      | add u v hu hv =>
        simp only [Equiv.toFun_as_coe,LinearEquiv.coe_toEquiv,RingHom.id_apply,canEval] at hu hv
        simp only [Equiv.toFun_as_coe,LinearEquiv.coe_toEquiv,RingHom.id_apply,canEval,map_add]
        rw [hu,hv]
    | add x y hx hy =>
      simp only [Equiv.toFun_as_coe,LinearEquiv.coe_toEquiv,RingHom.id_apply] at hx hy
      simp [smul_add,map_add,hx,hy]
  | add a b ha hb =>
    simp only [Equiv.toFun_as_coe,LinearEquiv.coe_toEquiv,RingHom.id_apply] at ha hb
    simp [add_smul,map_add,ha,hb]

/-- If the left map has image in the left radical, its external tensor
map has image in the radical of the product algebra. -/
theorem extMap_left_radical {M M' : ModuleCat A} {N N' : ModuleCat B}
    (f : M ⟶ M') (g : N ⟶ N')
    (hf : ∀ x, f x ∈ maximalIdeal A • (⊤ : Submodule A M'))
    (z : extObj A B M N) :
    extMap f g z ∈ maximalIdeal (A.tensor B) • (⊤ : Submodule (A.tensor B) (extObj A B M' N')) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [extMap_tmul]
    refine Submodule.smul_induction_on (hf x) ?_ ?_
    · intro r hr m hm
      have hmem : (r ⊗ₜ[ℚ] (1:B)) ∈ maximalIdeal (A.tensor B) := by
        rw [← (A.tensor B).ker_eq]
        change tensorAug A B (r ⊗ₜ[ℚ] (1:B))=0
        have h : A.ε r=0 := by simpa [← A.ker_eq] using hr
        simp [h]
      have h : (show (A.tensor B) from r ⊗ₜ[ℚ] (1:B)) •
          (show extObj A B M' N' from m ⊗ₜ[ℚ] g y) ∈
          maximalIdeal (A.tensor B) • (⊤ : Submodule (A.tensor B) (extObj A B M' N')) :=
        Submodule.smul_mem_smul hmem (Submodule.mem_top)
      rw [extS_mul A B M' N' r 1] at h
      simpa using h
    · intro u v hu hv
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ hu hv
  | add z w hz hw =>
    rw [map_add]
    exact Submodule.add_mem _ hz hw

/-- The corresponding right-radical assertion. -/
theorem extMap_right_radical {M M' : ModuleCat A} {N N' : ModuleCat B}
    (f : M ⟶ M') (g : N ⟶ N')
    (hg : ∀ x, g x ∈ maximalIdeal B • (⊤ : Submodule B N'))
    (z : extObj A B M N) :
    extMap f g z ∈ maximalIdeal (A.tensor B) • (⊤ : Submodule (A.tensor B) (extObj A B M' N')) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [extMap_tmul]
    refine Submodule.smul_induction_on (hg y) ?_ ?_
    · intro r hr m hm
      have hmem : ((1:A) ⊗ₜ[ℚ] r) ∈ maximalIdeal (A.tensor B) := by
        rw [← (A.tensor B).ker_eq]
        change tensorAug A B ((1:A) ⊗ₜ[ℚ] r)=0
        have h : B.ε r=0 := by simpa [← B.ker_eq] using hr
        simp [h]
      have h : (show (A.tensor B) from (1:A) ⊗ₜ[ℚ] r) •
          (show extObj A B M' N' from f x ⊗ₜ[ℚ] m) ∈
          maximalIdeal (A.tensor B) • (⊤ : Submodule (A.tensor B) (extObj A B M' N')) :=
        Submodule.smul_mem_smul hmem (Submodule.mem_top)
      rw [extS_mul A B M' N' 1 r] at h
      simpa using h
    · intro u v hu hv
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hu hv
  | add z w hz hw =>
    rw [map_add]
    exact Submodule.add_mem _ hz hw

/-- Vanishing after reduction modulo the maximal ideal. -/
theorem radical_map_residue_zero (R : Type) [CommRing R] [IsLocalRing R] {M N : ModuleCat R} (f : M ⟶ N)
    (hf : ∀ x, f x ∈ maximalIdeal R • (⊤ : Submodule R N)) :
    (FiniteMod.residueTensor (R:=R)).map f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a x =>
    change a ⊗ₜ[R] f x = 0
    have h := hf x
    rw [← LinearMap.ker_tensorProductMk] at h
    change (1:ResidueField R) ⊗ₜ[R] f x = 0 at h
    obtain ⟨r,hr⟩ := residue_surjective a
    rw [← hr]
    rw [← IsLocalRing.ResidueField.algebraMap_eq, ← mul_one (algebraMap R (ResidueField R) r), ← Algebra.smul_def]
    rw [← TensorProduct.smul_tmul',h,smul_zero]
  | add z w hz hw =>
    change ((FiniteMod.residueTensor (R:=R)).map f).hom (z+w) = 0
    rw [map_add]
    change ((FiniteMod.residueTensor (R:=R)).map f).hom z = 0 at hz
    change ((FiniteMod.residueTensor (R:=R)).map f).hom w = 0 at hw
    rw [hz,hw,add_zero]

end TruthMines.Core.RingTheory.LocalHomological
