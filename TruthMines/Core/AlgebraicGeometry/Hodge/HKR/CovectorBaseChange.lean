module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorBaseChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulFunctoriality
public import Mathlib.Algebra.Module.Projective

/-!
# Base change of the covector and the Koszul differential

Extend the actual linear covector. On homogeneous components the
exterior base-change equivalence commutes with Clifford contraction.
The exterior powers of a projective generator module are projective.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u v w

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B]
  {M : Type w} [AddCommGroup M] [Module A M]

/-- Extend a linear covector along the indicated coefficient algebra. -/
def extendCovector (f : M →ₗ[A] A) : B ⊗[A] M →ₗ[B] B :=
  (AlgebraTensorModule.rid A B B).toLinearMap.comp (AlgebraTensorModule.lTensor B B f)

@[simp] theorem extendCovector_tmul (f : M →ₗ[A] A) (b : B) (m : M) :
    extendCovector B f (b ⊗ₜ[A] m) = algebraMap A B (f m) * b := by
  simp only [extendCovector, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AlgebraTensorModule.lTensor_tmul, AlgebraTensorModule.rid_tmul, Algebra.smul_def]

theorem ambientExteriorExtension_contract (f : M →ₗ[A] A) (z : ExteriorAlgebra A M) :
    ambientExteriorExtension A B M (ambientContract f z) =
      ambientContract (extendCovector B f) (ambientExteriorExtension A B M z) := by
  let E := ambientExteriorExtension A B M
  change E (ambientContract f z) = ambientContract (extendCovector B f) (E z)
  induction z using CliffordAlgebra.left_induction with
  | algebraMap a =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, E.commutes,
      IsScalarTower.algebraMap_apply A B, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    change E (ambientContract f (ExteriorAlgebra.ι A m * x)) =
      ambientContract (extendCovector B f) (E (ExteriorAlgebra.ι A m * x))
    have he : E (ExteriorAlgebra.ι A m) = ExteriorAlgebra.ι B ((1 : B) ⊗ₜ[A] m) :=
      ambientExteriorExtension_ι A B M m
    simp only [ambientContract_mul, map_mul, map_sub, map_smul, he, extendCovector_tmul,
      mul_one, hx]
    rw [Algebra.smul_def (R := A), Algebra.smul_def (R := B),
      IsScalarTower.algebraMap_apply A B]

/-- The homogeneous Koszul comparison is compatible with extension of
its differential, on the actual tensor-extended term. -/
theorem exteriorBaseChange_contract (f : M →ₗ[A] A) (n : ℕ)
    (z : B ⊗[A] (⋀[A]^(n + 1) M)) :
    exteriorBaseChange A B M n (AlgebraTensorModule.lTensor B B (contract f n) z) =
      contract (extendCovector B f) n (exteriorBaseChange A B M (n + 1) z) := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul b w =>
    apply Subtype.ext
    simp only [AlgebraTensorModule.lTensor_tmul, exteriorBaseChange_tmul_coe, contract_coe,
      map_smul, ambientExteriorExtension_contract]

/-- An equivalence of generator modules induces an equivalence in each exterior degree. -/
def exteriorGeneratorEquiv {W : Type*} [AddCommGroup W] [Module A W]
    (e : M ≃ₗ[A] W) (n : ℕ) : (⋀[A]^n M) ≃ₗ[A] (⋀[A]^n W) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap) (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

variable (A M) in
/-- Exterior powers preserve projectivity, since the exterior functor
preserves the retraction of a free module onto a projective summand. -/
theorem exteriorPower_projective [Module.Projective A M] (n : ℕ) :
    Module.Projective A (⋀[A]^n M) := by
  obtain ⟨F, hF₁, hF₂, hF₃, i, p, h⟩ := Module.Projective.iff_split.mp
    (inferInstance : Module.Projective A M)
  let : AddCommGroup F := Module.addCommMonoidToAddCommGroup A
  exact Module.Projective.of_split (exteriorPower.map n i) (exteriorPower.map n p)
    (by rw [← exteriorPower.map_comp, h, exteriorPower.map_id])

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
