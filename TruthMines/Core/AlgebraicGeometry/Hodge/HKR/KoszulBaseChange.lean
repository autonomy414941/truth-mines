module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulDifferential
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CovectorBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The coordinate specialization of covector base change

The scalar-extended coordinate exterior powers in the polynomial
diagonal resolution agree with the actual covector model over its
envelope. This specializes the homogeneous, basis-free base change.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u v w

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B]
  (I : Type w) [Fintype I] [DecidableEq I]

/-- The comparison of each scalar-extended coordinate exterior power
to the corresponding exterior power of coefficient vectors. -/
def coordinateExteriorBaseChange (n : ℕ) :
    Term A B I n ≃ₗ[B] (⋀[B]^n (I → B)) :=
  (exteriorBaseChange A B (I → A) n).trans (exteriorGeneratorEquiv (piScalarRight A B B I) n)

private theorem projection_extend (i : I) :
    (LinearMap.proj i : (I → B) →ₗ[B] B).comp
      (piScalarRight A B B I).toLinearMap = extendCovector B (LinearMap.proj i) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b v =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, piScalarRight_apply,
      piScalarRightHom_tmul, LinearMap.proj_apply, extendCovector_tmul, Algebra.smul_def]

private theorem coordinateExteriorBaseChange_projection (i : I) (n : ℕ) (b : B)
    (x : ⋀[A]^(n + 1) (I → A)) :
    coordinateExteriorBaseChange A B I n (b ⊗ₜ[A] contract (LinearMap.proj i) n x) =
      contract (LinearMap.proj i) n
        (coordinateExteriorBaseChange A B I (n + 1) (b ⊗ₜ[A] x)) := by
  let e := piScalarRight A B B I
  change exteriorPower.map n e.toLinearMap
      (exteriorBaseChange A B (I → A) n (b ⊗ₜ[A] contract (LinearMap.proj i) n x)) =
    contract (LinearMap.proj i) n (exteriorPower.map (n + 1) e.toLinearMap
      (exteriorBaseChange A B (I → A) (n + 1) (b ⊗ₜ[A] x)))
  have hTensor :
      AlgebraTensorModule.lTensor B B (contract (LinearMap.proj i) n) (b ⊗ₜ[A] x) =
        b ⊗ₜ[A] contract (LinearMap.proj i) n x := rfl
  rw [← hTensor, exteriorBaseChange_contract]
  have hCovector : (LinearMap.proj i : (I → B) →ₗ[B] B).comp e.toLinearMap =
      extendCovector B (LinearMap.proj i) := projection_extend A B I i
  rw [← hCovector]
  exact contract_map e.toLinearMap (LinearMap.proj i) n _

variable {A B I}

/-- Covector over the coefficient ring prescribed by the given coordinates. -/
def coordinateCovector (x : I → B) : (I → B) →ₗ[B] B :=
  ∑ i, x i • LinearMap.proj i

omit [DecidableEq I] in
private theorem contract_coordinateCovector (x : I → B) (n : ℕ)
    (z : ⋀[B]^(n + 1) (I → B)) :
    contract (coordinateCovector x) n z = ∑ i, x i • contract (LinearMap.proj i) n z := by
  apply Subtype.ext
  simp only [contract_coe, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coordinateCovector,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]

/-- The comparison intertwines the actual coordinate Koszul differential. -/
theorem coordinateExteriorBaseChange_differential (x : I → B) (n : ℕ)
    (z : Term A B I (n + 1)) :
    coordinateExteriorBaseChange A B I n (differential x n z) =
      contract (coordinateCovector x) n (coordinateExteriorBaseChange A B I (n + 1) z) := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul b w =>
    rw [differential_tmul, map_sum, contract_coordinateCovector]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (x i * b) ⊗ₜ[A] contract (LinearMap.proj i) n w =
      x i • (b ⊗ₜ[A] contract (LinearMap.proj i) n w) by rw [TensorProduct.smul_tmul', smul_eq_mul],
      map_smul, coordinateExteriorBaseChange_projection]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
