module

public import TruthMines.Core.Geometry.Hodge.HKR.KoszulDifferential
public import TruthMines.Core.Geometry.Hodge.HKR.KoszulFunctoriality
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of the native Koszul differential

The coordinate model with scalar-extended exterior powers is isomorphic
to the ordinary covector complex over the new coefficient ring. The
comparison uses the ambient exterior-algebra base change and retains the
contraction, not just the underlying free modules.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct TruthMines.Core.Geometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u v w

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B]
  (I : Type w) [Fintype I] [DecidableEq I]

private def ambientExtend : ExteriorAlgebra A (I → A) →ₐ[A] ExteriorAlgebra B (I → B) :=
  (((ExteriorAlgebra.map (piScalarRight A B B I).toLinearMap).comp
    (ExteriorAlgebra.baseChangeEquiv A (I → A) B).toAlgHom).restrictScalars A).comp
      Algebra.TensorProduct.includeRight

private theorem ambientExtend_ι (v : I → A) :
    ambientExtend A B I (ExteriorAlgebra.ι A v) =
      ExteriorAlgebra.ι B (fun i => algebraMap A B (v i)) := by
  change ExteriorAlgebra.map (piScalarRight A B B I).toLinearMap
    (ExteriorAlgebra.baseChangeEquiv A (I → A) B (1 ⊗ₜ[A] ExteriorAlgebra.ι A v)) = _
  rw [ExteriorAlgebra.baseChangeEquiv_apply, ExteriorAlgebra.map_apply_ι]
  congr 1
  funext i
  simp [piScalarRight_apply, Algebra.smul_def]

private theorem ambientExtend_ιMulti (n : ℕ) (v : Fin n → (I → A)) :
    ambientExtend A B I (ExteriorAlgebra.ιMulti A n v) =
      ExteriorAlgebra.ιMulti B n (fun j i => algebraMap A B (v j i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, ambientExtend_ι, ih,
      ExteriorAlgebra.ιMulti_succ_apply]
    rfl

private theorem ambientExtend_contract (i : I) (x : ExteriorAlgebra A (I → A)) :
    ambientExtend A B I (ambientContract (LinearMap.proj i) x) =
      ambientContract (LinearMap.proj i) (ambientExtend A B I x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero,
      (ambientExtend A B I).commutes, IsScalarTower.algebraMap_apply A B,
      CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    change ambientExtend A B I
        (ambientContract (LinearMap.proj i) (ExteriorAlgebra.ι A m * x)) =
      ambientContract (LinearMap.proj i) (ambientExtend A B I (ExteriorAlgebra.ι A m * x))
    simp only [ambientContract_mul, map_mul, map_sub, map_smul,
      ambientExtend_ι, LinearMap.proj_apply, hx]
    rw [Algebra.smul_def (R := A), Algebra.smul_def (R := B),
      IsScalarTower.algebraMap_apply A B]

variable [LinearOrder I]

/-- Canonical base change of each coordinate exterior power. -/
def coordinateExteriorBaseChange (n : ℕ) :
    Term A B I n ≃ₗ[B] (⋀[B]^n (I → B)) :=
  (((Pi.basisFun A I).exteriorPower n).baseChange B).equiv
    ((Pi.basisFun B I).exteriorPower n) (Equiv.refl _)

private theorem coordinateExteriorBaseChange_one (n : ℕ) (x : ⋀[A]^n (I → A)) :
    (coordinateExteriorBaseChange A B I n (1 ⊗ₜ[A] x) : ExteriorAlgebra B (I → B)) =
      ambientExtend A B I x := by
  let L : (⋀[A]^n (I → A)) →ₗ[A] ExteriorAlgebra B (I → B) :=
    (((⋀[B]^n (I → B)).subtype.comp
      (coordinateExteriorBaseChange A B I n).toLinearMap).restrictScalars A).comp
      (TensorProduct.mk A B _ 1)
  let H : (⋀[A]^n (I → A)) →ₗ[A] ExteriorAlgebra B (I → B) :=
    (ambientExtend A B I).toLinearMap.comp (⋀[A]^n (I → A)).subtype
  have heq : L = H := by
    apply ((Pi.basisFun A I).exteriorPower n).ext
    intro s
    change ((coordinateExteriorBaseChange A B I n
      (1 ⊗ₜ[A] (Pi.basisFun A I).exteriorPower n s) : (⋀[B]^n (I → B))) :
        ExteriorAlgebra B (I → B)) =
      ambientExtend A B I ((Pi.basisFun A I).exteriorPower n s : (⋀[A]^n (I → A)))
    unfold coordinateExteriorBaseChange
    rw [← Module.Basis.baseChange_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
    simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe]
    unfold ExteriorAlgebra.ιMulti_family
    rw [ambientExtend_ιMulti]
    congr 1
    funext j i
    simp only [Function.comp_apply, Pi.basisFun_apply, Pi.single_apply]
    split_ifs <;> simp
  exact LinearMap.congr_fun heq x

private theorem coordinateExteriorBaseChange_tmul (n : ℕ) (b : B)
    (x : ⋀[A]^n (I → A)) :
    (coordinateExteriorBaseChange A B I n (b ⊗ₜ[A] x) : ExteriorAlgebra B (I → B)) =
      b • ambientExtend A B I x := by
  rw [show b ⊗ₜ[A] x = b • (1 ⊗ₜ[A] x) by simp [TensorProduct.smul_tmul'],
    map_smul, SetLike.val_smul, coordinateExteriorBaseChange_one]

variable {A B I}

/-- Covector over the full coefficient ring prescribed by the coordinate generators. -/
def coordinateCovector (x : I → B) : (I → B) →ₗ[B] B :=
  ∑ i, x i • LinearMap.proj i

omit [LinearOrder I] [DecidableEq I] in
private theorem ambientContract_coordinateCovector (x : I → B)
    (z : ExteriorAlgebra B (I → B)) :
    ambientContract (coordinateCovector x) z =
      ∑ i, x i • ambientContract (LinearMap.proj i) z := by
  simp [coordinateCovector, LinearMap.sum_apply]

/-- The comparison intertwines the actual differentials, including signs
in characteristic two. -/
theorem coordinateExteriorBaseChange_differential (x : I → B) (n : ℕ)
    (z : Term A B I (n + 1)) :
    coordinateExteriorBaseChange A B I n (differential x n z) =
      contract (coordinateCovector x) n (coordinateExteriorBaseChange A B I (n + 1) z) := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul b w =>
    apply Subtype.ext
    simp only [differential_tmul, map_sum, AddSubmonoidClass.coe_finsetSum,
      coordinateExteriorBaseChange_tmul, contract_coe, map_smul, ambientExtend_contract]
    rw [ambientContract_coordinateCovector, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [smul_smul, mul_comm b (x i)])

/-- The degree-zero coordinate comparison sends a pure tensor to the
product of its scalar and the image of the ordinary exterior scalar. -/
theorem coordinateExteriorBaseChange_zero (b : B) (z : ⋀[A]^0 (I → A)) :
    exteriorPower.zeroEquiv B (I → B)
        (coordinateExteriorBaseChange A B I 0 (b ⊗ₜ[A] z)) =
      b * algebraMap A B (exteriorPower.zeroEquiv A (I → A) z) := by
  let F : (⋀[A]^0 (I → A)) →ₗ[A] B :=
    (((exteriorPower.zeroEquiv B (I → B)).toLinearMap.comp
      (coordinateExteriorBaseChange A B I 0).toLinearMap).restrictScalars A).comp
        (TensorProduct.mk A B _ b)
  let G : (⋀[A]^0 (I → A)) →ₗ[A] B :=
    ((LinearMap.mulLeft B b).restrictScalars A).comp
      ((Algebra.linearMap A B).comp (exteriorPower.zeroEquiv A (I → A)).toLinearMap)
  have hh : F = G := by
    apply exteriorPower.linearMap_ext
    ext v
    have h1 : coordinateExteriorBaseChange A B I 0 (b ⊗ₜ[A] exteriorPower.ιMulti A 0 v) =
        b • exteriorPower.ιMulti B 0 (fun j i => algebraMap A B (v j i)) := by
      apply Subtype.ext
      simp only [coordinateExteriorBaseChange_tmul, exteriorPower.ιMulti_apply_coe,
        ambientExtend_ιMulti, SetLike.val_smul]
    change exteriorPower.zeroEquiv B (I → B)
      (coordinateExteriorBaseChange A B I 0 (b ⊗ₜ[A] exteriorPower.ιMulti A 0 v)) =
        b * algebraMap A B (exteriorPower.zeroEquiv A (I → A) (exteriorPower.ιMulti A 0 v))
    simp [h1, exteriorPower.zeroEquiv_ιMulti]
  exact LinearMap.congr_fun hh z

end TruthMines.Core.Geometry.Hodge.Hochschild
