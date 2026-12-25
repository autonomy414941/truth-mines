/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.SemilinearDeterminant
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.FixedQuotientDeterminant
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm

/-!
# Determinant identity for the true twisted matrix adjoint

The ordinary adjoint acts on the actual matrix Lie algebra by
conjugation. The cyclicly twisted adjoint adds the coefficient
automorphism. Its full cyclic power is the adjoint of the native ordered
norm, so the determinant transfer applies to this very tangent space.
-/

@[expose] public section
noncomputable section

open Matrix Module
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F : Type*} [Field F] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "M" => Matrix (Fin n) (Fin n) F

/-- Ordinary conjugation on the actual matrix Lie algebra. -/
def matrixAdjoint (g : B) : End F M :=
  (LinearMap.mulRight F g⁻¹.val).comp (LinearMap.mulLeft F g.val)

@[simp] theorem matrixAdjoint_apply (g : B) (X : M) :
    matrixAdjoint g X = g.val * X * g⁻¹.val := rfl

private def flatMatrix : M ≃ₗ[F] (Fin n × Fin n → F) where
  toFun x p := x p.1 p.2
  invFun x i j := x (i,j)
  left_inv _ := rfl
  right_inv := by intro x; funext p; rcases p with ⟨i,j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def adjointCoefficient (g : B) : Matrix (Fin n × Fin n) (Fin n × Fin n) F :=
  fun i j => g.val i.1 j.1 * g⁻¹.val j.2 i.2

private theorem flatMatrix_adjoint (g : B) (X : M) :
    flatMatrix (matrixAdjoint g X) = (adjointCoefficient g).mulVec (flatMatrix X) := by
  funext p
  rcases p with ⟨i,j⟩
  change (g.val * X * g⁻¹.val) i j =
    ∑ p : Fin n × Fin n, (g.val i p.1 * g⁻¹.val p.2 j) * X p.1 p.2
  simp only [Matrix.mul_apply,Finset.sum_mul,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

private theorem det_matrixAdjoint_sub (g : B) (z : F) :
    (LinearMap.id - z • matrixAdjoint g).det = (1-z • adjointCoefficient g).det := by
  let e := flatMatrix (F:=F) (n:=n)
  have h : e.toLinearMap ∘ₗ (LinearMap.id-z • matrixAdjoint g) ∘ₗ e.symm.toLinearMap =
      (1-z • adjointCoefficient g).toLin' := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.smul_apply,map_sub,map_smul]
    change e (e.symm x) - z • e (matrixAdjoint g (e.symm x)) = _
    rw [e.apply_symm_apply,show e (matrixAdjoint g (e.symm x)) =
      (adjointCoefficient g).mulVec x by
        have := flatMatrix_adjoint g (e.symm x)
        change e (matrixAdjoint g (e.symm x)) = (adjointCoefficient g).mulVec (e (e.symm x)) at this
        rwa [e.apply_symm_apply] at this]
    rw [map_sub,map_smul,Matrix.toLin'_one,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply]
    rfl
  rw [← LinearMap.det_conj _ e,h,LinearMap.det_toLin']

variable {E : Type*} [Field E] [Algebra F E]
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "ME" => Matrix (Fin n) (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

/-- Adjoint determinant over the scalar extension is the ordinary
base-field adjoint determinant under the scalar embedding. -/
theorem det_matrixAdjoint_map (u : B) (z : F) :
    (LinearMap.id - algebraMap F E z • matrixAdjoint (φ u)).det =
      algebraMap F E ((LinearMap.id - z • matrixAdjoint u).det) := by
  rw [det_matrixAdjoint_sub,det_matrixAdjoint_sub,RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [adjointCoefficient,h,Matrix.GeneralLinearGroup.map,
    Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> rw [Algebra.smul_def]

/-- Coefficientwise cyclic automorphism on actual matrices as a
fixed-field linear map. -/
def matrixCoefficientLinear (σ : Gal(E/F)) : End F ME where
  toFun X := X.map σ.toRingHom
  map_add' X Y := by ext i j; exact map_add σ (X i j) (Y i j)
  map_smul' a X := by
    ext i j
    change σ (a • X i j) = a • σ (X i j)
    rw [Algebra.smul_def,map_mul,σ.commutes,Algebra.smul_def]

/-- The actual twisted adjoint (coefficient action, then conjugation). -/
def twistedAdjoint (σ : Gal(E/F)) (δ : G) : End F ME :=
  (matrixAdjoint δ).restrictScalars F ∘ₗ matrixCoefficientLinear σ

@[simp] theorem twistedAdjoint_apply (σ : Gal(E/F)) (δ : G) (X : ME) :
    twistedAdjoint σ δ X = δ.val * X.map σ.toRingHom * δ⁻¹.val := rfl

theorem twistedAdjoint_semilinear (σ : Gal(E/F)) (δ : G) (a : E) (X : ME) :
    twistedAdjoint σ δ (a • X) = σ a • twistedAdjoint σ δ X := by
  have hm : (a • X).map σ.toRingHom = σ a • X.map σ.toRingHom := by
    ext i j
    change σ (a * X i j) = σ a * σ (X i j)
    exact map_mul σ _ _
  rw [twistedAdjoint_apply,twistedAdjoint_apply,hm,Matrix.mul_smul,Matrix.smul_mul]

/-- Every power agrees with the adjoint of the actual ordered partial norm
followed by the corresponding power of the coefficient action. -/
theorem twistedAdjoint_pow_apply (σ : Gal(E/F)) (δ : G) (k : ℕ) (X : ME) :
    (twistedAdjoint σ δ ^ k) X =
      matrixAdjoint (twistedNorm (glCoefficients n σ) k δ) (X.map (σ^k).toRingHom) := by
  induction k generalizing X with
  | zero => simp [twistedNorm,matrixAdjoint]; rfl
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply,ih,twistedAdjoint_apply,twistedNorm,← map_pow]
    simp only [matrixAdjoint_apply,Matrix.map_mul,Units.val_mul,_root_.mul_inv_rev]
    rw [Matrix.map_map]
    change _ = (twistedNorm (glCoefficients n σ) k δ).val * (δ.val.map (σ^k).toRingHom) *
      X.map (σ^(k+1)).toRingHom *
      ((δ⁻¹.val.map (σ^k).toRingHom) * (twistedNorm (glCoefficients n σ) k δ)⁻¹.val)
    rw [show (σ^(k+1)).toRingHom = (σ^k).toRingHom.comp σ.toRingHom by
      ext z; rw [pow_succ]; rfl]
    simp only [Matrix.mul_assoc]
    rfl

theorem twistedAdjoint_cycle_exact (σ : Gal(E/F)) (δ : G) (u : B)
    (hN : cyclicNorm σ n δ = φ u) (X : ME) :
    (twistedAdjoint σ δ ^ orderOf σ) X = matrixAdjoint (φ u) X := by
  rw [twistedAdjoint_pow_apply,pow_orderOf_eq_one]
  change matrixAdjoint (cyclicNorm σ n δ) X = _
  rw [hN]

variable [FiniteDimensional F E] [IsGalois F E]

/-- The equality of the actual ordinary and twisted determinant
polynomials at every base-field parameter. -/
theorem twistedAdjoint_det_identity (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (δ : G) (u : B) (hN : cyclicNorm σ n δ = φ u) (z : F) :
    (LinearMap.id - z • twistedAdjoint σ δ).det =
      (LinearMap.id - z^(orderOf σ) • matrixAdjoint u).det := by
  let d := orderOf σ - 1
  have hd : orderOf σ = d+1 := by have := orderOf_pos σ; omega
  let f := z • twistedAdjoint σ δ
  let g := (algebraMap F E (z^orderOf σ)) • matrixAdjoint (φ u)
  have hf (a : E) (X : ME) : f (a • X) = σ a • f X := by
    change z • twistedAdjoint σ δ (a • X) = σ a • (z • twistedAdjoint σ δ X)
    rw [twistedAdjoint_semilinear,smul_comm]
  have hg (X : ME) : (f^(d+1)) X = g X := by
    rw [← hd]
    change ((z • twistedAdjoint σ δ)^(orderOf σ)) X = _
    rw [smul_pow,LinearMap.smul_apply,twistedAdjoint_cycle_exact σ δ u hN]
    change _ = (algebraMap F E (z^orderOf σ)) • (matrixAdjoint (φ u) X)
    rw [algebraMap_smul]
  apply (algebraMap F E).injective
  have H := det_one_sub_semilinear σ hσ hd f g hf hg
  rw [det_matrixAdjoint_map] at H
  exact H

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
