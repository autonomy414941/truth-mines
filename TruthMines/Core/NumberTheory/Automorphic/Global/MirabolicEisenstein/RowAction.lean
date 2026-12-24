/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.LocalRowJacobian

/-! # Local Haar Jacobians for adelic matrix rows

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.Global

/-- Exact dot-product duality between right multiplication by `g` and right multiplication
by `Gn.tinv g`. -/
theorem dot_vecMul_tinv {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) (y x : Fin n → R) :
    (∑ j : Fin n, (y ᵥ* (Gn.tinv g).val) j * (x ᵥ* g.val) j) =
      ∑ i : Fin n, y i * x i := by
  change (y ᵥ* (Gn.tinv g).val) ⬝ᵥ (x ᵥ* g.val) = y ⬝ᵥ x
  rw [Gn.val_tinv, Matrix.vecMul_transpose, dotProduct_comm _ (x ᵥ* g.val),
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one,
    dotProduct_comm]

/-- Idelic determinant `det g ∈ Idele K` of an adelic matrix `g ∈ AdelicGL n K`. -/
def adelicGLDetIdele {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    AdelicGL n K →* Idele K :=
  Idele.unitsEquiv.symm.toMonoidHom.comp Matrix.GeneralLinearGroup.det

@[simp] theorem adelicGLDetIdele_val_place {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) (v : Place K) :
    ((adelicGLDetIdele g v : v.Completionˣ) : v.Completion) =
      (adelicGLEval n v g).val.det := by
  rw [adelicGLDetIdele, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Idele.unitsEquiv_symm_apply]
  change (Adele.eval v).toRingHom g.val.det =
    ((Adele.eval v).toRingHom.mapMatrix g.val).det
  exact RingHom.map_det (Adele.eval v).toRingHom g.val

@[simp] theorem determinantModulus_tinv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    (Global.determinantModulus _ _) (Gn.tinv g) = ((Global.determinantModulus _ _) g)⁻¹ := by
  change Idele.moduleCharacter (Idele.unitsEquiv.symm (Gn.det (Gn.tinv g))) = _
  rw [Gn.det_tinv, map_inv, map_inv]
  rfl

@[simp] theorem adelicGLDetIdele_rationalGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    adelicGLDetIdele (rationalGL n K γ) =
      Idele.diag (Matrix.GeneralLinearGroup.det γ) := by
  apply Idele.ext
  intro v
  apply Units.ext
  rw [adelicGLDetIdele_val_place, Idele.diag_apply_val]
  change (adelicGLEval n v (rationalGL n K γ)).val.det =
    (algebraMap K v.Completion) γ.val.det
  rw [adelicGLEval_rationalGL]
  exact (RingHom.map_det (algebraMap K v.Completion) γ.val).symm

/-- Center embedding `c ↦ c • I_n` from `Idele K` into `AdelicGL n K`. -/
def scalarAdelicGL (n : ℕ) {K : Type*} [Field K] [NumberField K] :
    Idele K →* AdelicGL n K :=
  (GeneralLinearGroup.scalar (Fin n)).comp Idele.unitsEquiv.toMonoidHom

@[simp] theorem adelicGLDetIdele_scalarAdelicGL (n : ℕ) {K : Type*} [Field K] [NumberField K]
    (c : Idele K) :
    adelicGLDetIdele (scalarAdelicGL n c) = c ^ n := by
  simp [adelicGLDetIdele, scalarAdelicGL, GeneralLinearGroup.det_scalar]

@[simp] theorem adelicGLDetMod_scalarAdelicGL (n : ℕ) {K : Type*} [Field K] [NumberField K]
    (c : Idele K) :
    (Global.determinantModulus _ _) (scalarAdelicGL n c) = (Idele.moduleCharacter c) ^ n := by
  exact Global.determinantModulus_scalar n c

@[simp] theorem adelicGLEval_tinv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (g : AdelicGL n K) :
    adelicGLEval n v (Gn.tinv g) = Gn.tinv (adelicGLEval n v g) := by
  apply Units.ext
  change ((g⁻¹ : AdelicGL n K).val.transpose).map (Adele.eval v).toRingHom =
    (((adelicGLEval n v g)⁻¹ : PlaceGL n v).val).transpose
  have hinv : adelicGLEval n v g⁻¹ = (adelicGLEval n v g)⁻¹ := map_inv (adelicGLEval n v) g
  rw [← hinv]
  ext i j
  rfl

/-- Local right row-scaling `r ↦ a • (r ᵥ* g)` as a continuous linear equivalence on
`Fin n → v.Completion` at any place `v : Place K` (finite or archimedean). -/
def localRowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v) :
    (Fin n → v.Completion) ≃L[v.Completion] (Fin n → v.Completion) :=
  let lin : (Fin n → v.Completion) ≃ₗ[v.Completion] (Fin n → v.Completion) :=
    { toFun := fun r => (a : v.Completion) • (r ᵥ* g.val)
      invFun := fun r => ((a⁻¹ : v.Completionˣ) : v.Completion) • (r ᵥ* (g⁻¹ : PlaceGL n v).val)
      map_add' := fun r₁ r₂ => by rw [Matrix.add_vecMul, smul_add]
      map_smul' := fun c r => by
        rw [Matrix.smul_vecMul, RingHom.id_apply, smul_comm]
      left_inv := fun r => by
        ext j
        change ((a⁻¹ : v.Completionˣ) : v.Completion) *
          ((((a : v.Completion) • (r ᵥ* g.val)) ᵥ* (g⁻¹ : PlaceGL n v).val) j) = r j
        rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
        change ((a⁻¹ : v.Completionˣ) : v.Completion) * ((a : v.Completion) * r j) = r j
        rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun r => by
        ext j
        change (a : v.Completion) *
          (((((a⁻¹ : v.Completionˣ) : v.Completion) • (r ᵥ* (g⁻¹ : PlaceGL n v).val)) ᵥ* g.val) j) =
          r j
        rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
        change (a : v.Completion) * (((a⁻¹ : v.Completionˣ) : v.Completion) * r j) = r j
        rw [← mul_assoc, Units.mul_inv, one_mul] }
  lin.toContinuousLinearEquiv

@[simp] theorem localRowScaleRight_apply {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v)
    (r : Fin n → v.Completion) (j : Fin n) :
    localRowScaleRight v a g r j = (a : v.Completion) * (r ᵥ* g.val) j := rfl

@[simp] theorem localRowScaleRight_symm {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v) :
    (localRowScaleRight v a g).symm = localRowScaleRight v a⁻¹ g⁻¹ := by
  ext r j
  rfl

private theorem localRowScaleRight_eq_toLin {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v) :
    (localRowScaleRight v a g : (Fin n → v.Completion) → (Fin n → v.Completion)) =
      Matrix.toLin' (((a : v.Completion) • g.val).transpose) := by
  funext r
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  ext j
  change (a : v.Completion) * (r ᵥ* g.val) j = (r ᵥ* ((a : v.Completion) • g.val)) j
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Local Haar scaling multiplier `(v.moduleCharacter a ^ n * v.moduleCharacter (det g))`
for `localRowScaleRight v a g` at any place `v : Place K` (finite or archimedean). -/
def localRowScaleMod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v) : ℝ :=
  v.moduleCharacter (a : v.Completion) ^ n * v.moduleCharacter g.val.det

theorem localRowScaleMod_pos {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v) :
    0 < localRowScaleMod v a g :=
  mul_pos (pow_pos (v.moduleCharacter_pos a) n)
    (v.moduleCharacter_pos (Matrix.GeneralLinearGroup.det g))

/-- All-place (finite and archimedean) row change-of-variables law on
`localVectorMeasure (Fin n) K v`. -/
theorem map_localVectorMeasure_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v) :
    (localVectorMeasure (Fin n) K v).map (localRowScaleRight v a g) =
      ENNReal.ofReal ((localRowScaleMod v a g)⁻¹) • localVectorMeasure (Fin n) K v := by
  let M : Matrix (Fin n) (Fin n) v.Completion := ((a : v.Completion) • g.val).transpose
  have hdet : M.det = (a : v.Completion) ^ n * g.val.det := by
    change (((a : v.Completion) • g.val).transpose).det = _
    rw [Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
  have hM : M.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero n a.ne_zero)
      (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [localRowScaleRight_eq_toLin, map_vectorHaar_toLin v M hM, hdet,
    map_mul, map_pow]
  rfl


end TruthMines.Core.NumberTheory.Automorphic.Global
