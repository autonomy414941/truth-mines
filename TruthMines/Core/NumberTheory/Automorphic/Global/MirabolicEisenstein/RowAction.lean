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

/-! # Local Haar Jacobians for adelic matrix rows

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic

/-- Transpose of an invertible matrix in `GL_n(R)` over a commutative ring `R`. -/
def glTranspose {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin n) R where
  val := g.val.transpose
  inv := (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val.transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

@[simp] theorem glTranspose_val {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (glTranspose g).val = g.val.transpose := rfl

/-- Contragredient automorphism `g ↦ (g⁻¹)ᵀ` on `GL_n(R)`. -/
def glContragredient {n : ℕ} {R : Type*} [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun g := glTranspose g⁻¹
  map_one' := by
    apply Units.ext
    simp [glTranspose]
  map_mul' g h := by
    apply Units.ext
    change ((g * h)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val.transpose =
      (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val.transpose *
        (h⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val.transpose
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

@[simp] theorem glContragredient_val {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (glContragredient g).val = (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val.transpose := rfl

@[simp] theorem glContragredient_involutive {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glContragredient (glContragredient g) = g := by
  apply Units.ext
  have hinv : ((glContragredient g)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val =
      g.val.transpose := by
    have h1 : (glContragredient g).val * g.val.transpose = 1 := by
      rw [glContragredient_val, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    exact Units.inv_eq_of_mul_eq_one_right h1
  rw [glContragredient_val, hinv, Matrix.transpose_transpose]

@[simp] theorem det_glContragredient {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.det (glContragredient g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change (glContragredient g).val.det =
    (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)
  rw [glContragredient_val, Matrix.det_transpose, ← map_inv]
  rfl

/-- Exact dot-product duality between right multiplication by `g` and right multiplication
by `glContragredient g`. -/
theorem dot_vecMul_glContragredient {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) (y x : Fin n → R) :
    (∑ j : Fin n, (y ᵥ* (glContragredient g).val) j * (x ᵥ* g.val) j) =
      ∑ i : Fin n, y i * x i := by
  change (y ᵥ* (glContragredient g).val) ⬝ᵥ (x ᵥ* g.val) = y ⬝ᵥ x
  rw [glContragredient_val, Matrix.vecMul_transpose, dotProduct_comm _ (x ᵥ* g.val),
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

@[simp] theorem adelicGLDetMod_glContragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    (Global.determinantModulus _ _) (glContragredient g) = ((Global.determinantModulus _ _) g)⁻¹ := by
  change Idele.moduleCharacter (Idele.unitsEquiv.symm (GeneralLinearGroup.det (glContragredient g))) = _
  rw [det_glContragredient, map_inv, map_inv]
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

@[simp] theorem adelicGLEval_glContragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (g : AdelicGL n K) :
    adelicGLEval n v (glContragredient g) = glContragredient (adelicGLEval n v g) := by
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

private theorem map_localVectorMeasure_diagonal {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (D : Fin n → v.Completion) (hD : (Matrix.diagonal D).det ≠ 0) :
    (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D)) =
      ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) •
        localVectorMeasure (Fin n) K v := by
  have hne (i : Fin n) : D i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by simpa [Matrix.det_diagonal] using hD) i (Finset.mem_univ i)
  let a (i : Fin n) : v.Completionˣ := Units.mk0 (D i) (hne i)
  have hpos : 0 < v.moduleCharacter (Matrix.diagonal D).det :=
    v.moduleCharacter_pos (Units.mk0 _ hD)
  have hnormal :
      ENNReal.ofReal (v.moduleCharacter (Matrix.diagonal D).det) •
        (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D)) =
      localVectorMeasure (Fin n) K v := by
    unfold localVectorMeasure
    refine (Measure.pi_eq fun S hS => ?_).symm
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (Matrix.toLin' (Matrix.diagonal D)).continuous_of_finiteDimensional.measurable
        (MeasurableSet.univ_pi hS)]
    have hpre : (Matrix.toLin' (Matrix.diagonal D)) ⁻¹' Set.univ.pi S =
        Set.univ.pi fun i : Fin n => (D i * ·) ⁻¹' S i := by
      ext x
      simp [Matrix.diagonal_toLin']
    rw [hpre, Measure.pi_pi, Matrix.det_diagonal, map_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => v.moduleCharacter_nonneg (D i)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm := congrArg (fun μ : Measure v.Completion => μ (S i)) (v.map_mul_dx (a i))
    change (Measure.map (D i * ·) v.dx) (S i) =
      (ENNReal.ofReal ((v.moduleCharacter (D i))⁻¹) • v.dx) (S i) at hm
    rw [Measure.map_apply (by fun_prop) (hS i), Measure.smul_apply, smul_eq_mul] at hm
    have hunit : v.moduleCharacter (D i) ≠ 0 := (v.moduleCharacter_pos (a i)).ne'
    rw [hm, ← mul_assoc, ← ENNReal.ofReal_mul (v.moduleCharacter_nonneg (D i)),
      mul_inv_cancel₀ hunit, ENNReal.ofReal_one, one_mul]
  have hcancel :
      ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) *
        ENNReal.ofReal (v.moduleCharacter (Matrix.diagonal D).det) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D))
      = ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) •
          (ENNReal.ofReal (v.moduleCharacter (Matrix.diagonal D).det) •
            (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D))) := by
        rw [smul_smul, hcancel, one_smul]
    _ = _ := congrArg (ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) • ·) hnormal

private theorem map_localVectorMeasure_transvection {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (tr : Matrix.TransvectionStruct (Fin n) v.Completion) :
    (localVectorMeasure (Fin n) K v).map (Matrix.toLin' tr.toMatrix) =
      localVectorMeasure (Fin n) K v := by
  have htr : Measurable (Matrix.toLin' tr.toMatrix) :=
    (Matrix.toLin' tr.toMatrix).continuous_of_finiteDimensional.measurable
  refine Measure.ext fun S hS => ?_
  calc ((localVectorMeasure (Fin n) K v).map (Matrix.toLin' tr.toMatrix)) S
      = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) (Matrix.toLin' tr.toMatrix x)
          ∂localVectorMeasure (Fin n) K v :=
        (lintegral_indicator_one hS).symm.trans (lintegral_map (measurable_one.indicator hS) htr)
    _ = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂localVectorMeasure (Fin n) K v := by
        unfold localVectorMeasure
        let f := S.indicator fun _ => (1 : ℝ≥0∞)
        have hf : Measurable f := measurable_one.indicator hS
        change (∫⁻ x, (f ∘ Matrix.toLin' tr.toMatrix) x ∂Measure.pi (fun _ : Fin n => v.dx)) = _
        refine lintegral_eq_of_lmarginal_eq {tr.i} (hf.comp htr) hf ?_
        simp only [lmarginal_singleton, Function.comp_apply]
        funext x
        rcases tr with ⟨i, j, hij, c⟩
        simp [Matrix.transvection, Matrix.single_mulVec, hij.symm, ← Function.update_add,
          lintegral_add_right_eq_self (fun z => f (Function.update x i z))]
        rfl
    _ = (localVectorMeasure (Fin n) K v) S := lintegral_indicator_one hS

private theorem map_localVectorMeasure_toLin {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (M : Matrix (Fin n) (Fin n) v.Completion) (hM : M.det ≠ 0) :
    (localVectorMeasure (Fin n) K v).map (Matrix.toLin' M) =
      ENNReal.ofReal ((v.moduleCharacter M.det)⁻¹) • localVectorMeasure (Fin n) K v := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => (localVectorMeasure (Fin n) K v).map (Matrix.toLin' A) =
      ENNReal.ofReal ((v.moduleCharacter A.det)⁻¹) • localVectorMeasure (Fin n) K v) M hM
    (map_localVectorMeasure_diagonal v) ?_ ?_
  · intro tr
    rw [Matrix.TransvectionStruct.det, map_one, inv_one, ENNReal.ofReal_one, one_smul]
    exact map_localVectorMeasure_transvection v tr
  · intro A B _ _ hA hB
    have hAm := (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
    have hBm := (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
    rw [Matrix.toLin'_mul, LinearMap.coe_comp, ← Measure.map_map hAm hBm, hB,
      Measure.map_smul _ hAm.aemeasurable, hA, smul_smul, Matrix.det_mul, map_mul, mul_inv,
      mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (v.moduleCharacter_nonneg A.det))]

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
  rw [localRowScaleRight_eq_toLin, map_localVectorMeasure_toLin v M hM, hdet,
    map_mul, map_pow]
  rfl


end TruthMines.Core.NumberTheory.Automorphic
