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

/-!
# Global Rank-`n` Mirabolic Eisenstein Series on `GL_n(𝔸_K)`

Builds the unconditional rank-`n` global Mirabolic (Godement–Jacquet / Jacquet–Shalika)
Eisenstein series directly on `Automorphic.GodementJacquet.AdelicPoisson` (`vector_poisson`)
and `Arith.Thesis`:

1. **Adelic row-scaling & contragredient Fourier Jacobian**: proves closure of
   `SchwartzBruhat (Fin n) K` under right multiplication by `g ∈ AdelicGL n K` and
   idelic dilation by `t ∈ Idele K`, together with the exact global Fourier transform
   identity
   `vecFourier (Fin n) K (Φ ∘ rowScaleRight t g) y = (|t|^n |det g|)⁻¹ vecFourier (Fin n) K Φ (rowScaleRight t⁻¹ (g⁻¹)ᵀ y)`.
2. **Rank-`n` Mirabolic theta series, geometry-of-numbers rapid decay, and Poisson identity**:
   proves left `GL_n(K)`-invariance, idelic periodicity, arbitrary-degree rapid decay as
   `|t|_{𝔸_K} → ∞`, and
   `Θ(Φ, g, t) + Φ(0) = (|t|^n |det g|)⁻¹ (Θ(Φ̂, (g⁻¹)ᵀ, t⁻¹) + Φ̂(0))`.
3. **Double-difference entire continuation, global functional equation, and simple pole at `s = 1`**:
   constructs the double-difference entire zeta integral `mirabolicDoubleDiffZeta` and
   normal-form meromorphic Eisenstein series `mirabolicEisenstein`, proving analyticity on
   `ℂ \ {0, 1}`, exact global functional equation
   `E(g; Φ, χ, s) = E((g⁻¹)ᵀ; Φ̂, χ⁻¹, 1 - s)` across all of `ℂ`, and via the telescoping
   idelic shell theorem on `S_a = {1 ≤ |t| < |a|}` the exact nonvanishing constant residue at
   `s = 1` whenever `Φ̂(0) ≠ 0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic

section LocalAndAdelicRowScaling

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
  have hstep :
      (∑ j : Fin n, (y ᵥ* (glContragredient g).val) j * (x ᵥ* g.val) j) =
        ∑ k : Fin n, ∑ i : Fin n, y k * x i *
          (g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val) i k := by
    calc (∑ j : Fin n, (y ᵥ* (glContragredient g).val) j * (x ᵥ* g.val) j)
        = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
            (y k * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val j k) * (x i * g.val i j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.vecMul, dotProduct, glContragredient_val, Matrix.transpose_apply,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            (y k * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val j k) * (x i * g.val i j) :=
          Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            y k * x i * (g.val i j * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val j k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ k : Fin n, ∑ i : Fin n, y k * x i *
            (g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val) i k := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
  rw [hstep, Units.mul_inv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Matrix.one_apply_ne hik]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Scalar diagonal matrix embedding `a ↦ a • I_n` into `GL_n(R)`. -/
def glScalar {n : ℕ} {R : Type*} [CommRing R] :
    Rˣ →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun a :=
    { val := Matrix.diagonal fun _ => (a : R)
      inv := Matrix.diagonal fun _ => ((a⁻¹ : Rˣ) : R)
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        simp [Units.mul_inv]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        simp [Units.inv_mul] }
  map_one' := by
    apply Units.ext
    simp
  map_mul' a b := by
    apply Units.ext
    change Matrix.diagonal (fun _ => ((a * b : Rˣ) : R)) =
      Matrix.diagonal (fun _ => (a : R)) * Matrix.diagonal (fun _ => (b : R))
    rw [Matrix.diagonal_mul_diagonal]
    rfl

@[simp] theorem glScalar_val {n : ℕ} {R : Type*} [CommRing R] (a : Rˣ) :
    (glScalar (n := n) a).val = Matrix.diagonal (fun _ => (a : R)) := rfl

@[simp] theorem det_glScalar {n : ℕ} {R : Type*} [CommRing R] (a : Rˣ) :
    Matrix.GeneralLinearGroup.det (glScalar (n := n) a) = a ^ n := by
  apply Units.ext
  change (Matrix.diagonal fun _ : Fin n => (a : R)).det = ((a ^ n : Rˣ) : R)
  rw [Matrix.det_diagonal]
  simp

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

/-- Normalized idelic determinant module `|det g|_{𝔸_K} > 0` on `AdelicGL n K`. -/
def adelicGLDetMod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : ℝ :=
  Idele.moduleCharacter (adelicGLDetIdele g)

theorem adelicGLDetMod_pos {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : 0 < adelicGLDetMod g :=
  Idele.moduleCharacter_pos (adelicGLDetIdele g)

@[simp] theorem adelicGLDetMod_one {n : ℕ} {K : Type*} [Field K] [NumberField K] :
    adelicGLDetMod (1 : AdelicGL n K) = 1 := by
  simp [adelicGLDetMod]

theorem adelicGLDetMod_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g h : AdelicGL n K) :
    adelicGLDetMod (g * h) = adelicGLDetMod g * adelicGLDetMod h := by
  simp [adelicGLDetMod, map_mul]

@[simp] theorem adelicGLDetMod_inv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    adelicGLDetMod g⁻¹ = (adelicGLDetMod g)⁻¹ := by
  simp [adelicGLDetMod, map_inv]

@[simp] theorem adelicGLDetMod_glContragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    adelicGLDetMod (glContragredient g) = (adelicGLDetMod g)⁻¹ := by
  unfold adelicGLDetMod adelicGLDetIdele
  rw [MonoidHom.comp_apply, det_glContragredient, map_inv, map_inv]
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

@[simp] theorem adelicGLDetMod_rationalGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    adelicGLDetMod (rationalGL n K γ) = 1 := by
  rw [adelicGLDetMod, adelicGLDetIdele_rationalGL, Idele.moduleCharacter_diag]

/-- Center embedding `c ↦ c • I_n` from `Idele K` into `AdelicGL n K`. -/
def scalarAdelicGL (n : ℕ) {K : Type*} [Field K] [NumberField K] :
    Idele K →* AdelicGL n K :=
  (glScalar (n := n)).comp Idele.unitsEquiv.toMonoidHom

@[simp] theorem adelicGLDetIdele_scalarAdelicGL (n : ℕ) {K : Type*} [Field K] [NumberField K]
    (c : Idele K) :
    adelicGLDetIdele (scalarAdelicGL n c) = c ^ n := by
  dsimp [adelicGLDetIdele, scalarAdelicGL]
  rw [det_glScalar, map_pow, MulEquiv.symm_apply_apply]

@[simp] theorem adelicGLDetMod_scalarAdelicGL (n : ℕ) {K : Type*} [Field K] [NumberField K]
    (c : Idele K) :
    adelicGLDetMod (scalarAdelicGL n c) = (Idele.moduleCharacter c) ^ n := by
  rw [adelicGLDetMod, adelicGLDetIdele_scalarAdelicGL, map_pow]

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

private theorem localRowScaleRight_preserves_integer {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) (a : (Place.fin w).Completionˣ) (g : PlaceGL n (Place.fin w))
    (ha : a ∈ (Place.fin w).subgroup) (hg : g ∈ placeGLSubgroup n (Place.fin w))
    (x : FiniteVector (Fin n) w) (hx : x ∈ integerVec (Fin n) K (Place.fin w)) :
    localRowScaleRight (Place.fin w) a g x ∈ integerVec (Fin n) K (Place.fin w) := by
  rw [placeGLSubgroup, integralSubgroup_eq_matrix_units] at hg
  have ha_sub : (a : (Place.fin w).Completion) ∈ (Place.fin w).subring :=
    ((Place.mem_subgroup_subring (Place.fin w) a).mp ha).1
  apply (AddSubgroup.mem_pi _).mpr
  intro j _
  rw [localRowScaleRight_apply]
  refine (Place.fin w).subring.mul_mem ha_sub ?_
  exact (Place.fin w).subring.sum_mem fun i _ =>
    (Place.fin w).subring.mul_mem ((AddSubgroup.mem_pi _).mp hx i (Set.mem_univ _)) (hg.1 i j)

private theorem localRowScaleRight_preserves_basic {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) (a : (Place.fin w).Completionˣ) (g : PlaceGL n (Place.fin w))
    (ha : a ∈ (Place.fin w).subgroup) (hg : g ∈ placeGLSubgroup n (Place.fin w))
    (x : FiniteVector (Fin n) w) :
    basicVec (Fin n) w (localRowScaleRight (Place.fin w) a g x) = basicVec (Fin n) w x := by
  have he : localRowScaleRight (Place.fin w) a g x ∈ integerVec (Fin n) K (Place.fin w) ↔
      x ∈ integerVec (Fin n) K (Place.fin w) := by
    constructor
    · intro hx
      have hm := localRowScaleRight_preserves_integer w a⁻¹ g⁻¹
        ((Place.fin w).subgroup.inv_mem ha) ((placeGLSubgroup n (Place.fin w)).inv_mem hg) _ hx
      rw [← localRowScaleRight_symm, ContinuousLinearEquiv.symm_apply_apply] at hm
      exact hm
    · exact localRowScaleRight_preserves_integer w a g ha hg x
  unfold basicVec
  by_cases hx : x ∈ integerVec (Fin n) K (Place.fin w)
  · rw [indicator_of_mem hx, indicator_of_mem (he.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt he.mp hx)]

/-- Global adelic row-scaling action `x ↦ t • (x ᵥ* g)` on `Fin n → Adele K`. -/
def rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) : Fin n → Adele K :=
  fun j => Idele.toAdele t * (x ᵥ* g.val) j

@[simp] theorem rowScaleRight_zero {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) :
    rowScaleRight t g 0 = 0 := by
  ext j
  simp [rowScaleRight]

@[simp] theorem rowScaleRight_one_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (x : Fin n → Adele K) :
    rowScaleRight 1 1 x = x := by
  ext j
  simp [rowScaleRight]

theorem rowScaleRight_place {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) (v : Place K) :
    (fun j : Fin n => rowScaleRight t g x j v) =
      localRowScaleRight v (t v) (adelicGLEval n v g) (fun j => x j v) := by
  funext j
  change (Adele.eval v) (Idele.toAdele t * (∑ i : Fin n, x i * g.val i j)) =
    ((t v : v.Completionˣ) : v.Completion) *
      (∑ i : Fin n, x i v * (adelicGLEval n v g).val i j)
  rw [map_mul, _root_.map_sum]
  rfl

private def archRowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) :
    ArchVector (Fin n) K ≃L[ℝ] ArchVector (Fin n) K :=
  (LinearEquiv.piCongrRight fun w : InfinitePlace K =>
    (localRowScaleRight (Place.inf w) (t (Place.inf w))
      (adelicGLEval n (Place.inf w) g)).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

private def rowScaleRightTest {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (T : RestrictedTest (Fin n) K) :
    RestrictedTest (Fin n) K where
  arch := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archRowScaleRight t g) T.arch
  fin w := T.fin w ∘ localRowScaleRight (Place.fin w) (t (Place.fin w))
    (adelicGLEval n (Place.fin w) g)
  finite_test w := ⟨(T.finite_test w).1.comp_continuous (localRowScaleRight _ _ _).continuous,
    (T.finite_test w).2.comp_homeomorph (localRowScaleRight _ _ _).toHomeomorph⟩
  standard := by
    have hT : ∀ᶠ w : FinPlace K in cofinite, t (Place.fin w) ∈ (Place.fin w).subgroup :=
      Place.eventually_iff_fin.mp (Idele.eventually_mem t)
    have hG : ∀ᶠ w : FinPlace K in cofinite,
        adelicGLEval n (Place.fin w) g ∈ placeGLSubgroup n (Place.fin w) :=
      Place.eventually_iff_fin.mp (adelicGLToPlaces g).2
    filter_upwards [T.standard, hT, hG] with w hw ht hg
    funext x
    exact (congrFun hw _).trans (localRowScaleRight_preserves_basic w _ _ ht hg x)

private theorem rowScaleRightTest_eval {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (T : RestrictedTest (Fin n) K) (x : Fin n → Adele K) :
    (rowScaleRightTest t g T).eval x = T.eval (rowScaleRight t g x) := by
  simp only [RestrictedTest.eval, restrictedTensor, toLocal_apply, rowScaleRightTest,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  congr 1
  · congr 1
    funext w
    exact (rowScaleRight_place t g x (Place.inf w)).symm
  · apply finprod_congr
    intro w
    exact congrArg (T.fin w) (rowScaleRight_place t g x (Place.fin w)).symm

/-- `SchwartzBruhat (Fin n) K` is closed under right `AdelicGL n K` row-translation and
`Idele K` scaling. -/
theorem schwartzBruhat_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    (fun x => Φ (rowScaleRight t g x)) ∈ SchwartzBruhat (Fin n) K := by
  refine Submodule.span_induction
    (p := fun f _ => (fun x => f (rowScaleRight t g x)) ∈ SchwartzBruhat (Fin n) K)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨T, rfl⟩
    have he : (fun x => T.eval (rowScaleRight t g x)) = (rowScaleRightTest t g T).eval :=
      funext fun x => (rowScaleRightTest_eval t g T x).symm
    rw [he]
    exact Submodule.subset_span ⟨_, rfl⟩
  · exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ h₁ h₂
    exact Submodule.add_mem _ h₁ h₂
  · intro c f _ hf
    exact Submodule.smul_mem _ c hf

private theorem dot_localRowScaleRight_symm {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v)
    (y z : Fin n → v.Completion) :
    (∑ i : Fin n, y i * (localRowScaleRight v a g).symm z i) =
      ∑ j : Fin n, localRowScaleRight v a⁻¹ (glContragredient g) y j * z j := by
  simp only [localRowScaleRight_symm, localRowScaleRight_apply, glContragredient_val,
    Matrix.vecMul, dotProduct, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem localVecFourier_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (a : v.Completionˣ) (g : PlaceGL n v)
    (f : (Fin n → v.Completion) → ℂ) (y : Fin n → v.Completion) :
    localVecFourier v (f ∘ localRowScaleRight v a g) y =
      ((localRowScaleMod v a g : ℂ))⁻¹ *
        localVecFourier v f (localRowScaleRight v a⁻¹ (glContragredient g) y) := by
  let e := (localRowScaleRight v a g).toHomeomorph.toMeasurableEquiv
  let y' := localRowScaleRight v a⁻¹ (glContragredient g) y
  let F : (Fin n → v.Completion) → ℂ := fun z => f z * v.psi (-(∑ j : Fin n, y' j * z j))
  have hpt : ∀ x : Fin n → v.Completion,
      f (localRowScaleRight v a g x) * v.psi (-(∑ i : Fin n, y i * x i)) = F (e x) := by
    intro x
    change f (localRowScaleRight v a g x) * v.psi (-(∑ i : Fin n, y i * x i)) =
      f (localRowScaleRight v a g x) * v.psi (-(∑ j : Fin n, y' j * localRowScaleRight v a g x j))
    congr 2
    congr 1
    have hx : x = (localRowScaleRight v a g).symm (localRowScaleRight v a g x) :=
      ((localRowScaleRight v a g).symm_apply_apply x).symm
    conv_lhs => rw [hx]
    exact dot_localRowScaleRight_symm v a g y (localRowScaleRight v a g x)
  calc localVecFourier v (f ∘ localRowScaleRight v a g) y
      = ∫ x, F (e x) ∂localVectorMeasure (Fin n) K v := by
        unfold localVecFourier
        exact integral_congr_ae (.of_forall hpt)
    _ = ∫ z, F z ∂((localVectorMeasure (Fin n) K v).map e) :=
        (integral_map_equiv e F).symm
    _ = ((localRowScaleMod v a g : ℂ))⁻¹ * localVecFourier v f y' := by
        have hmap : (localVectorMeasure (Fin n) K v).map e =
            ENNReal.ofReal ((localRowScaleMod v a g)⁻¹) • localVectorMeasure (Fin n) K v :=
          map_localVectorMeasure_rowScaleRight v a g
        rw [hmap, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (localRowScaleMod_pos v a g).le),
          Complex.real_smul, Complex.ofReal_inv]
        rfl

private theorem pi_nnreal_smul_aux {A : Type*} [Fintype A] {X : A → Type*}
    [∀ a, MeasurableSpace (X a)] (ν : ∀ a, Measure (X a)) [∀ a, SigmaFinite (ν a)]
    (c : A → ℝ≥0) :
    Measure.pi (fun a => c a • ν a) = (∏ a, c a) • Measure.pi ν := by
  refine Measure.pi_eq fun s _ => ?_
  change ((↑(∏ a, c a) : ℝ≥0∞) * Measure.pi ν (Set.pi Set.univ s)) =
    ∏ a, (c a : ℝ≥0∞) * ν a (s a)
  rw [Measure.pi_pi, ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]

private theorem archVectorFourier_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K)
    (A : ArchVector (Fin n) K → ℂ) (y : ArchVector (Fin n) K) :
    archVectorFourier (Fin n) K (A ∘ archRowScaleRight t g) y =
      ((∏ w : InfinitePlace K,
          localRowScaleMod (Place.inf w) (t (Place.inf w))
            (adelicGLEval n (Place.inf w) g) : ℝ) : ℂ)⁻¹ *
        archVectorFourier (Fin n) K A
          (fun w => localRowScaleRight (Place.inf w) (t (Place.inf w))⁻¹
            (glContragredient (adelicGLEval n (Place.inf w) g)) (y w)) := by
  let e := (archRowScaleRight t g).toHomeomorph.toMeasurableEquiv
  let y' : ArchVector (Fin n) K := fun w =>
    localRowScaleRight (Place.inf w) (t (Place.inf w))⁻¹
      (glContragredient (adelicGLEval n (Place.inf w) g)) (y w)
  let F : ArchVector (Fin n) K → ℂ := fun z =>
    A z * Thesis.phase (-(∑ w : InfinitePlace K, ∑ j : Fin n,
      Place.Infinity.localTrace w (z w j * y' w j)))
  have hpt : ∀ x : ArchVector (Fin n) K,
      A (archRowScaleRight t g x) * Thesis.phase (-(∑ w : InfinitePlace K, ∑ i : Fin n,
        Place.Infinity.localTrace w (x w i * y w i))) = F (e x) := by
    intro x
    change A (archRowScaleRight t g x) * Thesis.phase (-(∑ w : InfinitePlace K, ∑ i : Fin n,
      Place.Infinity.localTrace w (x w i * y w i))) =
      A (archRowScaleRight t g x) * Thesis.phase (-(∑ w : InfinitePlace K, ∑ j : Fin n,
        Place.Infinity.localTrace w (archRowScaleRight t g x w j * y' w j)))
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : (∑ i : Fin n, x w i * y w i) =
        ∑ i : Fin n, y w i *
          (localRowScaleRight (Place.inf w) (t (Place.inf w))
            (adelicGLEval n (Place.inf w) g)).symm (archRowScaleRight t g x w) i := by
      have hsymm : (localRowScaleRight (Place.inf w) (t (Place.inf w))
          (adelicGLEval n (Place.inf w) g)).symm (archRowScaleRight t g x w) = x w :=
        (localRowScaleRight (Place.inf w) (t (Place.inf w))
          (adelicGLEval n (Place.inf w) g)).symm_apply_apply (x w)
      rw [hsymm]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : (∑ i : Fin n, Place.Infinity.localTrace w (x w i * y w i)) =
        Place.Infinity.localTrace w (∑ i : Fin n, x w i * y w i) :=
      (_root_.map_sum (Place.Infinity.localTrace w) _ _).symm
    have h3 : (∑ j : Fin n, Place.Infinity.localTrace w
          (archRowScaleRight t g x w j * y' w j)) =
        Place.Infinity.localTrace w
          (∑ j : Fin n, y' w j * archRowScaleRight t g x w j) := by
      rw [← _root_.map_sum]
      exact congrArg (Place.Infinity.localTrace w)
        (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    rw [h2, h3, h1, dot_localRowScaleRight_symm]
  have hmap : (archVectorMeasure (Fin n) K).map e =
      ENNReal.ofReal (∏ w : InfinitePlace K,
        (localRowScaleMod (Place.inf w) (t (Place.inf w))
          (adelicGLEval n (Place.inf w) g))⁻¹) • archVectorMeasure (Fin n) K := by
    let c (w : InfinitePlace K) : ℝ :=
      (localRowScaleMod (Place.inf w) (t (Place.inf w))
        (adelicGLEval n (Place.inf w) g))⁻¹
    have hc_nn : ∀ w, 0 ≤ c w := fun w => inv_nonneg.mpr (localRowScaleMod_pos _ _ _).le
    let cnn (w : InfinitePlace K) : ℝ≥0 := (c w).toNNReal
    have hsmul_eq : ∀ w : InfinitePlace K,
        (localVectorMeasure (Fin n) K (Place.inf w)).map
          (localRowScaleRight (Place.inf w) (t (Place.inf w)) (adelicGLEval n (Place.inf w) g)) =
        cnn w • localVectorMeasure (Fin n) K (Place.inf w) := by
      intro w
      rw [map_localVectorMeasure_rowScaleRight]
      refine Measure.ext fun S _ => ?_
      rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
        ENNReal.ofReal]
    have hmp := measurePreserving_pi
      (fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w))
      (fun w : InfinitePlace K => cnn w • localVectorMeasure (Fin n) K (Place.inf w))
      (f := fun w xw => localRowScaleRight (Place.inf w) (t (Place.inf w))
        (adelicGLEval n (Place.inf w) g) xw)
      (fun w => ⟨(localRowScaleRight _ _ _).continuous.measurable, hsmul_eq w⟩)
    unfold archVectorMeasure
    calc (Measure.pi fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w)).map e
        = Measure.pi (fun w : InfinitePlace K =>
            cnn w • localVectorMeasure (Fin n) K (Place.inf w)) := hmp.map_eq
      _ = (∏ w : InfinitePlace K, cnn w) •
            Measure.pi (fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w)) :=
          pi_nnreal_smul_aux _ cnn
      _ = ENNReal.ofReal (∏ w : InfinitePlace K, c w) •
            Measure.pi (fun w : InfinitePlace K => localVectorMeasure (Fin n) K (Place.inf w)) := by
          have hcoe : ((∏ w : InfinitePlace K, cnn w : ℝ≥0) : ℝ≥0∞) =
              ENNReal.ofReal (∏ w : InfinitePlace K, c w) := by
            rw [ENNReal.ofReal]
            congr 1
            apply NNReal.eq
            rw [NNReal.coe_prod, Real.coe_toNNReal _ (Finset.prod_nonneg fun w _ => hc_nn w)]
            exact Finset.prod_congr rfl fun w _ => Real.coe_toNNReal (c w) (hc_nn w)
          refine Measure.ext fun S _ => ?_
          rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
            hcoe]
  calc archVectorFourier (Fin n) K (A ∘ archRowScaleRight t g) y
      = ∫ x, F (e x) ∂archVectorMeasure (Fin n) K := by
        unfold archVectorFourier
        exact integral_congr_ae (.of_forall hpt)
    _ = ∫ z, F z ∂((archVectorMeasure (Fin n) K).map e) :=
        (integral_map_equiv e F).symm
    _ = ((∏ w : InfinitePlace K,
            localRowScaleMod (Place.inf w) (t (Place.inf w))
              (adelicGLEval n (Place.inf w) g) : ℝ) : ℂ)⁻¹ *
          archVectorFourier (Fin n) K A y' := by
        rw [hmap, integral_smul_measure,
          ENNReal.toReal_ofReal (Finset.prod_nonneg fun w _ =>
            inv_nonneg.mpr (localRowScaleMod_pos _ _ _).le),
          Complex.real_smul, Finset.prod_inv_distrib, Complex.ofReal_inv]
        rfl

private theorem finprod_localRowScaleMod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) :
    Function.HasFiniteMulSupport
        (fun v : Place K => localRowScaleMod v (t v) (adelicGLEval n v g)) ∧
      (∏ᶠ v : Place K, localRowScaleMod v (t v) (adelicGLEval n v g)) =
        (Idele.moduleCharacter t) ^ n * adelicGLDetMod g := by
  have ht_fin : Function.HasFiniteMulSupport
      (fun v : Place K => v.moduleCharacter (t v : v.Completion) ^ n) := by
    refine (Idele.finite_moduleCharacter t).subset fun v hv => ?_
    rw [Function.mem_mulSupport] at hv ⊢
    intro h1
    apply hv
    rw [h1, one_pow]
  have hd_fin : Function.HasFiniteMulSupport
      (fun v : Place K => v.moduleCharacter ((adelicGLDetIdele g v : v.Completionˣ) : v.Completion)) :=
    Idele.finite_moduleCharacter (adelicGLDetIdele g)
  have heq : (fun v : Place K => localRowScaleMod v (t v) (adelicGLEval n v g)) =
      fun v : Place K =>
        v.moduleCharacter (t v : v.Completion) ^ n *
          v.moduleCharacter ((adelicGLDetIdele g v : v.Completionˣ) : v.Completion) := by
    funext v
    unfold localRowScaleMod
    rw [adelicGLDetIdele_val_place]
  rw [heq]
  refine ⟨ht_fin.mul hd_fin, ?_⟩
  rw [finprod_mul_distrib ht_fin hd_fin, ← finprod_pow (Idele.finite_moduleCharacter t),
    ← Idele.moduleCharacter_def t, ← Idele.moduleCharacter_def (adelicGLDetIdele g)]
  rfl

/-- Exact global Fourier Jacobian on `SchwartzBruhat (Fin n) K` under `rowScaleRight t g`:
`(Φ ∘ rowScaleRight t g)^∧ (y) = (|t|^n |det g|)⁻¹ Φ̂(rowScaleRight t⁻¹ (glContragredient g) y)`. -/
theorem vecFourier_rowScaleRight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    vecFourier (Fin n) K (fun x => Φ (rowScaleRight t g x)) =
      fun y => (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
        vecFourier (Fin n) K Φ (rowScaleRight t⁻¹ (glContragredient g) y) := by
  have hadd : ∀ {f₁ f₂ : (Fin n → Adele K) → ℂ},
      Integrable f₁ (dxVec (Fin n) K) → Integrable f₂ (dxVec (Fin n) K) →
      vecFourier (Fin n) K (f₁ + f₂) = vecFourier (Fin n) K f₁ + vecFourier (Fin n) K f₂ := by
    intro f₁ f₂ hf₁ hf₂
    funext y
    let p (x : Fin n → Adele K) := Adele.psi (-(∑ i, y i * x i))
    have hp : AEStronglyMeasurable p (dxVec (Fin n) K) :=
      (Adele.continuous_psi.comp ((continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).neg)).aestronglyMeasurable
    have h₁ : Integrable (fun x => f₁ x * p x) (dxVec (Fin n) K) :=
      hf₁.mono (hf₁.1.mul hp) (.of_forall fun x => by simp [p])
    have h₂ : Integrable (fun x => f₂ x * p x) (dxVec (Fin n) K) :=
      hf₂.mono (hf₂.1.mul hp) (.of_forall fun x => by simp [p])
    change (∫ x, (f₁ x + f₂ x) * p x ∂dxVec (Fin n) K) = _
    simp only [add_mul]
    exact integral_add h₁ h₂
  have hsmul : ∀ (c : ℂ) (f : (Fin n → Adele K) → ℂ),
      vecFourier (Fin n) K (c • f) = c • vecFourier (Fin n) K f := by
    intro c f
    funext y
    simp [vecFourier, smul_eq_mul, mul_assoc, integral_const_mul]
  refine Submodule.span_induction
    (p := fun f _ =>
      vecFourier (Fin n) K (fun x => f (rowScaleRight t g x)) =
        fun y => (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
          vecFourier (Fin n) K f (rowScaleRight t⁻¹ (glContragredient g) y))
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨T, rfl⟩
    funext y
    have hev : (fun x => T.eval (rowScaleRight t g x)) = (rowScaleRightTest t g T).eval :=
      funext fun x => (rowScaleRightTest_eval t g T x).symm
    rw [hev, (rowScaleRightTest t g T).fourier_eval y]
    dsimp only [rowScaleRightTest]
    have harch_coe :
        (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archRowScaleRight t g) T.arch) :
          ArchVector (Fin n) K → ℂ) = (⇑T.arch ∘ archRowScaleRight t g) := rfl
    rw [harch_coe, archVectorFourier_rowScaleRight]
    simp_rw [localVecFourier_rowScaleRight]
    obtain ⟨hmod_fin, hmod_eq⟩ := finprod_localRowScaleMod t g
    have hfin_inv : Function.HasFiniteMulSupport
        (fun w : FinPlace K =>
          ((localRowScaleMod (Place.fin w) (t (Place.fin w))
            (adelicGLEval n (Place.fin w) g) : ℂ))⁻¹) := by
      have h1 : ∀ᶠ w : FinPlace K in cofinite,
          localRowScaleMod (Place.fin w) (t (Place.fin w))
            (adelicGLEval n (Place.fin w) g) = 1 :=
        Place.eventually_iff_fin.mp hmod_fin
      exact h1.mono fun w hw => by simp [hw]
    have hfin_four : Function.HasFiniteMulSupport
        (fun w : FinPlace K =>
          localVecFourier (Place.fin w) (T.fin w)
            (localRowScaleRight (Place.fin w) (t (Place.fin w))⁻¹
              (glContragredient (adelicGLEval n (Place.fin w) g))
              (fun i => y i (Place.fin w)))) := by
      let y' := rowScaleRight t⁻¹ (glContragredient g) y
      have hy' : ∀ w : FinPlace K,
          localRowScaleRight (Place.fin w) (t (Place.fin w))⁻¹
            (glContragredient (adelicGLEval n (Place.fin w) g))
            (fun i => y i (Place.fin w)) = fun i => y' i (Place.fin w) := by
        intro w
        rw [← adelicGLEval_glContragredient]
        exact (rowScaleRight_place t⁻¹ (glContragredient g) y (Place.fin w)).symm
      simp_rw [hy']
      have hy'_int : ∀ᶠ w : FinPlace K in cofinite,
          (fun i => y' i (Place.fin w)) ∈ integerVec (Fin n) K (Place.fin w) :=
        Place.eventually_iff_fin.mp (toLocal (Fin n) K y').2
      filter_upwards [T.hat.standard, hy'_int] with w hw hx
      change T.hat.fin w (fun i => y' i (Place.fin w)) = 1
      rw [hw]
      exact indicator_of_mem hx _
    rw [finprod_mul_distrib hfin_inv hfin_four]
    have hmod_split :
        (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ =
          ((∏ w : InfinitePlace K,
              localRowScaleMod (Place.inf w) (t (Place.inf w))
                (adelicGLEval n (Place.inf w) g) : ℝ) : ℂ)⁻¹ *
            ∏ᶠ w : FinPlace K,
              ((localRowScaleMod (Place.fin w) (t (Place.fin w))
                (adelicGLEval n (Place.fin w) g) : ℂ))⁻¹ := by
      rw [← hmod_eq, Place.finprod_split hmod_fin, Complex.ofReal_mul, mul_inv]
      congr 1
      have hfin_real : Function.HasFiniteMulSupport
          (fun w : FinPlace K =>
            localRowScaleMod (Place.fin w) (t (Place.fin w))
              (adelicGLEval n (Place.fin w) g)) :=
        Place.eventually_iff_fin.mp hmod_fin
      change (Complex.ofRealHom (∏ᶠ w : FinPlace K,
        localRowScaleMod (Place.fin w) (t (Place.fin w))
          (adelicGLEval n (Place.fin w) g)))⁻¹ = _
      rw [map_finprod Complex.ofRealHom hfin_real, finprod_inv_distrib]
      rfl
    rw [hmod_split, T.fourier_eval (rowScaleRight t⁻¹ (glContragredient g) y)]
    have harch_y :
        (fun w : InfinitePlace K =>
          localRowScaleRight (Place.inf w) (t (Place.inf w))⁻¹
            (glContragredient (adelicGLEval n (Place.inf w) g))
            (fun i => y i (Place.inf w))) =
        fun w i => rowScaleRight t⁻¹ (glContragredient g) y i (Place.inf w) := by
      funext w
      rw [← adelicGLEval_glContragredient]
      exact (rowScaleRight_place t⁻¹ (glContragredient g) y (Place.inf w)).symm
    have hfin_y :
        (∏ᶠ w : FinPlace K,
          localVecFourier (Place.fin w) (T.fin w)
            (localRowScaleRight (Place.fin w) (t (Place.fin w))⁻¹
              (glContragredient (adelicGLEval n (Place.fin w) g))
              (fun i => y i (Place.fin w)))) =
        ∏ᶠ w : FinPlace K,
          localVecFourier (Place.fin w) (T.fin w)
            (fun i => rowScaleRight t⁻¹ (glContragredient g) y i (Place.fin w)) := by
      apply finprod_congr
      intro w
      congr 1
      rw [← adelicGLEval_glContragredient]
      exact (rowScaleRight_place t⁻¹ (glContragredient g) y (Place.fin w)).symm
    rw [harch_y, hfin_y]
    ring
  · funext y
    simp [vecFourier]
  · intro f₁ f₂ hf₁ hf₂ h₁ h₂
    have h₁' := schwartzBruhat_integrable (schwartzBruhat_rowScaleRight t g hf₁)
    have h₂' := schwartzBruhat_integrable (schwartzBruhat_rowScaleRight t g hf₂)
    have hadd₁ := hadd h₁' h₂'
    have hadd₂ := hadd (schwartzBruhat_integrable hf₁) (schwartzBruhat_integrable hf₂)
    funext y
    change vecFourier (Fin n) K ((fun x => f₁ (rowScaleRight t g x)) +
      (fun x => f₂ (rowScaleRight t g x))) y = _
    rw [hadd₁, Pi.add_apply, h₁, h₂, hadd₂, Pi.add_apply, mul_add]
  · intro c f _ hf
    funext y
    change vecFourier (Fin n) K (c • fun x => f (rowScaleRight t g x)) y = _
    rw [hsmul, hsmul, Pi.smul_apply, Pi.smul_apply, hf]
    dsimp only [smul_eq_mul]
    ring

end LocalAndAdelicRowScaling

section MirabolicThetaAndRapidDecay

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
    have hga0 : 0 ≤ g a := le_trans ha0 (hle a (Finset.mem_cons_self a t))
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul (hle a (Finset.mem_cons_self a t))
      (ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
        (fun i hi => hle i (Finset.mem_cons_of_mem hi))) ht0 hga0

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_real s h0 hle

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h1 : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_real s (fun _ _ => zero_le_one) h1

private lemma single_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} {a : ι}
    (h1 : ∀ i ∈ s, 1 ≤ f i) (ha : a ∈ s) :
    f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (le_trans zero_le_one (h1 a ha))
    (one_le_prod_real (s.erase a) fun i hi => h1 i (Finset.mem_of_mem_erase hi))

/-- Right row-scaling factors through idelic dilation followed by matrix action:
`rowScaleRight t g x = rowScaleRight 1 g (rowScaleRight t 1 x)`. -/
theorem rowScaleRight_decomp {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) :
    rowScaleRight t g x = rowScaleRight 1 g (rowScaleRight t 1 x) := by
  funext j
  have h1 : rowScaleRight t 1 x = fun i => Idele.toAdele t * x i := by
    funext i
    simp [rowScaleRight, Matrix.vecMul, dotProduct, Matrix.one_apply]
  rw [h1]
  simp only [rowScaleRight, map_one, one_mul, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- Left multiplication by `rationalGL n K γ` inside `rowScaleRight` translates into
right multiplication of the rational row vector `ξ : Fin n → K` by `γ.val`. -/
theorem rowScaleRight_rationalGL_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K)
    (ξ : Fin n → K) :
    rowScaleRight t (rationalGL n K γ * g) (diagVec (Fin n) K ξ) =
      rowScaleRight t g (diagVec (Fin n) K (ξ ᵥ* γ.val)) := by
  funext j
  simp only [rowScaleRight, Units.val_mul, ← Matrix.vecMul_vecMul]
  congr 1
  have h1 : diagVec (Fin n) K ξ ᵥ* (rationalGL n K γ).val = diagVec (Fin n) K (ξ ᵥ* γ.val) := by
    funext k
    simp only [Matrix.vecMul, dotProduct, diagVec, rationalGL_apply, _root_.map_sum, map_mul]
  rw [h1]

/-- Multiplying the idele `t` by a principal idele `Idele.diag a` scales the rational
row vector `ξ : Fin n → K` by `(a : K)`. -/
theorem rowScaleRight_mul_diag {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (a : Kˣ) (g : AdelicGL n K) (ξ : Fin n → K) :
    rowScaleRight (t * Idele.diag a) g (diagVec (Fin n) K ξ) =
      rowScaleRight t g (diagVec (Fin n) K ((a : K) • ξ)) := by
  funext j
  simp only [rowScaleRight, map_mul, Idele.toAdele_diag, Matrix.vecMul, dotProduct, diagVec,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Left multiplication by `scalarAdelicGL n c` inside `rowScaleRight` shifts the idele `t`
to `c * t`. -/
theorem rowScaleRight_scalarAdelicGL_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t c : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) :
    rowScaleRight t (scalarAdelicGL n c * g) x = rowScaleRight (c * t) g x := by
  funext j
  have hsc : x ᵥ* (scalarAdelicGL n c).val = fun i => Idele.toAdele c * x i := by
    funext i
    change ∑ k : Fin n, x k * Matrix.diagonal (fun _ => Idele.toAdele c) k i = _
    simp [Matrix.diagonal_apply, mul_comm]
  unfold rowScaleRight
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, hsc, map_mul]
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Arbitrary-degree global height decay for every `Φ ∈ SchwartzBruhat (Fin n) K`:
for every `N : ℕ`, `(∏ i : Fin n, (x i).height ^ N) * ‖Φ x‖` is uniformly bounded on `(𝔸_K)^n`. -/
theorem schwartzBruhat_arbitrary_height_bound {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (N : ℕ) :
    ∃ C ≥ 0, ∀ x : Fin n → Adele K, (∏ i : Fin n, (x i).height ^ N) * ‖Φ x‖ ≤ C := by
  refine Submodule.span_induction
    (p := fun f _ => ∃ C ≥ 0, ∀ x : Fin n → Adele K,
      (∏ i : Fin n, (x i).height ^ N) * ‖f x‖ ≤ C)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨T, rfl⟩
    let F_fin (w : FinPlace K) (y : FiniteVector (Fin n) w) : ℝ :=
      (∏ i : Fin n, max 1 ((Place.fin w).moduleCharacter (y i)) ^ N) * ‖T.fin w y‖
    have hF_nonneg : ∀ w y, 0 ≤ F_fin w y := fun w y =>
      mul_nonneg (Finset.prod_nonneg fun i _ =>
        pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (norm_nonneg _)
    have hF_basic : ∀ w : FinPlace K, T.fin w = basicVec (Fin n) w →
        ∀ y : FiniteVector (Fin n) w, F_fin w y ≤ 1 := by
      intro w hw y
      dsimp only [F_fin]
      rw [hw]
      by_cases hy : y ∈ integerVec (Fin n) K (Place.fin w)
      · have hmc : ∀ i : Fin n, max 1 ((Place.fin w).moduleCharacter (y i)) = 1 := by
          intro i
          have hmem : y i ∈ (Place.fin w).subring :=
            (AddSubgroup.mem_pi _).mp hy i (Set.mem_univ _)
          have hle : ‖y i‖ ≤ 1 := (Place.mem_subring_fin w (y i)).mp hmem
          exact max_eq_left (Place.mc_le_one (Place.fin w) hle)
        have hb : basicVec (Fin n) w y = 1 := indicator_of_mem hy _
        simp [hmc, hb]
      · have hb : basicVec (Fin n) w y = 0 := indicator_of_notMem hy _
        simp [hb]
    have hF_bdd : ∀ w : FinPlace K, ∃ M ≥ 1, ∀ y : FiniteVector (Fin n) w, F_fin w y ≤ M := by
      intro w
      have hcs : HasCompactSupport (F_fin w) :=
        ((T.finite_test w).2.norm).mul_left
      have hcont : Continuous (F_fin w) := by
        refine (continuous_finsetProd _ fun i _ => ?_).mul (T.finite_test w).1.continuous.norm
        exact (continuous_const.max
          ((Place.continuous_moduleCharacter (v := Place.fin w)).comp (continuous_apply i))).pow N
      obtain ⟨C₀, hC₀⟩ := hcs.exists_bound_of_continuous hcont
      refine ⟨max C₀ 1, le_max_right _ _, fun y => ?_⟩
      exact le_trans (le_abs_self _) (le_trans (by simpa [Real.norm_eq_abs] using hC₀ y)
        (le_max_left _ _))
    have hS_fin : {w : FinPlace K | T.fin w ≠ basicVec (Fin n) w}.Finite := T.standard
    let S : Finset (FinPlace K) := hS_fin.toFinset
    let M_fin (w : FinPlace K) : ℝ := if w ∈ S then Classical.choose (hF_bdd w) else 1
    have hM_ge_one : ∀ w : FinPlace K, 1 ≤ M_fin w := by
      intro w
      dsimp only [M_fin]
      split_ifs with hw
      · exact (Classical.choose_spec (hF_bdd w)).1
      · exact le_rfl
    have hF_le_M : ∀ (w : FinPlace K) (y : FiniteVector (Fin n) w), F_fin w y ≤ M_fin w := by
      intro w y
      dsimp only [M_fin]
      split_ifs with hw
      · exact (Classical.choose_spec (hF_bdd w)).2 y
      · have heq : T.fin w = basicVec (Fin n) w := by
          by_contra hne
          exact hw (hS_fin.mem_toFinset.mpr hne)
        exact hF_basic w heq y
    let D : ℕ := n * ∑ w : InfinitePlace K, (Place.inf w).deg * N
    let C_arch : ℝ :=
      (2 : ℝ) ^ D * ((Finset.Iic (D, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) T.arch
    have hC_arch_nn : 0 ≤ C_arch := by
      have h0 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (D, 0))
        (k := D) (n := 0) le_rfl le_rfl T.arch 0
      exact le_trans (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)) h0
    let C_tot : ℝ := C_arch * ∏ w ∈ S, M_fin w
    refine ⟨C_tot, mul_nonneg hC_arch_nn
      (Finset.prod_nonneg fun w _ => le_trans zero_le_one (hM_ge_one w)), fun x => ?_⟩
    let x_arch : ArchVector (Fin n) K := fun w i => x i (Place.inf w)
    have harch_bd :
        (∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) *
          ‖T.arch x_arch‖ ≤ C_arch := by
      have hlocal : ∀ (i : Fin n) (w : InfinitePlace K),
          max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N ≤
            (1 + ‖x_arch‖) ^ ((Place.inf w).deg * N) := by
        intro i w
        have h1 : 1 ≤ 1 + ‖x_arch‖ := le_add_of_nonneg_right (norm_nonneg _)
        have hnorm : ‖x i (Place.inf w)‖ ≤ 1 + ‖x_arch‖ := by
          have hw1 : ‖x_arch w i‖ ≤ ‖x_arch w‖ := norm_le_pi_norm (x_arch w) i
          have hw2 : ‖x_arch w‖ ≤ ‖x_arch‖ := norm_le_pi_norm x_arch w
          linarith [hw1, hw2]
        have hmc : max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ≤
            (1 + ‖x_arch‖) ^ (Place.inf w).deg := by
          rw [Place.moduleCharacter_def]
          exact max_le (one_le_pow₀ h1)
            (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
        calc max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N
            ≤ ((1 + ‖x_arch‖) ^ (Place.inf w).deg) ^ N :=
              pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmc N
          _ = (1 + ‖x_arch‖) ^ ((Place.inf w).deg * N) := (pow_mul _ _ _).symm
      have hprod_le :
          (∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) ≤
            (1 + ‖x_arch‖) ^ D := by
        calc (∏ i : Fin n, ∏ w : InfinitePlace K,
              max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N)
            ≤ ∏ _i : Fin n, ∏ w : InfinitePlace K,
                (1 + ‖x_arch‖) ^ ((Place.inf w).deg * N) := by
              refine prod_le_prod_real Finset.univ (fun i _ => Finset.prod_nonneg fun w _ =>
                pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) fun i _ => ?_
              exact prod_le_prod_real Finset.univ (fun w _ =>
                pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) fun w _ => hlocal i w
          _ = ∏ _i : Fin n, (1 + ‖x_arch‖) ^ (∑ w : InfinitePlace K, (Place.inf w).deg * N) := by
              refine Finset.prod_congr rfl fun _ _ => ?_
              rw [Finset.prod_pow_eq_pow_sum]
          _ = (1 + ‖x_arch‖) ^ D := by
              rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
      have hsch := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (D, 0))
        (k := D) (n := 0) le_rfl le_rfl T.arch x_arch
      rw [norm_iteratedFDeriv_zero] at hsch
      exact le_trans (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)) hsch
    have hsupp_h : ∀ i : Fin n, Function.HasFiniteMulSupport
        (fun w : FinPlace K => max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w)))) :=
      fun i => Place.eventually_iff_fin.mp (Adele.finite_height (x i))
    have hsupp_T : Function.HasFiniteMulSupport
        (fun w : FinPlace K => T.fin w (fun i => x i (Place.fin w))) := by
      have hx_int : ∀ᶠ w : FinPlace K in cofinite,
          (fun i => x i (Place.fin w)) ∈ integerVec (Fin n) K (Place.fin w) :=
        Place.eventually_iff_fin.mp (toLocal (Fin n) K x).2
      show ∀ᶠ w : FinPlace K in cofinite, T.fin w (fun i => x i (Place.fin w)) = 1
      filter_upwards [T.standard, hx_int] with w hw hx
      rw [hw]
      exact indicator_of_mem hx _
    let U : Finset (FinPlace K) :=
      S ∪ hsupp_T.toFinset ∪ Finset.univ.biUnion fun i : Fin n => (hsupp_h i).toFinset
    have hS_sub : S ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
    have hT_sub : Function.mulSupport
        (fun w : FinPlace K => T.fin w (fun i => x i (Place.fin w))) ⊆ (U : Set (FinPlace K)) := by
      intro w hw
      have hw1 : w ∈ hsupp_T.toFinset := hsupp_T.mem_toFinset.mpr hw
      exact Finset.mem_coe.mpr (Finset.subset_union_left (Finset.mem_union_right _ hw1))
    have hh_sub : ∀ i : Fin n, Function.mulSupport
        (fun w : FinPlace K => max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w)))) ⊆
          (U : Set (FinPlace K)) := by
      intro i w hw
      have hw1 : w ∈ (hsupp_h i).toFinset := (hsupp_h i).mem_toFinset.mpr hw
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hw1⟩))
    have hheight_split : ∀ i : Fin n,
        (x i).height ^ N =
          (∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) *
          (∏ w ∈ U, max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N) := by
      intro i
      change (∏ᶠ v : Place K, max 1 (v.moduleCharacter (x i v))) ^ N = _
      rw [Place.finprod_split (Adele.finite_height (x i)),
        finprod_eq_prod_of_mulSupport_subset _ (hh_sub i),
        mul_pow, Finset.prod_pow, Finset.prod_pow]
    have heval_norm : ‖T.eval x‖ =
        ‖T.arch x_arch‖ * ∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖ := by
      simp only [RestrictedTest.eval, restrictedTensor, toLocal_apply]
      rw [finprod_eq_prod_of_mulSupport_subset _ hT_sub, norm_mul, norm_prod]
    have hfin_bd :
        (∏ i : Fin n, ∏ w ∈ U,
            max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N) *
          (∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖) ≤ ∏ w ∈ S, M_fin w := by
      rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      calc ∏ w ∈ U, F_fin w (fun i => x i (Place.fin w))
          ≤ ∏ w ∈ U, M_fin w :=
            prod_le_prod_real U (fun w _ => hF_nonneg w _) fun w _ => hF_le_M w _
        _ = ∏ w ∈ S, M_fin w := by
            symm
            refine Finset.prod_subset hS_sub fun w _ hwS => ?_
            simp [M_fin, hwS]
    simp_rw [hheight_split]
    rw [Finset.prod_mul_distrib, heval_norm]
    calc ((∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) *
          (∏ i : Fin n, ∏ w ∈ U,
            max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N)) *
          (‖T.arch x_arch‖ * ∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖)
        = ((∏ i : Fin n, ∏ w : InfinitePlace K,
            max 1 ((Place.inf w).moduleCharacter (x i (Place.inf w))) ^ N) * ‖T.arch x_arch‖) *
          ((∏ i : Fin n, ∏ w ∈ U,
            max 1 ((Place.fin w).moduleCharacter (x i (Place.fin w))) ^ N) *
            ∏ w ∈ U, ‖T.fin w (fun i => x i (Place.fin w))‖) := by ring
      _ ≤ C_arch * ∏ w ∈ S, M_fin w :=
          mul_le_mul harch_bd hfin_bd
            (mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
              pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            hC_arch_nn
  · exact ⟨0, le_rfl, fun x => by simp⟩
  · rintro f₁ f₂ _ _ ⟨C₁, hC₁, hf₁⟩ ⟨C₂, hC₂, hf₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
    have hnn : 0 ≤ ∏ i : Fin n, (x i).height ^ N :=
      Finset.prod_nonneg fun i _ => pow_nonneg (Adele.height_pos (x i)).le N
    calc (∏ i : Fin n, (x i).height ^ N) * ‖(f₁ + f₂) x‖
        ≤ (∏ i : Fin n, (x i).height ^ N) * (‖f₁ x‖ + ‖f₂ x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hnn
      _ = (∏ i : Fin n, (x i).height ^ N) * ‖f₁ x‖ +
            (∏ i : Fin n, (x i).height ^ N) * ‖f₂ x‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hf₁ x) (hf₂ x)
  · rintro c f _ ⟨C, hC, hf⟩
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg c)
/-- For every idele `u : Idele K`, the adelic height of `Idele.toAdele u` dominates
`Idele.moduleCharacter u`. -/
theorem moduleCharacter_le_height_toAdele {K : Type*} [Field K] [NumberField K]
    (u : Idele K) :
    Idele.moduleCharacter u ≤ (Idele.toAdele u).height := by
  have hfin_u : Function.HasFiniteMulSupport
      (fun v : Place K => v.moduleCharacter ((u v : v.Completionˣ) : v.Completion)) :=
    Idele.finite_moduleCharacter u
  have hfin_h : Function.HasFiniteMulSupport
      (fun v : Place K => max 1 (v.moduleCharacter ((Idele.toAdele u) v))) :=
    Adele.finite_height (Idele.toAdele u)
  let S : Finset (Place K) := hfin_u.toFinset ∪ hfin_h.toFinset
  have hu_sub : Function.mulSupport
      (fun v : Place K => v.moduleCharacter ((u v : v.Completionˣ) : v.Completion)) ⊆
        (S : Set (Place K)) :=
    fun v hv => Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin_u.mem_toFinset.mpr hv))
  have hh_sub : Function.mulSupport
      (fun v : Place K => max 1 (v.moduleCharacter ((Idele.toAdele u) v))) ⊆
        (S : Set (Place K)) :=
    fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_h.mem_toFinset.mpr hv))
  rw [Idele.moduleCharacter_def u, Adele.height,
    finprod_eq_prod_of_mulSupport_subset _ hu_sub,
    finprod_eq_prod_of_mulSupport_subset _ hh_sub]
  exact prod_le_prod_real S
    (fun v _ => Place.moduleCharacter_nonneg v _) fun v _ => le_max_right 1 _

/-- Uniform geometry-of-numbers lattice-sum bound for `Adele.decay`:
there exists `K₀ ≥ 0` such that for every idele `t ∈ 𝔸_K^×` with `|t|_{𝔸_K} ≥ 1`,
`∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤ K₀`. -/
theorem tsum_adele_decay_idele_le (K : Type*) [Field K] [NumberField K] :
    ∃ K₀ ≥ 0, ∀ t : Idele K, 1 ≤ Idele.moduleCharacter t →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K₀ := by
  let U_open (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.ball (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let U_comp (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.closedBall (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let B₀ : Set (Adele K) := Adele.pi U_open
  let B_bar : Set (Adele K) := Adele.pi U_comp
  have hB_open : IsOpen B₀ := by
    refine Adele.isOpen_pi (fun v => ?_) ?_
    · dsimp only [U_open]
      split_ifs
      · exact Metric.isOpen_ball
      · exact Place.isOpen_subring v
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_open, hv]
  have hB_bar_comp : IsCompact B_bar := by
    refine Adele.isCompact_pi (fun v => ?_) ?_
    · dsimp only [U_comp]
      split_ifs with hv
      · exact isCompact_closedBall 0 (1 / 2)
      · exact Place.isCompact_subring v hv
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_comp, hv]
  have hB_sub : B₀ ⊆ B_bar := by
    intro y hy
    rw [Adele.mem_pi] at hy ⊢
    intro v
    specialize hy v
    dsimp only [U_open, U_comp] at hy ⊢
    split_ifs at hy ⊢
    · exact Metric.ball_subset_closedBall hy
    · exact hy
  have h0_mem : (0 : Adele K) ∈ B₀ := by
    rw [Adele.mem_pi]
    intro v
    dsimp only [U_open]
    split_ifs
    · exact Metric.mem_ball_self (by norm_num)
    · exact v.subring.zero_mem
  have hμ_pos : 0 < (Adele.dx K) B₀ :=
    hB_open.measure_pos (Adele.dx K) ⟨0, h0_mem⟩
  have hμ_lt_top : (Adele.dx K) B₀ < ⊤ :=
    lt_of_le_of_lt (measure_mono hB_sub) hB_bar_comp.measure_lt_top
  have hvol_pos : 0 < (Adele.dx K).real B₀ :=
    ENNReal.toReal_pos hμ_pos.ne' hμ_lt_top.ne
  have hy_height : ∀ y ∈ B₀, y.height = 1 := by
    intro y hy
    rw [Adele.mem_pi] at hy
    have hmc_one : ∀ v : Place K, max 1 (v.moduleCharacter (y v)) = 1 := by
      intro v
      apply max_eq_left
      apply Place.mc_le_one v
      have hyv := hy v
      dsimp only [U_open] at hyv
      by_cases hinf : v.IsInf
      · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hyv
        linarith
      · cases v with
        | inf w => exact absurd (Place.isInf_inf w) hinf
        | fin w =>
          simp only [Place.not_isInf_fin, ↓reduceIte] at hyv
          exact (Place.mem_subring_fin w _).mp hyv
    simp [Adele.height, hmc_one]
  obtain ⟨C_dec, hC_dec_nn, hdec_bd⟩ := Adele.decay_add_bound K
  let C₁ : ℝ := max C_dec 1
  have hC₁_pos : 0 < C₁ ^ 3 := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) 3
  have hdec_lower : ∀ (x : Adele K), ∀ y ∈ B₀, x.decay ≤ C₁ ^ 3 * (x + y).decay := by
    intro x y hy
    have h1 := hdec_bd (x + y) (-y)
    rw [add_neg_cancel_right, Adele.height_neg, hy_height y hy, mul_one] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC_dec_nn (le_max_left _ _) 3) (Adele.decay_nonneg _))
  let I_dec : ℝ := ∫ z : Adele K, z.decay ∂Adele.dx K
  have hI_dec_nn : 0 ≤ I_dec :=
    integral_nonneg fun z => Adele.decay_nonneg z
  let K_strict : ℝ := (C₁ ^ 3 * I_dec) / (Adele.dx K).real B₀
  have hstrict : ∀ t : Idele K, 1 < Idele.moduleCharacter t →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K_strict := by
    intro t ht
    let U_tr (β : K) : Set (Adele K) :=
      (fun y => Idele.toAdele t * algebraMap K (Adele K) β + y) '' B₀
    have hU_pre : ∀ β : K, U_tr β =
        (fun z => -(Idele.toAdele t * algebraMap K (Adele K) β) + z) ⁻¹' B₀ := by
      intro β
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hz
        refine ⟨-(Idele.toAdele t * algebraMap K (Adele K) β) + z, hz, ?_⟩
        abel_nf
    have hU_meas : ∀ β : K, MeasurableSet (U_tr β) := by
      intro β
      rw [hU_pre β]
      exact hB_open.measurableSet.preimage (measurable_const.add measurable_id)
    have hU_vol : ∀ β : K, (Adele.dx K).real (U_tr β) = (Adele.dx K).real B₀ := by
      intro β
      simp only [measureReal_def, hU_pre β, measure_preimage_add]
    have hU_disj : Pairwise fun β₁ β₂ : K => Disjoint (U_tr β₁) (U_tr β₂) := by
      intro β₁ β₂ hne
      rw [Set.disjoint_left]
      rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h2⟩
      let γ : Kˣ := Units.mk0 (β₁ - β₂) (sub_ne_zero.mpr hne)
      have hz_eq : Idele.toAdele (t * Idele.diag γ) = y₂ - y₁ := by
        dsimp only at h2
        rw [map_mul, Idele.toAdele_diag]
        change Idele.toAdele t * algebraMap K (Adele K) (β₁ - β₂) = y₂ - y₁
        rw [map_sub, mul_sub]
        calc Idele.toAdele t * algebraMap K (Adele K) β₁ -
              Idele.toAdele t * algebraMap K (Adele K) β₂
            = (Idele.toAdele t * algebraMap K (Adele K) β₁ + y₁) -
              (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₁) := by abel
          _ = (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₂) -
              (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₁) := by rw [← h2]
          _ = y₂ - y₁ := by abel
      have hmc_le_one : ∀ v : Place K,
          v.moduleCharacter ((t * Idele.diag γ) v : v.Completion) ≤ 1 := by
        intro v
        have hv_eq : (((t * Idele.diag γ) v : v.Completionˣ) : v.Completion) = y₂ v - y₁ v := by
          have h := congrArg (Adele.eval v) hz_eq
          simpa using h
        rw [hv_eq]
        apply Place.mc_le_one v
        rw [Adele.mem_pi] at hy₁ hy₂
        have h1v := hy₁ v
        have h2v := hy₂ v
        dsimp only [U_open] at h1v h2v
        by_cases hinf : v.IsInf
        · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at h1v h2v
          calc ‖y₂ v - y₁ v‖ ≤ ‖y₂ v‖ + ‖y₁ v‖ := norm_sub_le _ _
            _ ≤ 1 := by linarith
        · cases v with
          | inf w => exact absurd (Place.isInf_inf w) hinf
          | fin w =>
            simp only [Place.not_isInf_fin, ↓reduceIte] at h1v h2v
            exact (Place.mem_subring_fin w _).mp ((Place.fin w).subring.sub_mem h2v h1v)
      have hprod_le : Idele.moduleCharacter (t * Idele.diag γ) ≤ 1 := by
        have hfin := Idele.finite_moduleCharacter (t * Idele.diag γ)
        rw [Idele.moduleCharacter_def, finprod_eq_prod_of_mulSupport_subset _
          (fun v hv => Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hv))]
        exact prod_le_one_real hfin.toFinset
          (fun v _ => Place.moduleCharacter_nonneg v _) fun v _ => hmc_le_one v
      rw [map_mul, Idele.moduleCharacter_diag, mul_one] at hprod_le
      exact (not_lt_of_ge hprod_le) ht
    have hfin_sum : ∀ F : Finset K,
        (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K_strict := by
      intro F
      have hterm : ∀ β ∈ F,
          (Adele.dx K).real B₀ * (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
            C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K := by
        intro β _
        rw [← hU_vol β]
        have hconst : (Adele.dx K).real (U_tr β) *
            (Idele.toAdele t * algebraMap K (Adele K) β).decay =
              ∫ _z in U_tr β, (Idele.toAdele t * algebraMap K (Adele K) β).decay ∂Adele.dx K := by
          rw [setIntegral_const, smul_eq_mul]
        rw [hconst, ← integral_const_mul]
        refine setIntegral_mono_on (integrableOn_const (by
          rw [hU_pre β, measure_preimage_add]
          exact hμ_lt_top.ne))
          (Adele.integrable_decay.integrableOn.const_mul (C₁ ^ 3))
          (hU_meas β) fun z hz => ?_
        rcases hz with ⟨y, hy, rfl⟩
        exact hdec_lower _ y hy
      have hsum_le :
          (Adele.dx K).real B₀ *
              (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
            C₁ ^ 3 * I_dec := by
        rw [Finset.mul_sum]
        calc ∑ β ∈ F, (Adele.dx K).real B₀ *
                (Idele.toAdele t * algebraMap K (Adele K) β).decay
            ≤ ∑ β ∈ F, C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K :=
              Finset.sum_le_sum hterm
          _ = C₁ ^ 3 * ∑ β ∈ F, ∫ z in U_tr β, z.decay ∂Adele.dx K :=
              (Finset.mul_sum _ _ _).symm
          _ = C₁ ^ 3 * ∫ z in (⋃ β ∈ F, U_tr β), z.decay ∂Adele.dx K := by
              congr 1
              symm
              exact integral_biUnion_finset F (fun β _ => hU_meas β)
                (hU_disj.set_pairwise ↑F) (fun β _ => Adele.integrable_decay.integrableOn)
          _ ≤ C₁ ^ 3 * I_dec := by
              refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
              exact setIntegral_le_integral Adele.integrable_decay
                (.of_forall fun z => Adele.decay_nonneg z)
      exact (le_div_iff₀' hvol_pos).mpr hsum_le
    have hsum : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
      summable_of_sum_le (fun β => Adele.decay_nonneg _) hfin_sum
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_sum⟩
  obtain ⟨a₀, ha₀_mod, _⟩ := Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1
  let H₀ : ℝ := (Idele.toAdele a₀).height ^ 3
  have hH₀_nn : 0 ≤ H₀ := pow_nonneg (Adele.height_pos _).le 3
  refine ⟨H₀ * K_strict, mul_nonneg hH₀_nn
    (div_nonneg (mul_nonneg hC₁_pos.le hI_dec_nn) hvol_pos.le), fun t ht => ?_⟩
  have ha₀t : 1 < Idele.moduleCharacter (a₀ * t) := by
    rw [map_mul, ha₀_mod]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith [ht, hexp]
  obtain ⟨hsum_at, htsum_at⟩ := hstrict (a₀ * t) ha₀t
  have hpt : ∀ β : K,
      (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
        H₀ * (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay := by
    intro β
    have hmul_h : (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ≤
        (Idele.toAdele a₀).height * (Idele.toAdele t * algebraMap K (Adele K) β).height := by
      rw [map_mul, mul_assoc]
      exact Adele.height_mul (Idele.toAdele a₀) (Idele.toAdele t * algebraMap K (Adele K) β)
    have hpow : (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3 ≤
        H₀ * (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 := by
      calc (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3
          ≤ ((Idele.toAdele a₀).height *
              (Idele.toAdele t * algebraMap K (Adele K) β).height) ^ 3 :=
            pow_le_pow_left₀ (Adele.height_pos _).le hmul_h 3
        _ = H₀ * (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 := mul_pow _ _ 3
    have hp1 : 0 < (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 :=
      pow_pos (Adele.height_pos _) 3
    have hp2 : 0 < (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3 :=
      pow_pos (Adele.height_pos _) 3
    change ((Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3)⁻¹ ≤
      H₀ * ((Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3)⁻¹
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp1 hp2, one_mul]
    exact hpow
  have hsum_t : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
    Summable.of_nonneg_of_le (fun β => Adele.decay_nonneg _) hpt (hsum_at.mul_left H₀)
  refine ⟨hsum_t, ?_⟩
  calc (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay)
      ≤ ∑' β : K, H₀ * (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay :=
        hsum_t.tsum_le_tsum hpt (hsum_at.mul_left H₀)
    _ = H₀ * ∑' β : K, (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay :=
        tsum_mul_left
    _ ≤ H₀ * K_strict := mul_le_mul_of_nonneg_left htsum_at hH₀_nn
/-- Rank-`n` global Mirabolic theta series on `GL_n(𝔸_K) × 𝔸_K^×`:
`Θ(Φ, g, t) = ∑_{ξ ∈ K^n \ {0}} Φ(rowScaleRight t g (diagVec ξ))`. -/
def mirabolicTheta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (g : AdelicGL n K) (t : Idele K) : ℂ :=
  ∑' ξ : {x : Fin n → K // x ≠ 0}, Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))

theorem mirabolicTheta_decomp_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ g t = mirabolicTheta (fun y => Φ (rowScaleRight 1 g y)) 1 t := by
  unfold mirabolicTheta
  refine tsum_congr fun ξ => ?_
  rw [rowScaleRight_decomp]

/-- Adding the origin term `Φ(0)` to `mirabolicTheta Φ g t` recovers the full `K^n` lattice
sum `vecTraceSum (Fin n) K (fun x => Φ (rowScaleRight t g x))`. -/
theorem mirabolicTheta_add_zero {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ g t + Φ 0 =
      vecTraceSum (Fin n) K (fun x => Φ (rowScaleRight t g x)) := by
  have hsum_norm := (vector_poisson (schwartzBruhat_rowScaleRight t g hΦ)).1
  have hsum : Summable (fun ξ : Fin n → K => Φ (rowScaleRight t g (diagVec (Fin n) K ξ))) :=
    hsum_norm.of_norm
  rw [vecTraceSum, ← hsum.tsum_subtype_add_tsum_subtype_compl {x : Fin n → K | x ≠ 0}]
  have hcompl : (∑' ξ : ({x : Fin n → K | x ≠ 0}ᶜ : Set (Fin n → K)),
      Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))) = Φ 0 := by
    let z0 : ({x : Fin n → K | x ≠ 0}ᶜ : Set (Fin n → K)) := ⟨0, by simp⟩
    rw [tsum_eq_single z0 fun ⟨x, hx⟩ hne =>
      absurd (Subtype.ext (by simpa [z0] using hx)) hne]
    have h0 : diagVec (Fin n) K (0 : Fin n → K) = 0 := by
      funext i
      simp [diagVec]
    change Φ (rowScaleRight t g (diagVec (Fin n) K 0)) = Φ 0
    rw [h0, rowScaleRight_zero]
  rw [hcompl]
  rfl

/-- Exact global Mirabolic Poisson summation identity on `(𝔸_K)^n`:
`Θ(Φ, g, t) + Φ(0) = (|t|^n |det g|)⁻¹ (Θ(Φ̂, (g⁻¹)ᵀ, t⁻¹) + Φ̂(0))`. -/
theorem mirabolicTheta_poisson {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ g t + Φ 0 =
      (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
        (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
          vecFourier (Fin n) K Φ 0) := by
  rw [mirabolicTheta_add_zero hΦ g t,
    (vector_poisson (schwartzBruhat_rowScaleRight t g hΦ)).2.2,
    vecFourier_rowScaleRight t g hΦ,
    mirabolicTheta_add_zero (vecFourier_mem hΦ) (glContragredient g) t⁻¹]
  simp only [vecTraceSum, tsum_mul_left]

/-- Left `GL_n(K)`-invariance of the rank-`n` Mirabolic theta series. -/
theorem mirabolicTheta_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (γ : Matrix.GeneralLinearGroup (Fin n) K)
    (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ (rationalGL n K γ * g) t = mirabolicTheta Φ g t := by
  let e : {x : Fin n → K // x ≠ 0} ≃ {x : Fin n → K // x ≠ 0} :=
    { toFun := fun ξ => ⟨ξ.1 ᵥ* γ.val, fun h0 => ξ.2 (by
        have h1 := congrArg (fun v => v ᵥ* (γ⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).val) h0
        simpa [Matrix.vecMul_vecMul] using h1)⟩
      invFun := fun ξ => ⟨ξ.1 ᵥ* (γ⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).val, fun h0 =>
        ξ.2 (by
          have h1 := congrArg (fun v => v ᵥ* γ.val) h0
          simpa [Matrix.vecMul_vecMul] using h1)⟩
      left_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul])
      right_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul]) }
  unfold mirabolicTheta
  simp_rw [rowScaleRight_rationalGL_mul]
  exact e.tsum_eq fun ξ => Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))

/-- Idelic periodicity `Θ(Φ, g, t · a) = Θ(Φ, g, t)` (`a ∈ K^×`) of `mirabolicTheta`. -/
theorem mirabolicTheta_periodic {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (g : AdelicGL n K) :
    Idele.Periodic (mirabolicTheta Φ g) := by
  intro t a
  let e : {x : Fin n → K // x ≠ 0} ≃ {x : Fin n → K // x ≠ 0} :=
    { toFun := fun ξ => ⟨(a : K) • ξ.1, fun h0 => ξ.2 (by
        have h1 := congrArg (((a⁻¹ : Kˣ) : K) • ·) h0
        rw [smul_zero, ← mul_smul, Units.inv_mul, one_smul] at h1
        exact h1)⟩
      invFun := fun ξ => ⟨((a⁻¹ : Kˣ) : K) • ξ.1, fun h0 => ξ.2 (by
        have h1 := congrArg ((a : K) • ·) h0
        rw [smul_zero, ← mul_smul, Units.mul_inv, one_smul] at h1
        exact h1)⟩
      left_inv := fun ξ => Subtype.ext (by dsimp only; rw [← mul_smul, Units.inv_mul, one_smul])
      right_inv := fun ξ => Subtype.ext (by dsimp only; rw [← mul_smul, Units.mul_inv, one_smul]) }
  unfold mirabolicTheta
  simp_rw [rowScaleRight_mul_diag]
  exact e.tsum_eq fun ξ => Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))

/-- Adelic center shift identity `Θ(Φ, c I_n · g, t) = Θ(Φ, g, c t)` for `c ∈ 𝔸_K^×`. -/
theorem mirabolicTheta_scalarAdelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (c : Idele K) (g : AdelicGL n K) (t : Idele K) :
    mirabolicTheta Φ (scalarAdelicGL n c * g) t = mirabolicTheta Φ g (c * t) := by
  unfold mirabolicTheta
  refine tsum_congr fun ξ => ?_
  rw [rowScaleRight_scalarAdelicGL_mul]

/-- Measurability of `t ↦ mirabolicTheta Φ g t` on `Idele K` for `Φ ∈ SchwartzBruhat (Fin n) K`. -/
theorem measurable_mirabolicTheta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (g : AdelicGL n K) :
    Measurable (mirabolicTheta Φ g) := by
  have : Countable (Fin n → K) :=
    (principalEquivVec (Fin n) K).countable_iff.mpr (principalVec_countable (Fin n) K)
  have hΦ_cont : Continuous Φ := (schwartzBruhat_summation hΦ).1
  refine Measurable.tsum fun ξ => ?_
  refine (hΦ_cont.comp (continuous_pi fun j => ?_)).measurable
  exact Idele.continuous_toAdele.mul continuous_const

/-- Arbitrary-degree rapid decay of the rank-`n` Mirabolic theta series for `|t|_{𝔸_K} ≥ 1`:
for every `M : ℕ`, there exists `C ≥ 0` such that `‖Θ(Φ, g, t)‖ ≤ C · |t|_{𝔸_K}^{-M}` for all
`t ∈ 𝔸_K^×` with `1 ≤ |t|_{𝔸_K}`. -/
theorem mirabolicTheta_rapid_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (M : ℕ) :
    ∃ C ≥ 0, ∀ t : Idele K, 1 ≤ Idele.moduleCharacter t →
      ‖mirabolicTheta Φ g t‖ ≤ C * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  let Ψ : (Fin n → Adele K) → ℂ := fun y => Φ (rowScaleRight 1 g y)
  have hΨ : Ψ ∈ SchwartzBruhat (Fin n) K := schwartzBruhat_rowScaleRight 1 g hΦ
  obtain ⟨C₀, hC₀_nn, hΨ_bd⟩ := schwartzBruhat_arbitrary_height_bound hΨ (M + 3)
  obtain ⟨K₀, hK₀_nn, hdecay_bd⟩ := tsum_adele_decay_idele_le K
  refine ⟨C₀ * K₀ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₀_nn n), fun t ht => ?_⟩
  rw [mirabolicTheta_decomp_one]
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t ht
  have hterm_bd : ∀ ξ : {x : Fin n → K // x ≠ 0},
      ‖Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖ ≤
        (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) *
          ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay := by
    intro ξ
    have hex : ∃ i₀ : Fin n, ξ.1 i₀ ≠ 0 := Function.ne_iff.mp ξ.2
    obtain ⟨i₀, hi₀⟩ := hex
    let y : Fin n → Adele K := rowScaleRight t 1 (diagVec (Fin n) K ξ.1)
    have hy_eq : ∀ i : Fin n, y i = Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i) := by
      intro i
      simp [y, rowScaleRight, diagVec, Matrix.vecMul, dotProduct, Matrix.one_apply]
    have hi₀_h : Idele.moduleCharacter t ≤ (y i₀).height := by
      rw [hy_eq i₀]
      let γ : Kˣ := Units.mk0 (ξ.1 i₀) hi₀
      have h1 : Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i₀) =
          Idele.toAdele (t * Idele.diag γ) := by
        rw [map_mul, Idele.toAdele_diag]
        rfl
      rw [h1]
      have h2 := moduleCharacter_le_height_toAdele (t * Idele.diag γ)
      rwa [map_mul, Idele.moduleCharacter_diag, mul_one] at h2
    have hpow_prod :
        ((Idele.moduleCharacter t) ^ M * ∏ i : Fin n, (y i).height ^ 3) ≤
          ∏ i : Fin n, (y i).height ^ (M + 3) := by
      have hsplit : (∏ i : Fin n, (y i).height ^ (M + 3)) =
          (∏ i : Fin n, (y i).height ^ M) * (∏ i : Fin n, (y i).height ^ 3) := by
        simp_rw [pow_add]
        exact Finset.prod_mul_distrib
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.prod_nonneg fun i _ => pow_nonneg (Adele.height_pos (y i)).le 3)
      have hsingle : (y i₀).height ^ M ≤ ∏ i : Fin n, (y i).height ^ M :=
        single_le_prod_real Finset.univ
          (fun i _ => one_le_pow₀ (Adele.one_le_height (y i)))
          (Finset.mem_univ i₀)
      exact le_trans (pow_le_pow_left₀ (Idele.moduleCharacter_pos t).le hi₀_h M) hsingle
    have hmain := le_trans
      (mul_le_mul_of_nonneg_right hpow_prod (norm_nonneg (Ψ y))) (hΨ_bd y)
    have hpos_t : 0 < (Idele.moduleCharacter t) ^ M :=
      pow_pos (Idele.moduleCharacter_pos t) M
    have hpos_h : 0 < ∏ i : Fin n, (y i).height ^ 3 :=
      Finset.prod_pos fun i _ => pow_pos (Adele.height_pos (y i)) 3
    have hdecay_prod : (∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) =
        (∏ i : Fin n, (y i).height ^ 3)⁻¹ := by
      simp_rw [← hy_eq, Adele.decay, Finset.prod_inv_distrib]
    rw [hdecay_prod]
    exact (le_mul_inv_iff₀ hpos_h).mpr
      ((le_mul_inv_iff₀ hpos_t).mpr (by linarith [hmain]))
  let d (β : K) : ℝ := (Idele.toAdele t * algebraMap K (Adele K) β).decay
  have hfin_pi : ∀ (m : ℕ) (F : Finset (Fin m → K)),
      (∑ ξ ∈ F, ∏ i : Fin m, d (ξ i)) ≤ K₀ ^ m := by
    intro m
    induction m with
    | zero =>
      intro F
      rw [pow_zero]
      have hcard : F.card ≤ 1 := le_trans (Finset.card_le_univ F) (by simp)
      calc ∑ ξ ∈ F, ∏ i : Fin 0, d (ξ i)
          = ∑ _ξ ∈ F, (1 : ℝ) := by simp
        _ = (F.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
    | succ k ih =>
      intro F
      let S₀ : Finset K := F.image (fun ξ => ξ 0)
      let S_tail : Finset (Fin k → K) := F.image Fin.tail
      let emb : (K × (Fin k → K)) ↪ (Fin (k + 1) → K) :=
        ⟨fun p => Fin.cons p.1 p.2, fun p₁ p₂ h => Prod.ext
          (by simpa using congrFun h 0)
          (funext fun i => by simpa using congrFun h i.succ)⟩
      have hsub : F ⊆ (S₀ ×ˢ S_tail).map emb := by
        intro ξ hξ
        rw [Finset.mem_map]
        refine ⟨(ξ 0, Fin.tail ξ), Finset.mem_product.mpr ⟨?_, ?_⟩, Fin.cons_self_tail ξ⟩
        · exact Finset.mem_image_of_mem (fun η : Fin (k + 1) → K => η 0) hξ
        · exact Finset.mem_image_of_mem (Fin.tail : (Fin (k + 1) → K) → (Fin k → K)) hξ
      calc ∑ ξ ∈ F, ∏ i : Fin (k + 1), d (ξ i)
          ≤ ∑ ξ ∈ (S₀ ×ˢ S_tail).map emb, ∏ i : Fin (k + 1), d (ξ i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _
        _ = (∑ a ∈ S₀, d a) * (∑ η ∈ S_tail, ∏ i : Fin k, d (η i)) := by
            rw [Finset.sum_map, Finset.sum_product]
            have hcons : ∀ (a : K) (η : Fin k → K),
                (∏ i : Fin (k + 1), d (emb (a, η) i)) = d a * ∏ i : Fin k, d (η i) := by
              intro a η
              rw [Fin.prod_univ_succ]
              rfl
            simp_rw [hcons, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
        _ ≤ K₀ * K₀ ^ k := by
            refine mul_le_mul ?_ (ih S_tail)
              (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _)
              hK₀_nn
            exact le_trans (hsum_d.sum_le_tsum S₀ fun _ _ => Adele.decay_nonneg _) htsum_d
        _ = K₀ ^ (k + 1) := (pow_succ' _ _).symm
  have hsum_pi : Summable (fun ξ : Fin n → K => ∏ i : Fin n, d (ξ i)) :=
    summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _) (hfin_pi n)
  have hfin_sub : ∀ F : Finset {x : Fin n → K // x ≠ 0},
      (∑ ξ ∈ F, ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) ≤
        K₀ ^ n := by
    intro F
    let emb_sub : {x : Fin n → K // x ≠ 0} ↪ (Fin n → K) := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : (∑ ξ ∈ F, ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) =
        ∑ ξ ∈ F.map emb_sub, ∏ i : Fin n, d (ξ i) := by
      rw [Finset.sum_map]
      rfl
    rw [heq]
    exact hfin_pi n (F.map emb_sub)
  have hsum_sub : Summable (fun ξ : {x : Fin n → K // x ≠ 0} =>
      ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) :=
    summable_of_sum_le
      (fun _ => Finset.prod_nonneg fun _ _ => Adele.decay_nonneg _) hfin_sub
  have hsub_le_full :
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay) ≤ K₀ ^ n :=
    hsum_sub.tsum_le_of_sum_le hfin_sub
  have hC_fac_nn : 0 ≤ C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹ :=
    mul_nonneg hC₀_nn (inv_nonneg.mpr (pow_pos (Idele.moduleCharacter_pos t) M).le)
  have hsum_norm : Summable (fun ξ : {x : Fin n → K // x ≠ 0} =>
      ‖Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsum_sub.mul_left _)
  unfold mirabolicTheta
  calc ‖∑' ξ : {x : Fin n → K // x ≠ 0}, Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖
      ≤ ∑' ξ : {x : Fin n → K // x ≠ 0}, ‖Ψ (rowScaleRight t 1 (diagVec (Fin n) K ξ.1))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' ξ : {x : Fin n → K // x ≠ 0},
          (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) *
            ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay :=
        hsum_norm.tsum_le_tsum hterm_bd (hsum_sub.mul_left _)
    _ = (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) *
          ∑' ξ : {x : Fin n → K // x ≠ 0},
            ∏ i : Fin n, (Idele.toAdele t * algebraMap K (Adele K) (ξ.1 i)).decay :=
        tsum_mul_left
    _ ≤ (C₀ * ((Idele.moduleCharacter t) ^ M)⁻¹) * K₀ ^ n :=
        mul_le_mul_of_nonneg_left hsub_le_full hC_fac_nn
    _ = (C₀ * K₀ ^ n) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by ring

/-- Small-idele polynomial growth bound for `mirabolicTheta` when `|t|_{𝔸_K} ≤ 1`:
there exists `C ≥ 0` such that `‖Θ(Φ, g, t)‖ ≤ C · |t|_{𝔸_K}^{-n}` for all `t ∈ 𝔸_K^×`
with `|t|_{𝔸_K} ≤ 1`. -/
theorem mirabolicTheta_bound_le_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    ∃ C ≥ 0, ∀ t : Idele K, Idele.moduleCharacter t ≤ 1 →
      ‖mirabolicTheta Φ g t‖ ≤ C * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
  have hΦ_hat : vecFourier (Fin n) K Φ ∈ SchwartzBruhat (Fin n) K :=
    vecFourier_mem hΦ
  obtain ⟨C₁, hC₁_nn, hdual_bd⟩ :=
    mirabolicTheta_rapid_decay_ge_one hΦ_hat (glContragredient g) 0
  have hdet_pos0 : 0 < adelicGLDetMod g :=
    Idele.moduleCharacter_pos (adelicGLDetIdele g)
  have hdet_pos : 0 < (adelicGLDetMod g)⁻¹ := inv_pos.mpr hdet_pos0
  let C_tot : ℝ := ‖Φ 0‖ + (adelicGLDetMod g)⁻¹ * (C₁ + ‖vecFourier (Fin n) K Φ 0‖)
  refine ⟨C_tot, by positivity, fun t ht => ?_⟩
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  have ht_inv_ge : 1 ≤ Idele.moduleCharacter t⁻¹ := by
    rw [map_inv]
    exact one_le_inv₀ ht_pos |>.mpr ht
  have hpoiss := mirabolicTheta_poisson hΦ g t
  have htheta_eq : mirabolicTheta Φ g t =
      (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
        (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
          vecFourier (Fin n) K Φ 0) - Φ 0 :=
    eq_sub_of_add_eq hpoiss
  have h1_le_inv : 1 ≤ ((Idele.moduleCharacter t) ^ n)⁻¹ :=
    one_le_inv₀ (pow_pos ht_pos n) |>.mpr (pow_le_one₀ ht_pos.le ht)
  have hd_bd : ‖mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹‖ ≤ C₁ := by
    simpa using hdual_bd t⁻¹ ht_inv_ge
  rw [htheta_eq]
  calc ‖(((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
          (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
            vecFourier (Fin n) K Φ 0) - Φ 0‖
      ≤ ‖(((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
          (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
            vecFourier (Fin n) K Φ 0)‖ + ‖Φ 0‖ := norm_sub_le _ _
    _ = ((Idele.moduleCharacter t) ^ n)⁻¹ * (adelicGLDetMod g)⁻¹ *
          ‖mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g) t⁻¹ +
            vecFourier (Fin n) K Φ 0‖ + ‖Φ 0‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (pow_pos ht_pos n).le hdet_pos0.le),
          mul_inv, mul_assoc]
    _ ≤ ((Idele.moduleCharacter t) ^ n)⁻¹ *
          ((adelicGLDetMod g)⁻¹ * (C₁ + ‖vecFourier (Fin n) K Φ 0‖)) +
        ‖Φ 0‖ * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
        refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) h1_le_inv)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_pos ht_pos n).le)
        refine mul_le_mul_of_nonneg_left ?_ hdet_pos.le
        exact le_trans (norm_add_le _ _) (add_le_add_left hd_bd _)
    _ = C_tot * ((Idele.moduleCharacter t) ^ n)⁻¹ := by
        dsimp only [C_tot]
        ring

end MirabolicThetaAndRapidDecay
section IdelicSliceIntegrabilityAndShellVolume

private lemma standard_zeta_not_analyticAt_one (K : Type*) [Field K] [NumberField K] :
    ¬ AnalyticAt ℂ (Thesis.Z ((1 : CFT.Hecke K).standard) 1) 1 := by
  let : Thesis.LTheory := TruthMines.Core.NumberTheory.Arith.Thesis.assemblyStepLTheory
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  have heq_gt : ∀ {s : ℂ}, 1 < s.re →
      (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s = (1 : CFT.Hecke K).L ∅ s := by
    intro s hs
    have hs0 : 0 < s.re := lt_trans zero_lt_one hs
    exact (1 : CFT.Hecke K).standard_product hs0
      ((1 : CFT.Hecke K).L_empty_hasProd hs)
      (Thesis.Test.Z_hasProd (1 : CFT.Hecke K) hf₀ hs)
  have hev₂ : (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) =ᶠ[𝓝[≠] (2 : ℂ)]
      (1 : CFT.Hecke K).L ∅ := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    exact eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun s hs => heq_gt hs)
  have hinv_nf : MeromorphicNFOn (1 : CFT.Hecke K).invArch Set.univ :=
    fun s _ => ((1 : CFT.Hecke K).analyticAt_invArch s).meromorphicNFAt
  have hM_lhs : MeromorphicOn
      (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) Set.univ :=
    hinv_nf.meromorphicOn.mul
      (Thesis.Tate.completed_nf (Thesis.thetaStar f₀) 1).meromorphicOn
  have hM_rhs : MeromorphicOn ((1 : CFT.Hecke K).L ∅) Set.univ :=
    (1 : CFT.Hecke K).L_meromorphicOn ∅
  have hev₁ : (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) =ᶠ[𝓝[≠] (1 : ℂ)]
      (1 : CFT.Hecke K).L ∅ :=
    Thesis.mero_eq_on isPreconnected_univ hM_lhs hM_rhs
      (Set.mem_univ (2 : ℂ)) hev₂ (Set.mem_univ (1 : ℂ))
  intro hZ_an
  have hprod_an : AnalyticAt ℂ (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) 1 :=
    ((1 : CFT.Hecke K).analyticAt_invArch 1).mul hZ_an
  have hord_eq : meromorphicOrderAt ((1 : CFT.Hecke K).L ∅) 1 =
      meromorphicOrderAt (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) 1 :=
    meromorphicOrderAt_congr hev₁.symm
  have hord_L : meromorphicOrderAt ((1 : CFT.Hecke K).L ∅) 1 = (-1 : ℤ) := by
    simpa using CFT.Hecke.L_order_one (1 : CFT.Hecke K) ∅
  rw [hord_L, hprod_an.meromorphicOrderAt_eq] at hord_eq
  cases h : analyticOrderAt (fun s => (1 : CFT.Hecke K).invArch s * Thesis.Z f₀ 1 s) 1 with
  | top =>
    rw [h] at hord_eq
    exact WithTop.coe_ne_top hord_eq
  | coe m =>
    rw [h] at hord_eq
    change ((-1 : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) at hord_eq
    have hm : (-1 : ℤ) = (m : ℤ) := WithTop.coe_inj.mp hord_eq
    omega

/-- The idelic slice measure `Idele.classSlice K` on `𝔸_K^×` is nonvanishing for every
number field `K`. -/
theorem idele_classSlice_ne_zero (K : Type*) [Field K] [NumberField K] :
    Idele.classSlice K ≠ 0 := by
  intro h0
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  have hev₂ : Thesis.Z f₀ 1 =ᶠ[𝓝[≠] (2 : ℂ)] (0 : ℂ → ℂ) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun s hs => ?_)
    change Thesis.Tate.completed (Thesis.thetaStar f₀) 1 s = 0
    rw [hf₀.zetaPair.completed_eq 1 hs]
    unfold Thesis.Tate.zeta
    rw [h0, integral_zero_measure]
  have hzero_nf : MeromorphicNFOn (0 : ℂ → ℂ) Set.univ :=
    fun s _ => analyticAt_const.meromorphicNFAt
  have hZ_zero : Thesis.Z f₀ 1 = 0 :=
    Thesis.meroNF_ext (Thesis.Tate.completed_nf _ _) hzero_nf hev₂
  apply standard_zeta_not_analyticAt_one K
  rw [hZ_zero]
  exact analyticAt_const

private lemma standard_hat_zero_ne_zero (K : Type*) [Field K] [NumberField K] :
    Thesis.tensor (Thesis.hat ((1 : CFT.Hecke K).standard)) 0 ≠ 0 := by
  intro hv0
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  obtain ⟨a, ha_mod, _⟩ := Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1
  have ha_ne : Idele.moduleCharacter a ≠ 1 := by
    rw [ha_mod]
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  have hpair0 : Thesis.Tate.Pair (Thesis.thetaStar f₀) (Thesis.thetaStar (Thesis.hat f₀))
      (Thesis.tensor f₀ 0) 0 := by
    have hp := hf₀.thetaStar_pair
    rwa [hv0] at hp
  have hpair1 : Thesis.Tate.Pair
      (Thesis.Tate.diff (Thesis.thetaStar f₀) a 1)
      (Thesis.Tate.diff (Thesis.thetaStar (Thesis.hat f₀)) a⁻¹
        (1 / (Idele.moduleCharacter a : ℂ))) 0 0 := by
    have hp := hpair0.diff a 1
    simpa using hp
  let F₁ : Idele K → ℂ := Thesis.Tate.diff (Thesis.thetaStar f₀) a 1
  have hF₁_an : ∀ s : ℂ, AnalyticAt ℂ (Thesis.Tate.zeta F₁ 1) s :=
    Thesis.Tate.Pair.center_analytic 1 hpair1 (hf₀.regular.diff a 1)
      (hf₀.hat.regular.diff a⁻¹ _)
  let g_quot : ℂ → ℂ := fun s => Thesis.Tate.zeta F₁ 1 s / Thesis.Tate.delta 1 a s
  have hdel_ne1 : Thesis.Tate.delta (1 : CFT.Hecke K) a 1 ≠ 0 :=
    Thesis.Tate.delta_ne 1 ha_ne (by norm_num : (1 : ℂ).re ≠ 0)
  have hg_an1 : AnalyticAt ℂ g_quot 1 :=
    (hF₁_an 1).div (Thesis.Tate.delta_analytic 1 a 1) hdel_ne1
  have hF₁_nf : MeromorphicNFOn (Thesis.Tate.zeta F₁ 1) Set.univ :=
    fun s _ => (hF₁_an s).meromorphicNFAt
  have hdel_nf : MeromorphicNFOn (Thesis.Tate.delta (1 : CFT.Hecke K) a) Set.univ :=
    fun s _ => (Thesis.Tate.delta_analytic 1 a s).meromorphicNFAt
  have hg_mero : MeromorphicOn g_quot Set.univ :=
    hF₁_nf.meromorphicOn.div hdel_nf.meromorphicOn
  have hev₂ : Thesis.Z f₀ 1 =ᶠ[𝓝[≠] (2 : ℂ)] g_quot := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun s hs => ?_)
    have hdel_s : Thesis.Tate.delta (1 : CFT.Hecke K) a s ≠ 0 :=
      Thesis.Tate.delta_ne 1 ha_ne (lt_trans zero_lt_one hs).ne'
    have hdiff_s : Thesis.Tate.zeta F₁ 1 s =
        Thesis.Tate.delta 1 a s * Thesis.Tate.zeta (Thesis.thetaStar f₀) 1 s := by
      have hd := hf₀.regular.zeta_diff 1 a 1 hs
      simpa [F₁, Thesis.Tate.delta] using hd
    change Thesis.Tate.completed (Thesis.thetaStar f₀) 1 s =
      Thesis.Tate.zeta F₁ 1 s / Thesis.Tate.delta 1 a s
    rw [hf₀.zetaPair.completed_eq 1 hs, hdiff_s, mul_div_cancel_left₀ _ hdel_s]
  have hev₁ : Thesis.Z f₀ 1 =ᶠ[𝓝[≠] (1 : ℂ)] g_quot :=
    Thesis.mero_eq_on isPreconnected_univ
      (Thesis.Tate.completed_nf _ _).meromorphicOn
      hg_mero (Set.mem_univ (2 : ℂ)) hev₂ (Set.mem_univ (1 : ℂ))
  exact standard_zeta_not_analyticAt_one K
    (Thesis.mero_analytic (Thesis.Tate.completed_nf _ _ (Set.mem_univ 1)) hg_an1 hev₁)

/-- Small-idele power integrability on `Idele.classSlice K`:
for every `R > 0` and `ε > 0`, `1_{|t| ≤ R} |t|_{𝔸_K}^ε` is integrable with respect to
`Idele.classSlice K`. -/
theorem integrableOn_idele_le_rpow {K : Type*} [Field K] [NumberField K]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Integrable (Set.indicator {t : Idele K | Idele.moduleCharacter t ≤ R}
      (fun t => (Idele.moduleCharacter t) ^ ε)) (Idele.classSlice K) := by
  let f₀ : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf₀ : Thesis.Test f₀ := CFT.Hecke.test_standard (1 : CFT.Hecke K)
  let u₀ : ℂ := Thesis.tensor f₀ 0
  let v₀ : ℂ := Thesis.tensor (Thesis.hat f₀) 0
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr (standard_hat_zero_ne_zero K)
  obtain ⟨C₄, hC₄_nn, hbd₄⟩ := Thesis.Test.height_bound hf₀.hat 4
  obtain ⟨K₀, hK₀_nn, hdecay⟩ := tsum_adele_decay_idele_le K
  have htheta_hat_bd : ∀ w : Idele K, 1 ≤ Idele.moduleCharacter w →
      ‖Thesis.thetaStar (Thesis.hat f₀) w‖ ≤ (C₄ * K₀) * (Idele.moduleCharacter w)⁻¹ := by
    intro w hw
    obtain ⟨hsum_d, htsum_d⟩ := hdecay w hw
    have hterm : ∀ x : Kˣ,
        ‖Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖ ≤
          (C₄ * (Idele.moduleCharacter w)⁻¹) *
            (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay := by
      intro x
      let z : Adele K := Idele.toAdele (w * Idele.diag x)
      have hz_eq : z = Idele.toAdele w * algebraMap K (Adele K) (x : K) := by
        simp [z, map_mul, Idele.toAdele_diag]
      have hwh : Idele.moduleCharacter w ≤ z.height := by
        have h1 := moduleCharacter_le_height_toAdele (w * Idele.diag x)
        rwa [map_mul, Idele.moduleCharacter_diag, mul_one] at h1
      have hpow : Idele.moduleCharacter w * z.height ^ 3 ≤ z.height ^ 4 := by
        have h4 : z.height ^ 4 = z.height * z.height ^ 3 := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right hwh (pow_nonneg (Adele.height_pos z).le 3)
      have hmain := le_trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (hbd₄ z)
      have hw_pos : 0 < Idele.moduleCharacter w := Idele.moduleCharacter_pos w
      have hh_pos : 0 < z.height ^ 3 := pow_pos (Adele.height_pos z) 3
      rw [← hz_eq]
      change ‖Thesis.tensor (Thesis.hat f₀) z‖ ≤
        (C₄ * (Idele.moduleCharacter w)⁻¹) * (z.height ^ 3)⁻¹
      exact (le_mul_inv_iff₀ hh_pos).mpr ((le_mul_inv_iff₀ hw_pos).mpr (by linarith [hmain]))
    let emb : Kˣ ↪ K := ⟨Units.val, fun _ _ => Units.ext⟩
    have hfin_u : ∀ F : Finset Kˣ,
        (∑ x ∈ F, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) ≤ K₀ := by
      intro F
      have heq_u : (∑ x ∈ F, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) =
          ∑ β ∈ F.map emb, (Idele.toAdele w * algebraMap K (Adele K) β).decay := by
        rw [Finset.sum_map]
        rfl
      rw [heq_u]
      exact le_trans (hsum_d.sum_le_tsum (F.map emb) fun _ _ => Adele.decay_nonneg _) htsum_d
    have hsum_u : Summable (fun x : Kˣ =>
        (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) :=
      summable_of_sum_le (fun _ => Adele.decay_nonneg _) hfin_u
    have htsum_u : (∑' x : Kˣ, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay) ≤ K₀ :=
      hsum_u.tsum_le_of_sum_le hfin_u
    have hC_nn : 0 ≤ C₄ * (Idele.moduleCharacter w)⁻¹ :=
      mul_nonneg hC₄_nn (inv_nonneg.mpr (Idele.moduleCharacter_pos w).le)
    have hsum_norm : Summable (fun x : Kˣ =>
        ‖Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum_u.mul_left _)
    change ‖∑' x : Kˣ, Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖ ≤ _
    calc ‖∑' x : Kˣ, Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖
        ≤ ∑' x : Kˣ, ‖Thesis.tensor (Thesis.hat f₀) (Idele.toAdele (w * Idele.diag x))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' x : Kˣ, (C₄ * (Idele.moduleCharacter w)⁻¹) *
            (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay :=
          hsum_norm.tsum_le_tsum hterm (hsum_u.mul_left _)
      _ = (C₄ * (Idele.moduleCharacter w)⁻¹) *
            ∑' x : Kˣ, (Idele.toAdele w * algebraMap K (Adele K) (x : K)).decay :=
          tsum_mul_left
      _ ≤ (C₄ * (Idele.moduleCharacter w)⁻¹) * K₀ :=
          mul_le_mul_of_nonneg_left htsum_u hC_nn
      _ = (C₄ * K₀) * (Idele.moduleCharacter w)⁻¹ := by ring
  let D_den : ℝ := 4 * (C₄ * K₀ + ‖u₀‖ + 1)
  have hD_pos : 0 < D_den := by
    have : 0 ≤ C₄ * K₀ := mul_nonneg hC₄_nn hK₀_nn
    have : 0 ≤ ‖u₀‖ := norm_nonneg u₀
    positivity
  let δ₀ : ℝ := min 1 (‖v₀‖ / D_den)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hv₀_pos hD_pos)
  have htheta_lower : ∀ u : Idele K, Idele.moduleCharacter u ≤ δ₀ →
      (‖v₀‖ / 2) * (Idele.moduleCharacter u)⁻¹ ≤ ‖Thesis.thetaStar f₀ u‖ := by
    intro u hu
    have hu_pos : 0 < Idele.moduleCharacter u := Idele.moduleCharacter_pos u
    have hu_le1 : Idele.moduleCharacter u ≤ 1 := le_trans hu (min_le_left _ _)
    have hu_le_div : Idele.moduleCharacter u ≤ ‖v₀‖ / D_den := le_trans hu (min_le_right _ _)
    have hu_mul_D : Idele.moduleCharacter u * D_den ≤ ‖v₀‖ :=
      (le_div_iff₀ hD_pos).mp hu_le_div
    have hinv_ge1 : 1 ≤ Idele.moduleCharacter u⁻¹ := by
      rw [map_inv]
      exact one_le_inv₀ hu_pos |>.mpr hu_le1
    have hhat_u : ‖Thesis.thetaStar (Thesis.hat f₀) u⁻¹‖ ≤ C₄ * K₀ * Idele.moduleCharacter u := by
      have h1 := htheta_hat_bd u⁻¹ hinv_ge1
      rwa [map_inv, inv_inv] at h1
    have hpair_u : Thesis.thetaStar f₀ u + u₀ =
        ((Idele.moduleCharacter u : ℝ) : ℂ)⁻¹ *
          (Thesis.thetaStar (Thesis.hat f₀) u⁻¹ + v₀) :=
      hf₀.thetaStar_pair u
    have hnorm_rhs :
        (Idele.moduleCharacter u)⁻¹ * (‖v₀‖ - ‖Thesis.thetaStar (Thesis.hat f₀) u⁻¹‖) ≤
          ‖Thesis.thetaStar f₀ u + u₀‖ := by
      rw [hpair_u, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hu_pos.le)
      have htri := norm_sub_norm_le v₀ (-Thesis.thetaStar (Thesis.hat f₀) u⁻¹)
      rw [sub_neg_eq_add, norm_neg, add_comm] at htri
      exact htri
    have htri2 : ‖Thesis.thetaStar f₀ u + u₀‖ - ‖u₀‖ ≤ ‖Thesis.thetaStar f₀ u‖ := by
      have h := norm_add_le (Thesis.thetaStar f₀ u) u₀
      linarith
    have hCK_le : C₄ * K₀ * Idele.moduleCharacter u ≤ ‖v₀‖ / 4 := by
      have h1 : 4 * (C₄ * K₀ * Idele.moduleCharacter u) ≤ Idele.moduleCharacter u * D_den := by
        dsimp only [D_den]
        have : 0 ≤ ‖u₀‖ := norm_nonneg u₀
        nlinarith [hu_pos.le]
      linarith [h1, hu_mul_D]
    have hu0_le : ‖u₀‖ ≤ (Idele.moduleCharacter u)⁻¹ * (‖v₀‖ / 4) := by
      rw [inv_mul_eq_div, le_div_iff₀ hu_pos]
      have h1 : 4 * (‖u₀‖ * Idele.moduleCharacter u) ≤ Idele.moduleCharacter u * D_den := by
        dsimp only [D_den]
        have : 0 ≤ C₄ * K₀ := mul_nonneg hC₄_nn hK₀_nn
        nlinarith [hu_pos.le]
      linarith [h1, hu_mul_D]
    have hstep1 : (Idele.moduleCharacter u)⁻¹ * (3 * ‖v₀‖ / 4) ≤
        ‖Thesis.thetaStar f₀ u + u₀‖ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hu_pos.le)) hnorm_rhs
      linarith [hhat_u, hCK_le]
    linarith [htri2, hstep1, hu0_le]
  let ratio : ℝ := δ₀ / R
  have hratio_pos : 0 < ratio := div_pos hδ₀_pos hR
  obtain ⟨a, ha_mod_exp, _⟩ := Thesis.Tate.exists_exp (1 : CFT.Hecke K) (Real.log ratio)
  have ha_mod : Idele.moduleCharacter a = ratio := by
    rw [ha_mod_exp, Real.exp_log hratio_pos]
  let s₀ : ℂ := ((1 + ε : ℝ) : ℂ)
  have hs₀_re : 1 < s₀.re := by
    simp [s₀]
    linarith
  have hint_raw : Integrable (Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀)
      (Idele.classSlice K) := hf₀.regular.int 1 hs₀_re
  have hint_shift : Integrable
      (fun t => Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t))
      (Idele.classSlice K) :=
    (Idele.Periodic.shift (hf₀.regular.periodic_twist 1 s₀) a).1.mpr hint_raw
  let c_pos : ℝ := (‖v₀‖ / 2) * ratio ^ ε
  have hc_pos : 0 < c_pos := mul_pos (half_pos hv₀_pos) (Real.rpow_pos_of_pos hratio_pos ε)
  have hdom : Integrable
      (fun t => c_pos⁻¹ * ‖Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t)‖)
      (Idele.classSlice K) :=
    hint_shift.norm.const_mul c_pos⁻¹
  have hmeas_set : MeasurableSet {t : Idele K | Idele.moduleCharacter t ≤ R} :=
    measurableSet_Iic.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_fn : AEStronglyMeasurable
      (Set.indicator {t : Idele K | Idele.moduleCharacter t ≤ R}
        (fun t => (Idele.moduleCharacter t) ^ ε)) (Idele.classSlice K) :=
    ((Idele.continuous_moduleCharacter.rpow_const fun _ => Or.inr hε.le).aestronglyMeasurable).indicator
      hmeas_set
  refine hdom.mono' hmeas_fn (.of_forall fun t => ?_)
  by_cases ht : t ∈ {t : Idele K | Idele.moduleCharacter t ≤ R}
  · rw [Set.indicator_of_mem ht]
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hat_le : Idele.moduleCharacter (a * t) ≤ δ₀ := by
      rw [map_mul, ha_mod]
      dsimp only [ratio]
      calc (δ₀ / R) * Idele.moduleCharacter t ≤ (δ₀ / R) * R :=
          mul_le_mul_of_nonneg_left ht hratio_pos.le
        _ = δ₀ := div_mul_cancel₀ δ₀ hR.ne'
    have hlow := htheta_lower (a * t) hat_le
    have hnorm_tw : ‖Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t)‖ =
        ‖Thesis.thetaStar f₀ (a * t)‖ * (Idele.moduleCharacter (a * t)) ^ (1 + ε) := by
      unfold Thesis.Tate.twist
      rw [norm_mul, CFT.Hecke.norm_zetaTwist]
      simp [s₀]
    have hat_pos : 0 < Idele.moduleCharacter (a * t) := Idele.moduleCharacter_pos (a * t)
    have hrpow_id : (Idele.moduleCharacter (a * t))⁻¹ *
        (Idele.moduleCharacter (a * t)) ^ (1 + ε) =
          ratio ^ ε * (Idele.moduleCharacter t) ^ ε := by
      rw [Real.rpow_add hat_pos 1 ε, Real.rpow_one, ← mul_assoc,
        inv_mul_cancel₀ hat_pos.ne', one_mul, map_mul, ha_mod,
        Real.mul_rpow hratio_pos.le ht_pos.le]
    have hc_mul : c_pos * (Idele.moduleCharacter t) ^ ε ≤
        ‖Thesis.Tate.twist (Thesis.thetaStar f₀) 1 s₀ (a * t)‖ := by
      rw [hnorm_tw]
      calc c_pos * (Idele.moduleCharacter t) ^ ε
          = (‖v₀‖ / 2) * ((Idele.moduleCharacter (a * t))⁻¹ *
              (Idele.moduleCharacter (a * t)) ^ (1 + ε)) := by
            rw [hrpow_id]
            dsimp only [c_pos]
            ring
        _ = ((‖v₀‖ / 2) * (Idele.moduleCharacter (a * t))⁻¹) *
              (Idele.moduleCharacter (a * t)) ^ (1 + ε) := (mul_assoc _ _ _).symm
        _ ≤ ‖Thesis.thetaStar f₀ (a * t)‖ * (Idele.moduleCharacter (a * t)) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hat_pos.le _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le ε)]
    exact (le_inv_mul_iff₀ hc_pos).mpr hc_mul
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (norm_nonneg _)

/-- Large-idele power integrability on `Idele.classSlice K`:
for every `r > 0` and `ε > 0`, `1_{|t| ≥ r} |t|_{𝔸_K}^{-ε}` is integrable with respect to
`Idele.classSlice K`. -/
theorem integrableOn_idele_ge_neg_rpow {K : Type*} [Field K] [NumberField K]
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Integrable (Set.indicator {t : Idele K | r ≤ Idele.moduleCharacter t}
      (fun t => (Idele.moduleCharacter t) ^ (-ε))) (Idele.classSlice K) := by
  let S_sm : Set (Idele K) := {u : Idele K | Idele.moduleCharacter u ≤ r⁻¹}
  let S_lg : Set (Idele K) := {t : Idele K | r ≤ Idele.moduleCharacter t}
  let f_small : Idele K → ℝ := S_sm.indicator (fun u => (Idele.moduleCharacter u) ^ ε)
  have hf_int : Integrable (fun u => (f_small u : ℂ)) (Idele.classSlice K) :=
    (integrableOn_idele_le_rpow (K := K) (inv_pos.mpr hr) hε).ofReal
  have hf_per : Idele.Periodic (fun u => (f_small u : ℂ)) := by
    intro u x
    dsimp only [f_small]
    have hmc : Idele.moduleCharacter (u * Idele.diag x) = Idele.moduleCharacter u := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    by_cases hu : u ∈ S_sm
    · have hux : u * Idele.diag x ∈ S_sm := by simpa [S_sm, hmc] using hu
      rw [Set.indicator_of_mem hux, Set.indicator_of_mem hu, hmc]
    · have hux : u * Idele.diag x ∉ S_sm := by simpa [S_sm, hmc] using hu
      rw [Set.indicator_of_notMem hux, Set.indicator_of_notMem hu]
  have hf_inv : Integrable (fun t => (f_small t⁻¹ : ℂ)) (Idele.classSlice K) :=
    (Idele.Periodic.invert hf_per).1.mpr hf_int
  have heq : S_lg.indicator (fun t => (Idele.moduleCharacter t) ^ (-ε)) =
      fun t => ‖(f_small t⁻¹ : ℂ)‖ := by
    funext t
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hiff : t ∈ S_lg ↔ t⁻¹ ∈ S_sm := by
      change r ≤ Idele.moduleCharacter t ↔ Idele.moduleCharacter t⁻¹ ≤ r⁻¹
      rw [map_inv]
      exact (inv_le_inv₀ ht_pos hr).symm
    dsimp only [f_small]
    by_cases ht : t ∈ S_lg
    · have ht' : t⁻¹ ∈ S_sm := hiff.mp ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht', Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Idele.moduleCharacter_pos t⁻¹).le ε),
        map_inv, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
    · have ht' : t⁻¹ ∉ S_sm := mt hiff.mpr ht
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht', Complex.ofReal_zero, norm_zero]
  change Integrable (S_lg.indicator (fun t => (Idele.moduleCharacter t) ^ (-ε))) (Idele.classSlice K)
  rw [heq]
  exact hf_inv.norm

/-- Fundamental idelic shell `S_a = {t ∈ 𝔸_K^× | 1 ≤ |t|_{𝔸_K} < |a|_{𝔸_K}}`. -/
def ideleShell {K : Type*} [Field K] [NumberField K] (a : Idele K) : Set (Idele K) :=
  {t : Idele K | 1 ≤ Idele.moduleCharacter t ∧ Idele.moduleCharacter t < Idele.moduleCharacter a}

theorem measurableSet_ideleShell {K : Type*} [Field K] [NumberField K] (a : Idele K) :
    MeasurableSet (ideleShell a) :=
  (measurableSet_Ici.preimage Idele.continuous_moduleCharacter.measurable).inter
    (measurableSet_Iio.preimage Idele.continuous_moduleCharacter.measurable)

/-- For every idele `a` with `1 < |a|_{𝔸_K}`, the fundamental shell `ideleShell a` has strictly
positive and finite measure under `Idele.classSlice K`. -/
theorem ideleShell_measure_pos_and_lt_top {K : Type*} [Field K] [NumberField K]
    {a : Idele K} (ha : 1 < Idele.moduleCharacter a) :
    0 < (Idele.classSlice K) (ideleShell a) ∧ (Idele.classSlice K) (ideleShell a) < ⊤ ∧
      0 < (Idele.classSlice K).real (ideleShell a) := by
  have ha_pos : 0 < Idele.moduleCharacter a := lt_trans zero_lt_one ha
  have hshell_lt_top_of_upper : ∀ (R : ℝ), 0 < R →
      ∀ {S : Set (Idele K)}, MeasurableSet S →
        (∀ t ∈ S, 1 ≤ Idele.moduleCharacter t ∧ Idele.moduleCharacter t ≤ R) →
        (Idele.classSlice K) S < ⊤ := by
    intro R hR S hS hS_bd
    let S_R : Set (Idele K) := {u : Idele K | Idele.moduleCharacter u ≤ R}
    have hdom := integrableOn_idele_le_rpow (K := K) hR zero_lt_one
    have hind : Integrable (S.indicator (fun _ : Idele K => (1 : ℝ))) (Idele.classSlice K) := by
      refine hdom.mono' (aestronglyMeasurable_const.indicator hS) (.of_forall fun t => ?_)
      by_cases ht : t ∈ S
      · have ht_R : t ∈ S_R := (hS_bd t ht).2
        rw [Set.indicator_of_mem ht]
        change ‖(1 : ℝ)‖ ≤ S_R.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
        rw [Set.indicator_of_mem ht_R, Real.rpow_one, Real.norm_eq_abs, abs_one]
        exact (hS_bd t ht).1
      · rw [Set.indicator_of_notMem ht, norm_zero]
        change (0 : ℝ) ≤ S_R.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
        by_cases h2 : t ∈ S_R
        · rw [Set.indicator_of_mem h2]
          exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le 1
        · rw [Set.indicator_of_notMem h2]
    have hlint := hind.lintegral_lt_top
    have hle_m : (Idele.classSlice K) S ≤
        ∫⁻ t, ENNReal.ofReal (S.indicator (fun _ : Idele K => (1 : ℝ)) t) ∂Idele.classSlice K := by
      rw [← lintegral_indicator_one hS]
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ S <;> simp [ht]
    exact lt_of_le_of_lt hle_m hlint
  have hlt_top : (Idele.classSlice K) (ideleShell a) < ⊤ :=
    hshell_lt_top_of_upper (Idele.moduleCharacter a) ha_pos (measurableSet_ideleShell a)
      fun t ht => ⟨ht.1, ht.2.le⟩
  have hpos : 0 < (Idele.classSlice K) (ideleShell a) := by
    by_contra hnot
    have hzero : (Idele.classSlice K) (ideleShell a) = 0 :=
      le_antisymm (not_lt.mp hnot) zero_le
    let f_ind : Idele K → ℂ := Set.indicator (ideleShell a) (fun _ => (1 : ℂ))
    have hf_per : Idele.Periodic f_ind := by
      intro t x
      have hmc : Idele.moduleCharacter (t * Idele.diag x) = Idele.moduleCharacter t := by
        rw [map_mul, Idele.moduleCharacter_diag, mul_one]
      have hmem_iff : t * Idele.diag x ∈ ideleShell a ↔ t ∈ ideleShell a := by
        simp [ideleShell, hmc]
      dsimp only [f_ind]
      by_cases ht : t ∈ ideleShell a
      · rw [Set.indicator_of_mem (hmem_iff.mpr ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp ht), Set.indicator_of_notMem ht]
    have hint0 : ∫ t, f_ind t ∂Idele.classSlice K = 0 := by
      dsimp only [f_ind]
      rw [integral_indicator (measurableSet_ideleShell a), setIntegral_const,
        measureReal_def, hzero, ENNReal.toReal_zero, zero_smul]
    have hshift_zero : ∀ k : ℤ,
        (Idele.classSlice K) ((fun t => a ^ (-k) * t) ⁻¹' ideleShell a) = 0 := by
      intro k
      let S_k : Set (Idele K) := (fun t => a ^ (-k) * t) ⁻¹' ideleShell a
      have hSk_meas : MeasurableSet S_k :=
        (measurableSet_ideleShell a).preimage (by
          have : Continuous (fun t : Idele K => a ^ (-k) * t) :=
            (Homeomorph.mulLeft (a ^ (-k))).continuous
          exact this.measurable)
      have hfeq : (fun t => f_ind (a ^ (-k) * t)) = Set.indicator S_k (fun _ => (1 : ℂ)) := by
        funext t
        dsimp only [f_ind]
        by_cases ht : t ∈ S_k
        · have hta : a ^ (-k) * t ∈ ideleShell a := ht
          rw [Set.indicator_of_mem hta, Set.indicator_of_mem ht]
        · have hta : a ^ (-k) * t ∉ ideleShell a := ht
          rw [Set.indicator_of_notMem hta, Set.indicator_of_notMem ht]
      have hf_int0 : Integrable f_ind (Idele.classSlice K) := by
        dsimp only [f_ind]
        rw [integrable_indicator_iff (measurableSet_ideleShell a)]
        exact integrableOn_const hlt_top.ne
      obtain ⟨hSk_int, hSk_val⟩ := Idele.Periodic.shift hf_per (a ^ (-k))
      have hSk_int' := hSk_int.mpr hf_int0
      rw [hfeq] at hSk_int' hSk_val
      have hSk_fin : (Idele.classSlice K) S_k < ⊤ := by
        have hlint := hSk_int'.norm.lintegral_lt_top
        have hle_m : (Idele.classSlice K) S_k ≤
            ∫⁻ t, ENNReal.ofReal ‖S_k.indicator (fun _ : Idele K => (1 : ℂ)) t‖
              ∂Idele.classSlice K := by
          rw [← lintegral_indicator_one hSk_meas]
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ S_k <;> simp [ht]
        exact lt_of_le_of_lt hle_m hlint
      rw [hint0, integral_indicator hSk_meas, setIntegral_const,
        Complex.real_smul, mul_one] at hSk_val
      have hreal0 : (Idele.classSlice K).real S_k = 0 := Complex.ofReal_eq_zero.mp hSk_val
      by_contra hne0
      exact absurd hreal0 (ENNReal.toReal_pos hne0 hSk_fin.ne).ne'
    have hcover : (⋃ k : ℤ, (fun t => a ^ (-k) * t) ⁻¹' ideleShell a) = Set.univ := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have hlog_a : 0 < Real.log (Idele.moduleCharacter a) := Real.log_pos ha
      have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      let k : ℤ := ⌊Real.log (Idele.moduleCharacter t) / Real.log (Idele.moduleCharacter a)⌋
      refine ⟨k, ?_⟩
      have hk_le : (k : ℝ) * Real.log (Idele.moduleCharacter a) ≤
          Real.log (Idele.moduleCharacter t) :=
        (le_div_iff₀ hlog_a).mp (Int.floor_le _)
      have hk_lt : Real.log (Idele.moduleCharacter t) <
          ((k : ℝ) + 1) * Real.log (Idele.moduleCharacter a) :=
        (div_lt_iff₀ hlog_a).mp (Int.lt_floor_add_one _)
      have hmc_shift : Idele.moduleCharacter (a ^ (-k) * t) =
          (Idele.moduleCharacter a) ^ (-k) * Idele.moduleCharacter t := by
        rw [map_mul, map_zpow]
      have hlog_shift : Real.log (Idele.moduleCharacter (a ^ (-k) * t)) =
          -(k : ℝ) * Real.log (Idele.moduleCharacter a) + Real.log (Idele.moduleCharacter t) := by
        rw [hmc_shift, Real.log_mul (zpow_pos ha_pos (-k)).ne' ht_pos.ne',
          Real.log_zpow, Int.cast_neg]
      refine ⟨?_, ?_⟩
      · rw [← Real.log_le_log_iff zero_lt_one (Idele.moduleCharacter_pos (a ^ (-k) * t)),
          Real.log_one, hlog_shift]
        linarith
      · rw [← Real.log_lt_log_iff (Idele.moduleCharacter_pos (a ^ (-k) * t)) ha_pos, hlog_shift]
        linarith
    have huniv0 : (Idele.classSlice K) Set.univ = 0 := by
      rw [← hcover]
      exact measure_iUnion_null hshift_zero
    exact idele_classSlice_ne_zero K (Measure.measure_univ_eq_zero.mp huniv0)
  exact ⟨hpos, hlt_top, ENNReal.toReal_pos hpos.ne' hlt_top.ne⟩

end IdelicSliceIntegrabilityAndShellVolume

section MirabolicEisensteinContinuationAndResidue

private lemma ofReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') z,
    ← Complex.ofReal_log hx.le]

/-- Rank-`n` idelic Mellin transform `∫_{K^× \ 𝔸_K^×} F(t) χ(t)^n |t|_{𝔸_K}^{n s} d^×t`. -/
def mirabolicZeta {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (F : Idele K → ℂ) (χ : CFT.Hecke K) (s : ℂ) : ℂ :=
  Thesis.Tate.zeta F (χ ^ n) ((n : ℂ) * s)

/-- Rank-`n` double-difference operator `Δ_{a, |a|^n} ∘ Δ_{a, 1}` annihilating both `1` and
`|t|_{𝔸_K}^{-n}` in the rank-`n` Mirabolic Poisson identity. -/
def mirabolicCentered {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (F : Idele K → ℂ) (a : Idele K) : Idele K → ℂ :=
  Thesis.Tate.diff (Thesis.Tate.diff F a 1) a (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ)

/-- Rank-`n` double-difference denominator
`(1 - χ(a)^{-n} |a|^{-n s}) (1 - χ(a)^{-n} |a|^{-n(s - 1)})`. -/
def mirabolicDenom {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) : ℂ :=
  Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * s) *
    Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * (s - 1))

/-- Entire numerator of the rank-`n` Mirabolic Eisenstein series:
`χ(det g) |det g|_{𝔸_K}^s ∫_{K^× \ 𝔸_K^×} (mirabolicCentered n Θ(Φ, g, ·) a)(t) χ(t)^n |t|^{n s} d^×t`. -/
def mirabolicCompletedNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K)
    (a : Idele K) (s : ℂ) : ℂ :=
  (χ (adelicGLDetIdele g) : ℂ) * ((adelicGLDetMod g : ℝ) : ℂ) ^ s *
    mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ s

/-- Auxiliary raw quotient `mirabolicCompletedNum / mirabolicDenom` for an auxiliary idele `a`. -/
def mirabolicRaw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K)
    (a : Idele K) (s : ℂ) : ℂ :=
  mirabolicCompletedNum Φ χ g a s / mirabolicDenom n χ a s

/-- Canonical base idele `a₀ ∈ 𝔸_K^×` with `|a₀|_{𝔸_K} = exp 1 > 1`. -/
def mirabolicBaseIdele (K : Type*) [Field K] [NumberField K] : Idele K :=
  (Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1).choose

theorem mirabolicBaseIdele_moduleCharacter (K : Type*) [Field K] [NumberField K] :
    Idele.moduleCharacter (mirabolicBaseIdele K) = Real.exp 1 :=
  (Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1).choose_spec.1

theorem one_lt_mirabolicBaseIdele_moduleCharacter (K : Type*) [Field K] [NumberField K] :
    1 < Idele.moduleCharacter (mirabolicBaseIdele K) := by
  rw [mirabolicBaseIdele_moduleCharacter]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Normal-form meromorphic continuation of the rank-`n` global Mirabolic Eisenstein series
`E(g; Φ, χ, s)` on `ℂ`. -/
def mirabolicEisenstein {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K) : ℂ → ℂ :=
  toMeromorphicNFOn (mirabolicRaw Φ χ g (mirabolicBaseIdele K)) Set.univ

theorem mirabolicEisenstein_meromorphicNFOn {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K) (g : AdelicGL n K) :
    MeromorphicNFOn (mirabolicEisenstein Φ χ g) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ Set.univ

theorem analyticAt_mirabolicDenom {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicDenom n χ a) s := by
  unfold mirabolicDenom
  have h1 : AnalyticAt ℂ ((Thesis.Tate.delta (χ ^ n) a) ∘ fun z : ℂ => (n : ℂ) * z) s :=
    AnalyticAt.comp (Thesis.Tate.delta_analytic (χ ^ n) a ((n : ℂ) * s))
      (analyticAt_const.mul analyticAt_id)
  have h2 : AnalyticAt ℂ ((Thesis.Tate.delta (χ ^ n) a) ∘ fun z : ℂ => (n : ℂ) * (z - 1)) s :=
    AnalyticAt.comp (Thesis.Tate.delta_analytic (χ ^ n) a ((n : ℂ) * (s - 1)))
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  exact h1.mul h2

theorem mirabolicDenom_ne_of_one_lt_re {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (χ : CFT.Hecke K) {a : Idele K}
    (ha : Idele.moduleCharacter a ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    mirabolicDenom n χ a s ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hre1 : ((n : ℂ) * s).re ≠ 0 := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact (mul_pos hn_pos (lt_trans zero_lt_one hs)).ne'
  have hre2 : ((n : ℂ) * (s - 1)).re ≠ 0 := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.sub_re,
      Complex.one_re, zero_mul, sub_zero]
    exact (mul_pos hn_pos (sub_pos.mpr hs)).ne'
  exact mul_ne_zero (Thesis.Tate.delta_ne (χ ^ n) ha hre1)
    (Thesis.Tate.delta_ne (χ ^ n) ha hre2)

theorem exists_mirabolicDenom_ne {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (χ : CFT.Hecke K) (s : ℂ)
    (hs : χ ^ n = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a : Idele K, Idele.moduleCharacter a ≠ 1 ∧ mirabolicDenom n χ a s ≠ 0 := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hs0 : s.re = 0
  · obtain ⟨a, ha_ne, hdel1⟩ := Thesis.Tate.exists_delta_ne (χ ^ n) ((n : ℂ) * s)
      (fun hχ => mul_ne_zero hn_c (hs hχ).1)
    have hre2 : ((n : ℂ) * (s - 1)).re ≠ 0 := by
      simp [hs0, hn_r]
    exact ⟨a, ha_ne, mul_ne_zero hdel1 (Thesis.Tate.delta_ne (χ ^ n) ha_ne hre2)⟩
  · obtain ⟨a, ha_ne, hdel2⟩ := Thesis.Tate.exists_delta_ne (χ ^ n) ((n : ℂ) * (s - 1))
      (fun hχ => mul_ne_zero hn_c (sub_ne_zero.mpr (hs hχ).2))
    have hre1 : ((n : ℂ) * s).re ≠ 0 := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_ne_zero hn_r hs0
    exact ⟨a, ha_ne, mul_ne_zero (Thesis.Tate.delta_ne (χ ^ n) ha_ne hre1) hdel2⟩

theorem mirabolicDenom_dual {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (χ : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    mirabolicDenom n χ⁻¹ a⁻¹ (1 - s) = mirabolicDenom n χ a s := by
  have hpow_inv : (χ⁻¹ : CFT.Hecke K) ^ n = (χ ^ n)⁻¹ := inv_pow χ n
  have hfac1 : Thesis.Tate.delta (χ⁻¹ ^ n) a⁻¹ ((n : ℂ) * (1 - s)) =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * (s - 1)) := by
    unfold Thesis.Tate.delta
    rw [hpow_inv, inv_inv, CFT.Hecke.zetaTwist_apply, CFT.Hecke.zetaTwist_apply,
      CFT.Hecke.inv_apply, ← map_inv (χ ^ n), map_inv Idele.moduleCharacter]
    have ha_pos : 0 < Idele.moduleCharacter a := Idele.moduleCharacter_pos a
    have hcpow : ((Idele.moduleCharacter a : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s)) =
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * (s - 1)) := by
      rw [← Complex.ofReal_inv, ofReal_cpow_eq_exp ha_pos,
        ofReal_cpow_eq_exp (inv_pos.mpr ha_pos), Real.log_inv, Complex.ofReal_neg]
      congr 1
      ring
    rw [hcpow, Complex.ofReal_inv]
  have hfac2 : Thesis.Tate.delta (χ⁻¹ ^ n) a⁻¹ ((n : ℂ) * ((1 - s) - 1)) =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * s) := by
    unfold Thesis.Tate.delta
    rw [hpow_inv, inv_inv, CFT.Hecke.zetaTwist_apply, CFT.Hecke.zetaTwist_apply,
      CFT.Hecke.inv_apply, ← map_inv (χ ^ n), map_inv Idele.moduleCharacter]
    have ha_pos : 0 < Idele.moduleCharacter a := Idele.moduleCharacter_pos a
    have hcpow : ((Idele.moduleCharacter a : ℝ) : ℂ) ^ ((n : ℂ) * ((1 - s) - 1)) =
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s) := by
      rw [← Complex.ofReal_inv, ofReal_cpow_eq_exp ha_pos,
        ofReal_cpow_eq_exp (inv_pos.mpr ha_pos), Real.log_inv, Complex.ofReal_neg]
      congr 1
      ring
    rw [hcpow, Complex.ofReal_inv]
  unfold mirabolicDenom
  rw [hfac1, hfac2, mul_comm]

/-- Raw convergence of the rank-`n` Mirabolic zeta integral on `Re(s) > 1` (`n ≥ 1`). -/
theorem integrable_mirabolicTheta_twist {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Thesis.Tate.twist (mirabolicTheta Φ g) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  let ε₁ : ℝ := (n : ℝ) * (s.re - 1)
  have hε₁_pos : 0 < ε₁ := mul_pos hn_pos (sub_pos.mpr hs)
  obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) * s.re + 1)
  let ε₂ : ℝ := (M : ℝ) - (n : ℝ) * s.re
  have hε₂_pos : 0 < ε₂ := by dsimp only [ε₂]; linarith
  obtain ⟨C_le, hC_le_nn, hbd_le⟩ := mirabolicTheta_bound_le_one hΦ g
  obtain ⟨C_ge, hC_ge_nn, hbd_ge⟩ := mirabolicTheta_rapid_decay_ge_one hΦ g M
  let S_le : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ 1}
  let S_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
  have hdom : Integrable
      (fun t : Idele K =>
        C_le * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ ε₁) t +
        C_ge * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε₂)) t)
      (Idele.classSlice K) :=
    ((integrableOn_idele_le_rpow (K := K) zero_lt_one hε₁_pos).const_mul C_le).add
      ((integrableOn_idele_ge_neg_rpow (K := K) zero_lt_one hε₂_pos).const_mul C_ge)
  have hmeas : AEStronglyMeasurable
      (Thesis.Tate.twist (mirabolicTheta Φ g) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) :=
    ((measurable_mirabolicTheta hΦ g).mul
      ((χ ^ n).continuous_zetaTwist ((n : ℂ) * s)).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun t => ?_)
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  unfold Thesis.Tate.twist
  rw [norm_mul, CFT.Hecke.norm_zetaTwist]
  have hre : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
  rw [hre]
  rcases le_total (Idele.moduleCharacter t) 1 with htle | htge
  · have h1 := mul_le_mul_of_nonneg_right (hbd_le t htle)
      (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
    have hexp : ((Idele.moduleCharacter t) ^ n)⁻¹ *
        (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) = (Idele.moduleCharacter t) ^ ε₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      dsimp only [ε₁]
      congr 1
      ring
    rw [mul_assoc, hexp] at h1
    have hmem : t ∈ S_le := htle
    have h2_nn : 0 ≤ C_ge * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε₂)) t := by
      refine mul_nonneg hC_ge_nn ?_
      by_cases h : t ∈ S_ge
      · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
      · rw [Set.indicator_of_notMem h]
    rw [Set.indicator_of_mem hmem]
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (hbd_ge t htge)
      (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
    have hexp : ((Idele.moduleCharacter t) ^ M)⁻¹ *
        (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) = (Idele.moduleCharacter t) ^ (-ε₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      dsimp only [ε₂]
      congr 1
      ring
    rw [mul_assoc, hexp] at h1
    have hmem : t ∈ S_ge := htge
    have h2_nn : 0 ≤ C_le * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ ε₁) t := by
      refine mul_nonneg hC_le_nn ?_
      by_cases h : t ∈ S_le
      · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
      · rw [Set.indicator_of_notMem h]
    rw [Set.indicator_of_mem hmem]
    linarith

private lemma periodic_mirabolicTwist {K : Type*} [Field K] [NumberField K]
    {F : Idele K → ℂ} (hF : Idele.Periodic F) (n : ℕ) (χ : CFT.Hecke K) (s : ℂ) :
    Idele.Periodic (Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s)) := by
  intro t x
  unfold Thesis.Tate.twist
  rw [hF t x, map_mul, CFT.Hecke.zetaTwist_diag, mul_one]

private lemma integrable_diff_mirabolicTwist {K : Type*} [Field K] [NumberField K]
    {F : Idele K → ℂ} (hF : Idele.Periodic F) {n : ℕ} {χ : CFT.Hecke K} {s : ℂ}
    (hint : Integrable (Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s)) (Idele.classSlice K))
    (a : Idele K) (k : ℂ) :
    Integrable (Thesis.Tate.twist (Thesis.Tate.diff F a k) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) ∧
      mirabolicZeta n (Thesis.Tate.diff F a k) χ s =
        (1 - k * ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹) * mirabolicZeta n F χ s := by
  have hper := periodic_mirabolicTwist hF n χ s
  obtain ⟨hsh_int, hsh_eq⟩ := Idele.Periodic.shift hper a
  have hsh_int' : Integrable
      (fun t => Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) (a * t))
      (Idele.classSlice K) := hsh_int.mpr hint
  have hpt : (fun t => F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t) =
      fun t => (((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹) *
        Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) (a * t) := by
    funext t
    unfold Thesis.Tate.twist
    have hmul : ((χ ^ n).zetaTwist ((n : ℂ) * s)) t =
        ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹ *
          ((χ ^ n).zetaTwist ((n : ℂ) * s)) (a * t) := by
      rw [← map_mul, inv_mul_cancel_left]
    rw [hmul]
    ring
  have h2_int : Integrable
      (fun t => k * (F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t))
      (Idele.classSlice K) := by
    simp_rw [congrFun hpt]
    exact (hsh_int'.const_mul _).const_mul k
  have hdiff_eq : Thesis.Tate.twist (Thesis.Tate.diff F a k) (χ ^ n) ((n : ℂ) * s) =
      fun t => Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) t -
        k * (F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t) := by
    funext t
    unfold Thesis.Tate.twist Thesis.Tate.diff
    ring
  refine ⟨by rw [hdiff_eq]; exact hint.sub h2_int, ?_⟩
  unfold mirabolicZeta Thesis.Tate.zeta
  rw [hdiff_eq, integral_sub hint h2_int]
  have hint_shift_val :
      (∫ t, k * (F (a * t) * ((χ ^ n).zetaTwist ((n : ℂ) * s)) t) ∂Idele.classSlice K) =
        (k * ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹) *
          ∫ t, Thesis.Tate.twist F (χ ^ n) ((n : ℂ) * s) t ∂Idele.classSlice K := by
    simp_rw [congrFun hpt]
    rw [integral_const_mul, integral_const_mul, hsh_eq, mul_assoc]
  rw [hint_shift_val]
  ring

theorem mirabolicZeta_centered {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ s =
      mirabolicDenom n χ a s * mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  have hper0 := mirabolicTheta_periodic Φ g
  have hint0 := integrable_mirabolicTheta_twist hn hΦ χ g hs
  obtain ⟨hint1, hval1⟩ := integrable_diff_mirabolicTwist hper0 hint0 a 1
  have hper1 : Idele.Periodic (Thesis.Tate.diff (mirabolicTheta Φ g) a 1) := by
    intro t x
    dsimp only [Thesis.Tate.diff]
    rw [← mul_assoc, hper0 t x, hper0 (a * t) x]
  obtain ⟨_, hval2⟩ := integrable_diff_mirabolicTwist hper1 hint1 a
    (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ)
  unfold mirabolicCentered
  rw [hval2, hval1]
  have hfac1 : (1 : ℂ) - 1 * ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹ =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * s) := by
    unfold Thesis.Tate.delta
    ring
  have hfac2 : (1 : ℂ) - (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
        ((χ ^ n).zetaTwist ((n : ℂ) * s)) a⁻¹ =
      Thesis.Tate.delta (χ ^ n) a ((n : ℂ) * (s - 1)) := by
    unfold Thesis.Tate.delta
    rw [CFT.Hecke.zetaTwist_apply, CFT.Hecke.zetaTwist_apply, map_inv Idele.moduleCharacter]
    have ha_pos : 0 < Idele.moduleCharacter a := Idele.moduleCharacter_pos a
    have hcpow : (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s) =
        (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * (s - 1)) := by
      rw [← Complex.ofReal_inv, ofReal_cpow_eq_exp (inv_pos.mpr ha_pos),
        ofReal_cpow_eq_exp (inv_pos.mpr ha_pos), Real.log_inv, Complex.ofReal_neg]
      have hpow_exp : (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) =
          Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter a) : ℂ)) := by
        have h1 : (n : ℂ) * (Real.log (Idele.moduleCharacter a) : ℂ) =
            ((n * Real.log (Idele.moduleCharacter a) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (pow_pos ha_pos n)]
      rw [hpow_exp, ← Complex.exp_add]
      congr 1
      ring
    simp only [Complex.ofReal_inv] at hcpow ⊢
    calc (1 : ℂ) - (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
            (↑((χ ^ n) a⁻¹) * (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s))
        = 1 - ↑((χ ^ n) a⁻¹) * ((((Idele.moduleCharacter a) ^ n : ℝ) : ℂ) *
            (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s)) := by ring
      _ = 1 - ↑((χ ^ n) a⁻¹) * (((Idele.moduleCharacter a : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * (s - 1)) := by
            rw [hcpow]
  rw [hfac1, hfac2]
  unfold mirabolicDenom
  ring

/-- Constant-free Poisson symmetry of the double-difference Mirabolic theta series:
`(mirabolicCentered n Θ(Φ, g) a)(t) = (|t|^n |det g|)⁻¹ (mirabolicCentered n Θ(Φ̂, (g⁻¹)ᵀ) a⁻¹)(t⁻¹)`. -/
theorem mirabolicCentered_poisson {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (a t : Idele K) :
    mirabolicCentered n (mirabolicTheta Φ g) a t =
      (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
        mirabolicCentered n (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g))
          a⁻¹ t⁻¹ := by
  let F := mirabolicTheta Φ g
  let G := mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)
  let u₀ := Φ 0
  let v₀ := vecFourier (Fin n) K Φ 0
  let D : ℂ := ((adelicGLDetMod g : ℝ) : ℂ)⁻¹
  let A : ℂ := (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ)
  let T : ℂ := (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)
  have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (Idele.moduleCharacter_pos a) n).ne'
  have hT_ne : T ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (Idele.moduleCharacter_pos t) n).ne'
  have hp : ∀ w : Idele K,
      F w = (((Idele.moduleCharacter w) ^ n : ℝ) : ℂ)⁻¹ * D * (G w⁻¹ + v₀) - u₀ := by
    intro w
    have h1 := mirabolicTheta_poisson hΦ g w
    have h2 : (((Idele.moduleCharacter w) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ =
        (((Idele.moduleCharacter w) ^ n : ℝ) : ℂ)⁻¹ * D := by
      rw [Complex.ofReal_mul, mul_inv]
    rw [h2] at h1
    exact eq_sub_of_add_eq h1
  have hmc_at : (((Idele.moduleCharacter (a * t)) ^ n : ℝ) : ℂ) = A * T := by
    rw [map_mul, mul_pow, Complex.ofReal_mul]
  have hmc_a2t : (((Idele.moduleCharacter (a * (a * t))) ^ n : ℝ) : ℂ) = A * (A * T) := by
    rw [map_mul, map_mul, mul_pow, mul_pow, Complex.ofReal_mul, Complex.ofReal_mul]
  have hmc_ainv : (((Idele.moduleCharacter a⁻¹) ^ n : ℝ) : ℂ) = A⁻¹ := by
    rw [map_inv, inv_pow, Complex.ofReal_inv]
  have hinv1 : (a * t)⁻¹ = a⁻¹ * t⁻¹ := by
    rw [_root_.mul_inv_rev, mul_comm]
  have hinv2 : (a * (a * t))⁻¹ = a⁻¹ * (a⁻¹ * t⁻¹) := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, mul_comm (t⁻¹ * a⁻¹) a⁻¹,
      mul_comm t⁻¹ a⁻¹]
  change (F t - 1 * F (a * t)) - A * (F (a * t) - 1 * F (a * (a * t))) =
    (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
      ((G t⁻¹ - 1 * G (a⁻¹ * t⁻¹)) -
        (((Idele.moduleCharacter a⁻¹) ^ n : ℝ) : ℂ) *
          (G (a⁻¹ * t⁻¹) - 1 * G (a⁻¹ * (a⁻¹ * t⁻¹))))
  have hfac : (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ = T⁻¹ * D := by
    rw [Complex.ofReal_mul, mul_inv]
  rw [hfac, hmc_ainv, hp t, hp (a * t), hp (a * (a * t)), hmc_at, hmc_a2t, hinv1, hinv2]
  dsimp only [T] at hT_ne ⊢
  field_simp [hA_ne, hT_ne]
  ring
/-- Rapid decay at both `|t| → ∞` and `|t| → 0` makes the centered Mirabolic zeta integrand
integrable on `Idele.classSlice K` for **every** `s ∈ ℂ`. -/
theorem integrable_mirabolicCentered_twist {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    Integrable (Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
      (χ ^ n) ((n : ℂ) * s)) (Idele.classSlice K) := by
  let ha := Idele.moduleCharacter a
  have ha_pos : 0 < ha := Idele.moduleCharacter_pos a
  let R : ℝ := max 1 (max ha⁻¹ (ha ^ 2)⁻¹)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let r : ℝ := (max 1 (max ha (ha ^ 2)))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hr_le_R : r ≤ R := le_trans hr_le1 hR_ge1
  have h_large_decay : ∀ {Ψ : (Fin n → Adele K) → ℂ}, Ψ ∈ SchwartzBruhat (Fin n) K →
      ∀ (h : AdelicGL n K) (b : Idele K) (M : ℕ),
        ∃ C ≥ 0, ∀ u : Idele K,
          max 1 (max (Idele.moduleCharacter b)⁻¹ ((Idele.moduleCharacter b) ^ 2)⁻¹) ≤
            Idele.moduleCharacter u →
          ‖mirabolicCentered n (mirabolicTheta Ψ h) b u‖ ≤
            C * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
    intro Ψ hΨ h b M
    obtain ⟨C₀, hC₀_nn, hbd⟩ := mirabolicTheta_rapid_decay_ge_one hΨ h M
    let hb := Idele.moduleCharacter b
    have hb_pos : 0 < hb := Idele.moduleCharacter_pos b
    let C_tot : ℝ := C₀ * (1 + (1 + hb ^ n) * (hb ^ M)⁻¹ + hb ^ n * ((hb ^ 2) ^ M)⁻¹)
    refine ⟨C_tot, by positivity, fun u hu => ?_⟩
    have hu_pos : 0 < Idele.moduleCharacter u := Idele.moduleCharacter_pos u
    have hu1 : 1 ≤ Idele.moduleCharacter u := le_trans (le_max_left _ _) hu
    have hbu1 : 1 ≤ Idele.moduleCharacter (b * u) := by
      rw [map_mul]
      have h1 : hb⁻¹ ≤ Idele.moduleCharacter u :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu)
      exact (inv_le_iff_one_le_mul₀' hb_pos).mp h1
    have hb2u1 : 1 ≤ Idele.moduleCharacter (b * (b * u)) := by
      rw [map_mul, map_mul, ← mul_assoc, ← sq]
      have h1 : (hb ^ 2)⁻¹ ≤ Idele.moduleCharacter u :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu)
      exact (inv_le_iff_one_le_mul₀' (pow_pos hb_pos 2)).mp h1
    have h0 := hbd u hu1
    have h1 := hbd (b * u) hbu1
    have h2 := hbd (b * (b * u)) hb2u1
    have hmc_bu : Idele.moduleCharacter (b * u) = hb * Idele.moduleCharacter u := map_mul _ _ _
    have hmc_b2u : Idele.moduleCharacter (b * (b * u)) = hb ^ 2 * Idele.moduleCharacter u := by
      rw [map_mul, map_mul, ← mul_assoc, ← sq]
    rw [hmc_bu, mul_pow, mul_inv] at h1
    rw [hmc_b2u, mul_pow, mul_inv] at h2
    have hcent_eq : mirabolicCentered n (mirabolicTheta Ψ h) b u =
        mirabolicTheta Ψ h u -
          ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u) +
          ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u)) := by
      unfold mirabolicCentered Thesis.Tate.diff
      push_cast
      ring
    rw [hcent_eq]
    calc ‖mirabolicTheta Ψ h u -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u) +
            ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u))‖
        ≤ ‖mirabolicTheta Ψ h u -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u))‖ := norm_add_le _ _
      _ ≤ ‖mirabolicTheta Ψ h u‖ +
            ‖((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b * (b * u))‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ = ‖mirabolicTheta Ψ h u‖ +
            (1 + hb ^ n) * ‖mirabolicTheta Ψ h (b * u)‖ +
            hb ^ n * ‖mirabolicTheta Ψ h (b * (b * u))‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ C₀ * ((Idele.moduleCharacter u) ^ M)⁻¹ +
            (1 + hb ^ n) * (C₀ * ((hb ^ M)⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹)) +
            hb ^ n * (C₀ * (((hb ^ 2) ^ M)⁻¹ * ((Idele.moduleCharacter u) ^ M)⁻¹)) := by
          refine add_le_add (add_le_add h0 ?_) ?_
          · exact mul_le_mul_of_nonneg_left h1 (by positivity)
          · exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_tot * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
          dsimp only [C_tot]
          ring
  obtain ⟨M_lg, hM_lg⟩ := exists_nat_gt ((n : ℝ) * s.re + 1)
  obtain ⟨M_sm, hM_sm⟩ := exists_nat_gt ((n : ℝ) - (n : ℝ) * s.re + 1)
  obtain ⟨C_lg, hC_lg_nn, hbd_lg⟩ := h_large_decay hΦ g a M_lg
  obtain ⟨C_sm0, hC_sm0_nn, hbd_sm0⟩ :=
    h_large_decay (vecFourier_mem hΦ) (glContragredient g) a⁻¹ M_sm
  obtain ⟨B_le, hB_le_nn, hth_le⟩ := mirabolicTheta_bound_le_one hΦ g
  obtain ⟨B_ge, hB_ge_nn, hth_ge⟩ := mirabolicTheta_rapid_decay_ge_one hΦ g 0
  have htheta_mid : ∀ w : Idele K,
      ‖mirabolicTheta Φ g w‖ ≤ B_le * ((Idele.moduleCharacter w) ^ n)⁻¹ + B_ge := by
    intro w
    rcases le_total (Idele.moduleCharacter w) 1 with hw | hw
    · linarith [hth_le w hw]
    · have h1 : ‖mirabolicTheta Φ g w‖ ≤ B_ge := by simpa using hth_ge w hw
      have h2 : 0 ≤ B_le * ((Idele.moduleCharacter w) ^ n)⁻¹ :=
        mul_nonneg hB_le_nn (inv_nonneg.mpr (pow_pos (Idele.moduleCharacter_pos w) n).le)
      linarith
  let r_min : ℝ := min r (min (ha * r) (ha ^ 2 * r))
  have hr_min_pos : 0 < r_min :=
    lt_min hr_pos (lt_min (mul_pos ha_pos hr_pos) (mul_pos (pow_pos ha_pos 2) hr_pos))
  let C_mid_th : ℝ := B_le * (r_min ^ n)⁻¹ + B_ge
  let C_mid0 : ℝ := (2 + 2 * ha ^ n) * C_mid_th
  have hcent_mid : ∀ t : Idele K, r ≤ Idele.moduleCharacter t →
      ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ ≤ C_mid0 := by
    intro t ht
    have h_lower : ∀ w : Idele K, r_min ≤ Idele.moduleCharacter w →
        ‖mirabolicTheta Φ g w‖ ≤ C_mid_th := by
      intro w hw
      have hw_inv : ((Idele.moduleCharacter w) ^ n)⁻¹ ≤ (r_min ^ n)⁻¹ :=
        inv_anti₀ (pow_pos hr_min_pos n) (pow_le_pow_left₀ hr_min_pos.le hw n)
      exact le_trans (htheta_mid w)
        (add_le_add_left (mul_le_mul_of_nonneg_left hw_inv hB_le_nn) _)
    have ht0 : r_min ≤ Idele.moduleCharacter t := le_trans (min_le_left _ _) ht
    have ht1 : r_min ≤ Idele.moduleCharacter (a * t) := by
      rw [map_mul]
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
        (mul_le_mul_of_nonneg_left ht ha_pos.le)
    have ht2 : r_min ≤ Idele.moduleCharacter (a * (a * t)) := by
      rw [map_mul, map_mul, ← mul_assoc, ← sq]
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
        (mul_le_mul_of_nonneg_left ht (pow_pos ha_pos 2).le)
    unfold mirabolicCentered Thesis.Tate.diff
    have hb0 := h_lower t ht0
    have hb1 := h_lower (a * t) ht1
    have hb2 := h_lower (a * (a * t)) ht2
    calc ‖(mirabolicTheta Φ g t - 1 * mirabolicTheta Φ g (a * t)) -
            (((ha ^ n : ℝ) : ℂ)) *
              (mirabolicTheta Φ g (a * t) - 1 * mirabolicTheta Φ g (a * (a * t)))‖
        ≤ (‖mirabolicTheta Φ g t‖ + ‖1 * mirabolicTheta Φ g (a * t)‖) +
            ha ^ n * (‖mirabolicTheta Φ g (a * t)‖ +
              ‖1 * mirabolicTheta Φ g (a * (a * t))‖) := by
          refine le_trans (norm_sub_le _ _) (add_le_add (norm_sub_le _ _) ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos ha_pos n).le]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos ha_pos n).le
      _ ≤ (C_mid_th + C_mid_th) + ha ^ n * (C_mid_th + C_mid_th) := by
          simp only [one_mul]
          refine add_le_add (add_le_add hb0 hb1)
            (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (pow_pos ha_pos n).le)
      _ = C_mid0 := by dsimp only [C_mid0]; ring
  let p_exp : ℝ := (n : ℝ) * s.re - 1
  let K_pow : ℝ := max (r ^ p_exp) (R ^ p_exp)
  have hrpow_ann : ∀ x : ℝ, r ≤ x → x ≤ R → x ^ ((n : ℝ) * s.re) ≤ K_pow * x ^ (1 : ℝ) := by
    intro x hxr hxR
    have hx_pos : 0 < x := lt_of_lt_of_le hr_pos hxr
    have h1 : x ^ ((n : ℝ) * s.re) = x ^ p_exp * x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hx_pos]
      dsimp only [p_exp]
      congr 1
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le 1)
    rcases le_total 0 p_exp with hp | hp
    · exact le_trans (Real.rpow_le_rpow hx_pos.le hxR hp) (le_max_right _ _)
    · have hneg : 0 ≤ -p_exp := neg_nonneg.mpr hp
      have h2 : x ^ p_exp ≤ r ^ p_exp := by
        rw [← neg_neg p_exp, Real.rpow_neg hx_pos.le, Real.rpow_neg hr_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
          (Real.rpow_le_rpow hr_pos.le hxr hneg)
      exact le_trans h2 (le_max_left _ _)
  let ε_sm : ℝ := (M_sm : ℝ) + (n : ℝ) * s.re - (n : ℝ)
  have hε_sm_pos : 0 < ε_sm := by dsimp only [ε_sm]; linarith
  let ε_lg : ℝ := (M_lg : ℝ) - (n : ℝ) * s.re
  have hε_lg_pos : 0 < ε_lg := by dsimp only [ε_lg]; linarith
  let C_sm : ℝ := (adelicGLDetMod g)⁻¹ * C_sm0
  let C_mid : ℝ := C_mid0 * max K_pow 0
  let S_sm : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ r}
  let S_ann : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ R}
  let S_lg : Set (Idele K) := {t : Idele K | R ≤ Idele.moduleCharacter t}
  have hdom : Integrable
      (fun t : Idele K =>
        C_sm * S_sm.indicator (fun u => (Idele.moduleCharacter u) ^ ε_sm) t +
        C_mid * S_ann.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t +
        C_lg * S_lg.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε_lg)) t)
      (Idele.classSlice K) :=
    (((integrableOn_idele_le_rpow (K := K) hr_pos hε_sm_pos).const_mul C_sm).add
      ((integrableOn_idele_le_rpow (K := K) hR_pos zero_lt_one).const_mul C_mid)).add
      ((integrableOn_idele_ge_neg_rpow (K := K) hR_pos hε_lg_pos).const_mul C_lg)
  have hmeas_cent : Measurable (mirabolicCentered n (mirabolicTheta Φ g) a) := by
    unfold mirabolicCentered Thesis.Tate.diff
    have hm0 := measurable_mirabolicTheta hΦ g
    have hma : Measurable (fun t : Idele K => a * t) :=
      (Homeomorph.mulLeft a).continuous.measurable
    exact (hm0.sub (measurable_const.mul (hm0.comp hma))).sub
      (measurable_const.mul ((hm0.comp hma).sub (measurable_const.mul (hm0.comp (hma.comp hma)))))
  have hmeas : AEStronglyMeasurable
      (Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a) (χ ^ n) ((n : ℂ) * s))
      (Idele.classSlice K) :=
    (hmeas_cent.mul ((χ ^ n).continuous_zetaTwist ((n : ℂ) * s)).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun t => ?_)
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  have hdet_pos : 0 < adelicGLDetMod g := Idele.moduleCharacter_pos (adelicGLDetIdele g)
  unfold Thesis.Tate.twist
  rw [norm_mul, CFT.Hecke.norm_zetaTwist]
  have hre : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
  rw [hre]
  have h1_nn : 0 ≤ C_sm * S_sm.indicator (fun u => (Idele.moduleCharacter u) ^ ε_sm) t := by
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hdet_pos.le) hC_sm0_nn) ?_
    by_cases h : t ∈ S_sm
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
    · rw [Set.indicator_of_notMem h]
  have h2_nn : 0 ≤ C_mid * S_ann.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t := by
    have hC_mid0_nn : 0 ≤ C_mid0 := by
      dsimp only [C_mid0, C_mid_th]
      positivity
    refine mul_nonneg (mul_nonneg hC_mid0_nn (le_max_right _ _)) ?_
    by_cases h : t ∈ S_ann
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
    · rw [Set.indicator_of_notMem h]
  have h3_nn : 0 ≤ C_lg * S_lg.indicator (fun u => (Idele.moduleCharacter u) ^ (-ε_lg)) t := by
    refine mul_nonneg hC_lg_nn ?_
    by_cases h : t ∈ S_lg
    · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg ht_pos.le _
    · rw [Set.indicator_of_notMem h]
  rcases le_total (Idele.moduleCharacter t) r with htr | hrt
  · have htinv_ge : max 1 (max (Idele.moduleCharacter a⁻¹)⁻¹
        ((Idele.moduleCharacter a⁻¹) ^ 2)⁻¹) ≤ Idele.moduleCharacter t⁻¹ := by
      dsimp only [r] at htr
      rw [map_inv, map_inv, inv_inv, inv_pow, inv_inv]
      exact (le_inv_comm₀ ht_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp htr
    have hsm := hbd_sm0 t⁻¹ htinv_ge
    rw [mirabolicCentered_poisson hΦ g a t, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_pos ht_pos n).le hdet_pos.le), mul_inv]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsm
        (mul_nonneg (inv_nonneg.mpr (pow_pos ht_pos n).le) (inv_nonneg.mpr hdet_pos.le)))
      (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
    have hexp : ((Idele.moduleCharacter t) ^ n)⁻¹ * (adelicGLDetMod g)⁻¹ *
          (C_sm0 * ((Idele.moduleCharacter t⁻¹) ^ M_sm)⁻¹) *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) =
        C_sm * (Idele.moduleCharacter t) ^ ε_sm := by
      rw [map_inv, inv_pow, inv_inv]
      have hpow_eq : ((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M_sm *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) =
            (Idele.moduleCharacter t) ^ ε_sm := by
        rw [← Real.rpow_natCast _ n, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_natCast _ M_sm, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        dsimp only [ε_sm]
        congr 1
        ring
      calc ((Idele.moduleCharacter t) ^ n)⁻¹ * (adelicGLDetMod g)⁻¹ *
              (C_sm0 * (Idele.moduleCharacter t) ^ M_sm) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          = C_sm * (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M_sm *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)) := by
            dsimp only [C_sm]
            ring
        _ = C_sm * (Idele.moduleCharacter t) ^ ε_sm := by rw [hpow_eq]
    rw [hexp] at hstep
    have hmem : t ∈ S_sm := htr
    rw [Set.indicator_of_mem hmem]
    linarith
  · rcases le_total (Idele.moduleCharacter t) R with htR | hRt
    · have hmid := hcent_mid t hrt
      have hrp := hrpow_ann (Idele.moduleCharacter t) hrt htR
      have hK_le : K_pow * (Idele.moduleCharacter t) ^ (1 : ℝ) ≤
          max K_pow 0 * (Idele.moduleCharacter t) ^ (1 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le 1)
      have hC_mid0_nn : 0 ≤ C_mid0 := by
        dsimp only [C_mid0, C_mid_th]
        positivity
      have hstep : ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
            C_mid * (Idele.moduleCharacter t) ^ (1 : ℝ) := by
        calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
            ≤ C_mid0 * (max K_pow 0 * (Idele.moduleCharacter t) ^ (1 : ℝ)) :=
              mul_le_mul hmid (le_trans hrp hK_le)
                (Real.rpow_nonneg ht_pos.le _) hC_mid0_nn
          _ = C_mid * (Idele.moduleCharacter t) ^ (1 : ℝ) := by
              dsimp only [C_mid]
              ring
      have hmem : t ∈ S_ann := htR
      rw [Set.indicator_of_mem hmem]
      linarith
    · have hlg := mul_le_mul_of_nonneg_right (hbd_lg t hRt)
        (Real.rpow_nonneg ht_pos.le ((n : ℝ) * s.re))
      have hexp : C_lg * ((Idele.moduleCharacter t) ^ M_lg)⁻¹ *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) =
            C_lg * (Idele.moduleCharacter t) ^ (-ε_lg) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
        dsimp only [ε_lg]
        congr 2
        ring
      rw [hexp] at hlg
      have hmem : t ∈ S_lg := hRt
      rw [Set.indicator_of_mem hmem]
      linarith
/-- Entirety of the centered rank-`n` Mirabolic zeta integral across all of `ℂ`. -/
theorem analyticAt_mirabolicCentered_zeta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ) s := by
  let m (t : Idele K) : ℝ := (Idele.moduleCharacter t) ^ n
  have hm_meas : Measurable m := (Idele.continuous_moduleCharacter.pow n).measurable
  have hm_pos : ∀ t : Idele K, 0 < m t := fun t => pow_pos (Idele.moduleCharacter_pos t) n
  let f (t : Idele K) : ℂ :=
    mirabolicCentered n (mirabolicTheta Φ g) a t * ↑((χ ^ n) t)
  have htw_eq : ∀ z : ℂ,
      Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a) (χ ^ n) ((n : ℂ) * z) =
        fun t => f t * ((m t : ℝ) : ℂ) ^ z := by
    intro z
    funext t
    unfold Thesis.Tate.twist
    rw [CFT.Hecke.zetaTwist_apply]
    have hpow : ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * z) = ((m t : ℝ) : ℂ) ^ z := by
      simpa [m, Real.rpow_natCast] using
        Complex.cpow_mul_ofReal_nonneg (Idele.moduleCharacter_pos t).le (n : ℝ) z
    rw [hpow]
    dsimp only [f]
    ring
  have hint : ∀ z : ℂ, Integrable (fun t => f t * ((m t : ℝ) : ℂ) ^ z) (Idele.classSlice K) := by
    intro z
    rw [← htw_eq z]
    exact integrable_mirabolicCentered_twist hΦ χ g a z
  have hfn_eq : mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ =
      fun z => ∫ t, f t * ((m t : ℝ) : ℂ) ^ z ∂Idele.classSlice K := by
    funext z
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [htw_eq z]
  rw [hfn_eq]
  exact Thesis.analyticAt_power_integral m hm_meas hm_pos f hint s

theorem analyticAt_mirabolicCompletedNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicCompletedNum Φ χ g a) s := by
  unfold mirabolicCompletedNum
  have hdet_ne : ((adelicGLDetMod g : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Idele.moduleCharacter_pos (adelicGLDetIdele g)).ne'
  have hcpow : AnalyticAt ℂ (fun z : ℂ => ((adelicGLDetMod g : ℝ) : ℂ) ^ z) s := by
    have heq : (fun z : ℂ => ((adelicGLDetMod g : ℝ) : ℂ) ^ z) =
        fun z => Complex.exp (Complex.log ((adelicGLDetMod g : ℝ) : ℂ) * z) := by
      funext z
      exact Complex.cpow_def_of_ne_zero hdet_ne z
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  exact (analyticAt_const.mul hcpow).mul (analyticAt_mirabolicCentered_zeta hΦ χ g a s)

/-- Exact global functional equation of the entire numerator `mirabolicCompletedNum`:
`mirabolicCompletedNum Φ χ g a s = mirabolicCompletedNum Φ̂ χ⁻¹ (g⁻¹)ᵀ a⁻¹ (1 - s)`
for every `s ∈ ℂ`. -/
theorem mirabolicCompletedNum_functional_equation {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    mirabolicCompletedNum Φ χ g a s =
      mirabolicCompletedNum (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) a⁻¹ (1 - s) := by
  have hper_cent : Idele.Periodic (mirabolicCentered n (mirabolicTheta Φ g) a) := by
    intro t x
    have hp := mirabolicTheta_periodic Φ g
    dsimp only [mirabolicCentered, Thesis.Tate.diff]
    rw [← mul_assoc a t, ← mul_assoc a (a * t), hp t x, hp (a * t) x, hp (a * (a * t)) x]
  have hper_tw := periodic_mirabolicTwist hper_cent n χ s
  have hint_eq := (Idele.Periodic.invert hper_tw).2
  unfold mirabolicCompletedNum mirabolicZeta Thesis.Tate.zeta
  rw [← hint_eq]
  have hdet_cg : adelicGLDetIdele (glContragredient g) = (adelicGLDetIdele g)⁻¹ := by
    ext v
    change (((adelicGLDetIdele (glContragredient g) v : v.Completionˣ) : v.Completion)) =
      ((((adelicGLDetIdele g)⁻¹ v : v.Completionˣ) : v.Completion))
    rw [adelicGLDetIdele_val_place, adelicGLEval_glContragredient]
    have hdet_v := congrArg Units.val (det_glContragredient (adelicGLEval n v g))
    change (glContragredient (adelicGLEval n v g)).val.det =
      (((Matrix.GeneralLinearGroup.det (adelicGLEval n v g))⁻¹ : v.Completionˣ) : v.Completion) at hdet_v
    rw [hdet_v, Units.val_inv_eq_inv_val]
    have hinv_v : ((((adelicGLDetIdele g)⁻¹ v : v.Completionˣ) : v.Completion)) =
        (((adelicGLDetIdele g v)⁻¹ : v.Completionˣ) : v.Completion) := rfl
    rw [hinv_v, Units.val_inv_eq_inv_val, adelicGLDetIdele_val_place]
    rfl
  have hdet_chi : ((χ⁻¹ (adelicGLDetIdele (glContragredient g)) : _) : ℂ) =
      (χ (adelicGLDetIdele g) : ℂ) := by
    rw [hdet_cg, CFT.Hecke.inv_apply, map_inv χ, inv_inv]
  rw [hdet_chi]
  have hdet_pos : 0 < adelicGLDetMod g := Idele.moduleCharacter_pos (adelicGLDetIdele g)
  have hdet_mod : adelicGLDetMod (glContragredient g) = (adelicGLDetMod g)⁻¹ := by
    unfold adelicGLDetMod
    rw [hdet_cg, map_inv]
  have hdet_cpow : ((adelicGLDetMod (glContragredient g) : ℝ) : ℂ) ^ (1 - s) =
      ((adelicGLDetMod g : ℝ) : ℂ) ^ s * ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ := by
    rw [hdet_mod, ofReal_cpow_eq_exp (inv_pos.mpr hdet_pos),
      ofReal_cpow_eq_exp hdet_pos, Real.log_inv, Complex.ofReal_neg]
    have hexp_inv : ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ =
        Complex.exp (-(Real.log (adelicGLDetMod g) : ℂ)) := by
      rw [← Complex.ofReal_inv, ← Real.exp_log (inv_pos.mpr hdet_pos),
        Real.log_inv, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hexp_inv, ← Complex.exp_add]
    congr 1
    ring
  rw [hdet_cpow]
  have hint_pull :
      ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
        (∫ t, Thesis.Tate.twist
          (mirabolicCentered n
            (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹)
          (χ⁻¹ ^ n) ((n : ℂ) * (1 - s)) t ∂Idele.classSlice K) =
      ∫ t, Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
        (χ ^ n) ((n : ℂ) * s) t⁻¹ ∂Idele.classSlice K := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    unfold Thesis.Tate.twist
    rw [mirabolicCentered_poisson hΦ g a t⁻¹, inv_inv, CFT.Hecke.zetaTwist_apply,
      CFT.Hecke.zetaTwist_apply, inv_pow, CFT.Hecke.inv_apply, map_inv (χ ^ n),
      map_inv Idele.moduleCharacter]
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hcpow_t : ((((Idele.moduleCharacter t)⁻¹) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
          ((((Idele.moduleCharacter t)⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) * s)) =
        ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
          ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s)) := by
      have hfac_mod : ((((Idele.moduleCharacter t)⁻¹) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ =
          (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) * ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ := by
        rw [inv_pow, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, inv_inv]
      rw [hfac_mod, ofReal_cpow_eq_exp (inv_pos.mpr ht_pos), ofReal_cpow_eq_exp ht_pos,
        Real.log_inv, Complex.ofReal_neg]
      have ht_pow_exp : (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) =
          Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ)) := by
        have h1 : (n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ) =
            ((n * Real.log (Idele.moduleCharacter t) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (pow_pos ht_pos n)]
      rw [ht_pow_exp]
      calc (Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ)) *
              ((adelicGLDetMod g : ℝ) : ℂ)⁻¹) *
              Complex.exp ((-(Real.log (Idele.moduleCharacter t) : ℂ)) * ((n : ℂ) * s))
          = ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
              (Complex.exp ((n : ℂ) * (Real.log (Idele.moduleCharacter t) : ℂ)) *
                Complex.exp ((-(Real.log (Idele.moduleCharacter t) : ℂ)) * ((n : ℂ) * s))) := by
            ring
        _ = ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
              Complex.exp ((Real.log (Idele.moduleCharacter t) : ℂ) * ((n : ℂ) * (1 - s))) := by
            rw [← Complex.exp_add]
            congr 2
            ring
    have hcpow_t' : (((Idele.moduleCharacter t)⁻¹ ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
          ((((Idele.moduleCharacter t : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s)) =
        ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
          ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s)) := by
      simpa [Complex.ofReal_inv] using hcpow_t
    calc ((adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
            (mirabolicCentered n
              (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
            (↑(((χ ^ n) t)⁻¹) * ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s))))
        = mirabolicCentered n
            (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
          ↑(((χ ^ n) t)⁻¹) *
          (((adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
            ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * (1 - s))) := by ring
      _ = mirabolicCentered n
            (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
          ↑(((χ ^ n) t)⁻¹) *
          ((((Idele.moduleCharacter t)⁻¹ ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
            ((((Idele.moduleCharacter t : ℝ) : ℂ)⁻¹) ^ ((n : ℂ) * s))) := by rw [← hcpow_t']
      _ = (((Idele.moduleCharacter t)⁻¹ ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ *
            mirabolicCentered n
              (mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)) a⁻¹ t *
          (↑(((χ ^ n) t)⁻¹) *
            ((((Idele.moduleCharacter t)⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) * s))) := by
            rw [Complex.ofReal_inv]
            ring
  rw [← hint_pull]
  ring

private lemma meromorphicOn_mirabolicRaw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) :
    MeromorphicOn (mirabolicRaw Φ χ g a) Set.univ := by
  have hnum : MeromorphicNFOn (mirabolicCompletedNum Φ χ g a) Set.univ :=
    fun s _ => (analyticAt_mirabolicCompletedNum hΦ χ g a s).meromorphicNFAt
  have hden : MeromorphicNFOn (mirabolicDenom n χ a) Set.univ :=
    fun s _ => (analyticAt_mirabolicDenom n χ a s).meromorphicNFAt
  exact hnum.meromorphicOn.div hden.meromorphicOn

theorem mirabolicRaw_eq_zeta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {a : Idele K}
    (ha : Idele.moduleCharacter a ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    mirabolicRaw Φ χ g a s =
      (χ (adelicGLDetIdele g) : ℂ) * ((adelicGLDetMod g : ℝ) : ℂ) ^ s *
        mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  unfold mirabolicRaw mirabolicCompletedNum
  rw [mirabolicZeta_centered hn hΦ χ g a hs]
  have hden_ne := mirabolicDenom_ne_of_one_lt_re hn χ ha hs
  calc (χ (adelicGLDetIdele g) : ℂ) * ((adelicGLDetMod g : ℝ) : ℂ) ^ s *
          (mirabolicDenom n χ a s * mirabolicZeta n (mirabolicTheta Φ g) χ s) /
          mirabolicDenom n χ a s
      = mirabolicDenom n χ a s *
          ((χ (adelicGLDetIdele g) : ℂ) * ((adelicGLDetMod g : ℝ) : ℂ) ^ s *
            mirabolicZeta n (mirabolicTheta Φ g) χ s) /
          mirabolicDenom n χ a s := by ring
    _ = (χ (adelicGLDetIdele g) : ℂ) * ((adelicGLDetMod g : ℝ) : ℂ) ^ s *
          mirabolicZeta n (mirabolicTheta Φ g) χ s :=
        mul_div_cancel_left₀ _ hden_ne

/-- For every auxiliary idele `a` with `|a|_{𝔸_K} ≠ 1` and every `s ∈ ℂ`,
`mirabolicEisenstein Φ χ g` agrees with `mirabolicRaw Φ χ g a` on a punctured neighborhood
of `s`. -/
theorem mirabolicEisenstein_eventuallyEq_raw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {a : Idele K}
    (ha : Idele.moduleCharacter a ≠ 1) (s : ℂ) :
    mirabolicEisenstein Φ χ g =ᶠ[𝓝[≠] s] mirabolicRaw Φ χ g a := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hM_raw0 := meromorphicOn_mirabolicRaw hΦ χ g a₀
  have hM_rawa := meromorphicOn_mirabolicRaw hΦ χ g a
  have hM_eis := (mirabolicEisenstein_meromorphicNFOn Φ χ g).meromorphicOn
  have hev_nf2 : mirabolicEisenstein Φ χ g =ᶠ[𝓝[≠] (2 : ℂ)] mirabolicRaw Φ χ g a₀ := by
    have hcod := (toMeromorphicNFOn_eqOn_codiscrete hM_raw0).symm
    have hle : 𝓝[≠] (2 : ℂ) ≤ Filter.codiscreteWithin Set.univ := by
      rw [Filter.codiscreteWithin]
      have hset : (Set.univ \ {(2 : ℂ)} : Set ℂ) = {(2 : ℂ)}ᶜ := by ext y; simp
      rw [← hset]
      exact le_biSup (fun x : ℂ => 𝓝[Set.univ \ {x}] x) (Set.mem_univ (2 : ℂ))
    exact hcod.filter_mono hle
  have hev_a2 : mirabolicRaw Φ χ g a₀ =ᶠ[𝓝[≠] (2 : ℂ)] mirabolicRaw Φ χ g a := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    rw [mirabolicRaw_eq_zeta hn hΦ χ g ha₀_ne hz, mirabolicRaw_eq_zeta hn hΦ χ g ha hz]
  exact Thesis.mero_eq_on isPreconnected_univ hM_eis hM_rawa
    (Set.mem_univ (2 : ℂ)) (hev_nf2.trans hev_a2) (Set.mem_univ s)

/-- Analyticity of `mirabolicEisenstein Φ χ g` at every `s ∈ ℂ` (entire when `χ^n ≠ 1`,
analytic on `ℂ \ {0, 1}` when `χ^n = 1`). -/
theorem mirabolicEisenstein_analyticAt {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (s : ℂ)
    (hs : χ ^ n = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (mirabolicEisenstein Φ χ g) s := by
  obtain ⟨a, ha_ne, hden_ne⟩ := exists_mirabolicDenom_ne hn χ s hs
  have han_raw : AnalyticAt ℂ (mirabolicRaw Φ χ g a) s :=
    (analyticAt_mirabolicCompletedNum hΦ χ g a s).div
      (analyticAt_mirabolicDenom n χ a s) hden_ne
  exact Thesis.mero_analytic
    (mirabolicEisenstein_meromorphicNFOn Φ χ g (Set.mem_univ s))
    han_raw (mirabolicEisenstein_eventuallyEq_raw hn hΦ χ g ha_ne s)

/-- On the half-plane `Re(s) > 1`, `mirabolicEisenstein Φ χ g s` coincides with the raw
convergent Mirabolic zeta integral. -/
theorem mirabolicEisenstein_eq_on_re_gt_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {s : ℂ} (hs : 1 < s.re) :
    mirabolicEisenstein Φ χ g s =
      (χ (adelicGLDetIdele g) : ℂ) * ((adelicGLDetMod g : ℝ) : ℂ) ^ s *
        mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hs_ne : χ ^ n = 1 → s ≠ 0 ∧ s ≠ 1 := by
    intro _
    refine ⟨?_, ?_⟩ <;>
    · intro h
      subst h
      norm_num at hs
  have han_eis : ContinuousAt (mirabolicEisenstein Φ χ g) s :=
    (mirabolicEisenstein_analyticAt hn hΦ χ g s hs_ne).continuousAt
  have han_raw : ContinuousAt (mirabolicRaw Φ χ g a₀) s :=
    ((analyticAt_mirabolicCompletedNum hΦ χ g a₀ s).div
      (analyticAt_mirabolicDenom n χ a₀ s)
      (mirabolicDenom_ne_of_one_lt_re hn χ ha₀_ne hs)).continuousAt
  have hev := mirabolicEisenstein_eventuallyEq_raw hn hΦ χ g ha₀_ne s
  have hnhds : Filter.NeBot (𝓝[≠] s) := inferInstance
  have heq_raw : mirabolicEisenstein Φ χ g s = mirabolicRaw Φ χ g a₀ s :=
    tendsto_nhds_unique (han_eis.tendsto.mono_left nhdsWithin_le_nhds)
      ((han_raw.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  rw [heq_raw, mirabolicRaw_eq_zeta hn hΦ χ g ha₀_ne hs]

private lemma meromorphicNFOn_comp_one_sub {f : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ) :
    MeromorphicNFOn (fun s : ℂ => f (1 - s)) Set.univ := by
  intro s₀ _
  have hcont : Continuous (fun s : ℂ => 1 - s) := continuous_const.sub continuous_id
  rcases hf (Set.mem_univ (1 - s₀)) with hzero | ⟨m, g, hg_an, hg_ne, hgev⟩
  · left
    exact ((hcont.tendsto s₀).eventually hzero).mono fun s hs => hs
  · right
    let g' (s : ℂ) : ℂ := (-1 : ℂ) ^ m * g (1 - s)
    have hg'_an : AnalyticAt ℂ g' s₀ :=
      analyticAt_const.mul (hg_an.comp (analyticAt_const.sub analyticAt_id))
    have hg'_ne : g' s₀ ≠ 0 :=
      mul_ne_zero (zpow_ne_zero m (by norm_num)) hg_ne
    refine ⟨m, g', hg'_an, hg'_ne, ?_⟩
    refine ((hcont.tendsto s₀).eventually hgev).mono fun s hs => ?_
    change f (1 - s) = (s - s₀) ^ m * ((-1 : ℂ) ^ m * g (1 - s))
    have hs' : f (1 - s) = ((1 - s) - (1 - s₀)) ^ m * g (1 - s) := hs
    have hsub : (1 - s) - (1 - s₀) = (-1 : ℂ) * (s - s₀) := by ring
    rw [hs', hsub, mul_zpow]
    ring

/-- Global functional equation of the rank-`n` Mirabolic Eisenstein series across all of `ℂ`:
`E(g; Φ, χ, s) = E((g⁻¹)ᵀ; Φ̂, χ⁻¹, 1 - s)`. -/
theorem mirabolicEisenstein_functional_equation {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ g s =
      mirabolicEisenstein (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) (1 - s) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have ha₀_inv_ne : Idele.moduleCharacter a₀⁻¹ ≠ 1 := by
    rw [map_inv]
    exact inv_ne_one.mpr ha₀_ne
  have hraw_fe : ∀ z : ℂ, mirabolicRaw Φ χ g a₀ z =
      mirabolicRaw (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) a₀⁻¹ (1 - z) := by
    intro z
    unfold mirabolicRaw
    rw [mirabolicCompletedNum_functional_equation hΦ χ g a₀ z,
      mirabolicDenom_dual n χ a₀ z]
  have hev_lhs := mirabolicEisenstein_eventuallyEq_raw hn hΦ χ g ha₀_ne 2
  have hev_rhs_at := mirabolicEisenstein_eventuallyEq_raw hn (vecFourier_mem hΦ)
    χ⁻¹ (glContragredient g) ha₀_inv_ne (-1 : ℂ)
  have hev_rhs : (fun z : ℂ =>
      mirabolicEisenstein (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) (1 - z)) =ᶠ[𝓝[≠] (2 : ℂ)]
      fun z => mirabolicRaw (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) a₀⁻¹ (1 - z) := by
    have htend : Tendsto (fun z : ℂ => 1 - z) (𝓝[≠] (2 : ℂ)) (𝓝[≠] (-1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun z : ℂ => 1 - z) := continuous_const.sub continuous_id
        have hval : (1 : ℂ) - 2 = -1 := by norm_num
        simpa [hval] using hc.tendsto (2 : ℂ) |>.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_iff.mpr (.of_forall fun z hz => ?_)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
        intro h1
        apply hz
        linear_combination -h1
    exact htend.eventually hev_rhs_at
  have hev_eq : mirabolicEisenstein Φ χ g =ᶠ[𝓝[≠] (2 : ℂ)]
      fun z => mirabolicEisenstein (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) (1 - z) := by
    refine (hev_lhs.trans (.of_forall hraw_fe)).trans hev_rhs.symm
  have hfe_fun := Thesis.meroNF_ext (mirabolicEisenstein_meromorphicNFOn Φ χ g)
    (meromorphicNFOn_comp_one_sub
      (mirabolicEisenstein_meromorphicNFOn (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g)))
    hev_eq
  exact congrFun hfe_fun s
/-- Left `GL_n(K)`-invariance of the entire Mirabolic Eisenstein numerator `mirabolicCompletedNum`. -/
theorem mirabolicCompletedNum_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K)
    (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) (a : Idele K) :
    mirabolicCompletedNum Φ χ (rationalGL n K γ * g) a = mirabolicCompletedNum Φ χ g a := by
  funext z
  have hdet_id : adelicGLDetIdele (rationalGL n K γ * g) =
      Idele.diag (Matrix.GeneralLinearGroup.det γ) * adelicGLDetIdele g := by
    rw [map_mul]
    congr 1
    ext v
    change (((adelicGLDetIdele (rationalGL n K γ) v : v.Completionˣ) : v.Completion)) =
      (((Idele.diag (Matrix.GeneralLinearGroup.det γ) v : v.Completionˣ) : v.Completion))
    rw [adelicGLDetIdele_val_place, adelicGLEval_rationalGL]
    change ((Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) γ).val.det) =
      algebraMap K v.Completion ((Matrix.GeneralLinearGroup.det γ : Kˣ) : K)
    have hmap : (Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) γ).val =
        (algebraMap K v.Completion).mapMatrix γ.val := by
      ext i j
      rfl
    rw [hmap, ← RingHom.map_det]
    rfl
  have hchi : (χ (adelicGLDetIdele (rationalGL n K γ * g)) : ℂ) =
      (χ (adelicGLDetIdele g) : ℂ) := by
    rw [hdet_id, map_mul χ, CFT.Hecke.apply_diag, Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
  have hmod : adelicGLDetMod (rationalGL n K γ * g) = adelicGLDetMod g := by
    unfold adelicGLDetMod
    rw [hdet_id, map_mul, Idele.moduleCharacter_diag, one_mul]
  have hth : mirabolicTheta Φ (rationalGL n K γ * g) = mirabolicTheta Φ g :=
    funext (mirabolicTheta_rationalGL_left Φ γ g)
  unfold mirabolicCompletedNum
  rw [hchi, hmod, hth]

/-- Left `GL_n(K)`-invariance of the global rank-`n` Mirabolic Eisenstein series across `ℂ`. -/
theorem mirabolicEisenstein_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K)
    (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ (rationalGL n K γ * g) s = mirabolicEisenstein Φ χ g s := by
  have hraw : mirabolicRaw Φ χ (rationalGL n K γ * g) (mirabolicBaseIdele K) =
      mirabolicRaw Φ χ g (mirabolicBaseIdele K) := by
    funext z
    have hdet_id : adelicGLDetIdele (rationalGL n K γ * g) =
        Idele.diag (Matrix.GeneralLinearGroup.det γ) * adelicGLDetIdele g := by
      rw [map_mul]
      congr 1
      ext v
      change (((adelicGLDetIdele (rationalGL n K γ) v : v.Completionˣ) : v.Completion)) =
        (((Idele.diag (Matrix.GeneralLinearGroup.det γ) v : v.Completionˣ) : v.Completion))
      rw [adelicGLDetIdele_val_place, adelicGLEval_rationalGL]
      change ((Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) γ).val.det) =
        algebraMap K v.Completion ((Matrix.GeneralLinearGroup.det γ : Kˣ) : K)
      have hmap : (Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) γ).val =
          (algebraMap K v.Completion).mapMatrix γ.val := by
        ext i j
        rfl
      rw [hmap, ← RingHom.map_det]
      rfl
    have hchi : (χ (adelicGLDetIdele (rationalGL n K γ * g)) : ℂ) =
        (χ (adelicGLDetIdele g) : ℂ) := by
      rw [hdet_id, map_mul χ, CFT.Hecke.apply_diag, Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
    have hmod : adelicGLDetMod (rationalGL n K γ * g) = adelicGLDetMod g := by
      unfold adelicGLDetMod
      rw [hdet_id, map_mul, Idele.moduleCharacter_diag, one_mul]
    have hth : mirabolicTheta Φ (rationalGL n K γ * g) = mirabolicTheta Φ g :=
      funext (mirabolicTheta_rationalGL_left Φ γ g)
    unfold mirabolicRaw mirabolicCompletedNum
    rw [hchi, hmod, hth]
  unfold mirabolicEisenstein
  rw [hraw]

/-- Strict `Z_n(𝔸_K)`-invariance of `mirabolicEisenstein Φ χ` across all of `ℂ`. -/
theorem mirabolicEisenstein_scalarAdelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (c : Idele K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ (scalarAdelicGL n c * g) s = mirabolicEisenstein Φ χ g s := by
  have hev : mirabolicEisenstein Φ χ (scalarAdelicGL n c * g) =ᶠ[𝓝[≠] (2 : ℂ)]
      mirabolicEisenstein Φ χ g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    rw [mirabolicEisenstein_eq_on_re_gt_one hn hΦ χ (scalarAdelicGL n c * g) hz,
      mirabolicEisenstein_eq_on_re_gt_one hn hΦ χ g hz]
    have hdet_id : adelicGLDetIdele (scalarAdelicGL n c * g) = c ^ n * adelicGLDetIdele g := by
      rw [map_mul, adelicGLDetIdele_scalarAdelicGL]
    have hchi : (χ (adelicGLDetIdele (scalarAdelicGL n c * g)) : ℂ) =
        (((χ ^ n) c : _) : ℂ) * (χ (adelicGLDetIdele g) : ℂ) := by
      rw [hdet_id, map_mul χ, map_pow χ, CFT.Hecke.pow_apply, Submonoid.coe_mul]
    have hc_pos : 0 < Idele.moduleCharacter c := Idele.moduleCharacter_pos c
    have hg_pos : 0 < Idele.moduleCharacter (adelicGLDetIdele g) :=
      Idele.moduleCharacter_pos (adelicGLDetIdele g)
    have hmod_cpow : ((adelicGLDetMod (scalarAdelicGL n c * g) : ℝ) : ℂ) ^ z =
        ((Idele.moduleCharacter c : ℝ) : ℂ) ^ ((n : ℂ) * z) *
          ((adelicGLDetMod g : ℝ) : ℂ) ^ z := by
      unfold adelicGLDetMod
      rw [hdet_id, map_mul, map_pow, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (pow_pos hc_pos n).le hg_pos.le]
      congr 1
      symm
      simpa [Real.rpow_natCast] using
        Complex.cpow_mul_ofReal_nonneg hc_pos.le (n : ℝ) z
    have hper := periodic_mirabolicTwist (mirabolicTheta_periodic Φ g) n χ z
    have hsh_val := (Idele.Periodic.shift hper c).2
    have hzeta : mirabolicZeta n (mirabolicTheta Φ (scalarAdelicGL n c * g)) χ z =
        (((χ ^ n).zetaTwist ((n : ℂ) * z)) c)⁻¹ *
          mirabolicZeta n (mirabolicTheta Φ g) χ z := by
      unfold mirabolicZeta Thesis.Tate.zeta
      have hpt : Thesis.Tate.twist (mirabolicTheta Φ (scalarAdelicGL n c * g))
          (χ ^ n) ((n : ℂ) * z) =
          fun t => (((χ ^ n).zetaTwist ((n : ℂ) * z)) c)⁻¹ *
            Thesis.Tate.twist (mirabolicTheta Φ g) (χ ^ n) ((n : ℂ) * z) (c * t) := by
        funext t
        unfold Thesis.Tate.twist
        rw [mirabolicTheta_scalarAdelicGL, map_mul ((χ ^ n).zetaTwist ((n : ℂ) * z))]
        have hne : ((χ ^ n).zetaTwist ((n : ℂ) * z)) c ≠ 0 := by
          rw [← norm_ne_zero_iff, CFT.Hecke.norm_zetaTwist]
          exact (Real.rpow_pos_of_pos hc_pos _).ne'
        field_simp [hne]
      rw [hpt, integral_const_mul, hsh_val]
    rw [hchi, hmod_cpow, hzeta, CFT.Hecke.zetaTwist_apply]
    have hne1 : (((χ ^ n) c : _) : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, CFT.Hecke.norm_coe_apply]
      exact one_ne_zero
    have hne2 : ((Idele.moduleCharacter c : ℝ) : ℂ) ^ ((n : ℂ) * z) ≠ 0 := by
      rw [← norm_ne_zero_iff, Complex.norm_cpow_eq_rpow_re_of_pos hc_pos]
      exact (Real.rpow_pos_of_pos hc_pos _).ne'
    field_simp [hne1, hne2]
  exact congrFun (Thesis.meroNF_ext
    (mirabolicEisenstein_meromorphicNFOn Φ χ (scalarAdelicGL n c * g))
    (mirabolicEisenstein_meromorphicNFOn Φ χ g) hev) s

/-- Telescoping idelic-shell evaluation of `mirabolicCompletedNum Φ 1 g a₀` at `s = 1`:
`mirabolicCompletedNum Φ 1 g a₀ 1 = (1 - e^{-n}) · μ(ideleShell a₀) · Φ̂(0)`
(independent of `g ∈ GL_n(𝔸_K)`). -/
theorem mirabolicCompletedNum_one_at_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    mirabolicCompletedNum Φ 1 g (mirabolicBaseIdele K) 1 =
      (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
        ((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) : ℂ) *
        vecFourier (Fin n) K Φ 0 := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_mod : Idele.moduleCharacter a₀ = Real.exp 1 := mirabolicBaseIdele_moduleCharacter K
  have ha₀_gt1 : 1 < Idele.moduleCharacter a₀ := one_lt_mirabolicBaseIdele_moduleCharacter K
  have ha₀_pos : 0 < Idele.moduleCharacter a₀ := lt_trans zero_lt_one ha₀_gt1
  let F := mirabolicTheta Φ g
  let G := mirabolicTheta (vecFourier (Fin n) K Φ) (glContragredient g)
  let D : ℂ := ((adelicGLDetMod g : ℝ) : ℂ)⁻¹
  let A : ℂ := (((Idele.moduleCharacter a₀) ^ n : ℝ) : ℂ)
  let H (t : Idele K) : ℂ :=
    (F t - F (a₀ * t)) * (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)
  let H_tilde (t : Idele K) : ℂ :=
    G t⁻¹ - A⁻¹ * G (a₀⁻¹ * t⁻¹)
  have hpoiss_diff : ∀ t : Idele K,
      H t - D * H_tilde t = D * (1 - A⁻¹) * vecFourier (Fin n) K Φ 0 := by
    intro t
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hT_ne : (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos ht_pos n).ne'
    have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos ha₀_pos n).ne'
    have hp1 := eq_sub_of_add_eq (mirabolicTheta_poisson hΦ g t)
    have hp2 := eq_sub_of_add_eq (mirabolicTheta_poisson hΦ g (a₀ * t))
    have hinv_at : (a₀ * t)⁻¹ = a₀⁻¹ * t⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
    have hmod_t : (((Idele.moduleCharacter t) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ =
        (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)⁻¹ * D := by
      rw [Complex.ofReal_mul, mul_inv]
    have hmod_at : (((Idele.moduleCharacter (a₀ * t)) ^ n * adelicGLDetMod g : ℝ) : ℂ)⁻¹ =
        A⁻¹ * (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)⁻¹ * D := by
      rw [map_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_mul, mul_inv, mul_inv, mul_assoc]
    dsimp only [H, H_tilde, F, G]
    rw [hp1, hp2, hinv_at, hmod_t, hmod_at]
    field_simp [hT_ne, hA_ne]
    ring
  have hH_sub_eq : ∀ t : Idele K,
      H t - H (a₀ * t) = D * (H_tilde t - H_tilde (a₀ * t)) := by
    intro t
    have h1 := hpoiss_diff t
    have h2 := hpoiss_diff (a₀ * t)
    linear_combination h1 - h2
  have htw_eq : Thesis.Tate.twist (mirabolicCentered n F a₀) ((1 : CFT.Hecke K) ^ n) ((n : ℂ) * 1) =
      fun t => H t - H (a₀ * t) := by
    funext t
    unfold Thesis.Tate.twist mirabolicCentered Thesis.Tate.diff
    rw [one_pow, CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one,
      one_mul, mul_one]
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have hpow : ((Idele.moduleCharacter t : ℝ) : ℂ) ^ (n : ℂ) =
        (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) := by
      rw [ofReal_cpow_eq_exp ht_pos]
      have h1 : (Real.log (Idele.moduleCharacter t) : ℂ) * (n : ℂ) =
          ((n * Real.log (Idele.moduleCharacter t) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log (pow_pos ht_pos n)]
    have hat_pow : (((Idele.moduleCharacter (a₀ * t)) ^ n : ℝ) : ℂ) =
        A * (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ) := by
      rw [map_mul, mul_pow, Complex.ofReal_mul]
    rw [hpow]
    dsimp only [H]
    rw [hat_pow]
    ring
  let I_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
  let I_ge_a : Set (Idele K) :=
    {t : Idele K | Idele.moduleCharacter a₀ ≤ Idele.moduleCharacter t}
  let I_lt : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t < 1}
  let I_lt_a : Set (Idele K) :=
    {t : Idele K | Idele.moduleCharacter t < Idele.moduleCharacter a₀}
  have hmeas_ge : MeasurableSet I_ge :=
    measurableSet_Ici.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_ge_a : MeasurableSet I_ge_a :=
    measurableSet_Ici.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_lt : MeasurableSet I_lt :=
    measurableSet_Iio.preimage Idele.continuous_moduleCharacter.measurable
  have hmeas_lt_a : MeasurableSet I_lt_a :=
    measurableSet_Iio.preimage Idele.continuous_moduleCharacter.measurable
  have hH_meas : Measurable H := by
    have hmF := measurable_mirabolicTheta hΦ g
    have hma : Measurable (fun t : Idele K => a₀ * t) :=
      (Homeomorph.mulLeft a₀).continuous.measurable
    exact (hmF.sub (hmF.comp hma)).mul
      (Complex.continuous_ofReal.measurable.comp
        (Idele.continuous_moduleCharacter.pow n).measurable)
  have hHt_meas : Measurable H_tilde := by
    have hmG := measurable_mirabolicTheta (vecFourier_mem hΦ) (glContragredient g)
    have hminv : Measurable (fun t : Idele K => t⁻¹) := continuous_inv.measurable
    have hma : Measurable (fun t : Idele K => a₀⁻¹ * t⁻¹) :=
      ((Homeomorph.mulLeft a₀⁻¹).continuous.comp continuous_inv).measurable
    exact (hmG.comp hminv).sub (measurable_const.mul (hmG.comp hma))
  have hH_ge_int : Integrable (I_ge.indicator H) (Idele.classSlice K) := by
    obtain ⟨C₁, hC₁_nn, hbd⟩ := mirabolicTheta_rapid_decay_ge_one hΦ g (n + 1)
    have hdom := (integrableOn_idele_ge_neg_rpow (K := K) zero_lt_one zero_lt_one).const_mul
      (2 * C₁)
    refine hdom.mono' (hH_meas.aestronglyMeasurable.indicator hmeas_ge) (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_ge
    · have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      have hat : 1 ≤ Idele.moduleCharacter (a₀ * t) := by
        have ht1 : 1 ≤ Idele.moduleCharacter t := ht
        rw [map_mul]
        nlinarith [ht1, ha₀_gt1]
      have hb1 := hbd t ht
      have hb2 : ‖F (a₀ * t)‖ ≤ C₁ * ((Idele.moduleCharacter t) ^ (n + 1))⁻¹ := by
        refine le_trans (hbd (a₀ * t) hat) (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
        rw [map_mul]
        exact inv_anti₀ (pow_pos ht_pos (n + 1))
          (pow_le_pow_left₀ ht_pos.le (le_mul_of_one_le_left ht_pos.le ha₀_gt1.le) (n + 1))
      rw [Set.indicator_of_mem ht]
      change ‖H t‖ ≤ 2 * C₁ * I_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-1 : ℝ)) t
      rw [Set.indicator_of_mem ht]
      dsimp only [H]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos ht_pos n).le]
      calc ‖F t - F (a₀ * t)‖ * (Idele.moduleCharacter t) ^ n
          ≤ (‖F t‖ + ‖F (a₀ * t)‖) * (Idele.moduleCharacter t) ^ n :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_pos ht_pos n).le
        _ ≤ (2 * C₁ * ((Idele.moduleCharacter t) ^ (n + 1))⁻¹) *
              (Idele.moduleCharacter t) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_pos ht_pos n).le
            linarith [hb1, hb2]
        _ = 2 * C₁ * (Idele.moduleCharacter t) ^ (-1 : ℝ) := by
            rw [pow_succ, mul_inv, Real.rpow_neg_one]
            have hxn : (Idele.moduleCharacter t) ^ n ≠ 0 := (pow_pos ht_pos n).ne'
            field_simp [hxn]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      change (0 : ℝ) ≤ 2 * C₁ * I_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-1 : ℝ)) t
      rw [Set.indicator_of_notMem ht, mul_zero]
  have hH_gea_int : Integrable (I_ge_a.indicator H) (Idele.classSlice K) := by
    refine hH_ge_int.mono (hH_meas.aestronglyMeasurable.indicator hmeas_ge_a)
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_ge_a
    · have ht_ge : t ∈ I_ge := le_trans ha₀_gt1.le ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_ge]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  have hH_gea_per : Idele.Periodic (I_ge_a.indicator H) := by
    intro t x
    have hp := mirabolicTheta_periodic Φ g
    have hmc : Idele.moduleCharacter (t * Idele.diag x) = Idele.moduleCharacter t := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    have hH_per : H (t * Idele.diag x) = H t := by
      dsimp only [H, F]
      rw [← mul_assoc, hp, hp, hmc]
    by_cases ht : t ∈ I_ge_a
    · have htx : t * Idele.diag x ∈ I_ge_a := by simpa [I_ge_a, hmc] using ht
      rw [Set.indicator_of_mem htx, Set.indicator_of_mem ht, hH_per]
    · have htx : t * Idele.diag x ∉ I_ge_a := by simpa [I_ge_a, hmc] using ht
      rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem ht]
  have hH_shift_eq : (fun t => I_ge_a.indicator H (a₀ * t)) =
      I_ge.indicator (fun t => H (a₀ * t)) := by
    funext t
    have hiff : a₀ * t ∈ I_ge_a ↔ t ∈ I_ge := by
      change Idele.moduleCharacter a₀ ≤ Idele.moduleCharacter (a₀ * t) ↔
        1 ≤ Idele.moduleCharacter t
      rw [map_mul]
      exact ⟨fun h => (le_mul_iff_one_le_right ha₀_pos).mp h,
        fun h => le_mul_of_one_le_right ha₀_pos.le h⟩
    by_cases ht : t ∈ I_ge
    · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hiff.mp ht), Set.indicator_of_notMem ht]
  obtain ⟨hH_sh_int0, hH_sh_val0⟩ := Idele.Periodic.shift hH_gea_per a₀
  have hH_sh_int : Integrable (I_ge.indicator (fun t => H (a₀ * t))) (Idele.classSlice K) := by
    rw [← hH_shift_eq]
    exact hH_sh_int0.mpr hH_gea_int
  have hH_ge_diff : Integrable (I_ge.indicator (fun t => H t - H (a₀ * t)))
      (Idele.classSlice K) ∧
      (∫ t, I_ge.indicator (fun u => H u - H (a₀ * u)) t ∂Idele.classSlice K) =
        ∫ t, (ideleShell a₀).indicator H t ∂Idele.classSlice K := by
    have hpt1 : I_ge.indicator (fun u => H u - H (a₀ * u)) =
        fun t => I_ge.indicator H t - I_ge.indicator (fun u => H (a₀ * u)) t := by
      funext t
      by_cases ht : t ∈ I_ge <;> simp [ht]
    have hpt2 : (fun t => I_ge.indicator H t - I_ge_a.indicator H t) =
        (ideleShell a₀).indicator H := by
      funext t
      by_cases h1 : 1 ≤ Idele.moduleCharacter t
      · by_cases h2 : Idele.moduleCharacter t < Idele.moduleCharacter a₀
        · have hm_ge : t ∈ I_ge := h1
          have hm_nga : t ∉ I_ge_a := not_le.mpr h2
          have hm_sh : t ∈ ideleShell a₀ := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hm_ge, Set.indicator_of_notMem hm_nga,
            Set.indicator_of_mem hm_sh, sub_zero]
        · have hm_ge : t ∈ I_ge := h1
          have hm_ga : t ∈ I_ge_a := not_lt.mp h2
          have hm_nsh : t ∉ ideleShell a₀ := fun h => h2 h.2
          rw [Set.indicator_of_mem hm_ge, Set.indicator_of_mem hm_ga,
            Set.indicator_of_notMem hm_nsh, sub_self]
      · have hm_nge : t ∉ I_ge := h1
        have hm_nga : t ∉ I_ge_a := fun h => h1 (le_trans ha₀_gt1.le h)
        have hm_nsh : t ∉ ideleShell a₀ := fun h => h1 h.1
        rw [Set.indicator_of_notMem hm_nge, Set.indicator_of_notMem hm_nga,
          Set.indicator_of_notMem hm_nsh, sub_zero]
    refine ⟨by rw [hpt1]; exact hH_ge_int.sub hH_sh_int, ?_⟩
    rw [hpt1, integral_sub hH_ge_int hH_sh_int, ← hH_shift_eq, hH_sh_val0,
      ← integral_sub hH_ge_int hH_gea_int, hpt2]
  have hHt_lta_int : Integrable (I_lt_a.indicator H_tilde) (Idele.classSlice K) := by
    obtain ⟨C₁, hC₁_nn, hbd_ge⟩ :=
      mirabolicTheta_rapid_decay_ge_one (vecFourier_mem hΦ) (glContragredient g) 1
    obtain ⟨C₂, hC₂_nn, hbd_le⟩ :=
      mirabolicTheta_bound_le_one (vecFourier_mem hΦ) (glContragredient g)
    let e_val : ℝ := Idele.moduleCharacter a₀
    let K_G : ℝ := max C₁ (C₂ * (e_val ^ 2) ^ n)
    have hK_G_nn : 0 ≤ K_G := le_trans hC₁_nn (le_max_left _ _)
    let K_tot : ℝ := K_G + ((e_val ^ n)⁻¹ * e_val) * K_G
    let S_le_e : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ e_val ^ 2}
    have he2_pos : 0 < e_val ^ 2 := pow_pos ha₀_pos 2
    have hdom := (integrableOn_idele_le_rpow (K := K) he2_pos zero_lt_one).const_mul K_tot
    have hG_small_bd : ∀ w : Idele K, Idele.moduleCharacter w ≤ e_val ^ 2 →
        ‖G w⁻¹‖ ≤ K_G * Idele.moduleCharacter w := by
      intro w hw
      have hw_pos : 0 < Idele.moduleCharacter w := Idele.moduleCharacter_pos w
      rcases le_or_gt (Idele.moduleCharacter w) 1 with hw1 | hw1
      · have hinv : 1 ≤ Idele.moduleCharacter w⁻¹ := by
          rw [map_inv]; exact (one_le_inv₀ hw_pos).mpr hw1
        have hb := hbd_ge w⁻¹ hinv
        rw [pow_one, map_inv, inv_inv] at hb
        exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_pos.le)
      · have hinv : Idele.moduleCharacter w⁻¹ ≤ 1 := by
          rw [map_inv]; exact inv_le_one_of_one_le₀ hw1.le
        have hb := hbd_le w⁻¹ hinv
        rw [map_inv, inv_pow, inv_inv] at hb
        have hwn : (Idele.moduleCharacter w) ^ n ≤
            (e_val ^ 2) ^ n * Idele.moduleCharacter w := by
          calc (Idele.moduleCharacter w) ^ n ≤ (e_val ^ 2) ^ n :=
                pow_le_pow_left₀ hw_pos.le hw n
            _ ≤ (e_val ^ 2) ^ n * Idele.moduleCharacter w :=
                le_mul_of_one_le_right (pow_pos he2_pos n).le hw1.le
        calc ‖G w⁻¹‖ ≤ C₂ * ((e_val ^ 2) ^ n * Idele.moduleCharacter w) :=
              le_trans hb (mul_le_mul_of_nonneg_left hwn hC₂_nn)
          _ = (C₂ * (e_val ^ 2) ^ n) * Idele.moduleCharacter w := by ring
          _ ≤ K_G * Idele.moduleCharacter w :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hw_pos.le
    refine hdom.mono' (hHt_meas.aestronglyMeasurable.indicator hmeas_lt_a) (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_lt_a
    · have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      have he_le_e2 : e_val ≤ e_val ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right ha₀_pos.le ha₀_gt1.le
      have ht_le_e2 : Idele.moduleCharacter t ≤ e_val ^ 2 := le_trans ht.le he_le_e2
      have hat_le_e2 : Idele.moduleCharacter (a₀ * t) ≤ e_val ^ 2 := by
        rw [map_mul, sq]
        exact mul_le_mul_of_nonneg_left ht.le ha₀_pos.le
      have hb1 : ‖G t⁻¹‖ ≤ K_G * Idele.moduleCharacter t := hG_small_bd t ht_le_e2
      have hb2 : ‖G (a₀⁻¹ * t⁻¹)‖ ≤ K_G * (e_val * Idele.moduleCharacter t) := by
        have hinv_eq : a₀⁻¹ * t⁻¹ = (a₀ * t)⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
        rw [hinv_eq]
        simpa [map_mul, e_val] using hG_small_bd (a₀ * t) hat_le_e2
      have ht_S : t ∈ S_le_e := ht_le_e2
      rw [Set.indicator_of_mem ht]
      change ‖H_tilde t‖ ≤ K_tot * S_le_e.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
      rw [Set.indicator_of_mem ht_S, Real.rpow_one]
      dsimp only [H_tilde]
      have hnorm_Ainv : ‖A⁻¹‖ = (e_val ^ n)⁻¹ := by
        dsimp only [A, e_val]
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_pos ha₀_pos n).le]
      calc ‖G t⁻¹ - A⁻¹ * G (a₀⁻¹ * t⁻¹)‖
          ≤ ‖G t⁻¹‖ + ‖A⁻¹‖ * ‖G (a₀⁻¹ * t⁻¹)‖ := by
            rw [← norm_mul]
            exact norm_sub_le _ _
        _ ≤ K_G * Idele.moduleCharacter t +
              (e_val ^ n)⁻¹ * (K_G * (e_val * Idele.moduleCharacter t)) := by
            rw [hnorm_Ainv]
            exact add_le_add hb1 (mul_le_mul_of_nonneg_left hb2
              (inv_nonneg.mpr (pow_pos ha₀_pos n).le))
        _ = K_tot * Idele.moduleCharacter t := by dsimp only [K_tot]; ring
    · rw [Set.indicator_of_notMem ht, norm_zero]
      change (0 : ℝ) ≤ K_tot * S_le_e.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
      have hK_tot_nn : 0 ≤ K_tot := by
        dsimp only [K_tot]; positivity
      refine mul_nonneg hK_tot_nn ?_
      by_cases h2 : t ∈ S_le_e
      · rw [Set.indicator_of_mem h2]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le 1
      · rw [Set.indicator_of_notMem h2]
  have hHt_lt_int : Integrable (I_lt.indicator H_tilde) (Idele.classSlice K) := by
    refine hHt_lta_int.mono (hHt_meas.aestronglyMeasurable.indicator hmeas_lt)
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ I_lt
    · have ht_lta : t ∈ I_lt_a := lt_trans ht ha₀_gt1
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_lta]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  have hHt_lta_per : Idele.Periodic (I_lt_a.indicator H_tilde) := by
    intro t x
    have hp := mirabolicTheta_periodic (vecFourier (Fin n) K Φ) (glContragredient g)
    have hmc : Idele.moduleCharacter (t * Idele.diag x) = Idele.moduleCharacter t := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    have hHt_per : H_tilde (t * Idele.diag x) = H_tilde t := by
      dsimp only [H_tilde, G]
      have hinv1 : (t * Idele.diag x)⁻¹ = t⁻¹ * Idele.diag x⁻¹ := by
        rw [_root_.mul_inv_rev, mul_comm, map_inv]
      rw [hinv1, ← mul_assoc, hp, hp]
    by_cases ht : t ∈ I_lt_a
    · have htx : t * Idele.diag x ∈ I_lt_a := by simpa [I_lt_a, hmc] using ht
      rw [Set.indicator_of_mem htx, Set.indicator_of_mem ht, hHt_per]
    · have htx : t * Idele.diag x ∉ I_lt_a := by simpa [I_lt_a, hmc] using ht
      rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem ht]
  have hHt_shift_eq : (fun t => I_lt_a.indicator H_tilde (a₀ * t)) =
      I_lt.indicator (fun t => H_tilde (a₀ * t)) := by
    funext t
    have hiff : a₀ * t ∈ I_lt_a ↔ t ∈ I_lt := by
      change Idele.moduleCharacter (a₀ * t) < Idele.moduleCharacter a₀ ↔
        Idele.moduleCharacter t < 1
      rw [map_mul]
      exact ⟨fun h => (mul_lt_iff_lt_one_right ha₀_pos).mp h,
        fun h => (mul_lt_iff_lt_one_right ha₀_pos).mpr h⟩
    by_cases ht : t ∈ I_lt
    · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hiff.mp ht), Set.indicator_of_notMem ht]
  obtain ⟨hHt_sh_int0, hHt_sh_val0⟩ := Idele.Periodic.shift hHt_lta_per a₀
  have hHt_sh_int : Integrable (I_lt.indicator (fun t => H_tilde (a₀ * t)))
      (Idele.classSlice K) := by
    rw [← hHt_shift_eq]
    exact hHt_sh_int0.mpr hHt_lta_int
  have hHt_lt_diff : Integrable (I_lt.indicator (fun t => H_tilde t - H_tilde (a₀ * t)))
      (Idele.classSlice K) ∧
      (∫ t, I_lt.indicator (fun u => H_tilde u - H_tilde (a₀ * u)) t ∂Idele.classSlice K) =
        -(∫ t, (ideleShell a₀).indicator H_tilde t ∂Idele.classSlice K) := by
    have hpt1 : I_lt.indicator (fun u => H_tilde u - H_tilde (a₀ * u)) =
        fun t => I_lt.indicator H_tilde t - I_lt.indicator (fun u => H_tilde (a₀ * u)) t := by
      funext t
      by_cases ht : t ∈ I_lt <;> simp [ht]
    have hpt2 : (fun t => I_lt.indicator H_tilde t - I_lt_a.indicator H_tilde t) =
        fun t => -((ideleShell a₀).indicator H_tilde t) := by
      funext t
      by_cases h1 : Idele.moduleCharacter t < 1
      · have hm_lt : t ∈ I_lt := h1
        have hm_lta : t ∈ I_lt_a := lt_trans h1 ha₀_gt1
        have hm_nsh : t ∉ ideleShell a₀ := fun h => (not_le.mpr h1) h.1
        rw [Set.indicator_of_mem hm_lt, Set.indicator_of_mem hm_lta,
          Set.indicator_of_notMem hm_nsh, sub_self, neg_zero]
      · have h1' : 1 ≤ Idele.moduleCharacter t := not_lt.mp h1
        have hm_nlt : t ∉ I_lt := h1
        by_cases h2 : Idele.moduleCharacter t < Idele.moduleCharacter a₀
        · have hm_lta : t ∈ I_lt_a := h2
          have hm_sh : t ∈ ideleShell a₀ := ⟨h1', h2⟩
          rw [Set.indicator_of_notMem hm_nlt, Set.indicator_of_mem hm_lta,
            Set.indicator_of_mem hm_sh, zero_sub]
        · have hm_nlta : t ∉ I_lt_a := h2
          have hm_nsh : t ∉ ideleShell a₀ := fun h => h2 h.2
          rw [Set.indicator_of_notMem hm_nlt, Set.indicator_of_notMem hm_nlta,
            Set.indicator_of_notMem hm_nsh, sub_zero, neg_zero]
    refine ⟨by rw [hpt1]; exact hHt_lt_int.sub hHt_sh_int, ?_⟩
    rw [hpt1, integral_sub hHt_lt_int hHt_sh_int, ← hHt_shift_eq, hHt_sh_val0,
      ← integral_sub hHt_lt_int hHt_lta_int, hpt2, integral_neg]
  have hshell_H_int : Integrable ((ideleShell a₀).indicator H) (Idele.classSlice K) := by
    refine hH_ge_int.mono (hH_meas.aestronglyMeasurable.indicator (measurableSet_ideleShell a₀))
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ ideleShell a₀
    · have ht_ge : t ∈ I_ge := ht.1
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_ge]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
  have hshell_Ht_int : Integrable ((ideleShell a₀).indicator H_tilde) (Idele.classSlice K) := by
    refine hHt_lta_int.mono (hHt_meas.aestronglyMeasurable.indicator (measurableSet_ideleShell a₀))
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ ideleShell a₀
    · have ht_lta : t ∈ I_lt_a := ht.2
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht_lta]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
  have hdecomp : (fun t => H t - H (a₀ * t)) =
      fun t => I_ge.indicator (fun u => H u - H (a₀ * u)) t +
        D * I_lt.indicator (fun u => H_tilde u - H_tilde (a₀ * u)) t := by
    funext t
    by_cases h1 : 1 ≤ Idele.moduleCharacter t
    · have hm_ge : t ∈ I_ge := h1
      have hm_nlt : t ∉ I_lt := not_lt.mpr h1
      rw [Set.indicator_of_mem hm_ge, Set.indicator_of_notMem hm_nlt, mul_zero, add_zero]
    · have hm_nge : t ∉ I_ge := h1
      have hm_lt : t ∈ I_lt := not_le.mp h1
      rw [Set.indicator_of_notMem hm_nge, Set.indicator_of_mem hm_lt, zero_add, hH_sub_eq t]
  have hzeta_val : mirabolicZeta n (mirabolicCentered n F a₀) 1 1 =
      D * (1 - A⁻¹) * ((Idele.classSlice K).real (ideleShell a₀) : ℂ) *
        vecFourier (Fin n) K Φ 0 := by
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [htw_eq, hdecomp,
      integral_add hH_ge_diff.1 (hHt_lt_diff.1.const_mul D),
      integral_const_mul, hH_ge_diff.2, hHt_lt_diff.2, mul_neg, ← sub_eq_add_neg,
      ← integral_const_mul, ← integral_sub hshell_H_int (hshell_Ht_int.const_mul D)]
    have hshell_pt : (fun t => (ideleShell a₀).indicator H t -
        D * (ideleShell a₀).indicator H_tilde t) =
        (ideleShell a₀).indicator (fun _ => D * (1 - A⁻¹) * vecFourier (Fin n) K Φ 0) := by
      funext t
      by_cases ht : t ∈ ideleShell a₀
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
          hpoiss_diff t]
      · simp [ht]
    rw [hshell_pt, integral_indicator (measurableSet_ideleShell a₀),
      setIntegral_const, Complex.real_smul]
    ring
  unfold mirabolicCompletedNum
  rw [hzeta_val, CFT.Hecke.one_apply, OneMemClass.coe_one, one_mul, Complex.cpow_one]
  have hD_cancel : ((adelicGLDetMod g : ℝ) : ℂ) * D = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Idele.moduleCharacter_pos (adelicGLDetIdele g)).ne')
  have hA_eq : A = ((Real.exp 1 ^ n : ℝ) : ℂ) := by
    dsimp only [A]
    rw [ha₀_mod]
  rw [hA_eq]
  calc ((adelicGLDetMod g : ℝ) : ℂ) *
          (D * (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
            ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0)
      = (((adelicGLDetMod g : ℝ) : ℂ) * D) *
          ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
            ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0) := by
        ring
    _ = (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
          ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0 := by
        rw [hD_cancel, one_mul]

/-- Exact value and derivative of `mirabolicDenom n 1 (mirabolicBaseIdele K)` at `s = 1`. -/
theorem hasDerivAt_mirabolicDenom_one_at_one {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    mirabolicDenom n (1 : CFT.Hecke K) (mirabolicBaseIdele K) 1 = 0 ∧
      HasDerivAt (mirabolicDenom n (1 : CFT.Hecke K) (mirabolicBaseIdele K))
        ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ)) 1 := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_mod : Idele.moduleCharacter a₀ = Real.exp 1 := mirabolicBaseIdele_moduleCharacter K
  have hdelta_exp : ∀ w : ℂ,
      Thesis.Tate.delta ((1 : CFT.Hecke K) ^ n) a₀ w = 1 - Complex.exp (-w) := by
    intro w
    unfold Thesis.Tate.delta
    rw [one_pow, CFT.Hecke.zetaTwist_apply, CFT.Hecke.one_apply, OneMemClass.coe_one,
      one_mul, map_inv, ha₀_mod,
      ofReal_cpow_eq_exp (inv_pos.mpr (Real.exp_pos 1)),
      Real.log_inv, Real.log_exp, Complex.ofReal_neg, Complex.ofReal_one]
    congr 2
    ring
  have hden_eq : mirabolicDenom n (1 : CFT.Hecke K) a₀ =
      fun s : ℂ => (1 - Complex.exp (-((n : ℂ) * s))) *
        (1 - Complex.exp (-((n : ℂ) * (s - 1)))) := by
    funext s
    unfold mirabolicDenom
    rw [hdelta_exp, hdelta_exp]
  have hexp_neg_n : Complex.exp (-((n : ℂ) * 1)) = ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [mul_one]
    have h1 : (-(n : ℂ)) = ((-(n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_exp, Real.exp_neg, ← Complex.ofReal_inv]
    congr 2
    rw [← Real.exp_nat_mul, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hden_eq]
    simp
  · rw [hden_eq]
    have hd1 : HasDerivAt (fun s : ℂ => 1 - Complex.exp (-((n : ℂ) * s)))
        (0 - Complex.exp (-((n : ℂ) * 1)) * (-((n : ℂ) * 1))) 1 := by
      have hlin : HasDerivAt (fun s : ℂ => -((n : ℂ) * s)) (-((n : ℂ) * 1)) 1 :=
        ((hasDerivAt_id (1 : ℂ)).const_mul (n : ℂ)).neg
      exact (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hlin.cexp)
    have hd2 : HasDerivAt (fun s : ℂ => 1 - Complex.exp (-((n : ℂ) * (s - 1))))
        (n : ℂ) 1 := by
      have hlin : HasDerivAt (fun s : ℂ => -((n : ℂ) * (s - 1))) (-((n : ℂ) * 1)) 1 :=
        (((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_mul (n : ℂ)).neg
      have hraw := (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hlin.cexp)
      convert hraw using 1
      simp
    have hmul := hd1.mul hd2
    convert hmul using 1
    rw [hexp_neg_n]
    simp

/-- Constant residue formula for the global rank-`n` Mirabolic Eisenstein series at `s = 1`:
`lim_{s → 1, s ≠ 1} (s - 1) E(g; Φ, 1, s) = (μ(ideleShell a₀) / n) · Φ̂(0)`. -/
theorem mirabolicEisenstein_residue_tendsto_at_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) :
    Tendsto (fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s) (𝓝[≠] (1 : ℂ))
      (𝓝 ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0)) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  obtain ⟨hden1, hden_deriv⟩ := hasDerivAt_mirabolicDenom_one_at_one (K := K) n
  have h1_sub_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have hlt : (Real.exp 1 ^ n)⁻¹ < (1 : ℝ) := by
      refine inv_lt_one_of_one_lt₀ ?_
      exact one_lt_pow₀ (Real.one_lt_exp_iff.mpr zero_lt_one) (by omega)
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.zero_re] at hre
    linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ) ≠ 0 :=
    mul_ne_zero h1_sub_ne hn_ne
  have hslope : Tendsto (fun s : ℂ => mirabolicDenom n 1 a₀ s / (s - 1)) (𝓝[≠] (1 : ℂ))
      (𝓝 ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hden_deriv
    refine hs.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun s _ => ?_))
    dsimp only [a₀]
    simp [slope_def_field, hden1]
  have hnum_tend : Tendsto (mirabolicCompletedNum Φ 1 g a₀) (𝓝[≠] (1 : ℂ))
      (𝓝 ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
        ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0)) := by
    rw [← mirabolicCompletedNum_one_at_one hΦ g]
    exact (analyticAt_mirabolicCompletedNum hΦ 1 g a₀ 1).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hquot_tend := hnum_tend.div hslope hderiv_ne
  have hval_eq :
      ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
          ((Idele.classSlice K).real (ideleShell a₀) : ℂ) * vecFourier (Fin n) K Φ 0) /
        ((1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ)) =
      (((Idele.classSlice K).real (ideleShell a₀) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0 := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, mul_assoc (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹),
      mul_div_mul_left _ _ h1_sub_ne, div_mul_eq_mul_div]
  rw [hval_eq] at hquot_tend
  have hev_eis := mirabolicEisenstein_eventuallyEq_raw hn hΦ 1 g ha₀_ne 1
  have hev_fn : (fun s : ℂ =>
      mirabolicCompletedNum Φ 1 g a₀ s / (mirabolicDenom n 1 a₀ s / (s - 1))) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s := by
    refine hev_eis.mono fun s hs => ?_
    dsimp only
    by_cases hsub : s - 1 = 0
    · rw [hsub, zero_mul, div_zero, div_zero]
    · rw [hs]
      unfold mirabolicRaw
      rw [div_div_eq_mul_div, mul_comm _ (s - 1), mul_div_assoc]
  exact hquot_tend.congr' hev_fn

/-- Exact simple pole (`meromorphicOrderAt = -1`) of `mirabolicEisenstein Φ 1 g` at `s = 1`
with strictly nonvanishing residue whenever `Φ̂(0) ≠ 0`. -/
theorem mirabolicEisenstein_meromorphicOrderAt_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (hΦ_hat0 : vecFourier (Fin n) K Φ 0 ≠ 0) (g : AdelicGL n K) :
    ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0) ≠ 0 ∧
      meromorphicOrderAt (mirabolicEisenstein Φ 1 g) 1 = (-1 : ℤ) := by
  let R : ℂ :=
    (((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
      vecFourier (Fin n) K Φ 0
  have hvol_pos : 0 < (Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) :=
    (ideleShell_measure_pos_and_lt_top (one_lt_mirabolicBaseIdele_moduleCharacter K)).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hR_ne : R ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hvol_pos hn_pos).ne') hΦ_hat0
  refine ⟨hR_ne, ?_⟩
  have htend := mirabolicEisenstein_residue_tendsto_at_one hn hΦ g
  have hnf := mirabolicEisenstein_meromorphicNFOn Φ 1 g (Set.mem_univ (1 : ℂ))
  have hnhds : Filter.NeBot (𝓝[≠] (1 : ℂ)) := inferInstance
  rcases hnf with hzero | ⟨m, g_reg, hg_an, hg_ne, hgev⟩
  · exfalso
    have h0_tend : Tendsto (fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s)
        (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds hzero).mono fun s hs => ?_
      change (0 : ℂ) = (s - 1) * mirabolicEisenstein Φ 1 g s
      rw [show mirabolicEisenstein Φ 1 g s = 0 from hs, mul_zero]
    exact hR_ne (tendsto_nhds_unique htend h0_tend)
  · have hm_eq : m = -1 := by
      by_cases hm_nonneg : 0 ≤ m
      · exfalso
        lift m to ℕ using hm_nonneg
        have hsub_tend : Tendsto (fun s : ℂ => (s - 1) ^ (m + 1) * g_reg s)
            (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
          have hc : ContinuousAt (fun s : ℂ => (s - 1) ^ (m + 1) * g_reg s) 1 :=
            ((continuousAt_id.sub continuousAt_const).pow (m + 1)).mul hg_an.continuousAt
          have hval : ((1 : ℂ) - 1) ^ (m + 1) * g_reg 1 = 0 := by simp
          simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hev_m : (fun s : ℂ => (s - 1) ^ (m + 1) * g_reg s) =ᶠ[𝓝[≠] (1 : ℂ)]
            fun s : ℂ => (s - 1) * mirabolicEisenstein Φ 1 g s := by
          refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev).mono fun s hs => ?_
          dsimp only
          have hs' : mirabolicEisenstein Φ 1 g s = (s - 1) ^ (m : ℤ) * g_reg s := hs
          rw [hs', zpow_natCast, pow_succ', mul_assoc]
        exact hR_ne (tendsto_nhds_unique htend (hsub_tend.congr' hev_m))
      · by_cases hm_neg1 : m = -1
        · exact hm_neg1
        · exfalso
          have hm_le_neg2 : m ≤ -2 := by omega
          let k : ℕ := (-m - 1).toNat
          have hk_cast : (k : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
          have hk_ne0 : k ≠ 0 := by
            intro hk0
            rw [hk0] at hk_cast
            omega
          have hpow_zero : Tendsto (fun s : ℂ => (s - 1) ^ k) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
            have hc : ContinuousAt (fun s : ℂ => (s - 1) ^ k) 1 :=
              (continuousAt_id.sub continuousAt_const).pow k
            have hval : ((1 : ℂ) - 1) ^ k = 0 := by
              rw [sub_self]
              exact zero_pow hk_ne0
            have ht : Tendsto (fun s : ℂ => (s - 1) ^ k) (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) ^ k)) :=
              hc.tendsto.mono_left nhdsWithin_le_nhds
            rwa [hval] at ht
          have hprod_zero : Tendsto
              (fun s : ℂ => (s - 1) ^ k * ((s - 1) * mirabolicEisenstein Φ 1 g s))
              (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
            simpa using hpow_zero.mul htend
          have hev_g : (fun s : ℂ => (s - 1) ^ k * ((s - 1) * mirabolicEisenstein Φ 1 g s)) =ᶠ[𝓝[≠] (1 : ℂ)]
              g_reg := by
            refine (eventually_mem_nhdsWithin.and
              (Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev)).mono fun s ⟨hs_ne, hs_ev⟩ => ?_
            dsimp only
            have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
            have hs' : mirabolicEisenstein Φ 1 g s = (s - 1) ^ m * g_reg s := hs_ev
            rw [hs', ← mul_assoc, ← mul_assoc, ← zpow_natCast (s - 1) k, hk_cast]
            have hz : (s - 1) ^ (-m - 1) * (s - 1) * (s - 1) ^ m = 1 := by
              rw [← zpow_add_one₀ hsub_ne, sub_add_cancel, ← zpow_add₀ hsub_ne,
                neg_add_cancel, zpow_zero]
            rw [hz, one_mul]
          have hg_tend : Tendsto g_reg (𝓝[≠] (1 : ℂ)) (𝓝 (g_reg 1)) :=
            hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact hg_ne (tendsto_nhds_unique (hg_tend.congr' hev_g.symm) hprod_zero)
    subst hm_eq
    have hmero : MeromorphicAt (mirabolicEisenstein Φ 1 g) 1 :=
      (mirabolicEisenstein_meromorphicNFOn Φ 1 g (Set.mem_univ (1 : ℂ))).meromorphicAt
    rw [meromorphicOrderAt_eq_int_iff hmero]
    exact ⟨g_reg, hg_an, hg_ne, Filter.Eventually.filter_mono nhdsWithin_le_nhds hgev⟩

end MirabolicEisensteinContinuationAndResidue

section MirabolicCosetUnfoldingAndNonvanishingWitness

theorem compactLocallyConstant_basicVec (n : ℕ) {K : Type*} [Field K] [NumberField K]
    (w : FinPlace K) :
    CompactLocallyConstant (Place.fin w) (basicVec (Fin n) w) := by
  have heq : basicVec (Fin n) w = fun x : FiniteVector (Fin n) w =>
      ∏ i : Fin n, (Place.fin w).basic (x i) := funext (basicVec_eq w)
  rw [heq]
  refine CompactLocallyConstant.product (Place.fin w) fun _ => ?_
  have hopen : IsOpen ((Place.fin w).subring : Set (Place.fin w).Completion) :=
    Place.isOpen_subring _
  have hcomp : IsCompact ((Place.fin w).subring : Set (Place.fin w).Completion) :=
    Place.isCompact_subring _ (Place.not_isInf_fin w)
  have hclosed : IsClosed ((Place.fin w).subring : Set (Place.fin w).Completion) :=
    hcomp.isClosed
  have hbas : (Place.fin w).basic =
      ((Place.fin w).subring : Set (Place.fin w).Completion).indicator (fun _ => (1 : ℂ)) := by
    funext x
    unfold Place.basic
    have hset : {a : (Place.fin w).Completion | ‖a‖ ≤ 1} = ((Place.fin w).subring : Set _) := by
      ext a
      exact (Place.mem_subring_fin w a).symm
    rw [hset]
  refine ⟨?_, ?_⟩
  · rw [hbas, IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ (Place.fin w).subring
    · filter_upwards [hopen.mem_nhds hx] with y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  · rw [hbas]
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
    by_contra hnot
    exact hx (Set.indicator_of_notMem hnot _)

/-- Canonical Schwartz–Bruhat witness `standardVectorTest n K : RestrictedTest (Fin n) K`
constructed as the global Fourier transform of a compactly supported smooth bump at `∞`
tensored with the standard integral lattice indicators at all finite places, guaranteeing
`vecFourier (Fin n) K (standardVectorTest n K).eval 0 = 1`. -/
def standardPreVectorTest (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    RestrictedTest (Fin n) K :=
  let b : ContDiffBump (0 : ArchVector (Fin n) K) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let hcs : HasCompactSupport (fun x : ArchVector (Fin n) K => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ArchVector (Fin n) K => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  { arch := hcs.toSchwartzMap hcd
    fin := fun w => basicVec (Fin n) w
    finite_test := fun w => compactLocallyConstant_basicVec n w
    standard := .of_forall fun _ => rfl }

def standardVectorTest (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    RestrictedTest (Fin n) K :=
  (standardPreVectorTest n K).hat

theorem standardVectorTest_mem_schwartzBruhat (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    (standardVectorTest n K).eval ∈ SchwartzBruhat (Fin n) K :=
  Submodule.subset_span ⟨standardVectorTest n K, rfl⟩

@[simp] theorem vecFourier_standardVectorTest_zero (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    vecFourier (Fin n) K (standardVectorTest n K).eval 0 = 1 := by
  let T₀ := standardPreVectorTest n K
  let b : ContDiffBump (0 : ArchVector (Fin n) K) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  unfold standardVectorTest
  change vecFourier (Fin n) K T₀.hat.eval 0 = 1
  rw [← T₀.hat.hat_eval, T₀.hat_hat_eval, neg_zero]
  simp only [RestrictedTest.eval, restrictedTensor, toLocal_apply, Pi.zero_apply]
  have hb0 : (T₀.arch (fun _ _ => 0) : ℂ) = 1 := by
    change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
  have hfin0 : ∀ w : FinPlace K, T₀.fin w (fun _ => 0) = 1 := by
    intro w
    change basicVec (Fin n) w (fun _ => 0) = 1
    have hmem : (fun _ : Fin n => (0 : (Place.fin w).Completion)) ∈
        integerVec (Fin n) K (Place.fin w) :=
      (integerVec (Fin n) K (Place.fin w)).zero_mem
    exact Set.indicator_of_mem hmem _
  simp [hfin0]
  exact hb0

/-- Standard bottom basis row vector `e_{m} = (0, …, 0, 1) ∈ K^{m+1}`. -/
def bottomBasisRow (m : ℕ) (K : Type*) [Semiring K] : Fin (m + 1) → K :=
  Pi.single (Fin.last m) 1

@[simp] theorem bottomBasisRow_vecMul {m : ℕ} {K : Type*} [Semiring K]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (j : Fin (m + 1)) :
    (bottomBasisRow m K ᵥ* M) j = M (Fin.last m) j := by
  simp [bottomBasisRow, Matrix.vecMul, dotProduct, Pi.single_apply]

theorem mem_mirabolicSubgroup_iff_vecMul_bottomBasisRow {m : ℕ} {K : Type*} [CommRing K]
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) K) :
    γ ∈ mirabolicSubgroup (m + 1) K ↔
      bottomBasisRow m K ᵥ* γ.val = bottomBasisRow m K := by
  rw [mem_mirabolicSubgroup_succ]
  constructor
  · intro h
    funext j
    rw [bottomBasisRow_vecMul, h j, Matrix.one_apply, bottomBasisRow, Pi.single_apply]
    by_cases hlj : Fin.last m = j
    · subst hlj; simp
    · have hjl : j ≠ Fin.last m := fun h' => hlj h'.symm
      simp [hlj, hjl]
  · intro h j
    have hj := congrFun h j
    rw [bottomBasisRow_vecMul] at hj
    change γ.val (Fin.last m) j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) j
    rw [hj, Matrix.one_apply, bottomBasisRow, Pi.single_apply]
    by_cases hlj : Fin.last m = j
    · subst hlj; simp
    · have hjl : j ≠ Fin.last m := fun h' => hlj h'.symm
      simp [hlj, hjl]

private lemma exists_gl_bottomBasisRow_eq {m : ℕ} {K : Type*} [Field K]
    (ξ : Fin (m + 1) → K) (hξ : ξ ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin (m + 1)) K,
      bottomBasisRow m K ᵥ* g.val = ξ := by
  have haux : ∀ (η : Fin (m + 1) → K), η (Fin.last m) ≠ 0 →
      ∃ g : Matrix.GeneralLinearGroup (Fin (m + 1)) K,
        bottomBasisRow m K ᵥ* g.val = η := by
    intro η hη
    let u : Kˣ := Units.mk0 (η (Fin.last m)) hη
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      fun i j => if i = Fin.last m then η j else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      fun i j => if i = Fin.last m then
        (if j = Fin.last m then ((u⁻¹ : Kˣ) : K) else -(((u⁻¹ : Kˣ) : K) * η j))
      else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j
    have hAB : A * B = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi : i = Fin.last m
      · subst hi
        have hsplit : (∑ k : Fin (m + 1), A (Fin.last m) k * B k j) =
            A (Fin.last m) (Fin.last m) * B (Fin.last m) j +
              ∑ k ∈ Finset.univ.erase (Fin.last m), A (Fin.last m) k * B k j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
        rw [hsplit]
        by_cases hj : j = Fin.last m
        · subst hj
          have herase : (∑ k ∈ Finset.univ.erase (Fin.last m),
              A (Fin.last m) k * B k (Fin.last m)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk_ne : k ≠ Fin.last m := Finset.ne_of_mem_erase hk
            simp [A, B, hk_ne]
          rw [herase, add_zero]
          dsimp only [A, B]
          simp only [↓reduceIte]
          exact Units.mul_inv u
        · have hjl : Fin.last m ≠ j := fun h => hj h.symm
          have herase : (∑ k ∈ Finset.univ.erase (Fin.last m), A (Fin.last m) k * B k j) =
              η j := by
            have hj_mem : j ∈ Finset.univ.erase (Fin.last m) :=
              Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
            rw [Finset.sum_eq_single j]
            · simp [A, B, hj]
            · intro k hk hkj
              have hk_ne : k ≠ Fin.last m := Finset.ne_of_mem_erase hk
              simp [A, B, hk_ne, Matrix.one_apply, hkj]
            · intro hnot
              exact absurd hj_mem hnot
          rw [herase]
          dsimp only [A, B]
          simp only [↓reduceIte, hj, hjl]
          have hu : η (Fin.last m) * ((u⁻¹ : Kˣ) : K) = 1 := Units.mul_inv u
          calc η (Fin.last m) * (-(((u⁻¹ : Kˣ) : K) * η j)) + η j
              = -((η (Fin.last m) * ((u⁻¹ : Kˣ) : K)) * η j) + η j := by ring
            _ = -(1 * η j) + η j := by rw [hu]
            _ = 0 := by ring
      · have hsplit : (∑ k : Fin (m + 1), A i k * B k j) =
            A i i * B i j + ∑ k ∈ Finset.univ.erase i, A i k * B k j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
        rw [hsplit]
        have herase : (∑ k ∈ Finset.univ.erase i, A i k * B k j) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hki : i ≠ k := (Finset.ne_of_mem_erase hk).symm
          simp [A, hi, Matrix.one_apply, hki]
        rw [herase, add_zero]
        simp [A, B, hi, Matrix.one_apply]
    have hBA : B * A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi : i = Fin.last m
      · subst hi
        have hsplit : (∑ k : Fin (m + 1), B (Fin.last m) k * A k j) =
            B (Fin.last m) (Fin.last m) * A (Fin.last m) j +
              ∑ k ∈ Finset.univ.erase (Fin.last m), B (Fin.last m) k * A k j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
        rw [hsplit]
        by_cases hj : j = Fin.last m
        · subst hj
          have herase : (∑ k ∈ Finset.univ.erase (Fin.last m),
              B (Fin.last m) k * A k (Fin.last m)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk_ne : k ≠ Fin.last m := Finset.ne_of_mem_erase hk
            simp [A, hk_ne, Matrix.one_apply]
          rw [herase, add_zero]
          dsimp only [A, B]
          simp only [↓reduceIte]
          exact Units.inv_mul u
        · have hjl : Fin.last m ≠ j := fun h => hj h.symm
          have herase : (∑ k ∈ Finset.univ.erase (Fin.last m), B (Fin.last m) k * A k j) =
              -(((u⁻¹ : Kˣ) : K) * η j) := by
            have hj_mem : j ∈ Finset.univ.erase (Fin.last m) :=
              Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
            rw [Finset.sum_eq_single j]
            · simp [A, B, hj]
            · intro k hk hkj
              have hk_ne : k ≠ Fin.last m := Finset.ne_of_mem_erase hk
              simp [A, hk_ne, Matrix.one_apply, hkj]
            · intro hnot
              exact absurd hj_mem hnot
          rw [herase]
          dsimp only [A, B]
          simp only [↓reduceIte, hjl]
          ring
      · have hsplit : (∑ k : Fin (m + 1), B i k * A k j) =
            B i i * A i j + ∑ k ∈ Finset.univ.erase i, B i k * A k j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
        rw [hsplit]
        have herase : (∑ k ∈ Finset.univ.erase i, B i k * A k j) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hki : i ≠ k := (Finset.ne_of_mem_erase hk).symm
          simp [B, hi, Matrix.one_apply, hki]
        rw [herase, add_zero]
        simp [A, B, hi, Matrix.one_apply]
    refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
    funext j
    change (bottomBasisRow m K ᵥ* A) j = η j
    rw [bottomBasisRow_vecMul]
    simp [A]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap (Fin.last m) i₀
  let η : Fin (m + 1) → K := fun j => ξ (σ j)
  have hη_last : η (Fin.last m) ≠ 0 := by
    dsimp only [η, σ]
    rwa [Equiv.swap_apply_left]
  obtain ⟨g₀, hg₀⟩ := haux η hη_last
  let P : Matrix.GeneralLinearGroup (Fin (m + 1)) K :=
    TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.perm K σ
  refine ⟨g₀ * P, ?_⟩
  funext j
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, hg₀]
  simp only [Matrix.vecMul, dotProduct, P,
    TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.perm_apply]
  have hsum : (∑ k : Fin (m + 1), η k * (if k = σ j then (1 : K) else 0)) = η (σ j) := by
    simp
  rw [hsum]
  dsimp only [η, σ]
  rw [Equiv.swap_apply_self]

/-- Canonical bijection `(GL_{m+1}(K) ⧸ mirabolicSubgroup (m + 1) K) ≃ (K^{m+1} \ {0})`
sending `[γ]` to `e_{last} · γ⁻¹`, identifying nonzero rational row vectors with
cosets of the mirabolic bottom-row stabilizer `P_{m+1}(K) ≤ GL_{m+1}(K)`. -/
def mirabolicCosetEquiv (m : ℕ) (K : Type*) [Field K] :
    (Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) ≃
      {x : Fin (m + 1) → K // x ≠ 0} :=
  let toRow : Matrix.GeneralLinearGroup (Fin (m + 1)) K → {x : Fin (m + 1) → K // x ≠ 0} :=
    fun γ => ⟨bottomBasisRow m K ᵥ* (γ⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val,
      fun h0 => by
        have h1 := congrArg (fun v => v ᵥ* γ.val) h0
        simp only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
        have hlast := congrFun h1 (Fin.last m)
        simp [bottomBasisRow] at hlast⟩
  have hcompat : ∀ γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) K,
      QuotientGroup.leftRel (mirabolicSubgroup (m + 1) K) γ₁ γ₂ → toRow γ₁ = toRow γ₂ := by
    intro γ₁ γ₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    have hinv_mem : (γ₁⁻¹ * γ₂)⁻¹ ∈ mirabolicSubgroup (m + 1) K :=
      (mirabolicSubgroup (m + 1) K).inv_mem hrel
    rw [mem_mirabolicSubgroup_iff_vecMul_bottomBasisRow] at hinv_mem
    apply Subtype.ext
    dsimp only [toRow]
    have hmul : (γ₂⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val =
        ((γ₁⁻¹ * γ₂)⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val *
          (γ₁⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val := by
      rw [← Units.val_mul]
      congr 1
      group
    rw [hmul, ← Matrix.vecMul_vecMul, hinv_mem]
  Equiv.ofBijective (Quotient.lift toRow hcompat) ⟨by
    rintro ⟨γ₁⟩ ⟨γ₂⟩ h
    apply Quotient.sound
    have hval := congrArg Subtype.val h
    dsimp only [toRow] at hval
    have h1 := congrArg (fun v => v ᵥ* γ₂.val) hval
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.vecMul_one] at h1
    exact QuotientGroup.leftRel_apply.mpr
      ((mem_mirabolicSubgroup_iff_vecMul_bottomBasisRow (γ₁⁻¹ * γ₂)).mpr h1),
  by
    intro ξ
    obtain ⟨g, hg⟩ := exists_gl_bottomBasisRow_eq ξ.1 ξ.2
    refine ⟨⟦g⁻¹⟧, Subtype.ext ?_⟩
    dsimp only [toRow]
    simpa using hg⟩

/-- Exact Poincaré-series unfolding of the rank-`(m + 1)` Mirabolic theta series over
`GL_{m+1}(K) ⧸ P_{m+1}(K)`. -/
theorem mirabolicTheta_eq_tsum_mirabolicCoset {m : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin (m + 1) → Adele K) → ℂ) (g : AdelicGL (m + 1) K) (t : Idele K) :
    mirabolicTheta Φ g t =
      ∑' c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
        Φ (rowScaleRight t
          (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
          (diagVec (Fin (m + 1)) K (bottomBasisRow m K))) := by
  unfold mirabolicTheta
  rw [← (mirabolicCosetEquiv m K).tsum_eq]
  refine tsum_congr fun c => ?_
  have hout : (⟦Quotient.out c⟧ :
      Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) = c :=
    Quotient.out_eq c
  have hrow0 : mirabolicCosetEquiv m K c = mirabolicCosetEquiv m K ⟦Quotient.out c⟧ :=
    congrArg (mirabolicCosetEquiv m K) hout.symm
  have hrow : (mirabolicCosetEquiv m K c).1 =
      bottomBasisRow m K ᵥ* ((Quotient.out c)⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val :=
    congrArg Subtype.val hrow0
  rw [hrow, ← rowScaleRight_rationalGL_mul]

/-- Pairing any integrable weight `w : X → ℂ` (such as `φ₁(σ x) conj(φ₂(σ x))` on a fundamental
domain `X` for `Z_n(𝔸_K) GL_n(K) \ GL_n(𝔸_K)`) against the constant `s = 1` residue of
`mirabolicEisenstein Φ 1` factors out `∫ w ∂μ`, and is strictly nonvanishing whenever
`Φ̂(0) ≠ 0` and `∫ w ∂μ ≠ 0`. -/
theorem cuspidalPairing_mirabolicEisenstein_residue
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (hΦ_hat0 : vecFourier (Fin n) K Φ 0 ≠ 0)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℂ}
    (_hw_int : Integrable w μ) (hw_ne : (∫ x, w x ∂μ) ≠ 0) :
    let res : ℂ :=
      (((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0
    (∫ x, w x * res ∂μ) = res * (∫ x, w x ∂μ) ∧ (∫ x, w x * res ∂μ) ≠ 0 := by
  intro res
  have hres_ne : res ≠ 0 :=
    (mirabolicEisenstein_meromorphicOrderAt_one hn hΦ hΦ_hat0 1).1
  have heq : (∫ x, w x * res ∂μ) = res * (∫ x, w x ∂μ) := by
    simp_rw [mul_comm (w _) res]
    exact integral_const_mul res w
  exact ⟨heq, heq.symm ▸ mul_ne_zero hres_ne hw_ne⟩


end MirabolicCosetUnfoldingAndNonvanishingWitness

end TruthMines.Core.NumberTheory.Automorphic
