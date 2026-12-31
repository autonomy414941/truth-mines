module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernGramMetric
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Local trace transgression for the first Chern form

The two terms are the Chern connection of the induced Hermitian metric
and the Grassmann connection of a smooth split embedding. We use actual
continuous derivatives and actual matrix multiplication, including for
the rectangular matrices of an embedding.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Filter TorusHodge
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {ι κ τ E : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The operator-norm CLM instances use the same matrix topology, but their
-- implicit topological arguments need explicit elaboration for this scope.
local instance {a b : Type*} [Fintype a] [Fintype b] :
    NormedAddCommGroup (E →L[ℝ] Matrix a b ℂ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E (Matrix a b ℂ) _ _ _ _ _ _ (RingHom.id ℝ) _

local instance {a b : Type*} [Fintype a] [Fintype b] :
    NormedSpace ℝ (E →L[ℝ] Matrix a b ℂ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ E (Matrix a b ℂ) _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

local instance {a b : Type*} [Fintype a] [Fintype b] :
    IsNormableSpace ℝ (Matrix a b ℂ) :=
  ⟨⟨normSeminorm ℝ (Matrix a b ℂ), norm_withSeminorms ℝ (Matrix a b ℂ)⟩⟩

/-- Differentiate a product of rectangular matrices in its native matrix norm. -/
theorem fderiv_rectangularMatrix_mul
    {f : E → Matrix ι κ ℂ} {g : E → Matrix κ τ ℂ} {x u : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x u =
      fderiv ℝ f x u * g x + f x * fderiv ℝ g x u := by
  let L := matrixMulRealCLM (ι := ι) (κ := κ) (τ := τ)
  have h := (L.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt
  exact (congrArg (fun D : E →L[ℝ] Matrix ι τ ℂ => D u) h.fderiv).trans
    (add_comm _ _)

/-- Scalar entries commute with the actual Fréchet derivative of a smooth
matrix family. -/
theorem fderiv_matrix_entry
    {A : E → Matrix ι κ ℂ} {x u : E} (hA : DifferentiableAt ℝ A x) (i : ι) (j : κ) :
    fderiv ℝ (fun y => A y i j) x u = fderiv ℝ A x u i j := by
  let L : Matrix ι κ ℂ →L[ℝ] ℂ :=
    ({ toFun := fun m => m i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix ι κ ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x hA.hasFDerivAt).fderiv u

/-- Smoothness of ordinary rectangular matrix multiplication. -/
theorem contDiffAt_rectangularMatrix_mul {n : ℕ∞ω}
    {f : E → Matrix ι κ ℂ} {g : E → Matrix κ τ ℂ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => f y * g y) x :=
  ((matrixMulRealCLM (ι := ι) (κ := κ) (τ := τ)).contDiff.contDiffAt.comp x hf).clm_apply hg

/-- The Grassmann connection in a split frame is `V dU`. -/
def grassmannConnectionCoeff (U : E → Matrix ι κ ℂ) (V : E → Matrix κ ι ℂ) (x : E) :
    E →L[ℝ] Matrix κ κ ℂ :=
  (matrixMulRealCLM (ι := κ) (κ := ι) (τ := κ) (V x)).comp (fderiv ℝ U x)

@[simp]
theorem grassmannConnectionCoeff_apply (U : E → Matrix ι κ ℂ)
    (V : E → Matrix κ ι ℂ) (x u : E) :
    grassmannConnectionCoeff U V x u = V x * fderiv ℝ U x u := rfl

private theorem contDiffAt_grassmannConnectionCoeff
    {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ} {x : E}
    (hU : ContDiffAt ℝ ∞ U x) (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (grassmannConnectionCoeff U V) x := by
  let L := matrixMulRealCLM (ι := κ) (κ := ι) (τ := κ)
  exact (L.contDiff.contDiffAt.comp x hV).clm_comp (hU.fderiv_right (by simp))

section Projector

variable [DecidableEq κ]

private theorem grassmann_traceMatrix_id
    (U : Matrix ι κ ℂ) (V : Matrix κ ι ℂ)
    (a a' : Matrix ι κ ℂ) (b b' : Matrix κ ι ℂ)
    (h : V * U = 1) (hb : b * U = -(V * a)) (hb' : b' * U = -(V * a')) :
    Matrix.trace ((U * V) * ((a * V + U * b) * (a' * V + U * b') -
        (a' * V + U * b') * (a * V + U * b))) =
      Matrix.trace (b * a' - b' * a) := by
  have enc (a₁ a₂ : Matrix ι κ ℂ) (b₁ b₂ : Matrix κ ι ℂ)
      (hb₂ : b₂ * U = -(V * a₂)) (hb₁ : b₁ * U = -(V * a₁)) :
      V * ((a₁ * V + U * b₁) * (a₂ * V + U * b₂)) * U =
        b₁ * a₂ + (V * a₁) * (V * a₂) := by
    have hL : V * (a₁ * V + U * b₁) = (V * a₁) * V + b₁ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]
    have hR : (a₂ * V + U * b₂) * U = a₂ - U * (V * a₂) := by
      rw [Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_one, Matrix.mul_assoc, hb₂,
        Matrix.mul_neg, sub_eq_add_neg]
    calc
      _ = (V * (a₁ * V + U * b₁)) * ((a₂ * V + U * b₂) * U) := by
        simp only [Matrix.mul_assoc]
      _ = b₁ * a₂ + (V * a₁) * (V * a₂) := by
        have hUV : (V * a₁) * V * (U * (V * a₂)) = (V * a₁) * (V * a₂) := by
          rw [show (V * a₁) * V * (U * (V * a₂)) =
            ((V * a₁) * (V * U)) * (V * a₂) by simp only [Matrix.mul_assoc], h, Matrix.mul_one]
        have hbV : b₁ * (U * (V * a₂)) = -((V * a₁) * (V * a₂)) := by
          rw [← Matrix.mul_assoc, hb₁, Matrix.neg_mul]
        rw [hL, hR, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hUV, hbV,
          Matrix.mul_assoc (V * a₁) V a₂]
        abel
  rw [Matrix.mul_assoc U V, Matrix.trace_mul_comm U, Matrix.mul_sub, Matrix.sub_mul,
    enc a a' b b' hb' hb, enc a' a b' b hb hb', Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm (V * a') (V * a),
    add_sub_add_right_eq_sub]

omit [DecidableEq κ] in
private theorem grassmann_antisym_deriv {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ}
    {x u v : E} (hU : ContDiffAt ℝ ∞ U x) (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ (fun y => V y * fderiv ℝ U y v) x u -
        fderiv ℝ (fun y => V y * fderiv ℝ U y u) x v =
      fderiv ℝ V x u * fderiv ℝ U x v - fderiv ℝ V x v * fderiv ℝ U x u := by
  have hDF : ContDiffAt ℝ ∞ (fderiv ℝ U) x := hU.fderiv_right (by simp)
  have hD := hDF.differentiableAt (by simp)
  have hv (w : E) : DifferentiableAt ℝ (fun y => fderiv ℝ U y w) x :=
    (ContinuousLinearMap.apply ℝ (Matrix ι κ ℂ) w).differentiableAt.comp x hD
  have hd (w t : E) :
      fderiv ℝ (fun y => fderiv ℝ U y w) x t = fderiv ℝ (fderiv ℝ U) x t w :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ (Matrix ι κ ℂ) w).hasFDerivAt.comp x
      hD.hasFDerivAt).fderiv) t
  rw [fderiv_rectangularMatrix_mul hV (hv v), fderiv_rectangularMatrix_mul hV (hv u),
    hd v u, hd u v]
  have hS := hU.isSymmSndFDerivAt (by simp) u v
  erw [hS]
  exact add_sub_add_right_eq_sub _ _ _

/-- The antisymmetrized derivative of the Grassmann trace equals the trace
of the geometric projector curvature, expressed in local coordinates. -/
theorem grassmann_trace_deriv_projector {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ}
    {x u v : E} (hU : ContDiffAt ℝ ∞ U x) (hV : DifferentiableAt ℝ V x)
    (hVU : (fun y => V y * U y) =ᶠ[𝓝 x] (fun _ => 1)) :
    Matrix.trace (fderiv ℝ (fun y => V y * fderiv ℝ U y v) x u -
      fderiv ℝ (fun y => V y * fderiv ℝ U y u) x v) =
      Matrix.trace ((U x * V x) * (fderiv ℝ (fun y => U y * V y) x u *
        fderiv ℝ (fun y => U y * V y) x v - fderiv ℝ (fun y => U y * V y) x v *
        fderiv ℝ (fun y => U y * V y) x u)) := by
  have hUd := hU.differentiableAt (by simp)
  have hz (w : E) : fderiv ℝ V x w * U x = -(V x * fderiv ℝ U x w) := by
    have hD (t : E) : fderiv ℝ (fun y => V y * U y) x t = 0 := by
      rw [hVU.fderiv_eq (𝕜 := ℝ)]
      simp
    have hw := hD w
    rw [fderiv_rectangularMatrix_mul hV hUd] at hw
    exact eq_neg_iff_add_eq_zero.mpr hw
  rw [grassmann_antisym_deriv hU hV]
  simp only [fderiv_rectangularMatrix_mul hUd hV]
  exact (grassmann_traceMatrix_id (U x) (V x) _ _ _ _ hVU.eq_of_nhds (hz u) (hz v)).symm

end Projector

section Holomorphic

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [DecidableEq κ]

/-- The shared holomorphic projection as a continuous operator on covectors. -/
def holomorphicCovectorPartRealCLM (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] [SMulCommClass ℝ ℂ A] :
    (E →L[ℝ] A) →L[ℝ] (E →L[ℝ] A) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.compL ℝ E A A (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).comp
      ((ContinuousLinearMap.compL ℝ E E A).flip (Slots.J E)))

private theorem holomorphicCovectorPartRealCLM_eq_plusPart
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] [SMulCommClass ℝ ℂ A]
    (B : E →L[ℝ] A) :
    holomorphicCovectorPartRealCLM A B = DerivativeTypes.plusPart B := by
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- The Chern connection coefficient packaged as a continuous real one-form. -/
def chernConnectionOneForm (H Hi : E → Matrix κ κ ℂ) (x : E) : E →L[ℝ] Matrix κ κ ℂ :=
  (matrixMulRealCLM (ι := κ) (κ := κ) (τ := κ) (Hi x)).comp (holomorphicCovectorPartRealCLM _ (fderiv ℝ H x))

@[simp]
theorem chernConnectionOneForm_apply (H Hi : E → Matrix κ κ ℂ) (x u : E) :
    chernConnectionOneForm H Hi x u = chernConnectionCoeff H Hi x u := by
  change Hi x * (holomorphicCovectorPartRealCLM _ (fderiv ℝ H x)) u = _
  rw [holomorphicCovectorPartRealCLM_eq_plusPart]
  rfl

omit [DecidableEq κ] in
theorem contDiffAt_chernConnectionOneForm
    {H Hi : E → Matrix κ κ ℂ} {x : E}
    (hH : ContDiffAt ℝ ∞ H x) (hHi : ContDiffAt ℝ ∞ Hi x) :
    ContDiffAt ℝ ∞ (chernConnectionOneForm H Hi) x := by
  let L := matrixMulRealCLM (ι := κ) (κ := κ) (τ := κ)
  exact (L.contDiff.contDiffAt.comp x hHi).clm_comp
    ((holomorphicCovectorPartRealCLM _).contDiff.contDiffAt.comp x (hH.fderiv_right (by simp)))

/-- Matrix trace as a continuous real linear map. -/
def matrixTraceRealCLM : Matrix κ κ ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap κ ℝ ℂ).toContinuousLinearMap

private def connectionDifference (U : E → Matrix ι κ ℂ) (V : E → Matrix κ ι ℂ)
    (H Hi : E → Matrix κ κ ℂ) (x : E) : E →L[ℝ] Matrix κ κ ℂ :=
  chernConnectionOneForm H Hi x - grassmannConnectionCoeff U V x

private theorem connectionDifference_apply (U : E → Matrix ι κ ℂ) (V : E → Matrix κ ι ℂ)
    (H Hi : E → Matrix κ κ ℂ) (x u : E) :
    connectionDifference U V H Hi x u =
      chernConnectionCoeff H Hi x u - V x * fderiv ℝ U x u := by
  change chernConnectionOneForm H Hi x u - grassmannConnectionCoeff U V x u = _
  rw [chernConnectionOneForm_apply, grassmannConnectionCoeff_apply]

omit [DecidableEq κ] in
private theorem contDiffAt_connectionDifference
    {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ} {H Hi : E → Matrix κ κ ℂ} {x : E}
    (hU : ContDiffAt ℝ ∞ U x) (hV : ContDiffAt ℝ ∞ V x)
    (hH : ContDiffAt ℝ ∞ H x) (hHi : ContDiffAt ℝ ∞ Hi x) :
    ContDiffAt ℝ ∞ (connectionDifference U V H Hi) x :=
  (contDiffAt_chernConnectionOneForm hH hHi).sub (contDiffAt_grassmannConnectionCoeff hU hV)

/-- In a frame, the one-form comparing the Chern and Grassmann traces. -/
def connectionTraceDifference (U : E → Matrix ι κ ℂ) (V : E → Matrix κ ι ℂ)
    (H Hi : E → Matrix κ κ ℂ) (x : E) : E →L[ℝ] ℂ :=
  matrixTraceRealCLM.comp (chernConnectionOneForm H Hi x - grassmannConnectionCoeff U V x)

@[simp]
theorem connectionTraceDifference_apply (U : E → Matrix ι κ ℂ) (V : E → Matrix κ ι ℂ)
    (H Hi : E → Matrix κ κ ℂ) (x u : E) :
    connectionTraceDifference U V H Hi x u =
      Matrix.trace (chernConnectionCoeff H Hi x u - V x * fderiv ℝ U x u) := by
  change Matrix.trace (connectionDifference U V H Hi x u) = _
  rw [connectionDifference_apply]

omit [DecidableEq κ] in
theorem contDiffAt_connectionTraceDifference
    {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ} {H Hi : E → Matrix κ κ ℂ} {x : E}
    (hU : ContDiffAt ℝ ∞ U x) (hV : ContDiffAt ℝ ∞ V x)
    (hH : ContDiffAt ℝ ∞ H x) (hHi : ContDiffAt ℝ ∞ Hi x) :
    ContDiffAt ℝ ∞ (connectionTraceDifference U V H Hi) x :=
  contDiffAt_const.clm_comp (contDiffAt_connectionDifference hU hV hH hHi)

/-- Extend the image-valued correction by zero to the ambient trivial bundle. -/
def ambientConnectionCorrection (U : E → Matrix ι κ ℂ) (V : E → Matrix κ ι ℂ)
    (H Hi : E → Matrix κ κ ℂ) (x : E) : E →L[ℝ] Matrix ι ι ℂ :=
  ((matrixMulRealCLM (ι := ι) (κ := κ) (τ := ι)).flip (V x)).comp
    ((matrixMulRealCLM (ι := ι) (κ := κ) (τ := κ) (U x)).comp
      (chernConnectionOneForm H Hi x - grassmannConnectionCoeff U V x))

/-- Its evaluation is the split-frame endomorphism extended by zero. -/
theorem ambientConnectionCorrection_apply (U : E → Matrix ι κ ℂ) (V : E → Matrix κ ι ℂ)
    (H Hi : E → Matrix κ κ ℂ) (x u : E) :
    ambientConnectionCorrection U V H Hi x u =
      U x * (chernConnectionCoeff H Hi x u - V x * fderiv ℝ U x u) * V x := by
  change U x * connectionDifference U V H Hi x u * V x = _
  rw [connectionDifference_apply]

omit [DecidableEq κ] in
/-- Smoothness of the full correction, not just its trace. -/
theorem contDiffAt_ambientConnectionCorrection
    {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ} {H Hi : E → Matrix κ κ ℂ} {x : E}
    (hU : ContDiffAt ℝ ∞ U x) (hV : ContDiffAt ℝ ∞ V x)
    (hH : ContDiffAt ℝ ∞ H x) (hHi : ContDiffAt ℝ ∞ Hi x) :
    ContDiffAt ℝ ∞ (ambientConnectionCorrection U V H Hi) x := by
  let L := matrixMulRealCLM (ι := ι) (κ := κ) (τ := κ)
  let R := (matrixMulRealCLM (ι := ι) (κ := κ) (τ := ι)).flip
  exact (R.contDiff.contDiffAt.comp x hV).clm_comp
    ((L.contDiff.contDiffAt.comp x hU).clm_comp (contDiffAt_connectionDifference hU hV hH hHi))

omit [DecidableEq κ] in
theorem partialFDeriv_matrix_conjTranspose_of_complexDifferentiable
    {G : E → Matrix κ κ ℂ} {x u : E} (hG : DifferentiableAt ℂ G x) :
    partialFDeriv (fun y => (G y)ᴴ) x u = 0 := by
  ext1 i j
  let L : Matrix κ κ ℂ →L[ℂ] ℂ :=
    ({ toFun := fun B => B j i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix κ κ ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  let K : Matrix κ κ ℂ →L[ℝ] ℂ :=
    ({ toFun := fun B => B i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix κ κ ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hs : DifferentiableAt ℝ (fun y => (G y)ᴴ) x :=
    (matrixConjTransposeRealCLM (ι := κ) (κ := κ)).differentiableAt.comp x (hG.restrictScalars ℝ)
  have hd (v : E) :
      (fderiv ℝ (fun y => (G y)ᴴ) x v) i j =
        fderiv ℝ (fun y => starRingEnd ℂ (G y j i)) x v :=
    (DFunLike.congr_fun (K.hasFDerivAt.comp x hs.hasFDerivAt).fderiv v).symm
  have hj : DifferentiableAt ℂ (fun y => G y j i) x := L.differentiableAt.comp x hG
  have hh := partialFDeriv_conj_of_complexDifferentiable hj u
  rw [partialFDeriv_formula] at hh
  rw [partialFDeriv_formula]
  change (1 / 2 : ℂ) • ((fderiv ℝ (fun y => (G y)ᴴ) x u) i j -
    Complex.I • (fderiv ℝ (fun y => (G y)ᴴ) x (Complex.I • u)) i j) = 0
  rw [hd, hd]
  exact hh

private theorem connectionDifference_frameChange
    {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ}
    {H Hi G Gi : E → Matrix κ κ ℂ} {x u : E}
    (hU : DifferentiableAt ℝ U x) (hH : DifferentiableAt ℝ H x)
    (hG : DifferentiableAt ℂ G x) (hHi : Hi x * H x = 1)
    (hGGi : G x * Gi x = 1) (hVU : V x * U x = 1) :
    connectionDifference (fun y => U y * G y) (fun y => Gi y * V y)
      (fun y => (G y)ᴴ * H y * G y) (fun y => Gi y * Hi y * (Gi y)ᴴ) x u =
    Gi x * connectionDifference U V H Hi x u * G x := by
  have hGs : DifferentiableAt ℝ (fun y => (G y)ᴴ) x :=
    (matrixConjTransposeRealCLM (ι := κ) (κ := κ)).differentiableAt.comp x (hG.restrictScalars ℝ)
  have hback : (Gi x)ᴴ * (G x)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hGGi, Matrix.conjTranspose_one]
  have hgauge := chernConnectionCoeff_gauge (Gstar := fun y => (G y)ᴴ)
    (GstarInv := fun y => (Gi y)ᴴ) (Gi := Gi) (u := u) hH hG hGs
    (partialFDeriv_matrix_conjTranspose_of_complexDifferentiable (u := u) hG) hHi hback
  simp only [connectionDifference_apply, hgauge,
    fderiv_rectangularMatrix_mul hU (hG.restrictScalars ℝ)]
  have hB :
      (Gi x * V x) * (fderiv ℝ U x u * G x + U x * fderiv ℝ G x u) =
        Gi x * (V x * fderiv ℝ U x u) * G x + Gi x * fderiv ℝ G x u := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc (Gi x * V x), Matrix.mul_assoc (Gi x) (V x),
      Matrix.mul_assoc (Gi x) (V x), ← Matrix.mul_assoc (V x) (U x), hVU, Matrix.one_mul]
  rw [hB]
  let A := chernConnectionCoeff H Hi x u
  let B := V x * fderiv ℝ U x u
  let Z := Gi x * fderiv ℝ G x u
  change (Gi x * A * G x + Z) - (Gi x * B * G x + Z) = Gi x * (A-B) * G x
  rw [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]


private theorem connectionDifference_congr
    {U U' : E → Matrix ι κ ℂ} {V V' : E → Matrix κ ι ℂ}
    {H H' Hi Hi' : E → Matrix κ κ ℂ} {x u : E}
    (hU : U =ᶠ[𝓝 x] U') (hV : V =ᶠ[𝓝 x] V')
    (hH : H =ᶠ[𝓝 x] H') (hHi : Hi =ᶠ[𝓝 x] Hi') :
    connectionDifference U V H Hi x u = connectionDifference U' V' H' Hi' x u := by
  simp only [connectionDifference_apply, chernConnectionCoeff, partialFDeriv_formula]
  rw [hHi.eq_of_nhds, hV.eq_of_nhds, hU.fderiv_eq (𝕜 := ℝ)]
  erw [hH.fderiv_eq (𝕜 := ℝ)]
  rfl


private theorem connectionDifference_comp {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    {f : D → E} {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ}
    {H Hi : E → Matrix κ κ ℂ} {x u : D}
    (hf : DifferentiableAt ℂ f x) (hU : DifferentiableAt ℝ U (f x)) (hH : DifferentiableAt ℝ H (f x)) :
    connectionDifference (U ∘ f) (V ∘ f) (H ∘ f) (Hi ∘ f) x u =
      connectionDifference U V H Hi (f x) (fderiv ℝ f x u) := by
  have hI : fderiv ℝ f x (Complex.I • u) = Complex.I • fderiv ℝ f x u := by
    rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
    exact (fderiv ℂ f x).map_smul Complex.I u
  simp only [connectionDifference_apply, chernConnectionCoeff, partialFDeriv_formula, Function.comp_apply,
    fderiv_comp x hH (hf.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply, hI]
  erw [fderiv_comp x hU (hf.restrictScalars ℝ)]
  rfl


/-- The actual ambient correction is frame invariant before taking any trace. -/
theorem ambientConnectionCorrection_frameChange
    {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ}
    {H Hi G Gi : E → Matrix κ κ ℂ} {x u : E}
    (hU : DifferentiableAt ℝ U x) (hH : DifferentiableAt ℝ H x)
    (hG : DifferentiableAt ℂ G x) (hHi : Hi x * H x = 1)
    (hGGi : G x * Gi x = 1) (hVU : V x * U x = 1) :
    ambientConnectionCorrection (fun y => U y * G y) (fun y => Gi y * V y)
      (fun y => (G y)ᴴ * H y * G y) (fun y => Gi y * Hi y * (Gi y)ᴴ) x u =
    ambientConnectionCorrection U V H Hi x u := by
  change (U x * G x) * connectionDifference (fun y => U y * G y) (fun y => Gi y * V y)
    (fun y => (G y)ᴴ * H y * G y) (fun y => Gi y * Hi y * (Gi y)ᴴ) x u * (Gi x * V x) =
    U x * connectionDifference U V H Hi x u * V x
  rw [connectionDifference_frameChange hU hH hG hHi hGGi hVU]
  let D := connectionDifference U V H Hi x u
  calc
    _ = U x * (G x * Gi x) * D * (G x * Gi x) * V x := by simp only [D, Matrix.mul_assoc]
    _ = _ := by rw [hGGi, Matrix.mul_one, Matrix.mul_one]

/-- The ambient correction depends only on the germs of the input matrices. -/
theorem ambientConnectionCorrection_congr
    {U U' : E → Matrix ι κ ℂ} {V V' : E → Matrix κ ι ℂ}
    {H H' Hi Hi' : E → Matrix κ κ ℂ} {x u : E}
    (hU : U =ᶠ[𝓝 x] U') (hV : V =ᶠ[𝓝 x] V')
    (hH : H =ᶠ[𝓝 x] H') (hHi : Hi =ᶠ[𝓝 x] Hi') :
    ambientConnectionCorrection U V H Hi x u = ambientConnectionCorrection U' V' H' Hi' x u := by
  change U x * connectionDifference U V H Hi x u * V x =
    U' x * connectionDifference U' V' H' Hi' x u * V' x
  rw [connectionDifference_congr hU hV hH hHi, hU.eq_of_nhds, hV.eq_of_nhds]

/-- The ambient correction pulls back under actual holomorphic coordinate
changes by the ordinary derivative. -/
theorem ambientConnectionCorrection_comp {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    {f : D → E} {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ}
    {H Hi : E → Matrix κ κ ℂ} {x u : D}
    (hf : DifferentiableAt ℂ f x) (hU : DifferentiableAt ℝ U (f x)) (hH : DifferentiableAt ℝ H (f x)) :
    ambientConnectionCorrection (U ∘ f) (V ∘ f) (H ∘ f) (Hi ∘ f) x u =
      ambientConnectionCorrection U V H Hi (f x) (fderiv ℝ f x u) := by
  change U (f x) * connectionDifference (U ∘ f) (V ∘ f) (H ∘ f) (Hi ∘ f) x u * V (f x) =
    U (f x) * connectionDifference U V H Hi (f x) (fderiv ℝ f x u) * V (f x)
  rw [connectionDifference_comp hf hU hH]

/-- The degree-two Chern--Weil transgression in local coordinates for a
split frame. Taking the trace cancels the square of each connection
one-form, while the Grassmann curvature has the projector expression. -/
theorem traceDifference_antisym_deriv
    {U : E → Matrix ι κ ℂ} {V : E → Matrix κ ι ℂ} {H Hi : E → Matrix κ κ ℂ} {x u v : E}
    (hU : ContDiffAt ℝ ∞ U x) (hV : ContDiffAt ℝ ∞ V x)
    (hH : ContDiffAt ℝ ∞ H x) (hHi : ContDiffAt ℝ ∞ Hi x)
    (hVU : (fun y => V y * U y) =ᶠ[𝓝 x] (fun _ => 1)) :
    fderiv ℝ (fun y => connectionTraceDifference U V H Hi y v) x u -
        fderiv ℝ (fun y => connectionTraceDifference U V H Hi y u) x v =
      Matrix.trace (chernLocalCurvature H Hi x u v) -
        Matrix.trace ((U x * V x) * (fderiv ℝ (fun y => U y * V y) x u *
          fderiv ℝ (fun y => U y * V y) x v - fderiv ℝ (fun y => U y * V y) x v *
          fderiv ℝ (fun y => U y * V y) x u)) := by
  let A (v : E) (y : E) := chernConnectionCoeff H Hi y v
  let B (v : E) (y : E) := V y * fderiv ℝ U y v
  have hA (w : E) : DifferentiableAt ℝ (A w) x :=
    (ContinuousLinearMap.apply ℝ (Matrix κ κ ℂ) w).differentiableAt.comp x
      ((contDiffAt_chernConnectionOneForm hH hHi).differentiableAt (by simp))
  have hB (w : E) : DifferentiableAt ℝ (B w) x :=
    (ContinuousLinearMap.apply ℝ (Matrix κ κ ℂ) w).differentiableAt.comp x
      ((contDiffAt_grassmannConnectionCoeff hU hV).differentiableAt (by simp))
  have hd (w t : E) :
      fderiv ℝ (fun y => connectionTraceDifference U V H Hi y w) x t =
        Matrix.trace (fderiv ℝ (A w) x t - fderiv ℝ (B w) x t) := by
    have h := matrixTraceRealCLM.hasFDerivAt.comp x ((hA w).hasFDerivAt.sub (hB w).hasFDerivAt)
    exact DFunLike.congr_fun h.fderiv t
  have hChern : Matrix.trace (chernLocalCurvature H Hi x u v) =
      Matrix.trace (fderiv ℝ (A v) x u - fderiv ℝ (A u) x v) := by
    rw [chernLocalCurvature, Matrix.trace_add, Matrix.trace_sub
      (chernConnectionCoeff H Hi x u * chernConnectionCoeff H Hi x v),
      Matrix.trace_mul_comm (chernConnectionCoeff H Hi x u), sub_self, add_zero]
    rfl
  have hProj := grassmann_trace_deriv_projector (u := u) (v := v) hU (hV.differentiableAt (by simp)) hVU
  rw [hd v u, hd u v, hChern, ← hProj]
  change Matrix.trace (_ - _) - Matrix.trace (_ - _) =
    Matrix.trace (fderiv ℝ (A v) x u - fderiv ℝ (A u) x v) -
      Matrix.trace (fderiv ℝ (B v) x u - fderiv ℝ (B u) x v)
  simp only [Matrix.trace_sub]
  abel

/-- The local type theorem with smoothness supplied by an actual smooth Gram
matrix and its inverse. -/
theorem chernLocalCurvature_type11_of_smooth
    {H Hi : E → Matrix κ κ ℂ} {x u v : E}
    (hH : ContDiffAt ℝ ∞ H x) (hHi : ContDiffAt ℝ ∞ Hi x)
    (hleft : (fun y => Hi y * H y) =ᶠ[𝓝 x] (fun _ => 1)) (hright : H x * Hi x = 1) :
    chernLocalCurvature H Hi x (Complex.I • u) (Complex.I • v) =
      chernLocalCurvature H Hi x u v := by
  have hDF : ContDiffAt ℝ ∞ (fderiv ℝ H) x := hH.fderiv_right (by simp)
  exact chernLocalCurvature_type11 (hH.differentiableAt (by simp)) (hHi.differentiableAt (by simp))
    (hDF.differentiableAt (by simp)) (hH.isSymmSndFDerivAt (by simp)) hleft hright

end Holomorphic

end
end TruthMines.Core.AlgebraicGeometry.Hodge
