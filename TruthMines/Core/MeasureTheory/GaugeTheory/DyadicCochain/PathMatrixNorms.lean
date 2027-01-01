/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContractionBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixed operator and Hilbert--Schmidt estimates for unitary path jets

The existing ordinary trace/Frobenius Cauchy--Schwarz inequality and
the matrix L2 operator norm are used together. The two different norms
are kept explicit, so neither a dimension factor nor a spurious
operator-norm bound on a normalized tangent vector is introduced.
-/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open TruthMines.Core.LinearAlgebra

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev Mat (J : Type*) := Matrix J J ℂ

/-- The Hilbert--Schmidt length, distinguished from the matrix operator norm. -/
def hsLength (A : Mat J) : ℝ := Real.sqrt (hsNormSq A)

omit [DecidableEq J] in
theorem hsLength_nonneg (A : Mat J) : 0 ≤ hsLength A := Real.sqrt_nonneg _

omit [DecidableEq J] in
theorem hsLength_sq (A : Mat J) : hsLength A ^ 2 = hsNormSq A :=
  Real.sq_sqrt (hsNormSq_nonneg A)

section Frobenius

open scoped Matrix.Norms.Frobenius

theorem hsLength_eq_frobenius (A : Mat J) : hsLength A = ‖A‖ := by
  simp [hsLength,hsNormSq,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]

theorem hsLength_zero : hsLength (0 : Mat J) = 0 := by rw [hsLength_eq_frobenius,norm_zero]

theorem hsLength_add (A B : Mat J) : hsLength (A+B) ≤ hsLength A+hsLength B := by
  simpa only [hsLength_eq_frobenius] using norm_add_le A B

theorem hsLength_smul (r : ℝ) (A : Mat J) :
    hsLength (r • A) = |r| * hsLength A := by
  simp only [hsLength_eq_frobenius,norm_smul,Real.norm_eq_abs]

theorem hsLength_sum {I : Type*} (s : Finset I) (f : I → Mat J) :
    hsLength (∑ i ∈ s,f i) ≤ ∑ i ∈ s,hsLength (f i) := by
  simpa only [hsLength_eq_frobenius] using norm_sum_le s f

theorem norm_trace_mul_le_hs (A B : Mat J) :
    ‖(A*B).trace‖ ≤ hsLength A*hsLength B := by
  simpa only [hsLength_eq_frobenius] using
    SUNSchurWeingarten.TraceContraction.norm_trace_mul_frobenius A B

theorem hsLength_conjTranspose (A : Mat J) :
    hsLength Aᴴ = hsLength A := by
  simp only [hsLength_eq_frobenius,Matrix.frobenius_norm_conjTranspose]

end Frobenius

section Operator

open scoped Matrix.Norms.L2Operator

/-- Left multiplication controls the Frobenius norm by the L2 operator
norm, by applying the operator to every column. -/
theorem hsLength_left_mul (A B : Mat J) :
    hsLength (A*B) ≤ ‖A‖ * hsLength B := by
  have hs : hsNormSq (A*B) ≤ ‖A‖^2 * hsNormSq B := by
    unfold hsNormSq
    rw [Finset.sum_comm (f := fun i j => ‖(A*B) i j‖^2),
      Finset.sum_comm (f := fun i j => ‖B i j‖^2),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    let x : EuclideanSpace ℂ J := WithLp.toLp 2 (fun i => B i j)
    have h := Matrix.l2_opNorm_mulVec A x
    have hh : ‖(EuclideanSpace.equiv J ℂ).symm (A *ᵥ x)‖^2 ≤ (‖A‖*‖x‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
    rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq] at hh
    simpa [x,Matrix.mul_apply,Matrix.mulVec,dotProduct] using hh
  apply (sq_le_sq₀ (hsLength_nonneg _) (mul_nonneg (norm_nonneg _) (hsLength_nonneg _))).mp
  rwa [hsLength_sq,mul_pow,hsLength_sq]

/-- Right multiplication has precisely the same mixed-norm bound. -/
theorem hsLength_right_mul (A B : Mat J) :
    hsLength (A*B) ≤ hsLength A * ‖B‖ := by
  have h := hsLength_left_mul Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul,hsLength_conjTranspose,
    Matrix.l2_opNorm_conjTranspose,hsLength_conjTranspose,mul_comm] at h
  exact h

theorem norm_trace_mul_three (R X Y : Mat J) :
    ‖(R*X*Y).trace‖ ≤ ‖R‖ * hsLength X * hsLength Y := by
  exact (norm_trace_mul_le_hs (R*X) Y).trans
    (mul_le_mul_of_nonneg_right (hsLength_left_mul R X) (hsLength_nonneg _))

theorem norm_trace_mul_four (R X Y B : Mat J) :
    ‖(R*X*Y*B).trace‖ ≤ ‖R‖ * hsLength X * hsLength Y * ‖B‖ := by
  rw [Matrix.trace_mul_comm (R*X*Y) B,← Matrix.mul_assoc,← Matrix.mul_assoc]
  calc
    _ ≤ ‖B*R‖ * hsLength X * hsLength Y := norm_trace_mul_three _ _ _
    _ ≤ ‖B‖ * ‖R‖ * hsLength X * hsLength Y := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_mul_le B R) (hsLength_nonneg X)) (hsLength_nonneg Y)
    _ = _ := by ring

variable [Nonempty J]

/-- A real-time exponential of a skew-adjoint matrix is genuinely unitary,
so its operator norm is one. -/
theorem norm_exp_skew (X : Mat J) (hX : X ∈ skewAdjoint (Mat J)) :
    ‖NormedSpace.exp X‖ = 1 := by
  let _ : NormedAlgebra ℚ (Mat J) := .restrictScalars ℚ ℂ (Mat J)
  let U : unitary (Mat J) := ⟨NormedSpace.exp X,
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hX⟩
  exact CStarRing.norm_coe_unitary U

/-- The chord of a skew-adjoint exponential is bounded by its generator,
not by a generic exponential growth factor. -/
theorem norm_exp_skew_sub_one (X : Mat J) (hX : X ∈ skewAdjoint (Mat J)) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ := by
  let f : ℝ → Mat J := fun t => NormedSpace.exp (t • X)
  have hf (t : ℝ) : HasDerivAt f (f t * X) t :=
    hasDerivAt_exp_smul_const X t
  have hn (t : ℝ) : ‖f t‖ = 1 := by
    apply norm_exp_skew
    rw [skewAdjoint.mem_iff] at hX ⊢
    simp [hX]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (x := (0:ℝ)) (y := 1)
    (fun z _ => (hf z).hasDerivWithinAt)
    (fun z _ => (norm_mul_le (f z) X).trans (by rw [hn,one_mul]))
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [f] using h

end Operator

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
