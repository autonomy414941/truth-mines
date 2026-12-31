/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Endpoint

/-!
# Coordinate energy of the physical history Hamiltonian

The coordinate inner product is the native Euclidean inner product. A guarded
propagation row is the difference of two slices with the second transported by
the adjoint of the corresponding data gate.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ} {ι : Type*} [Fintype ι]

theorem overlap_eq_inner (ψ φ : ι → ℂ) :
    overlap ψ φ = ⟪WithLp.toLp 2 ψ, WithLp.toLp 2 φ⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, overlap, dotProduct_comm]

theorem vectorNormSq_eq_norm (ψ : ι → ℂ) :
    vectorNormSq ψ = ‖WithLp.toLp 2 ψ‖ ^ 2 :=
  (EuclideanSpace.norm_sq_eq _).symm

theorem vectorNormSq_nonneg (ψ : ι → ℂ) : 0 ≤ vectorNormSq ψ :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The two orientations of a displacement have the same squared norm. -/
theorem vectorNormSq_sub_rev (v w : ι → ℂ) :
    vectorNormSq (v - w) = vectorNormSq (w - v) :=
  sum_congr rfl fun _ _ => by
    rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

theorem vectorNormSq_eq_zero (ψ : ι → ℂ) : vectorNormSq ψ = 0 ↔ ψ = 0 := by
  rw [vectorNormSq_eq_norm, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h => (WithLp.toLp_injective 2) (by simpa using h),
    fun h => by simp [h]⟩

theorem overlap_self (ψ : ι → ℂ) : overlap ψ ψ = (vectorNormSq ψ : ℂ) := by
  unfold overlap vectorNormSq dotProduct
  push_cast
  refine sum_congr rfl fun j _ => ?_
  simpa only [Pi.star_apply, Complex.ofReal_pow] using
    TruthMines.Core.LinearAlgebra.complex_star_mul_eq_norm_sq (ψ j)

theorem overlap_sub_right (ψ x y : ι → ℂ) :
    overlap ψ (x - y) = overlap ψ x - overlap ψ y := by
  simp [overlap, dotProduct, mul_sub, sum_sub_distrib]

theorem overlap_smul_right (ψ x : ι → ℂ) (z : ℂ) :
    overlap ψ (z • x) = z * overlap ψ x := by
  simp [overlap, dotProduct, ← mul_sum, smul_eq_mul, mul_left_comm]

theorem overlap_mulVec_left (A : Op ι) (ψ φ : ι → ℂ) :
    overlap (A *ᵥ ψ) φ = overlap ψ (Aᴴ *ᵥ φ) := by
  unfold overlap
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem vectorNormSq_smul_real (r : ℝ) (ψ : ι → ℂ) :
    vectorNormSq (r • ψ) = r ^ 2 * vectorNormSq ψ := by
  simp [vectorNormSq, Pi.smul_apply, mul_pow, Real.norm_eq_abs, ← mul_sum]

theorem energy_sum {σ : Type*} (s : Finset σ) (A : σ → Op ι) (ψ : ι → ℂ) :
    energy (∑ q ∈ s, A q) ψ = ∑ q ∈ s, energy (A q) ψ := by
  simp [energy, overlap, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

theorem energy_real_scale (a : ℝ) (A : Op ι) (ψ : ι → ℂ) :
    energy ((a : ℂ) • A) ψ = a * energy A ψ := by
  rw [energy, Matrix.smul_mulVec, overlap_smul_right, Complex.mul_re]
  simp [energy]

theorem energy_gram (A : Op ι) (ψ : ι → ℂ) :
    energy (Aᴴ * A) ψ = vectorNormSq (A *ᵥ ψ) := by
  unfold energy
  rw [← Matrix.mulVec_mulVec, ← overlap_mulVec_left, overlap_self, Complex.ofReal_re]

theorem vectorNormSq_unitary [DecidableEq ι] {A : Op ι}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ) :
    vectorNormSq (A *ᵥ ψ) = vectorNormSq ψ := by
  have hu : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  rw [← energy_gram, hu, energy, Matrix.one_mulVec, overlap_self, Complex.ofReal_re]

theorem unitary_adjoint [DecidableEq ι] {A : Op ι}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) : Aᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hu : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (Aᴴ)ᴴ * Aᴴ = 1
  rwa [Matrix.conjTranspose_conjTranspose]

private theorem energy_diagonal_indicator [DecidableEq ι] (P : ι → Prop)
    [DecidablePred P] (ψ : ι → ℂ) :
    energy (Matrix.diagonal fun j => if P j then 1 else 0) ψ =
      ∑ j, if P j then ‖ψ j‖ ^ 2 else 0 := by
  simp only [energy, overlap, dotProduct, Complex.re_sum, Matrix.mulVec_diagonal]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : P j
  · simp only [ite_eq_left h, one_mul, Pi.star_apply,
      TruthMines.Core.LinearAlgebra.complex_star_mul_eq_norm_sq, Complex.ofReal_re]
  · simp [h]

/-- The data slice at a physical clock word. -/
def dataSlice (ψ : Basis T n → ℂ) (x : Clock T) : Data n → ℂ :=
  fun y => ψ (x, y)

theorem slice_norm_le (ψ : Basis T n → ℂ) (x : Clock T) :
    vectorNormSq (dataSlice ψ x) ≤ vectorNormSq ψ := by
  unfold vectorNormSq
  rw [Fintype.sum_prod_type]
  exact single_le_sum (fun _ _ => vectorNormSq_nonneg _) (mem_univ x)

/-- Legal data slice in the moving frame of the circuit. -/
def gauge (G : Circuit T n) (ψ : Basis T n → ℂ) (t : Fin (T + 1)) : Data n → ℂ :=
  (circuitPrefix G t)ᴴ *ᵥ dataSlice ψ (unary t)

theorem gauge_norm (G : Circuit T n) (ψ : Basis T n → ℂ) (t : Fin (T + 1)) :
    vectorNormSq (gauge G ψ t) = vectorNormSq (dataSlice ψ (unary t)) :=
  vectorNormSq_unitary (unitary_adjoint (prefix_unitary G t)) _

theorem gauge_zero (G : Circuit T n) (ψ : Basis T n → ℂ) :
    gauge G ψ 0 = dataSlice ψ (unary 0) := by simp [gauge]

private theorem mulVec_clock_tensor (A : Op (Clock T)) (B : Op (Data n))
    (ψ : Basis T n → ℂ) (x : Clock T) (u : Data n) :
    ((A ⊗ₖ B) *ᵥ ψ) (x, u) = ∑ y, A x y * (B *ᵥ dataSlice ψ y) u := by
  simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Matrix.row, Matrix.kronecker_apply,
    dataSlice, mul_sum, mul_assoc]

theorem propagation_slice (G : Circuit T n) (k : Fin T) (ψ : Basis T n → ℂ)
    (x : Clock T) :
    dataSlice (propagationDifference G k *ᵥ ψ) x =
      (by
        classical
        exact if LowerGuard k x
          then dataSlice ψ x - (G k).onRegisterᴴ *ᵥ dataSlice ψ (raise k x) else 0) := by
  classical
  funext y
  simp only [propagationDifference, dataSlice, Matrix.sub_mulVec, Pi.sub_apply, mulVec_clock_tensor]
  by_cases h : LowerGuard k x
  · simp [lowerProjector, pullTransition, h, Matrix.diagonal_apply, ite_mul]
  · simp [lowerProjector, pullTransition, h, Matrix.diagonal_apply]

theorem propagation_cost (G : Circuit T n) (k : Fin T) (ψ : Basis T n → ℂ) :
    energy (propagationTerm G k) ψ =
      (1 / 2) * vectorNormSq (propagationDifference G k *ᵥ ψ) := by
  unfold propagationTerm
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
    energy_real_scale, energy_gram]

theorem clockPenalty_cost (j : Fin (T - 1)) (ψ : Basis T n → ℂ) :
    energy (clockPenalty n j) ψ =
      ∑ x : Clock T, (by classical
        exact if Violation j x then vectorNormSq (dataSlice ψ x) else 0) := by
  classical
  unfold clockPenalty
  rw [energy_diagonal_indicator, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Violation j x <;> simp [h, vectorNormSq, dataSlice]

theorem endpointBitPenalty_cost (i : Fin T) (j : Fin n) (a b : Fin 2) (ψ : Basis T n → ℂ) :
    energy (endpointBitPenalty i j a b) ψ =
      ∑ x : Clock T, ∑ y : Data n, if x i = a ∧ y j = b then ‖ψ (x, y)‖ ^ 2 else 0 := by
  unfold endpointBitPenalty
  rw [energy_diagonal_indicator, Fintype.sum_prod_type]

theorem inputPenalty_cost (hT : 0 < T) (j : Fin n) (ψ : Basis T n → ℂ) :
    energy (inputPenalty hT j) ψ =
      ∑ x : Clock T, ∑ y : Data n, if x ⟨0, hT⟩ = 0 ∧ y j = 1 then ‖ψ (x, y)‖ ^ 2 else 0 :=
  endpointBitPenalty_cost ⟨0, hT⟩ j 0 1 ψ

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
