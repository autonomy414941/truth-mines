module

public import TruthMines.Results.InseparableSlice.Factors
public import TruthMines.Results.InseparableSlice.Anisotropic

/-! A contraction followed by a fixed coordinate permutation is a sum
of commuting multiplication operators with scalar squares. -/

open Matrix Finset TruthMines.Core.Algebra.TensorStrength

@[expose] public section

namespace TruthMines.Results.InseparableSlice

noncomputable section

variable {n : ℕ} {K : Type} [Field K]

def operator (t : Fin n → K) (a : Word n) : Matrix (Word n) (Word n) K :=
  box fun i => generator (t i) (a i)

theorem operator_square (t : Fin n → K) (a : Word n) :
    operator t a * operator t a = weight t a • 1 := by
  unfold operator weight
  rw [box_mul]
  simp_rw [generator_square]
  exact box_scalar _

theorem operator_comm (t : Fin n → K) (a b : Word n) :
    operator t a * operator t b = operator t b * operator t a := by
  unfold operator
  rw [box_mul, box_mul]
  congr 1
  funext i
  exact generator_comm _ _ _

theorem multiply (t : Fin n → K) (x : Word n → K) :
    box (fun _ : Fin n => swapBit K) * contraction (tensor t) x =
      ∑ a, x a • operator t a := by
  unfold contraction
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : Matrix.of (tensor t a) =
      box (fun i => Matrix.of (localTable (t i) (a i))) := rfl
  rw [mul_smul_comm, he, box_mul]
  rfl

theorem square_sum [CharP K 2] (t : Fin n → K) (x : Word n → K)
    (s : Finset (Word n)) :
    (∑ a ∈ s, x a • operator t a) * (∑ a ∈ s, x a • operator t a) =
      (∑ a ∈ s, x a ^ 2 * weight t a) • 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc : (x a • operator t a) * (∑ b ∈ s, x b • operator t b) =
        (∑ b ∈ s, x b • operator t b) * (x a • operator t a) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          operator_comm t a b, smul_comm]
    have hz (M : Matrix (Word n) (Word n) K) : M + M = 0 := by
      ext i j
      exact CharTwo.add_self_eq_zero _
    rw [sum_insert ha, sum_insert ha, add_mul, mul_add, mul_add, hc,
        add_assoc, ← add_assoc _ _ (_ * _), hz, zero_add, ih,
        smul_mul_assoc, mul_smul_comm, operator_square, add_smul, pow_two,
        mul_smul, mul_smul]

/-- The nonzero scalar-square test works with any parameters. -/
theorem injective_of_scalar [CharP K 2] (t : Fin n → K) (x : Word n → K)
    (hc : ∑ a, x a ^ 2 * weight t a ≠ 0) :
    Function.Injective (contraction (tensor t) x).mulVecLin := by
  let A := contraction (tensor t) x
  let S := box (fun _ : Fin n => swapBit K)
  let c := ∑ a, x a ^ 2 * weight t a
  have hh : S * A * (S * A) = c • 1 := by
    unfold S A
    rw [multiply, square_sum]
  have hv (z : Word n → K) : S *ᵥ (A *ᵥ (S *ᵥ (A *ᵥ z))) = c • z := by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc (S * A) S A, hh,
      smul_mulVec, one_mulVec]
  intro y z h
  change A *ᵥ y = A *ᵥ z at h
  have he : c • y = c • z := by rw [← hv, ← hv, h]
  exact (smul_right_injective _ hc) he

theorem contraction_injective (x : Word n → Ground) (hx : x ≠ 0) :
    Function.Injective (contraction (tensor param) x).mulVecLin := by
  exact injective_of_scalar param x (anisotropic x hx)

theorem ground_bound (n : ℕ) :
    2 ^ n ≤ sliceRank (tensor (param (n := n))) := by
  simpa [Word, Fintype.card_fun] using
    full_rank (tensor (param (n := n))) contraction_injective

end

end TruthMines.Results.InseparableSlice
