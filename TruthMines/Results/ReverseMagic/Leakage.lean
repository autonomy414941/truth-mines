module
public import TruthMines.Results.ReverseMagic.Encoder
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

@[expose] public section
open Matrix
namespace TruthMines.Results.ReverseMagic
noncomputable section

def complexShift (x z : Pair) : Gate := (signedShift x z).map (Int.castRingHom ℂ)

def pinBlock (U : Gate) (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  U.submatrix (fun a => (a,i)) (fun b => (b,j))

theorem encoder_eq : encoder = (9 : ℂ)⁻¹ • intGate.map (Int.castRingHom ℂ) := by
  ext i j
  simp [encoder, intGate, div_eq_mul_inv, mul_comm]

theorem pin_leakage_eq (x z : Pair) :
    pinBlock (encoderᴴ * complexShift x z * encoder) 1 0 =
    (81 : ℂ)⁻¹ • (leakage x z).map (Int.castRingHom ℂ) := by
  have adj : (intGate.map (Int.castRingHom ℂ))ᴴ = intGateᵀ.map (Int.castRingHom ℂ) := by
    ext i j
    simp
  rw [encoder_eq, Matrix.conjTranspose_smul, adj, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hc : star ((9 : ℂ)⁻¹) * (9 : ℂ)⁻¹ = (81 : ℂ)⁻¹ := by norm_num
  rw [hc]
  unfold complexShift
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  rfl

theorem pin_leakage_unit (x z : Pair) (hne : x ≠ 0 ∨ z ≠ 0) :
    IsUnit (pinBlock (encoderᴴ * complexShift x z * encoder) 1 0) := by
  rw [pin_leakage_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  apply mul_ne_zero (by simp)
  change (Int.castRingHom ℂ |>.mapMatrix (leakage x z)).det ≠ 0
  rw [← RingHom.map_det]
  simpa using leakage_det x z hne


open scoped ComplexOrder

theorem signed_orthogonal (x z : Pair) :
    (signedShift x z)ᵀ * signedShift x z = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have ha : ∀ k : Pair, a = k + x ↔ k = a - x := fun k => by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [transpose_apply, signedShift, of_apply, ha, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_add_cancel]
  by_cases hab : a = b
  · subst b
    split <;> simp
  · simp [hab, Ne.symm hab]

theorem complexShift_unitary (x z : Pair) :
    complexShift x z ∈ Matrix.unitaryGroup Pair ℂ := by
  have adj : (complexShift x z)ᴴ = (signedShift x z)ᵀ.map (Int.castRingHom ℂ) := by
    ext i j
    simp [complexShift]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, adj]
  unfold complexShift
  rw [← Matrix.map_mul, signed_orthogonal]
  ext i j
  simp [Matrix.one_apply]

theorem block_balance (U : Gate) (h : U ∈ Matrix.unitaryGroup Pair ℂ) :
    1 - (pinBlock U 0 0)ᴴ * pinBlock U 0 0 =
      (pinBlock U 1 0)ᴴ * pinBlock U 1 0 := by
  rw [sub_eq_iff_eq_add]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
  ext i j
  have hh := congrFun (congrFun h (i,0)) (j,0)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] at hh
  simp [Matrix.mul_apply, Fin.sum_univ_two, pinBlock, Matrix.one_apply]
  rw [← hh]
  abel

theorem compression_defect_pos (x z : Pair) (hne : x ≠ 0 ∨ z ≠ 0) :
    let A := pinBlock (encoderᴴ * complexShift x z * encoder) 0 0
    (1 - Aᴴ * A).PosDef := by
  have hu : encoderᴴ * complexShift x z * encoder ∈ Matrix.unitaryGroup Pair ℂ := by
    apply mul_mem _ encoder_unitary
    apply mul_mem _ (complexShift_unitary x z)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp encoder_unitary
  dsimp only
  rw [block_balance _ hu]
  simpa using Matrix.PosDef.one.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (pin_leakage_unit x z hne))

end
end TruthMines.Results.ReverseMagic
