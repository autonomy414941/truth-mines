module

public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# A positive-product estimate independent of the discarded dimension

The left matrix factor is the retained register. We omit the common positive
normalizing factor in all its Pauli coefficients. The proof holds for singular
identity coefficients and uses no inverse on their support.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic

open Matrix TruthMines.Core.InformationTheory.Quantum
open scoped Kronecker MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Unnormalized coefficient on the discarded register. -/
def coeff (P : Matrix ι ι ℂ) (Y : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  partialTraceLeft ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)

omit [DecidableEq ι] in
theorem trace_left_cyclic (P : Matrix ι ι ℂ) (Y : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * Y) =
    partialTraceLeft (Y * (P ⊗ₖ (1 : Matrix κ κ ℂ))) := by
  ext a b
  simp [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem coeff_pos {P : Matrix ι ι ℂ} {Y : Matrix (ι × κ) (ι × κ) ℂ}
    (hP : P.PosSemidef) (hY : Y.PosSemidef) : (coeff P Y).PosSemidef := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  let Iκ := (1 : Matrix κ κ ℂ)
  have h : P ⊗ₖ Iκ = (R ⊗ₖ Iκ)ᴴ * (R ⊗ₖ Iκ) := by
    rw [hR, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    simp [Iκ]
  have adj : (R ⊗ₖ Iκ)ᴴ = Rᴴ ⊗ₖ Iκ := by
    rw [Matrix.conjTranspose_kronecker]
    simp [Iκ]
  unfold coeff
  rw [h, Matrix.mul_assoc, adj, trace_left_cyclic, ← adj]
  exact posSemidef_partialTraceLeft (hY.mul_mul_conjTranspose_same (R ⊗ₖ Iκ))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem sub_tensor (X Z : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    (X - Z) ⊗ₖ Y = X ⊗ₖ Y - Z ⊗ₖ Y := by
  ext a b
  simp [sub_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem tensor_sub (X : Matrix ι ι ℂ) (Y Z : Matrix κ κ ℂ) :
    X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
  ext a b
  simp [mul_sub]

/-- Both signs are positive even when the discarded marginal is singular. -/
theorem coeff_order {P : Matrix ι ι ℂ} {Y : Matrix (ι × κ) (ι × κ) ℂ}
    (hP : (1 + P).PosSemidef) (hN : (1 - P).PosSemidef) (hY : Y.PosSemidef) :
    (partialTraceLeft Y + coeff P Y).PosSemidef ∧
    (partialTraceLeft Y - coeff P Y).PosSemidef := by
  have plus := coeff_pos hP hY
  have minus := coeff_pos hN hY
  unfold coeff at *
  rw [Matrix.add_kronecker, Matrix.one_kronecker_one, add_mul, one_mul,
    partialTraceLeft_add] at plus
  rw [sub_tensor, Matrix.one_kronecker_one, sub_mul, one_mul] at minus
  have eq : ∀ A B : Matrix (ι × κ) (ι × κ) ℂ,
      partialTraceLeft (A - B) = partialTraceLeft A - partialTraceLeft B :=
    fun A B => map_sub partialTraceLeftLin A B
  rw [eq] at minus
  exact ⟨plus, minus⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem pos_of_twice_pos (Z : Matrix ι ι ℂ) (h : (Z + Z).PosSemidef) :
    Z.PosSemidef := by
  have hh := h.smul (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
  rw [← two_smul ℝ Z, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hh
  exact hh

/-- For a parent product Y and a compressed Pauli error X in [-A,A],
the retained error tensor its coefficient is dominated by A tensor the
actual marginal of this particular Y. -/
theorem positive_product_order {P X A : Matrix ι ι ℂ}
    {Y : Matrix (ι × κ) (ι × κ) ℂ}
    (hP : (1 + P).PosSemidef) (hN : (1 - P).PosSemidef)
    (hX : (A + X).PosSemidef) (hA : (A - X).PosSemidef)
    (hY : Y.PosSemidef) :
    -(A ⊗ₖ partialTraceLeft Y) ≤ X ⊗ₖ coeff P Y ∧
    X ⊗ₖ coeff P Y ≤ A ⊗ₖ partialTraceLeft Y := by
  obtain ⟨hp, hm⟩ := coeff_order hP hN hY
  constructor
  · rw [Matrix.le_iff, sub_neg_eq_add]
    apply pos_of_twice_pos
    convert (hX.kronecker hp).add (hA.kronecker hm) using 1
    simp only [Matrix.add_kronecker, Matrix.kronecker_add, sub_tensor, tensor_sub]
    abel
  · rw [Matrix.le_iff]
    apply pos_of_twice_pos
    convert (hX.kronecker hm).add (hA.kronecker hp) using 1
    simp only [Matrix.add_kronecker, Matrix.kronecker_add, sub_tensor, tensor_sub]
    abel

end TruthMines.Results.ReverseMagic
