module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatGlobalEvolution

/-! # Exact propagation of Bell-Pauli errors through the Shor encoder

The real Bell Pauli convention is (Z^z X^x). The phase on products
must be tracked, whereas the two-wire CNOT symplectic update is exact.
-/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Z exponent in the existing real Bell-Pauli convention. -/
def bellZBit : ABNBellLabel → Fin 2
  | .bI | .bX => 0
  | .bZ | .bXZ => 1

/-- Recover an existing Bell label from its two binary exponents. -/
def bellLabel (x z : Fin 2) : ABNBellLabel :=
  if x = 0 then (if z = 0 then .bI else .bZ)
  else (if z = 0 then .bX else .bXZ)

@[simp] theorem bellLabel_xBit (x z : Fin 2) : (bellLabel x z).xBit = x := by
  fin_cases x <;> fin_cases z <;> decide

@[simp] theorem bellLabel_zBit (x z : Fin 2) : bellZBit (bellLabel x z) = z := by
  fin_cases x <;> fin_cases z <;> decide

@[simp] theorem bellLabel_bits (p : ABNBellLabel) : bellLabel p.xBit (bellZBit p) = p := by
  cases p <;> rfl

def bellProductLabel (p q : ABNBellLabel) : ABNBellLabel :=
  bellLabel (p.xBit + q.xBit) (bellZBit p + bellZBit q)

def bellProductPhase (p q : ABNBellLabel) : ℂ :=
  if p.xBit = 1 ∧ bellZBit q = 1 then -1 else 1

theorem norm_bellProductPhase (p q : ABNBellLabel) : ‖bellProductPhase p q‖ = 1 := by
  unfold bellProductPhase; split_ifs <;> simp

theorem bellPauliMat_mul (p q : ABNBellLabel) :
    p.pauliMat * q.pauliMat = bellProductPhase p q • (bellProductLabel p q).pauliMat := by
  cases p <;> cases q <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ABNBellLabel.pauliMat, ABNBellLabel.xBit, bellZBit, bellLabel,
      bellProductLabel, bellProductPhase, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact pointwise product law for the native tensor-product Pauli operator. -/
theorem bellPauliStringOp_mul {n : ℕ} (P Q : Fin n → ABNBellLabel) :
    bellPauliStringOp P * bellPauliStringOp Q =
      (∏ i, bellProductPhase (P i) (Q i)) •
        bellPauliStringOp (fun i => bellProductLabel (P i) (Q i)) := by
  ext x y
  simp only [Matrix.mul_apply, bellPauliStringOp, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp_rw [← Finset.prod_mul_distrib]
  change (∑ z : Fin n → Fin 2, ∏ i, (P i).pauliMat (x i) (z i) *
    (Q i).pauliMat (z i) (y i)) = _
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Fin 2) =>
    (P i).pauliMat (x i) b * (Q i).pauliMat b (y i))]
  have h (i : Fin n) : (∑ b : Fin 2, (P i).pauliMat (x i) b * (Q i).pauliMat b (y i)) =
      bellProductPhase (P i) (Q i) * (bellProductLabel (P i) (Q i)).pauliMat (x i) (y i) := by
    change ((P i).pauliMat * (Q i).pauliMat) (x i) (y i) = _
    rw [bellPauliMat_mul]
    rfl
  simp_rw [h]

def bellHadamardLabel (p : ABNBellLabel) : ABNBellLabel :=
  bellLabel (bellZBit p) p.xBit

def bellHadamardPhase (p : ABNBellLabel) : ℂ :=
  if p = .bXZ then -1 else 1

theorem norm_bellHadamardPhase (p : ABNBellLabel) : ‖bellHadamardPhase p‖ = 1 := by
  unfold bellHadamardPhase; split_ifs <;> simp

theorem hadamard_mul_bellPauli (p : ABNBellLabel) :
    hadamard1Q * p.pauliMat =
      bellHadamardPhase p • ((bellHadamardLabel p).pauliMat * hadamard1Q) := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hadamard1Q, ABNBellLabel.pauliMat, ABNBellLabel.xBit, bellZBit,
      bellHadamardPhase, bellHadamardLabel, bellLabel, Matrix.mul_apply, Fin.sum_univ_two]

def bellPairMat (p q : ABNBellLabel) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  p.pauliMat ⊗ₖ q.pauliMat

theorem gateHadamardLeft_mul_bellPair (p q : ABNBellLabel) :
    gateHadamardLeft * bellPairMat p q =
      bellHadamardPhase p • (bellPairMat (bellHadamardLabel p) q * gateHadamardLeft) := by
  have hg : gateHadamardLeft = hadamard1Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b; simp [gateHadamardLeft, Matrix.one_apply]
  rw [hg, bellPairMat, bellPairMat, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hadamard_mul_bellPauli]
  ext a b
  simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]

def bellCnotControl (p q : ABNBellLabel) : ABNBellLabel :=
  bellLabel p.xBit (bellZBit p + bellZBit q)

def bellCnotTarget (p q : ABNBellLabel) : ABNBellLabel :=
  bellLabel (p.xBit + q.xBit) (bellZBit q)

theorem bellPairMat_zx (x₁ z₁ x₂ z₂ : Fin 2) :
    bellPairMat (bellLabel 0 z₁) (bellLabel 0 z₂) *
      bellPairMat (bellLabel x₁ 0) (bellLabel x₂ 0) =
    bellPairMat (bellLabel x₁ z₁) (bellLabel x₂ z₂) := by
  unfold bellPairMat
  rw [← Matrix.mul_kronecker_mul]
  simp [bellPauliMat_mul, bellProductPhase, bellProductLabel]

private theorem gateCnot_mul_bellZ (z₁ z₂ : Fin 2) :
    gateCtrl1 pauliXMat * bellPairMat (bellLabel 0 z₁) (bellLabel 0 z₂) =
      bellPairMat (bellLabel 0 (z₁ + z₂)) (bellLabel 0 z₂) * gateCtrl1 pauliXMat := by
  fin_cases z₁ <;> fin_cases z₂ <;>
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ <;> fin_cases a₁ <;> fin_cases a₂ <;>
      fin_cases b₁ <;> fin_cases b₂ <;>
    simp [gateCtrl1, pauliXMat, SinglePauli.mat, bellPairMat,
      ABNBellLabel.pauliMat, bellLabel, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

private theorem gateCnot_mul_bellX (x₁ x₂ : Fin 2) :
    gateCtrl1 pauliXMat * bellPairMat (bellLabel x₁ 0) (bellLabel x₂ 0) =
      bellPairMat (bellLabel x₁ 0) (bellLabel (x₁ + x₂) 0) * gateCtrl1 pauliXMat := by
  fin_cases x₁ <;> fin_cases x₂ <;>
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ <;> fin_cases a₁ <;> fin_cases a₂ <;>
      fin_cases b₁ <;> fin_cases b₂ <;>
    simp [gateCtrl1, pauliXMat, SinglePauli.mat, bellPairMat,
      ABNBellLabel.pauliMat, bellLabel, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem gateCnot_mul_bellPair (p q : ABNBellLabel) :
    gateCtrl1 pauliXMat * bellPairMat p q =
      bellPairMat (bellCnotControl p q) (bellCnotTarget p q) * gateCtrl1 pauliXMat := by
  calc
    _ = gateCtrl1 pauliXMat *
        (bellPairMat (bellLabel 0 (bellZBit p)) (bellLabel 0 (bellZBit q)) *
          bellPairMat (bellLabel p.xBit 0) (bellLabel q.xBit 0)) := by
      rw [bellPairMat_zx, bellLabel_bits, bellLabel_bits]
    _ = _ := by
      rw [← Matrix.mul_assoc, gateCnot_mul_bellZ, Matrix.mul_assoc, gateCnot_mul_bellX,
        ← Matrix.mul_assoc, bellPairMat_zx]
      rfl

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
