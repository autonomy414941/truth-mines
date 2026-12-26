module

public import TruthMines.Results.AlternatingRank.Substitution
public import Mathlib.Tactic.FinCases

/-!
Two independent copies of the regular representation of the square-zero
algebra on two generators. The alternating product has a unit minor of
size six, which is the source of the factor 3/8.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace TruthMines.AlternatingRank

abbrev Q := Bool × Bool

variable (K : Type*) [Field K]

def shift : Matrix Bool Bool K := of fun i j => if i = true ∧ j = false then 1 else 0

def first : Matrix Q Q K := shift K ⊗ₖ (1 : Matrix Bool Bool K)

def second : Matrix Q Q K := (1 : Matrix Bool Bool K) ⊗ₖ shift K

def pairMatrix : Matrix (Q × Q) (Q × Q) K :=
  first K ⊗ₖ second K + second K ⊗ₖ first K

theorem shift_sq : shift K * shift K = 0 := by
  ext i j
  simp [mul_apply, shift]

theorem shift_rank : 1 ≤ (shift K).rank := by
  let r : Unit → Bool := fun _ => true
  let c : Unit → Bool := fun _ => false
  have he : (shift K).submatrix r c = 1 := by ext i j; simp [r, c, shift, one_apply]
  simpa [he] using (shift K).rank_submatrix_le r c

theorem first_sq : first K * first K = 0 := by
  rw [first, ← mul_kronecker_mul, shift_sq, zero_kronecker]

theorem second_sq : second K * second K = 0 := by
  rw [second, ← mul_kronecker_mul, shift_sq, kronecker_zero]

theorem cross : first K * second K = second K * first K := by
  rw [first, second, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

private def e : Q := (false,false)
private def x : Q := (true,false)
private def y : Q := (false,true)
private def z : Q := (true,true)

private def inputs : Fin 6 → Q × Q := ![(e,e), (e,y), (e,x), (y,e), (x,e), (y,x)]
private def outputs : Fin 6 → Q × Q := ![(x,y), (y,z), (x,z), (z,y), (z,x), (z,z)]

theorem pair_rank : 6 ≤ (pairMatrix K).rank := by
  have hw : (pairMatrix K).submatrix outputs inputs = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inputs, outputs, e, x, y, z, pairMatrix, first, second, shift, one_apply]
  simpa only [hw, rank_one, Fintype.card_fin] using
    (pairMatrix K).rank_submatrix_le outputs inputs

variable {K}

def mix (a b : K) := a • first K + b • second K

theorem mix_mul (a b c d : K) :
    mix a b * mix c d = (a*d + b*c) • (first K * second K) := by
  simp only [mix, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    first_sq, second_sq, smul_zero, zero_add, add_zero, smul_smul, add_smul]
  rw [cross, add_comm, mul_comm d a, mul_comm c b]

theorem mix_comm (a b c d : K) : mix a b * mix c d = mix c d * mix a b := by
  rw [mix_mul, mix_mul, mul_comm c, mul_comm d, add_comm (b*c)]

theorem mix_sq [CharP K 2] (a b : K) : mix a b * mix a b = 0 := by
  rw [mix_mul, mul_comm b, CharTwo.add_self_eq_zero, zero_smul]

end TruthMines.AlternatingRank
