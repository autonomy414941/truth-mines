import TruthMines.InseparableSlice.Slice
import TruthMines.InseparableSlice.Parameters

/-! Quadratic multiplication on each binary leg. The coefficient of u
in a product of three basis elements of K[u]/(u²−t) gives the local table. -/

open Matrix Finset

namespace TruthMines.InseparableSlice

noncomputable section

variable {n : ℕ} {K : Type} [Field K]

def localTable (t : K) : Table Bool K
  | true, true, true => t
  | true, false, false | false, true, false | false, false, true => 1
  | _, _, _ => 0

def tensor (t : Fin n → K) : Table (Word n) K :=
  fun a b c => ∏ i, localTable (t i) (a i) (b i) (c i)

def changeField {L : Type} [Field L] [Algebra K L] {ι : Type}
    (T : Table ι K) : Table ι L :=
  fun a b c => algebraMap K L (T a b c)

theorem change_tensor {L : Type} [Field L] [Algebra K L] (t : Fin n → K) :
    (changeField (tensor t) : Table (Word n) L) = tensor (fun i => algebraMap K L (t i)) := by
  funext a b c
  unfold changeField tensor
  rw [map_prod]
  refine prod_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> cases c i <;> simp [localTable]

/-- Matrices acting independently in the binary coordinates. -/
def box (A : Fin n → Matrix Bool Bool K) : Matrix (Word n) (Word n) K :=
  Matrix.of fun b c => ∏ i, A i (b i) (c i)

theorem box_mul (A B : Fin n → Matrix Bool Bool K) :
    box A * box B = box (fun i => A i * B i) := by
  ext b c
  simp only [box, of_apply, mul_apply, Fintype.prod_sum, prod_mul_distrib]

theorem box_scalar (t : Fin n → K) :
    box (fun i => t i • (1 : Matrix Bool Bool K)) = (∏ i, t i) • 1 := by
  ext b c
  simp only [box, of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]
  by_cases h : b = c
  · subst c
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [one_apply_ne h, mul_zero, prod_eq_zero (f := fun j => (1 : Matrix Bool Bool K) (b j) (c j)) (mem_univ i) (one_apply_ne hi), mul_zero]

theorem box_one :
    box (fun _ : Fin n => (1 : Matrix Bool Bool K)) = 1 := by
  simpa using box_scalar (fun _ : Fin n => (1 : K))

def swapBit (K : Type) [Field K] : Matrix Bool Bool K :=
  Matrix.of fun a b => if a = b then 0 else 1

def generator (t : K) (a : Bool) : Matrix Bool Bool K :=
  swapBit K * Matrix.of (localTable t a)

theorem generator_square (t : K) (a : Bool) :
    generator t a * generator t a = factor t a • 1 := by
  ext b c
  cases a <;> cases b <;> cases c <;>
    simp [generator, swapBit, localTable, factor, mul_apply, one_apply]

theorem generator_comm (t : K) (a b : Bool) :
    generator t a * generator t b = generator t b * generator t a := by
  ext i j
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp [generator, swapBit, localTable, mul_apply]

end

end TruthMines.InseparableSlice
