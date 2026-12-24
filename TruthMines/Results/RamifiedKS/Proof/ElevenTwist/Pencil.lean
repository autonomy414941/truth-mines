module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Section

/-!
# A pencil of ternary real multiplication planes

The vectors in the first two pairs of columns stay fixed.
The last axis is the sum of two orthogonal axes with coefficient
33 n on the second. Both integral inclusions use this same pencil.
The two basis vectors in each pair correspond to 1 and √5.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

def origin : Rect 8 6 := Entries.read 8 6
  [[-5, 5, 7, 49, 0, -20],
   [0, -10, 28, 42, -10, -10],
   [-4, 12, 0, -88, -8, 34],
   [4, -4, -44, -44, 13, -3],
   [0, 2, 16, 2, 8, -22],
   [1, 1, 9, 41, -7, 9],
   [2, 0, -54, 40, 10, 0],
   [1, 5, -7, -115, 5, 25]]

def variation : Rect 8 6 := Entries.read 8 6
  [[0, 0, 0, 0, -33, 165],
   [0, 0, 0, 0, 66, 0],
   [0, 0, 0, 0, 99, 33],
   [0, 0, 0, 0, 66, 264],
   [0, 0, 0, 0, 165, -99],
   [0, 0, 0, 0, 33, 363],
   [0, 0, 0, 0, 99, -165],
   [0, 0, 0, 0, -33, 165]]

def A : Rect 6 6 := Entries.read 6 6
  [[-48, 192, 0, 0, 0, 0],
   [192, -240, 0, 0, 0, 0],
   [0, 0, -3344, 13376, 0, 0],
   [0, 0, 13376, -16720, 0, 0],
   [0, 0, 0, 0, -198, 110],
   [0, 0, 0, 0, 110, -990]]

def B : Rect 6 6 := Entries.read 6 6
  [[0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, -993168, -1241460],
   [0, 0, 0, 0, -1241460, -4965840]]

def C : Rect 6 6 := Entries.read 6 6
  [[0, 528, 0, 0, 0, 0],
   [528, 0, 0, 0, 0, 0],
   [0, 0, 0, 36784, 0, 0],
   [0, 0, 36784, 0, 0, 0],
   [0, 0, 0, 0, -682, -550],
   [0, 0, 0, 0, -550, -3410]]

def D : Rect 6 6 := Entries.read 6 6
  [[0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, -5214132, -9931680],
   [0, 0, 0, 0, -9931680, -26070660]]

def columns (n : ℕ) := origin + (n : ℤ) • variation

def source (n : ℕ) := A + (n : ℤ)^2 • B

def partner (n : ℕ) := C + (n : ℤ)^2 • D

private theorem gram {q : Sq 8} {a b : Sq 6}
    (ha : originᵀ * q * origin = a) (hb : variationᵀ * q * variation = b)
    (hl : originᵀ * q * variation = 0) (hr : variationᵀ * q * origin = 0) (n : ℕ) :
    (columns n)ᵀ * q * columns n = a + (n : ℤ)^2 • b := by
  rw [columns, transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, ha, hb, hl, hr, smul_zero, add_zero, zero_add, smul_smul, sq]

theorem first (n : ℕ) : (columns n)ᵀ * eight * columns n = source n := by
  apply gram <;> apply Entries.ext <;> rw [product_eval,product_eval] <;> decide +kernel

theorem second (n : ℕ) : (columns n)ᵀ * scaled * columns n = partner n := by
  apply gram <;> apply Entries.ext <;> rw [product_eval,product_eval] <;> decide +kernel

theorem linearity (n : ℕ) : squareRoot * columns n = columns n * root := by
  rw [columns, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  · apply Entries.ext
    rw [product_eval,product_eval]
    decide +kernel
  · congr 1
    apply Entries.ext
    rw [product_eval,product_eval]
    decide +kernel

end Pencil

end Bend

end

end TruthMines.ElevenTwist
