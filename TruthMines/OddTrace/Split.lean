module

public import TruthMines.OddTrace.Clifford
public import Mathlib.Algebra.Algebra.Prod

/-!
# Splitting the quaternion over a norm field

The explicit representation sends i to the matrix of multiplication
by √5 on the quadratic algebra. The image of j is conjugation followed
by multiplication by x + y√5, with x² − 5y² = b.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

namespace Spin

variable {K : Type*} [Field K] [CharZero K]

abbrev Two (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Four (K : Type*) := Two (Two K)

def represent (x y : K) {b : K} (q : D b) : Two K :=
  !![q.re + (x*q.imJ + 5*y*q.imK), 5 * (q.imI - (y*q.imJ + x*q.imK));
    q.imI + (y*q.imJ + x*q.imK), q.re - (x*q.imJ + 5*y*q.imK)]

def recover (x y b : K) (m : Two K) : D b :=
  let u := (m 0 0 - m 1 1) / 2
  let v := (m 1 0 - m 0 1 / 5) / 2
  ⟨(m 0 0 + m 1 1) / 2, (m 1 0 + m 0 1 / 5) / 2,
    (x*u - 5*y*v)/b, (x*v - y*u)/b⟩

def splitQuaternion (x y b : K) (h : x^2 - 5*y^2 = b) (hb : b ≠ 0) :
    D b ≃ₐ[K] Two K where
  toFun := represent x y
  invFun := recover x y b
  left_inv q := by
    subst b
    apply QuaternionAlgebra.ext <;> simp [recover, represent] <;>
      try apply (div_eq_iff hb).mpr
    all_goals ring
  right_inv m := by
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [represent, recover] <;> field_simp <;> ring
  map_mul' q r := by
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [represent, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_add' q r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [represent] <;> ring
  commutes' a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [represent, QuaternionAlgebra.algebraMap_eq, Matrix.algebraMap_eq_diagonal]

def matrixCentre {x y b c t : K} (h : x^2 - 5*y^2 = b) (hb : b ≠ 0)
    (e : 5*b*t^2 = c) (ht : t ≠ 0) :
    CliffordAlgebra.even (six b c) ≃ₐ[K] Four K × Four K :=
  let f : Block b ≃ₐ[K] Four K := (splitQuaternion x y b h hb).mapMatrix
  (splitCentre e hb ht).trans (AlgEquiv.prodCongr f f)

end Spin

end

end TruthMines.OddTrace
