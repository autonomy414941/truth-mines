-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math, commit 0a7d702ba, Transcendence/Modularity/Galois/Eisen.
-- Extract the two-dimensional trace identities and allow arbitrary determinants.
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
# The two-dimensional trace relation

Use the adjugate in place of the inverse. In particular the product of two
traces of powers reduces to the sum and difference of the exponents with
a determinant factor on the latter.
-/

public section

namespace TruthMines.Core.LinearAlgebra.TraceTwo

open Matrix

variable {A : Type*} [CommRing A]

theorem cayley (X : Matrix (Fin 2) (Fin 2) A) :
    X + X.adjugate = X.trace • (1 : Matrix _ _ A) := by
  rw [adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem skein (X Y : Matrix (Fin 2) (Fin 2) A) :
    X.trace * Y.trace = (X * Y).trace + (X * Y.adjugate).trace := by
  rw [← trace_add, ← mul_add, cayley, mul_smul_comm, mul_one, trace_smul, smul_eq_mul, mul_comm]

theorem pow_skein (X : Matrix (Fin 2) (Fin 2) A) {s t : ℕ} (ht : t ≤ s) :
    (X ^ s).trace * (X ^ t).trace =
      (X ^ (s + t)).trace + X.det ^ t * (X ^ (s - t)).trace := by
  rw [skein, ← pow_add, show X ^ s = X ^ (s - t) * X ^ t by rw [← pow_add, Nat.sub_add_cancel ht],
    mul_assoc, mul_adjugate, mul_smul_comm, mul_one, trace_smul, smul_eq_mul, det_pow]

end TruthMines.Core.LinearAlgebra.TraceTwo
