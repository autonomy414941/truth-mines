module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The ternary form over the real quadratic algebra and its two trace forms

All coordinates are defined over the ground field K. For K the rational
numbers we obtain the real quadratic field of discriminant eight. The
same definitions also describe each local specialization. The scalar
`η = 2 - √2` is the one in the geometric correspondence.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

open scoped QuadraticAlgebra

variable {K : Type*} [Field K]

/-- The quadratic algebra with distinguished square root of two. -/
abbrev E (K : Type*) [Field K] := QuadraticAlgebra K (2 : K) 0

/-- The generator with square two. -/
def root (K : Type*) [Field K] : E K := ⟨0, 1⟩

/-- The multiplier on the transcendental form. -/
def eta (K : Type*) [Field K] := 2 - root K

@[simp] theorem root_sq (K : Type*) [Field K] : root K ^ 2 = 2 := by
  apply QuadraticAlgebra.ext <;> simp [root, sq]

/-- Coordinates of (1 + u√2)/(2 - √2). -/
def coefficient (u : K) : E K := ⟨1 + u, u + 1 / 2⟩

theorem eta_coefficient [CharZero K] (u : K) :
    eta K * coefficient u = (⟨1, u⟩ : E K) := by
  apply QuadraticAlgebra.ext <;> simp [eta, root, coefficient] <;> ring

/-- Ambient quadratic space over the real multiplication field. -/
def ambient (K : Type*) [Field K] : QuadraticForm (E K) (Fin 5 → E K) :=
  QuadraticMap.weightedSumSquares (E K) ![root K, root K, -1, -1, -1]

/-- The source ternary form. -/
def ternary (u : K) : QuadraticForm (E K) (Fin 3 → E K) :=
  QuadraticMap.weightedSumSquares (E K) ![root K, root K - 1, -coefficient u]

theorem ambient_apply (v : Fin 5 → E K) :
    ambient K v = root K * v 0 ^ 2 + root K * v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 - v 4 ^ 2 := by
  simp [ambient, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]
  ring

theorem ternary_apply (u : K) (v : Fin 3 → E K) :
    ternary u v = root K * v 0 ^ 2 + (root K - 1) * v 1 ^ 2 - coefficient u * v 2 ^ 2 := by
  simp [ternary, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]
  ring

/-- Restriction of scalars using the quadratic trace. -/
def transfer (u : K) : QuadraticForm K (Fin 3 → E K) :=
  QuadraticAlgebra.trace.compQuadraticMap' (ternary u)

/-- Restriction of scalars after multiplying the form by the full
real quadratic multiplier. -/
def twist (u : K) : QuadraticForm K (Fin 3 → E K) :=
  QuadraticAlgebra.trace.compQuadraticMap' (eta K • ternary u)

theorem transfer_value (u : K) (v : Fin 3 → E K) :
    transfer u v = QuadraticAlgebra.trace (ternary u v) := rfl

theorem twist_value (u : K) (v : Fin 3 → E K) :
    twist u v = QuadraticAlgebra.trace (eta K * ternary u v) := rfl

theorem transfer_apply [CharZero K] (u : K) (v : Fin 3 → E K) :
    transfer u v =
      8 * (v 0).re * (v 0).im - 2 * ((v 1).re - 2 * (v 1).im) ^ 2 + 4 * (v 1).im ^ 2 -
        2 * (1 + u) * (v 2).re ^ 2 - 4 * (1 + 2 * u) * (v 2).re * (v 2).im -
        4 * (1 + u) * (v 2).im ^ 2 := by
  rw [transfer_value, ternary_apply, QuadraticAlgebra.trace_def]
  simp [coefficient, root, sq]
  ring

theorem twist_apply [CharZero K] (u : K) (v : Fin 3 → E K) :
    twist u v = -4 * ((v 0).re - 2 * (v 0).im) ^ 2 + 8 * (v 0).im ^ 2 -
      8 * ((v 1).re - (v 1).im) * ((v 1).re - 2 * (v 1).im) -
      2 * ((v 2).re + 2 * u * (v 2).im) ^ 2 - 4 * (1 - 2 * u ^ 2) * (v 2).im ^ 2 := by
  rw [twist_value, ternary_apply, QuadraticAlgebra.trace_def]
  simp [coefficient, eta, root, sq]
  ring

end RM

end TruthMines.OddRamifiedKugaSatake
