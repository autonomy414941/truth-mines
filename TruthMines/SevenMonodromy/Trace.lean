module

public import TruthMines.SevenMonodromy.Field
public import TruthMines.SevenMonodromy.Eigenspace

/-!
# Rational trace forms of a single ternary space

The basis used by all three integral markings groups consecutive
coordinates into pairs of coefficients of 1 and u. In these same
coordinates the comparison is the identity on the underlying vector
space.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

def vector (x : Six) : Fin 3 → E := ![⟨x 0,x 1⟩, ⟨x 2,x 3⟩, ⟨x 4,x 5⟩]

theorem vector_unit (x : Six) : vector (action unit x) = u • vector x := by
  rw [unit_action]
  funext i
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp [vector, u, smul_eq_mul]

theorem trace_untwisted (x y : Six) :
    pair untwisted x y = -QuadraticAlgebra.trace (ternary u (vector x) (vector y)) := by
  have h₀ : (1 : E).re = 1 := rfl
  have h₁ : (1 : E).im = 0 := rfl
  have h₂ : (2 : E).re = 2 := by rw [← one_add_one_eq_two, QuadraticAlgebra.re_add, h₀, one_add_one_eq_two]
  have h₃ : (2 : E).im = 0 := by rw [← one_add_one_eq_two, QuadraticAlgebra.im_add, h₁, zero_add]
  simp [h₀,h₁,h₂,h₃, pair, dotProduct, mulVec, Fin.sum_univ_succ, scalar_apply, untwisted, Entries.read,
    vector, ternary, u, QuadraticAlgebra.trace_def]
  ring

theorem vector_add (x y : Six) : vector (x+y) = vector x + vector y := by
  funext i
  fin_cases i <;> rfl

theorem linear_right (x y : Fin 3 → E) (a : E) : ternary u x (a • y) = a * ternary u x y := by
  simp [ternary, smul_eq_mul]
  ring

theorem trace_first (x y : Six) :
    pair atSeven x y = -QuadraticAlgebra.trace ((1+u) * ternary u (vector x) (vector y)) := by
  have e : pair atSeven x y = pair untwisted x (y + action unit y) := by
    have e' : scalar ℚ atSeven = scalar ℚ untwisted * (1 + scalar ℚ unit) := by
      simp only [scalar, first_multiplier, map_mul, map_add, map_one]
    rw [pair, e', ← mulVec_mulVec, add_mulVec, one_mulVec]
    rfl
  rw [e, trace_untwisted, vector_add, vector_unit,
    show vector y + u • vector y = (1+u) • vector y by rw [add_smul, one_smul], linear_right]

theorem trace_second (x y : Six) :
    pair otherSeven x y =
      -QuadraticAlgebra.trace (u*(1+u) * ternary u (vector x) (vector y)) := by
  have e : pair otherSeven x y = pair atSeven x (action unit y) := by
    have e' : scalar ℚ otherSeven = scalar ℚ atSeven * scalar ℚ unit := by
      simp only [scalar, second_multiplier, map_mul]
    rw [pair, e', ← mulVec_mulVec]
    rfl
  rw [e, trace_first, vector_unit, linear_right, ← mul_assoc, mul_comm (1+u)]

end Period

end

end TruthMines.SevenMonodromy
