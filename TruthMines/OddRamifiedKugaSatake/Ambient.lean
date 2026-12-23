module

public import TruthMines.OddRamifiedKugaSatake.RealField
public import TruthMines.OddRamifiedKugaSatake.RealMultiplication
public import TruthMines.OddRamifiedKugaSatake.Parameters
public import TruthMines.OddRamifiedKugaSatake.Ramification
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Simultaneous isometric embedding in the rank-ten ambient space

Two norm-one conics give the coefficient of the ternary form as a sum
of squares in the real quadratic field. The same rational parameters
were used for the local simple poles.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

open scoped QuadraticAlgebra

theorem coefficient_ne_zero (u : ℚ) : coefficient u ≠ 0 := by
  intro h
  have h' := eta_coefficient u
  rw [h, mul_zero] at h'
  exact zero_ne_one (congrArg QuadraticAlgebra.re h')

private theorem product (u : ℚ) (h : ∃ x y : E ℚ, x ^ 2 + y ^ 2 = ⟨1, u⟩) :
    ∃ x y : E ℚ, x ^ 2 + y ^ 2 = coefficient u := by
  obtain ⟨x, y, h⟩ := h
  let a : E ℚ := ⟨1 / 2, 1 / 2⟩
  let b : E ℚ := ⟨1 / 2, 0⟩
  refine ⟨a * x - b * y, a * y + b * x, ?_⟩
  rw [show (a * x - b * y) ^ 2 + (a * y + b * x) ^ 2 =
    (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) by ring, h]
  apply QuadraticAlgebra.ext <;> simp only [a, b, sq, coefficient,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add] <;> ring

theorem by_conics {a b r s : ℚ} (ha : a ^ 2 + 2 * b ^ 2 = 1) (hr : r ^ 2 + s ^ 2 = 1) :
    (∃ x y : E ℚ, x ^ 2 + y ^ 2 = coefficient (2 * a * b * r)) ∧
    0 < Spin.disc (2 * a * b * r) := by
  constructor
  · apply product
    refine ⟨⟨a * r, b⟩, ⟨a * s, 0⟩, ?_⟩
    apply QuadraticAlgebra.ext <;> simp [sq]
    · linear_combination ha + a ^ 2 * hr
    · ring
  · have hd : Spin.disc (2 * a * b * r) =
        (a ^ 2 - 2 * b ^ 2) ^ 2 + 8 * a ^ 2 * b ^ 2 * s ^ 2 := by
      unfold Spin.disc
      linear_combination -(a ^ 2 + 2 * b ^ 2 + 1) * ha - 8 * a ^ 2 * b ^ 2 * hr
    have hne : Spin.disc (2 * a * b * r) ≠ 0 := by
      intro h
      apply two_not_square (2 * (2 * a * b * r))
      unfold Spin.disc at h
      linear_combination -2 * h
    exact lt_of_le_of_ne (by rw [hd]; positivity) hne.symm

theorem by_parameters (x z : ℚ) :
    (∃ a b : E ℚ, a ^ 2 + b ^ 2 = coefficient (Poles.parameter x z)) ∧
    0 < Spin.disc (Poles.parameter x z) := by
  apply by_conics (s := (1 - x ^ 2) / (1 + x ^ 2))
  · have h : 1 + 2 * z ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · have h : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- The first coordinate is a basis vector, the second is the sum of
two basis vectors, and the third is supported on the last two entries. -/
@[simps apply]
def embed {u : ℚ} {a b : E ℚ} (h : a ^ 2 + b ^ 2 = coefficient u) :
    ternary u →qᵢ ambient ℚ where
  toFun v := ![v 0, v 1, v 1, a * v 2, b * v 2]
  map_add' v w := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [mul_left_comm]
  map_app' v := by
    rw [ambient_apply, ternary_apply, ← h]
    simp
    ring

theorem embed_injective {u : ℚ} {a b : E ℚ} (h : a ^ 2 + b ^ 2 = coefficient u) :
    Function.Injective (embed h) := by
  intro v w e
  funext i
  fin_cases i
  · simpa using congrFun e 0
  · simpa using congrFun e 1
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        exact coefficient_ne_zero u (by rw [← h, ha, hb]; simp)
      exact mul_left_cancel₀ hb (by simpa using congrFun e 4)
    · exact mul_left_cancel₀ ha (by simpa using congrFun e 3)

end RM

end TruthMines.OddRamifiedKugaSatake
