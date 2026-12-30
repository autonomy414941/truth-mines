import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra used at a maximum and for the normalized null directions.
This file supplies no compactness, transport or PDE theorem. -/

namespace AnalyticGrowth
open Finset

/-- The integrated and differentiated sides of the stress identity,
with a term for the null constraint. -/
theorem contact {pX Q dh dq dx : ℝ} (nz : pX ≠ 0) (null : Q = 0)
    (energy : -(pX * dq) = -(pX * dh) + Q * dx / 2) : dh - dq = 0 := by
  rw [null] at energy
  have h : pX * (dh - dq) = 0 := by linarith
  exact (mul_eq_zero.mp h).resolve_left nz

/-- In a stationary time coframe the mutual pairing has a sign. -/
theorem angle {r s u d : ℝ} (sphere : d = 2 - 2 * u) :
    -r * s + r * s * u = -(r * s) * d / 2 := by rw [sphere]; ring

/-- A nonzero null covector in a plane spanned by two independent
null covectors must be on one of the original lines. -/
theorem twoLines {a b q : ℝ} (nq : q ≠ 0) (null : 2 * a * b * q = 0) :
    a = 0 ∨ b = 0 := by
  have h : 2 * a * b = 0 := (mul_eq_zero.mp null).resolve_right nq
  rw [mul_assoc] at h
  exact mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

/-- Suppression of a second line by changing the null normal. -/
theorem suppress {q d : ℝ} (nq : q ≠ 0) :
    d + (-d / q) * q = 0 := by field_simp; ring

/-- Balance of signed angular distances using only the time and
the scalar component along the output unit direction. -/
theorem balance {ι : Type*} [Fintype ι] (a u : ι → ℝ)
    (time : ∑ i, a i = 1) (component : ∑ i, a i * u i = 1) :
    ∑ i, a i * (2 - 2 * u i) = 0 := by
  calc
    _ = ∑ i, (2 * a i - 2 * (a i * u i)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, time, component]; ring

/-- Sharp lower bound for the total normalized input energy. The
parameter D is the squared chordal separation. -/
theorem cost {P N D A : ℝ} (time : P - N = 1) (lower : D * P ≤ A)
    (upper : A ≤ 4 * N) (sep : D < 4) :
    (4 + D) / (4 - D) ≤ P + N := by
  rw [div_le_iff₀ (by linarith : 0 < 4 - D)]
  have h : D * P - D * N = D := by rw [← mul_sub, time, mul_one]
  linarith

/-- Weights on the two symmetric positive directions and the
opposing negative direction realize the sharp bound. -/
theorem sharp {u : ℝ} (left : -1 < u) :
    let t := 1 / (1 + u)
    let n := (1 - u) / (1 + u)
    let D := 2 - 2 * u
    2 * t - n = 1 ∧ 2 * t * u + n = 1 ∧
        (2 * t + n) * (4 - D) = 4 + D := by
  dsimp
  have h : 1 + u ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- Both derivatives of the spatial penalization have the required
scale, with transverse displacement r³ and angular error r. -/
theorem penalty {r e s b vs vb : ℝ} (hr : 0 < r) :
    2 * e * (2 * (r^2 * s) * vs / r^2 +
      2 * (r^3 * b) * (r * vb) / (r^2)^2) = 4 * e * (s * vs + b * vb) := by
  field_simp
  ring

end AnalyticGrowth
