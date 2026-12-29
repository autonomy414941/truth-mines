import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pointwise and operator comparison steps of the linearized ring argument. -/
namespace RingPerturbations

/-- The null equation removes the trace on the screen. -/
theorem screenTrace {s j x y z : ℝ} (tr : s = 2*j + x+y+z)
    (null : j = s/2) : z = -x-y := by linarith

def energy (x y a b c : ℝ) :=
  x^2+y^2+(-x-y)^2+2*(a^2+b^2+c^2)

/-- The five physical components all contribute with the same sign. -/
theorem screen {x y a b c : ℝ} (d : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < energy x y a b c := by
  unfold energy
  rcases d with h|h|h|h|h <;> positivity

/-- Change of frame and variation of the density vanish on the kernel. -/
theorem derivative {ρ ρ' p p' A A' D D' F : ℝ}
    (null : p = 0) (fix : D = 0) (pair : F = 0) :
    ρ'*(p*A+D^2)+ρ*(p'*A+p*A'+2*D*D')+F = ρ*p'*A := by
  rw [null, fix, pair]
  ring

/-- Gauge testing by a right inverse of the adjoint. -/
theorem gauge {A C R : ℝ} (c : 0 ≤ C*R)
    (test : A^2 ≤ C*A*R) : A ≤ C*R := by
  by_contra! h
  have : 0 < A*(A-C*R) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- The off-null derivative is allowed to have either sign. -/
theorem near {c C F R : ℝ} (op : F ≤ -c+C*R^2)
    (res : C*R^2 ≤ c/2) : F ≤ -c/2 := by linarith

/-- An approximate null element cannot live in a spectral gap. -/
theorem gap {ε δ x y : ℝ} (d : δ < ε) (a : 0 < x)
    (approx : y ≤ δ*x) (outside : ε*x ≤ y) : False := by
  linarith [mul_lt_mul_of_pos_right d a]

/-- The order of a transverse spectral branch on an interval. -/
theorem crosses {c t s e f : ℝ} (h : f-e ≤ -c*(t-s))
    (d : 0 < c) (left : e = 0) (dist : s < t) : f < 0 := by
  linarith [mul_pos d (sub_pos.mpr dist)]

/-- The lower norm forced by compactness contradicts a pure gauge. -/
theorem pureGauge {C B k x : ℝ} (a : 0 ≤ C) (n : 0 < k)
    (hi : C*B < k) (test : k^2*x ≤ B) (core : 1 ≤ C*k*x) : False := by
  have h := mul_le_mul_of_nonneg_left test a
  have g := mul_le_mul_of_nonneg_left core n.le
  nlinarith

end RingPerturbations
