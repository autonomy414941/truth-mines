module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# The odd-trace identity for a projector

The derivative of an idempotent is off-diagonal for the corresponding
splitting. This algebraic parity argument isolates the trace vanishing
needed by the closed geometric Chern–Weil representative.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

/-- The off-diagonal identity makes every square commute with the projector. -/
public theorem projector_square_commute {R : Type*} [Ring R] {p s : R}
    (h : p * s + s * p = s) : Commute p (s ^ 2) := by
  show p * s ^ 2 = s ^ 2 * p
  apply add_right_cancel (b := s * p * s)
  calc
    p * s ^ 2 + s * p * s = (p * s + s * p) * s := by noncomm_ring
    _ = s * s := by rw [h]
    _ = s * (s * p + p * s) := by rw [add_comm (s * p), h]
    _ = s ^ 2 * p + s * p * s := by noncomm_ring

private theorem odd_pow_anti {R : Type*} [Ring R] {p s : R}
    (h : p * s + s * p = s) (n : ℕ) :
    p * s ^ (2 * n + 1) + s ^ (2 * n + 1) * p = s ^ (2 * n + 1) := by
  have hc := (projector_square_commute h).pow_right n
  have hpow : s ^ (2 * n + 1) = s * (s ^ 2) ^ n := by rw [pow_succ', pow_mul]
  rw [hpow]
  calc
    p * (s * (s ^ 2) ^ n) + (s * (s ^ 2) ^ n) * p =
        p * s * (s ^ 2) ^ n + s * ((s ^ 2) ^ n * p) := by simp only [mul_assoc]
    _ = (p * s + s * p) * (s ^ 2) ^ n := by rw [← hc.eq]; noncomm_ring
    _ = s * (s ^ 2) ^ n := by rw [h]

/-- The corner of an off-diagonal element vanishes. -/
public theorem projector_offDiagonal_cross {R : Type*} [Ring R] {p x : R}
    (hp : p * p = p) (hx : p * x + x * p = x) : p * x * p = 0 := by
  have h := congrArg (p * ·) hx
  change p * (p * x + x * p) = p * x at h
  rw [mul_add, ← mul_assoc p p x, hp, ← mul_assoc p x p] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- Odd powers of an off-diagonal endomorphism have zero trace with respect to an
idempotent whose multiplication is cyclic under trace. This is the algebraic
vanishing used for the exterior derivative of the Chern–Weil forms. -/
public theorem trace_odd_power_of_projector {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
    {p s : Matrix ι ι R} (hp : p * p = p) (hs : p * s + s * p = s)
    (hcyc : ∀ a : Matrix ι ι R, Matrix.trace (p * a) = Matrix.trace (a * p)) (n : ℕ) :
    Matrix.trace (s ^ (2 * n + 1)) = 0 := by
  let x := s ^ (2 * n + 1)
  have hx : p * x + x * p = x := odd_pow_anti hs n
  have hz : p * x * p = 0 := projector_offDiagonal_cross hp hx
  have ht : Matrix.trace (p * x) = 0 := by
    calc
      Matrix.trace (p * x) = Matrix.trace (p * (p * x)) := by rw [← mul_assoc, hp]
      _ = Matrix.trace (p * x * p) := hcyc (p * x)
      _ = 0 := by rw [hz, Matrix.trace_zero]
  have ht' := congrArg Matrix.trace hx
  change Matrix.trace (p * x + x * p) = Matrix.trace x at ht'
  rw [Matrix.trace_add, ← hcyc x, ht, add_zero] at ht'
  exact ht'.symm

end TruthMines.Core.AlgebraicGeometry.Hodge
