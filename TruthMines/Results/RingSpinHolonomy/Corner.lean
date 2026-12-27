module

public import TruthMines.Results.RingSpinHolonomy.Statement.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalization, lapse and shift on the inner corner of the rotation axes. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

namespace PS

namespace Ring

structure Regular (q : Ring) : Prop where
  gap : 0 < q.gap
  P : 0 < q.P
  Q : 0 < q.Q

variable (q : Ring)

lemma D_one : q.D 1 = q.P := by unfold D P; ring
lemma D_neg_one : q.D (-1) = q.Q := by unfold D Q; ring
lemma H₀ : q.H 1 (-1) = q.gap * q.P^2 := by unfold H gap P; ring
lemma H₁ : q.H (-1) 1 = q.gap * q.Q^2 := by unfold H gap Q; ring

variable {q : Ring} (h : Regular q)
include h

lemma Regular.A₀ : q.A 0 0 = q.P / q.gap := by
  have := h.P
  have := h.gap
  simp only [A, sub_zero, add_zero, D_one, H₀]
  field_simp
  ring

lemma Regular.B₀ : q.B 0 0 = q.P^2 / (q.gap * q.Q) := by
  have := h.Q
  have := h.gap
  simp only [B, sub_zero, add_zero, D_neg_one, H₀]
  field_simp
  ring

lemma Regular.f₀ : q.f 0 0 = q.Q^2 / q.P^2 := by
  have := h.gap
  simp only [f, sub_zero, H₀, H₁]
  field_simp

lemma Regular.root_sq : q.root^2 = q.P*q.Q := by
  have e : (1+q.n)^2-q.l^2 = q.P*q.Q := by unfold Ring.P Ring.Q; ring
  rw [root, e, Real.sq_sqrt (mul_pos h.P h.Q).le]

omit h in
lemma m₁ : q.shiftP 0 0 = -4*q.l*q.root*q.z / (q.gap * q.P^2) := by
  simp only [shiftP, sub_zero, H₀]
  ring

lemma Regular.m₂ : q.shiftQ 0 0 =
    -2*q.l*q.root*(1+q.n) / (q.gap*q.P*q.Q) := by
  have hP := h.P
  have hg := h.gap
  have hQ := h.Q
  simp only [shiftQ, sub_zero, H₀]
  field_simp
  unfold Ring.P
  ring

lemma Regular.rates (s : ℝ) : q.rates s =
    (s * (-4*q.l*q.z*q.root / q.P^3), s * (-2*q.l*(1+q.n)*q.root / q.P^3)) := by
  have hP := h.P
  have hg := h.gap
  have hQ := h.Q
  rw [Ring.rates, m₁, h.m₂, h.A₀, h.B₀]
  congr 1 <;> field_simp

lemma Regular.J₀ : q.J = -4*q.l*q.z*((1+q.n)^2+q.l^2) / q.gap := by
  have hg := h.gap
  unfold J
  field_simp
  unfold Ring.gap
  ring

lemma Regular.cross₀ : q.cross = 4*q.l*q.z / q.gap^2 := by
  have hP := h.P
  have hg := h.gap
  have hQ := h.Q
  rw [cross, m₁, h.m₂, h.f₀, h.J₀, H₁]
  field_simp
  rw [h.root_sq]
  unfold Ring.P Ring.Q
  ring

end Ring

end PS

end TruthMines.Results.RingSpinHolonomy
