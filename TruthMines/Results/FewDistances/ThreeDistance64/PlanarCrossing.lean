module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! # Alternating determinant signs give an interior chord crossing -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The ordered area form in the coordinate plane. -/
def projectedArea (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

theorem projectedArea_add_right (x y z : ℝ × ℝ) : projectedArea x (y+z) = projectedArea x y + projectedArea x z := by
  change x.1*(y.2+z.2) - x.2*(y.1+z.1) = _
  unfold projectedArea
  ring

theorem projectedArea_sub_right (x y z : ℝ × ℝ) : projectedArea x (y-z) = projectedArea x y - projectedArea x z := by
  change x.1*(y.2-z.2) - x.2*(y.1-z.1) = _
  unfold projectedArea
  ring

theorem projectedArea_rev (x y : ℝ × ℝ) : projectedArea x y = -projectedArea y x := by
  unfold projectedArea
  ring

theorem projectedArea_neg_right (x y : ℝ × ℝ) : projectedArea x (-y) = -projectedArea x y := by
  change x.1*(-y.2) - x.2*(-y.1) = _
  unfold projectedArea
  ring

/-- If the endpoints alternate strictly, both intersection parameters
are in the open unit interval. Here the chords are from 0 to e and
from q to q + f, in that orientation. -/
theorem exists_strict_chord_crossing {e f q : ℝ × ℝ}
    (h₀ : projectedArea e q < 0) (h₁ : 0 < projectedArea e (q+f))
    (h₂ : 0 < projectedArea f (-q)) (h₃ : projectedArea f (e-q) < 0) :
    ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ s • e = q + t • f := by
  rw [projectedArea_add_right] at h₁
  rw [projectedArea_neg_right, ← projectedArea_rev q f] at h₂
  rw [projectedArea_sub_right, projectedArea_rev f e, projectedArea_rev f q] at h₃
  have hD : 0 < projectedArea e f := by linarith
  refine ⟨projectedArea q f / projectedArea e f, (-projectedArea e q) / projectedArea e f,
    div_pos h₂ hD, (div_lt_iff₀ hD).2 (by linarith), div_pos (neg_pos.mpr h₀) hD,
    (div_lt_iff₀ hD).2 (by linarith), ?_⟩
  have hDn := hD.ne'
  unfold projectedArea at hDn ⊢
  apply Prod.ext
  · change (q.1*f.2 - q.2*f.1)/(e.1*f.2 - e.2*f.1)*e.1 =
      q.1 + (-(e.1*q.2 - e.2*q.1))/(e.1*f.2 - e.2*f.1)*f.1
    generalize hden : e.1 * f.2 - e.2 * f.1 = d at hDn ⊢
    field_simp [hDn]
    rw [← hden]
    ring
  · change (q.1*f.2 - q.2*f.1)/(e.1*f.2 - e.2*f.1)*e.2 =
      q.2 + (-(e.1*q.2 - e.2*q.1))/(e.1*f.2 - e.2*f.1)*f.2
    generalize hden : e.1 * f.2 - e.2 * f.1 = d at hDn ⊢
    field_simp [hDn]
    rw [← hden]
    ring

end TruthMines.FewDistances.ThreeDistance64
