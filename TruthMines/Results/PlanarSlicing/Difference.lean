module

public import TruthMines.Results.PlanarSlicing.Envelope

/-!
# Uniform second differences of the double envelope

The upper estimate uses the midpoint of two independent trial points
in the supremum. The lower estimate uses the same trial point twice.
No differentiability or selection theorem is needed.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

namespace Obstacle

variable (b : Obstacle)

lemma lower_pair (u v : ℂ) :
    b.lower (u+v) + b.lower (u-v) ≤ 2*b.lower u + 2*‖v‖^2 := by
  suffices (b.lower (u+v)+b.lower (u-v)-2*‖v‖^2)/2 ≤ b.lower u by linarith
  apply le_ciInf
  intro y
  have H := add_le_add (b.lower_le (u+v) y) (b.lower_le (u-v) y)
  rw [show u+v-y = (u-y)+v by ring, show u-v-y = (u-y)-v by ring,
    norm_add_sq_real, norm_sub_sq_real (u-y)] at H
  linarith

lemma trial_pair (x d u v : ℂ) :
    (b.lower (u+v) - 2*‖x+d-(u+v)‖^2) + (b.lower (u-v) - 2*‖x-d-(u-v)‖^2) ≤
      2*b.envelope x + 4*‖d‖^2 := by
  rw [show x+d-(u+v) = (x-u)+(d-v) by ring, show x-d-(u-v) = (x-u)-(d-v) by ring,
    norm_add_sq_real, norm_sub_sq_real (x-u)]
  have he : ‖v‖ ≤ ‖d‖+‖d-v‖ := by simpa using norm_sub_le d (d-v)
  nlinarith only [b.lower_pair u v, b.le_envelope x u,
    pow_le_pow_left₀ (norm_nonneg _) he 2, sq_nonneg (‖d‖-‖d-v‖)]

lemma envelope_upper (x d : ℂ) :
    b.envelope (x+d) + b.envelope (x-d) ≤ 2*b.envelope x + 4*‖d‖^2 := by
  rw [← le_sub_iff_add_le]
  apply ciSup_le
  intro a
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply ciSup_le
  intro c
  have H := b.trial_pair x d ((a+c)/2) ((a-c)/2)
  rw [show (a+c)/2+(a-c)/2 = a by ring, show (a+c)/2-(a-c)/2 = c by ring] at H
  linarith only [H]

lemma envelope_lower (x d : ℂ) :
    2*b.envelope x ≤ b.envelope (x+d) + b.envelope (x-d) + 4*‖d‖^2 := by
  suffices b.envelope x ≤ (b.envelope (x+d) + b.envelope (x-d) + 4*‖d‖^2)/2 by linarith
  apply ciSup_le
  intro z
  have H := add_le_add (b.le_envelope (x+d) z) (b.le_envelope (x-d) z)
  rw [show x+d-z = (x-z)+d by ring, show x-d-z = (x-z)-d by ring,
    norm_add_sq_real, norm_sub_sq_real (x-z)] at H
  linarith

theorem envelope_difference (x d : ℂ) :
    |b.envelope (x+d) + b.envelope (x-d) - 2*b.envelope x| ≤ 4*‖d‖^2 :=
  abs_le.mpr ⟨by linarith [b.envelope_lower x d], by linarith [b.envelope_upper x d]⟩

end Obstacle

theorem sandwich (p : Potentials Disk) :
    ∃ (c : ℝ) (b : Obstacle), ∀ x : Disk,
      p.left x + c ≤ b.envelope x ∧ b.envelope x ≤ c - p.right x := by
  obtain ⟨c,b,hl,hr⟩ := obstacle_of_pair p
  exact ⟨c,b,fun x => ⟨(show p.left x+c ≤ b.lower x from le_ciInf (hl x)).trans
    (b.lower_le_envelope x), (b.envelope_le x).trans (hr x)⟩⟩

end TruthMines.Results.PlanarSlicing
