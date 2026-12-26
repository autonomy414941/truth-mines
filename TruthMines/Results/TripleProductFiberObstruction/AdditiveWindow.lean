/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Chart

/-!
# Exact projection by additive averaging

Both Whittaker signs are needed. For the converse to triviality on
the box use a single witness in the integers divided by the frequency.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped NNReal

variable (D : InducingData) (R : ℝ≥0)

local instance : Measure.IsAddLeftInvariant (boxMass R) := by
  unfold boxMass
  infer_instance

private lemma mass : boxMass R Set.univ = 1 :=
  Measure.addHaarMeasure_self (K₀ := ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩)

private lemma integral_char (z : K) :
    (∫ w, D.ψ (z * w.val) ∂boxMass R) = if ‖z‖ * (R : ℝ) < 1 then 1 else 0 := by
  split_ifs with hz
  · have h (w : ↥(box R)) : D.ψ (z * w.val) = 1 := by
      apply D.level.1
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left w.property (norm_nonneg _)) hz
    simp [h,integral_const,Measure.real,mass]
  · obtain ⟨a,ha,ha'⟩ := D.level.2
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    let v : ↥(box R) := ⟨a/z,by
      change ‖a/z‖ ≤ (R : ℝ)
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),mul_comm]
      exact ha.trans (le_of_not_gt hz)⟩
    let f (w : ↥(box R)) := D.ψ (z * w.val)
    have he (w : ↥(box R)) : f (v+w) = D.ψ a * f w := by
      change D.ψ (z * (a/z + w.val)) = _
      rw [mul_add,mul_div_cancel₀ _ hn,AddChar.map_add_eq_mul]
    have hi := integral_add_left_eq_self (μ := boxMass R) f v
    simp only [he,integral_const_mul] at hi
    by_contra h
    exact ha' (mul_right_cancel₀ h (hi.trans (one_mul _).symm))

public lemma shifted_eq {a b : K} {φ : K → ℂ} {c : ℂ}
    (h : ∀ w : ↥(box R), φ w.val = D.ψ (b * w.val) * c) :
    shifted D R a φ = if ‖a+b‖ * (R : ℝ) < 1 then c else 0 := by
  have he (w : ↥(box R)) : D.ψ (a*w.val) * φ w.val = D.ψ ((a+b)*w.val) * c := by
    rw [h,← mul_assoc,← AddChar.map_add_eq_mul, add_mul]
  unfold shifted
  simp only [he,integral_mul_const,integral_char]
  split <;> simp

end TruthMines.Results.TripleProductFiberObstruction.Chart
