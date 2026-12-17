import TruthMines.PlanarPhoton.Curve
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bounds for the angular kernel and the logarithmic singularity
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

abbrev square := unit.prod unit

theorem in_unit : ∀ᵐ t ∂unit, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

theorem in_square : ∀ᵐ p ∂square, p.1 ∈ Ioc (0:ℝ) 1 ∧ p.2 ∈ Ioc (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae in_unit).and
    (Measure.quasiMeasurePreserving_snd.ae in_unit)

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

private theorem close_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-1:ℝ) 2, ∀ y ∈ Icc (-1:ℝ) 2,
      |y-x| ≤ 1/2 → |angle z y x| ≤ B := by
  obtain ⟨M, hm, rem⟩ := h.remainder
  obtain ⟨c, hc, low⟩ := h.lower_chord
  refine ⟨M/c, div_nonneg hm hc.le, ?_⟩
  intro x hx y hy d
  by_cases e : x = y
  · simpa [angle, e] using div_nonneg hm hc.le
  have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))
  have he := sub_ne_zero.mpr (h.separated (lt_of_le_of_lt d (by norm_num)) e).symm
  have eq : ((z y-z x-(y-x) • deriv z x) / (z y-z x)).im = (y-x) * angle z y x := by
    rw [sub_div, div_self he, Complex.real_smul, mul_div_assoc,
      show z y-z x = -(z x-z y) by abel, div_neg, mul_neg, sub_neg_eq_add,
      Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rfl
  have hl := low x hx y hy d
  have a := Complex.abs_im_le_norm ((z y-z x-(y-x) • deriv z x) / (z y-z x))
  rw [eq, abs_mul, norm_div, le_div_iff₀ (norm_pos_iff.mpr he)] at a
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  calc
    _ = |y-x| * |angle z y x| * (c * |y-x|) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl (by positivity)).trans (a.trans (rem _ hx _ hy))

/-- Shift the base point of the chord to its nearest period. -/
theorem angle_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Icc (0:ℝ) 1, ∀ x : ℝ, |x-y| ≤ 1 → |angle z y x| ≤ B := by
  obtain ⟨B,hb,hb'⟩ := h.close_bound
  refine ⟨B, hb, ?_⟩
  intro y hy x d
  obtain ⟨dl,dr⟩ := abs_le.mp d
  have hx : x ∈ Icc (-1:ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  by_cases hi : y-x > 1/2
  · have eq : z (y-1) = z y := by simpa using (h.periodic (y-1)).symm
    rw [show angle z y x = angle z (y-1) x by simp only [angle, eq]]
    exact hb' _ hx _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  by_cases lo : y-x < -(1/2)
  · rw [show angle z y x = angle z (y+1) x by simp only [angle, h.periodic y]]
    exact hb' _ hx _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  exact hb' _ hx _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (abs_le.mpr ⟨le_of_not_gt lo, le_of_not_gt hi⟩)

theorem angle_mem : MemLp (fun p => angle z p.1 p.2) 2 square := by
  obtain ⟨B, _, hb⟩ := h.angle_bound
  apply MemLp.of_bound h.measurable_angle.aestronglyMeasurable B
  filter_upwards [in_square] with p hp
  rcases hp with ⟨⟨a,b⟩,⟨c,d⟩⟩
  exact hb p.1 ⟨a.le,b⟩ p.2 (abs_le.mpr ⟨by linarith, by linarith⟩)

end Curve

end TruthMines.PlanarPhoton
