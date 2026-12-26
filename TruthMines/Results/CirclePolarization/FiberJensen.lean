module

public import TruthMines.Results.CirclePolarization.Quadrature
public import Mathlib.Analysis.Convex.Jensen

/-!
# Conditional concave order and rigidity

At a fixed level the angular density in each gap is the reciprocal of the
slope. Normalize these densities to probabilities and apply Jensen's inequality.
-/

@[expose] public section

open Finset Set

noncomputable section

namespace TruthMines.CirclePolarization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {w a x : ι → ℝ} {t : ℝ} {φ : ℝ → ℝ}

omit [Nonempty ι] in
theorem Balanced.potential_eq (ha : Separated a) (hb : Balanced w a) {y : ℝ} (hy : Regular a y) :
    potential w a y = mass w ^ 2 + phase w a y ^ 2 := by
  apply sub_eq_zero.mp
  rw [potential_residual w ha hy]
  simp [show ∀ i, force w a i = 0 from hb]

/-- Failure of equilibrium forces a strict improvement over the mean at every level. -/
theorem Fiber.exists_below (hw : ∀ i, 0 < w i) (ha : Separated a)
    (h : Fiber w a t x) (hb : ¬Balanced w a) :
    ∃ i, potential w a (x i) < mass w ^ 2 + t ^ 2 := by
  by_contra! hle
  have he := (sum_eq_zero_iff_of_nonneg fun i _ =>
    div_nonneg (sub_nonneg.mpr (hle i)) (slope_pos hw (h.regular i)).le).mp (h.centered hw ha)
  have he' (i : ι) : potential w a (x i) = mass w ^ 2 + t ^ 2 :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp (he i (mem_univ i))).resolve_right
      (slope_pos hw (h.regular i)).ne')
  apply hb
  rw [← imbalance_zero_iff hw]
  have hv := h.variance hw ha
  simp [he'] at hv
  exact hv

private def prob (w a : ι → ℝ) (t y : ℝ) : ℝ :=
  (1 / slope w a y) / (mass w / (mass w ^ 2 + t ^ 2))

private lemma prob_pos (hw : ∀ i, 0 < w i) {y : ℝ} (hy : Regular a y) :
    0 < prob w a t y :=
  div_pos (one_div_pos.mpr (slope_pos hw hy)) (div_pos (mass_pos hw) (model_pos hw t))

private lemma Fiber.prob_sum (hw : ∀ i, 0 < w i) (h : Fiber w a t x) :
    (∑ i, prob w a t (x i)) = 1 := by
  unfold prob
  rw [← sum_div, h.density hw, div_self (div_pos (mass_pos hw) (model_pos hw t)).ne']

omit [Nonempty ι] in
private lemma prob_apply (f : ι → ℝ) :
    (∑ i, prob w a t (x i) • f i) =
      (∑ i, f i / slope w a (x i)) / (mass w / (mass w ^ 2 + t ^ 2)) := by
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [prob, smul_eq_mul]
  ring

private lemma Fiber.mean (hw : ∀ i, 0 < w i) (ha : Separated a) (h : Fiber w a t x) :
    (∑ i, prob w a t (x i) • potential w a (x i)) = mass w ^ 2 + t ^ 2 := by
  have H := h.centered hw ha
  simp only [sub_div, sum_sub_distrib] at H
  rw [prob_apply, sub_eq_zero.mp H, div_eq_iff (div_pos (mass_pos hw) (model_pos hw t)).ne',
    ← h.density hw, mul_sum]
  simp only [← mul_div_assoc, mul_one]

theorem Fiber.concave (hw : ∀ i, 0 < w i) (ha : Separated a) (h : Fiber w a t x)
    (hφ : ConcaveOn ℝ (Ioi 0) φ) :
    (∑ i, φ (potential w a (x i)) / slope w a (x i)) ≤
      φ (mass w ^ 2 + t ^ 2) * (mass w / (mass w ^ 2 + t ^ 2)) := by
  have H := hφ.le_map_sum (fun i _ => (prob_pos hw (h.regular i)).le)
    (h.prob_sum hw) (fun i _ => mem_Ioi.mpr (potential_pos hw (h.regular i)))
  rw [h.mean hw ha, prob_apply] at H
  exact (div_le_iff₀ (div_pos (mass_pos hw) (model_pos hw t))).mp H

theorem Fiber.strict (hw : ∀ i, 0 < w i) (ha : Separated a) (h : Fiber w a t x)
    (hb : ¬Balanced w a) (hφ : StrictConcaveOn ℝ (Ioi 0) φ) :
    (∑ i, φ (potential w a (x i)) / slope w a (x i)) <
      φ (mass w ^ 2 + t ^ 2) * (mass w / (mass w ^ 2 + t ^ 2)) := by
  obtain ⟨i, hi⟩ := h.exists_below hw ha hb
  have hne : ∃ j, potential w a (x i) ≠ potential w a (x j) := by
    by_contra! he
    have H := h.mean hw ha
    simp only [← he, ← Finset.sum_smul, h.prob_sum hw, one_smul] at H
    exact hi.ne H
  obtain ⟨j, hj⟩ := hne
  have H := hφ.lt_map_sum (fun k _ => prob_pos hw (h.regular k))
    (h.prob_sum hw) (fun k _ => mem_Ioi.mpr (potential_pos hw (h.regular k)))
    ⟨i, mem_univ i, j, mem_univ j, hj⟩
  rw [h.mean hw ha, prob_apply] at H
  exact (div_lt_iff₀ (div_pos (mass_pos hw) (model_pos hw t))).mp H

end TruthMines.CirclePolarization
