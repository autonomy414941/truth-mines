/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpOpticalEscape.Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape
noncomputable section

/-- The radius of the two multipliers is monotone since its square
has derivative 4 z sin² z. -/
private theorem radius_deriv (z : ℝ) :
    HasDerivAt (fun x => (sin x ^ 2) ^ 2 + D x ^ 2) (4 * z * sin z ^ 2) z := by
  have h : HasDerivAt D (2 * sin z ^ 2) z := by
    unfold D
    convert (hasDerivAt_id' z).sub ((hasDerivAt_sin z).mul (hasDerivAt_cos z)) using 1
    linarith [sin_sq_add_cos_sq z]
  convert (((hasDerivAt_sin z).pow 2).pow 2).add (h.pow 2) using 1
  simp only [Pi.pow_apply, D]
  ring

theorem radius_le {t z : ℝ} (hz : 0 ≤ z) (h : z ≤ t) :
    (sin z ^ 2) ^ 2 + D z ^ 2 ≤ R t ^ 2 := by
  have hm : MonotoneOn (fun x => (sin x ^ 2) ^ 2 + D x ^ 2) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 4 * x * sin x ^ 2)
      (convex_Ici _)
    · unfold D
      fun_prop
    · exact fun x _ => (radius_deriv x).hasDerivWithinAt
    · intro x hx
      have : 0 ≤ x := interior_subset hx
      positivity
  unfold R
  rw [sq_sqrt (by positivity)]
  exact hm hz (hz.trans h) h

theorem disk_support {t z k u v : ℝ} (hz : 0 ≤ z) (h : z ≤ t)
    (hk : 0 ≤ k) (hku : u ^ 2 + v ^ 2 ≤ k ^ 2) :
    sin z ^ 2 * u - D z * v ≤ R t * k := by
  have h1 := mul_le_mul (radius_le hz h) hku
    (by positivity) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (show 0 ≤ R t from sqrt_nonneg _) hk)
  rw [mul_pow]
  nlinarith only [h1, sq_nonneg (sin z ^ 2 * v + D z * u)]

theorem pos_theta {t : ℝ} (ht : t ∈ Ico (π / 2) π) : 0 < t := by
  linarith [ht.1, pi_pos]

theorem pos_sin {t : ℝ} (ht : t ∈ Ico (π / 2) π) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi (pos_theta ht) ht.2

theorem neg_cos {t : ℝ} (ht : t ∈ Ioo (π / 2) π) : cos t < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2, pi_pos])

theorem pos_D {t : ℝ} (ht : t ∈ Ico (π / 2) π) : 0 < D t := by
  have : sin t * cos t ≤ 0 := by
    rcases ht.1.eq_or_lt with e|e
    · simp [← e]
    exact (mul_neg_of_pos_of_neg (pos_sin ht) (neg_cos ⟨e,ht.2⟩)).le
  unfold D
  linarith [pos_theta ht]

theorem pos_R {t : ℝ} (ht : t ∈ Ico (π / 2) π) : 0 < R t := by
  have := pos_D ht
  unfold R
  positivity

theorem pos_scale {t : ℝ} (ht : t ∈ Ioo (π / 2) π) : 0 < scale t :=
  div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (pos_theta (Ioo_subset_Ico_self ht))) (neg_cos ht))
    (pow_pos (pos_sin (Ioo_subset_Ico_self ht)) _)

theorem sharp_eq {t : ℝ} (ht : t ∈ Ico (π / 2) π) :
    t ^ 2 + R t * budget t = D t * optimum t := by
  have hR : R t ^ 2 = (sin t ^ 2) ^ 2 + D t ^ 2 := sq_sqrt (by positivity)
  have hsin := (pos_sin ht).ne'
  unfold budget optimum
  have h : scale t * (sin t ^ 2) ^ 2 = D t * t - t ^ 2 := by
    unfold scale D
    field_simp
    ring
  linear_combination scale t * hR + h

/-- The endpoint at π is handled before division by sin³ t. -/
theorem covers (B : ℝ) (hB : 0 ≤ B) : ∃ t ∈ Ico (π / 2) π, budget t = B := by
  rcases hB.eq_or_lt with e|hB
  · exact ⟨π/2, ⟨le_rfl,by linarith [pi_pos]⟩, by simp [budget, scale, ← e]⟩
  let f (t : ℝ) := -t * cos t * R t - B * sin t ^ 3
  have hcont : Continuous f := by unfold f R D; fun_prop
  have hl : f (π / 2) < 0 := by simp [f, hB]
  have hr : 0 < f π := by
    simp [f, R, D, Real.sqrt_sq pi_pos.le, pi_pos]
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc (show π/2 ≤ π by linarith [pi_pos])
    hcont.continuousOn (show (0 : ℝ) ∈ Icc (f (π/2)) (f π) from ⟨hl.le,hr.le⟩)
  have hti : t ∈ Ioo (π / 2) π :=
    ⟨lt_of_le_of_ne ht.1 (by intro e; rw [e, h] at hl; simp at hl),
     lt_of_le_of_ne ht.2 (by intro e; rw [e] at h; linarith)⟩
  refine ⟨t, Ioo_subset_Ico_self hti, ?_⟩
  have := (pos_sin (Ioo_subset_Ico_self hti)).ne'
  unfold budget scale
  unfold f at h
  field_simp
  linarith

end
end TruthMines.Results.SharpOpticalEscape
