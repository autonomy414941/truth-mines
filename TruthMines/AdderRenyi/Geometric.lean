module

public import TruthMines.AdderRenyi.Product

/-!
# Weighted geometric means with unused weight assigned to one
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

private theorem tangent (u c : ℝ) : exp c * (u - c + 1) ≤ exp u := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos c).le).trans_eq ?_
  rw [← exp_add]
  ring_nf

variable {Ω : Type} [Fintype Ω]

/-- An arithmetic upper bound when the total weight can be smaller than one. -/
theorem geometric (p : Law Ω) (w g : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : p.mean w ≤ 1) :
    exp (p.mean (fun i ↦ w i * g i)) ≤
      1 + p.mean (fun i ↦ w i * (exp (g i) - 1)) := by
  let c := p.mean (fun i ↦ w i * g i)
  have h := p.mono (f := fun i ↦ exp c * (w i * g i) +
      (exp c * (1 - c) - 1) * w i)
    (g := fun i ↦ w i * (exp (g i) - 1)) (fun i _ ↦ by
      linarith only [mul_le_mul_of_nonneg_left (tangent (g i) c) (hw i)])
  rw [p.add, p.mul, p.mul] at h
  have h0 := tangent 0 c
  rw [exp_zero] at h0
  have hu := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1 - exp c * (1 - c) by linarith)
  change exp c * c + _ ≤ _ at h
  change exp c ≤ _
  linarith only [h, hu]

theorem reciprocal (p : Law Ω) (f : Ω → ℝ) (hf : ∀ i, 0 < f i) :
    exp (-(p.mean (fun i ↦ log (f i)))) ≤ p.mean (fun i ↦ (f i)⁻¹) := by
  have h := geometric p (fun _ ↦ 1) (fun i ↦ -log (f i))
    (fun _ ↦ zero_le_one) (by simp)
  simp only [one_mul, p.neg, exp_neg, exp_log (hf _), p.sub, p.const] at h
  rw [exp_neg]
  linarith

/-- Use a free log scale b to separate a fractional moment into two means. -/
theorem split_power {a z : ℝ} (ha : 0 < a) (hu : a < 1) (hz : 0 ≤ z) (b : ℝ) :
    z ^ a ≤ a * (z * exp (-b)) + (1 - a) * exp (a / (1 - a) * b) := by
  rcases hz.eq_or_lt with he | hp
  · rw [← he, zero_rpow ha.ne']
    have := sub_pos.mpr hu
    positivity
  rw [rpow_def_of_pos hp]
  let c := log z * a
  have h := tangent (log z - b) c
  rw [exp_sub, exp_log hp, div_eq_mul_inv, ← exp_neg] at h
  have hk : (1 - a) * (a / (1 - a) * b) = a * b := by
    have := (sub_pos.mpr hu).ne'
    field_simp
  have r := mul_le_mul_of_nonneg_left (tangent (a / (1 - a) * b) c)
    (sub_pos.mpr hu).le
  change exp c ≤ _
  have hid : exp c = a * (exp c * (log z - b - c + 1)) +
      (1 - a) * (exp c * (a / (1 - a) * b - c + 1)) := by
    have hc : c = log z * a := rfl
    linear_combination -exp c * hk + exp c * hc
  exact hid.trans_le (add_le_add (mul_le_mul_of_nonneg_left h ha.le) r)

end TruthMines.AdderRenyi
