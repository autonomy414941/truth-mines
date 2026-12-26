module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp

/-!
# A strip bound with uniform constants

The exponent and constant in the hypothesis of finite order drop out
of the conclusion. The polynomial bound is transported from the edges.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Complex Set Asymptotics Filter
open scoped Topology Nat

private theorem finite_order_majorant (m : ℕ) {b : ℝ} (hb : 0 < b)
    {z : ℂ} (hz : -1 ≤ z.re) (hz' : z.re ≤ 4) :
    b * (1 + ‖z‖) ^ m ≤ (b * 2 ^ m * (m ! : ℝ) * Real.exp (5 / 2)) *
      Real.exp (1 / 2 * |z.im|) := by
  have h0 : 0 < (m ! : ℝ) := by positivity
  have hz0 : 1 + ‖z‖ ≤ 5 + |z.im| := by
    have hr : |z.re| ≤ 4 := abs_le.mpr ⟨by linarith, hz'⟩
    linarith [norm_le_abs_re_add_abs_im z]
  have hu : (5 + |z.im|) ^ m ≤ Real.exp ((5 + |z.im|) / 2) * (2 ^ m * (m ! : ℝ)) := by
    have h' := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (5 + |z.im|) / 2) m
    rw [div_pow, div_div] at h'
    exact (div_le_iff₀ (by positivity)).mp h'
  have hv := (pow_le_pow_left₀ (by positivity) hz0 m).trans hu
  rw [show (5 + |z.im|) / 2 = 5 / 2 + 1 / 2 * |z.im| by ring, Real.exp_add] at hv
  exact (mul_le_mul_of_nonneg_left hv hb.le).trans (le_of_eq (by ring))

private theorem strip_ge_one {z : ℂ} (hz : -1 ≤ z.re) : 1 ≤ ‖z + 2‖ := by
  have hr := re_le_norm (z + 2)
  simp only [add_re, re_ofNat] at hr
  linarith

theorem uniform_strip {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hfinite : ∃ (b : ℝ) (l : ℕ), 0 < b ∧
      ∀ s : ℂ, ‖F s‖ ≤ Real.exp (b * (1 + ‖s‖) ^ l))
    {B : ℝ} (hB : 0 ≤ B) {m : ℕ}
    (edge : ∀ z : ℂ, z.re = -1 ∨ z.re = 4 → ‖F z‖ ≤ B * (1 + |z.im|) ^ m)
    {z : ℂ} (hz : -1 ≤ z.re) (hz' : z.re ≤ 4) :
    ‖F z‖ ≤ B * 12 ^ m * (1 + |z.im|) ^ m := by
  let f := fun w : ℂ => F w / (w + 2) ^ m
  let U := Complex.re ⁻¹' Ioo (-1) 4
  let V := Complex.re ⁻¹' Icc (-1) 4
  have huv : U ⊆ V := preimage_mono Ioo_subset_Icc_self
  have hcl : closure U ⊆ V := closure_minimal huv (isClosed_Icc.preimage continuous_re)
  have hd : DifferentiableOn ℂ f V := by
    refine hf.differentiableOn.div (by fun_prop) ?_
    exact fun w hw => pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le one_pos (strip_ge_one hw.1)))
  have hdc : DiffContOnCl ℂ f U := ⟨hd.mono huv, hd.continuousOn.mono hcl⟩
  have he (w : ℂ) (hw : w.re = -1 ∨ w.re = 4) : ‖f w‖ ≤ B * 2 ^ m := by
    have h0 : -1 ≤ w.re := by rcases hw with h | h <;> linarith
    have h1 := strip_ge_one h0
    have h2 := abs_im_le_norm (w + 2)
    simp only [add_im, im_ofNat, add_zero] at h2
    have h3 : 1 + |w.im| ≤ 2 * ‖w + 2‖ := by linarith
    rw [show f w = F w / (w + 2) ^ m from rfl, norm_div, norm_pow,
      div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
    exact (edge w hw).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) hB)
  obtain ⟨b, l, hb, hfinite⟩ := hfinite
  have hbound : ‖f z‖ ≤ B * 2 ^ m := by
    refine PhragmenLindelof.vertical_strip (a := -1) (b := 4) hdc ?_
      (fun w hw => he w (.inl hw)) (fun w hw => he w (.inr hw)) hz hz'
    refine ⟨1 / 2, by linarith [Real.pi_gt_three],
      b * 2 ^ l * (l ! : ℝ) * Real.exp (5 / 2), IsBigO.of_bound 1 ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    have hv := huv hw
    have h1 := strip_ge_one hv.1
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ ((hfinite w).trans
      (Real.exp_le_exp.mpr (finite_order_majorant l hb hv.1 hv.2)))
    rw [show f w = F w / (w + 2) ^ m from rfl, norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ h1)
  have h1 := strip_ge_one hz
  have h2 : ‖z + 2‖ ≤ 6 * (1 + |z.im|) := by
    have hr : |z.re| ≤ 4 := abs_le.mpr ⟨by linarith, hz'⟩
    have h := norm_add_le z 2
    rw [norm_ofNat] at h
    linarith [norm_le_abs_re_add_abs_im z, abs_nonneg z.im]
  rw [show f z = F z / (z + 2) ^ m from rfl, norm_div, norm_pow,
    div_le_iff₀ (by positivity)] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ B * 2 ^ m * (6 * (1 + |z.im|)) ^ m := by gcongr
    _ = _ := by rw [mul_pow, show (12 : ℝ) = 2 * 6 by norm_num, mul_pow]; ring

end TruthMines.Results.HybridDensity
