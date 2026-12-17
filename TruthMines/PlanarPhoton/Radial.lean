import TruthMines.PlanarPhoton.Photon

/-!
# Curves at constant distance from a point

The angular kernel is half of the source angular velocity, off the
diagonal. Its row integral is half of the change in polar angle.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

open Complex

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z) {o : ℂ} {r : ℝ}
    (hr : 0 < r) (ho : ∀ t, ‖z t-o‖ = r)
include h hr ho

private theorem angular_speed :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, deriv z t = ↑(b t) * I * (z t-o)) ∧
      ∀ᵐ p ∂square, angle z p.1 p.2 = b p.2 / 2 := by
  let b (s : ℝ) := (deriv z s / (z s-o)).im
  have hn (s : ℝ) : z s-o ≠ 0 := norm_ne_zero_iff.mp (by rw [ho]; exact hr.ne')
  have hd (s : ℝ) : deriv z s = ↑(b s) * I * (z s-o) := by
    have e := log_norm_deriv ((h.diff s).sub_const o) (hn s)
    simp only [ho] at e
    have re := e.unique (hasDerivAt_const s _)
    have a := re_add_im (deriv z s / (z s-o))
    rw [re, ofReal_zero, zero_add] at a
    unfold b
    rw [a, div_mul_cancel₀ _ (hn s)]
  refine ⟨b, continuous_im.comp (h.vel.div (h.cont.sub continuous_const) hn), hd, ?_⟩
  filter_upwards [h.distinct_image] with p hp
  let u := z p.2 - o
  let v := z p.1 - o
  have he : z p.2 - z p.1 = u-v := by unfold u v; abel
  have hv : u-v ≠ 0 := by rw [← he]; exact sub_ne_zero.mpr hp.symm
  have e : (u / (u-v)).re = 1/2 := by
    rw [real_ratio, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),
      inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real u v,
      show ‖u‖ = r from ho _, show ‖v‖ = r from ho _]
    ring
  rw [angle, hd, he,
    show ↑(b p.2) * I * u / (u-v) = (u / (u-v) * ↑(b p.2)) * I by ring,
    mul_I_im, mul_re, ofReal_re, ofReal_im, e]
  ring

theorem polar :
    ∃ a : ℝ → ℝ, Continuous a ∧ a 0 = 0 ∧
      (∀ s, z s - o = (z 0 - o) * exp (a s * I)) ∧
      photonNumber z = 2 * (a 1 / 2)^2 := by
  obtain ⟨b,hb,hd,he⟩ := h.angular_speed hr ho
  let a (s : ℝ) := ∫ t in (0:ℝ)..s, b t
  have ha (s : ℝ) : HasDerivAt a (b s) s :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have a0 : a 0 = 0 := by simp [a]
  refine ⟨a, continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt, a0, ?_, ?_⟩
  · let f (s : ℝ) := (z s - o) / exp (a s * I)
    have df (s : ℝ) : HasDerivAt f 0 s := by
      convert! ((h.diff s).sub_const o).div ((ha s).ofReal_comp.mul_const I).cexp
        (exp_ne_zero _) using 1
      rw [hd]
      ring
    intro s
    have e := is_const_of_deriv_eq_zero (f := f) (fun t => (df t).differentiableAt)
      (fun t => (df t).deriv) s 0
    simp only [f, a0, ofReal_zero, zero_mul, exp_zero, div_one] at e
    exact (div_eq_iff (exp_ne_zero _)).mp e
  · have hs : ∀ᵐ p ∂square, angle z p.2 p.1 = b p.1 / 2 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae he
    have eq : photonNumber z = 2 * ∫ p, (b p.1 / 2) * (b p.2 / 2) ∂square := by
      rw [photon_trace]
      congr 1
      apply integral_congr_ae
      filter_upwards [he, hs] with p e f
      rw [e, f, mul_comm]
    unfold a
    rw [eq, intervalIntegral.integral_of_le zero_le_one, sq,
      show square = unit.prod unit from rfl, integral_prod_mul (fun t => b t / 2) (fun t => b t / 2), integral_div]

end Curve

end TruthMines.PlanarPhoton
