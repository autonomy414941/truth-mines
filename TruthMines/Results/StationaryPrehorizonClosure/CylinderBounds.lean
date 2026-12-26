module

public import TruthMines.Results.StationaryPrehorizonClosure.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Uniform cylindrical controls -/

namespace Disk
open Real HorizontalDisk

def budget (K M : ℝ) := 4 * (M * K) ^ 2 + 2*M + 2

theorem budget_ge {M : ℝ} (hm : 0 ≤ M) (K : ℝ) :
    2 ≤ budget K M ∧ 2 * M ≤ budget K M ∧ 4 * (M*K)^2 ≤ budget K M := by
  unfold budget
  exact ⟨by nlinarith [sq_nonneg (M*K)], by nlinarith [sq_nonneg (M*K)], by linarith⟩

theorem square_estimate {a b L C r x y : ℝ} (ha : 1/2 ≤ a) (hb : 0 ≤ b)
    (hc : 4 * L^2 ≤ C) (he : b ≤ r * (L * (x + y))) :
    b ^ 2 ≤ a * (C * r ^ 2 * (x ^ 2 + y ^ 2)) := by
  have h0 : 0 ≤ C := le_trans (by positivity) hc
  have hh : 2 * L^2 ≤ a * C := by nlinarith [mul_le_mul_of_nonneg_right ha h0]
  calc
    _ ≤ (r * (L * (x + y)))^2 := pow_le_pow_left₀ hb he 2
    _ = r^2 * L^2 * (x+y)^2 := by ring
    _ ≤ r^2 * L^2 * (2 * (x^2 + y^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-y)]) (by positivity)
    _ = (2*L^2) * (r^2 * (x^2 + y^2)) := by ring
    _ ≤ a * C * (r^2 * (x^2 + y^2)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem multiplier_estimate (u : DataSpace) (m s r : ℝ) (hr : 0 ≤ r) :
    ‖r • (m • u - s • rot u)‖ ≤ r * ((‖m‖ + ‖s‖) * ‖u‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, add_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [norm_smul, rot_norm] using norm_sub_le (m • u) (s • rot u)) hr

variable {D : Disk} {K M : ℝ} {x : Base} {t θ : ℝ}

namespace Smooth
variable (h : D.Smooth)
include h

theorem residual (hm : 0 < M) (hg : D.Good K M x (exp t) θ) :
    Residual rot ((D.cylinder x).u t θ) ((D.cylinder x).ut t θ) ((D.cylinder x).uθ t θ)
      ((D.cylinder x).z t θ) ((D.cylinder x).zt t θ)
      ((D.cylinder x).a t θ) ((D.cylinder x).b t θ) (budget K M) (exp t) := by
  let y := D.polar x (exp t) θ
  have hr := (exp_pos t).le
  have hc := (budget_ge hm.le K).2.2
  have ht := hg.tests
  have nn : 0 ≤ K * (‖D.u y‖ + ‖D.z y‖) := (norm_nonneg _).trans ht.1
  constructor
  · rw [h.transformed]
    refine square_estimate hg.lower (norm_nonneg _) hc ?_
    refine (multiplier_estimate _ _ _ _ hr).trans (mul_le_mul_of_nonneg_left ?_ hr)
    rw [mul_assoc]
    exact mul_le_mul hg.multiplier ht.1 (norm_nonneg _) hm.le
  · rw [h.radial_eq]
    have he : ‖D.second y‖ ≤ exp t * (M * K * (‖D.u y‖ + ‖D.z y‖)) := by
      refine ht.2.trans ?_
      have hv : ‖y.2‖ ≤ exp t * M := by
        change ‖exp t • D.direction x θ‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left hg.dir hr
      refine (mul_le_mul_of_nonneg_right hv nn).trans (le_of_eq ?_)
      ring
    have hz := square_estimate (a := 1) (by norm_num) (norm_nonneg _) hc he
    rw [one_mul] at hz
    exact hz

theorem angle_bound {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ s ∈ Icc 0 r, D.Good K M x s θ) :
    D.angleB (x,r,θ) ≤ M * r := by
  have hd : ∀ s ∈ Icc 0 r, HasDerivWithinAt (fun s => D.angleB (x,s,θ))
      (D.mixedB (x,s,θ)) (Icc 0 r) s :=
    fun s _ => (has_x (smooth_slice h.angle_smooth x) s θ).hasDerivWithinAt
  have hb : ∀ s ∈ Ico 0 r, ‖D.mixedB (x,s,θ)‖ ≤ M :=
    fun s hs => (hg s (Ico_subset_Icc_self hs)).mixed
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb r (right_mem_Icc.mpr hr)
  rw [h.angle_zero, sub_zero, sub_zero, Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

theorem drift (hm : 0 < M) (hg : ∀ s ∈ Icc 0 (exp t), D.Good K M x s θ) :
    (D.cylinder x).ar t θ + (D.cylinder x).bθ t θ ≤ budget K M * exp t := by
  have hr := (exp_pos t).le
  have hb := h.angle_bound hr hg
  have hh := (hg _ (right_mem_Icc.mpr hr)).radial
  have ha : D.radialA (x,exp t,θ) ≤ M := (le_abs_self _).trans hh
  change along ex (logRad (D.coeffA x)) (t,θ) + along ey (logRad (D.coeffB x)) (t,θ) ≤ _
  rw [logRad_dx (h.smoothA x), logRad_dy (h.smoothB x), smul_eq_mul]
  change exp t * D.radialA (x,exp t,θ) + D.angleB (x,exp t,θ) ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_left ha hr) hb).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (budget_ge hm.le K).2.1 hr]

end Smooth

end Disk
end TruthMines.Results.StationaryPrehorizonClosure
