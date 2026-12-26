module

public import TruthMines.Results.TwistDivisors.Weights
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Uniform Lipschitz estimates near one without following individual roots -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.LocalTheory

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Metric

lemma slit {z : ℂ} (h : ‖z‖ < 1) : 1 + z ∈ slitPlane := by
  apply Or.inl
  rw [add_re, one_re]
  linarith [(abs_lt.mp ((abs_re_le_norm z).trans_lt h)).1]

lemma inv_bound {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : ‖(1 + z)⁻¹‖ ≤ 2 := by
  have h₁ := norm_sub_norm_le (1 : ℂ) (-z)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h₁
  rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma slope {z : ℂ} (h : ‖z‖ ≤ 1 / 2) :
    HasDerivAt (fun w => log (1 + w)) (1 + z)⁻¹ z := by
  have e := (hasDerivAt_log (slit (by linarith : ‖z‖ < 1))).comp z
    ((hasDerivAt_id' z).const_add 1)
  simpa only [Function.comp_def, mul_one] using e

lemma log_lipschitz {u v : ℂ} (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2) :
    ‖log (1 + u) - log (1 + v)‖ ≤ 2 * ‖u - v‖ := by
  refine (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (slope (by simpa using hz : ‖z‖ ≤ 1 / 2)).hasDerivWithinAt)
    (fun _ hz => inv_bound (by simpa using hz)) (by simpa using hv) (by simpa using hu)

/-- Quadratic remainder in the logarithm of a single polynomial. -/
def remainder (v : ℂ) := v - log (1 + v)

lemma remainder_lipschitz {u v : ℂ} (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2) :
    ‖remainder u - remainder v‖ ≤ 2 * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  let r := max ‖u‖ ‖v‖
  have hr : r ≤ 1/2 := max_le hu hv
  have hd (z : ℂ) (hz : ‖z‖ ≤ r) :
      HasDerivAt remainder (z * (1 + z)⁻¹) z := by
    have hn := slitPlane_ne_zero (slit ((hz.trans hr).trans_lt (by norm_num)))
    convert (hasDerivAt_id' z).sub (slope (hz.trans hr)) using 1
    · rfl
    · field_simp
      ring
  refine (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z (by simpa using hz)).hasDerivWithinAt) ?_
    (by simp [r]) (by simp [r])
  intro z hz
  have h : ‖z‖ ≤ r := by simpa using hz
  rw [norm_mul, mul_comm 2]
  exact mul_le_mul h (inv_bound (h.trans hr)) (norm_nonneg _) (le_trans (norm_nonneg u) (le_max_left _ _))

lemma rem_bound {v : ℂ} (h : ‖v‖ ≤ 1 / 2) : ‖remainder v‖ ≤ 2 * ‖v‖ * ‖v‖ := by
  have e := remainder_lipschitz h (by norm_num : ‖(0 : ℂ)‖ ≤ 1/2)
  simpa [show remainder 0 = 0 by simp [remainder]] using e

end TruthMines.Results.TwistDivisors.LocalTheory
