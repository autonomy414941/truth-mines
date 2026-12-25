module

public import TruthMines.Results.TwoPoint.SlopeIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Uniform lower density at every point of the ambient set -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

theorem hits_pointwise (C : Curve) (p : Plane) (t : ℝ) (hr : 0 < r) :
    (∫⁻ m in Icc (-1 : ℝ) 1, C.hit p r m t) ≤
      2 * C.localSpeed p (10*r) t +
      (ENNReal.ofReal (2*r) * weight (C.cone p) (C.slopeD p) t +
       ENNReal.ofReal (2*r^2) * weight (C.far p r) (C.inverseD p) t) := by
  by_cases hh : ∃ m ∈ Icc (-1 : ℝ) 1, t ∈ C.strip p r m
  · obtain ⟨m, hm, ht⟩ := hh
    by_cases hx : |C.x t - p.1| < 8*r
    · have hq : t ∈ C.point ⁻¹' ball p (10*r) := close_box hr ht hm hx
      rw [localSpeed, indicator_of_mem hq]
      exact (C.near_hit_bound p t r).trans le_self_add
    · have hf : t ∈ C.far p r := le_of_not_gt hx
      have ha : 0 < |C.x t - p.1| := lt_of_lt_of_le (by positivity : 0 < 8*r) hf
      have hn := abs_pos.mp ha
      have hc : t ∈ C.cone p := by
        have h₁ := close_slope ht hn
        have h₂ : r / |C.x t - p.1| ≤ 1/8 := (div_le_iff₀ ha).mpr (by linarith)
        have h₃ : |m| ≤ 1 := abs_le.mpr hm
        have h₄ := abs_sub_le (C.slope p t) m 0
        rw [sub_zero, sub_zero] at h₄
        exact ⟨hn, by linarith⟩
      rw [weight, weight, indicator_of_mem hc, indicator_of_mem hf]
      exact (C.far_hit_bound p t hr hn).trans le_add_self
  · have hz : (∫⁻ m in Icc (-1 : ℝ) 1, C.hit p r m t) ≤ ∫⁻ _m in Icc (-1 : ℝ) 1, (0 : ℝ≥0∞) := by
      apply setLIntegral_mono measurable_const
      intro m hm
      have he : t ∉ C.strip p r m := fun ht => hh ⟨m,hm,ht⟩
      rw [hit, weight, indicator_of_notMem he]
    rw [lintegral_zero] at hz
    exact hz.trans zero_le

theorem Embedded.hits_upper (h : C.Embedded S) (hs : Sparse S) (hp : p ∈ S) (hr : 0 < r) :
    (∫⁻ t in C.E, ∫⁻ m in Icc (-1 : ℝ) 1, C.hit p r m t) ≤
      2 * C.length (ball p (10*r)) + ENNReal.ofReal (6*r) := by
  have hm := measurable_weight (C.measurable_cone p) (C.measurable_slopeD p)
  refine (lintegral_mono (fun t => C.hits_pointwise p t hr) (μ := volume.restrict C.E)).trans ?_
  rw [lintegral_add_left ((C.measurable_localSpeed p (10*r)).const_mul 2),
    lintegral_add_left (hm.const_mul (ENNReal.ofReal (2*r))), lintegral_const_mul _ (C.measurable_localSpeed _ _),
    lintegral_const_mul _ hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, C.localSpeed_integral]
  refine add_le_add le_rfl ((add_le_add (mul_le_mul_right (h.slope_bound hs hp) _)
    (mul_le_mul_right (h.inverse_bound hs p hr) _)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r^2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by field_simp; linarith)

/-- Rectifiable double coverage at seven eighths of the normalized slopes
forces the curve to have positive lower length density, even at points it omits. -/
theorem Embedded.density (h : C.Embedded S) (hs : Sparse S) (hf : C.Full) (hp : p ∈ S)
    (hr : 0 < r) : ENNReal.ofReal (r/2) ≤ C.length (ball p (10*r)) := by
  have hu := (h.hits_lower hs hf p r).trans (h.hits_upper hs hp hr)
  by_contra! hlt
  have hh := hu.trans_lt (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top
    (ENNReal.mul_lt_mul_right (by norm_num) (by simp) hlt))
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity), show 2*(r/2)+6*r = 7*r by ring] at hh
  exact lt_irrefl _ hh

end Curve

end TruthMines.Results.TwoPoint
