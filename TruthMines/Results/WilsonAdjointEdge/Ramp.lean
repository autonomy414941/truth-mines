module
public import TruthMines.Results.WilsonAdjointEdge.Positive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A C¹ partition of unity with a transition supported on one lattice interval. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

structure Profile (a : ℝ) where
  density : ℝ → ℝ
  cont : Continuous density
  nn : ∀ t, 0 ≤ density t
  upper : ∀ t, density t ≤ 1/a
  out : ∀ t, t ≤ 0 ∨ 1 ≤ t → density t = 0
  norm : ∫ t, density t = 1

theorem has_profile {a : ℝ} (ha : 0 < a) (ha' : a < 1) : Nonempty (Profile a) := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨a/2, 1/2, by positivity, by linarith⟩
  refine ⟨⟨b.normed volume, b.continuous_normed, ?_, ?_, ?_, b.integral_normed⟩⟩
  · intro t
    rw [ContDiffBump.normed_def]
    exact div_nonneg b.nonneg b.integral_pos.le
  · intro t
    apply (b.normed_le_div_measure_closedBall_rIn volume t).trans
    rw [Real.volume_real_closedBall b.rIn_pos.le, show b.rIn = a/2 from rfl]
    norm_num
  · intro t ht
    have h : b.rOut ≤ dist t (1/2:ℝ) := by
      rw [Real.dist_eq, show b.rOut = 1/2 from rfl, le_abs]
      rcases ht with h | h
      · right; linarith
      · left; linarith
    rw [ContDiffBump.normed_def, b.zero_of_le_dist h, zero_div]

namespace Profile

variable {a : ℝ} (p : Profile a)

def ramp (x : ℝ) := ∫ t in (0:ℝ)..x, p.density t

theorem dramp (x : ℝ) : HasDerivAt p.ramp (p.density x) x :=
  intervalIntegral.integral_hasDerivAt_right (p.cont.intervalIntegrable _ _)
    p.cont.stronglyMeasurable.stronglyMeasurableAtFilter p.cont.continuousAt

theorem ramp_c1 : ContDiff ℝ 1 p.ramp := by
  have h : deriv p.ramp = p.density := funext fun x => (p.dramp x).deriv
  exact contDiff_one_iff_deriv.mpr ⟨fun x => (p.dramp x).differentiableAt, h.symm ▸ p.cont⟩

theorem ramp_mono : Monotone p.ramp := by
  intro x y hxy
  have h := intervalIntegral.integral_add_adjacent_intervals
    (p.cont.intervalIntegrable (μ := volume) 0 x) (p.cont.intervalIntegrable x y)
  unfold ramp
  rw [← h]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun t _ => p.nn t)

theorem ramp_low {x : ℝ} (hx : x ≤ 0) : p.ramp x = 0 := by
  have h : EqOn p.density (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_ge hx]
    exact fun t ht => p.out _ (Or.inl ht.2)
  rw [ramp, intervalIntegral.integral_congr h]
  simp

theorem ramp_high {x : ℝ} (hx : 1 ≤ x) : p.ramp x = 1 := by
  rw [ramp, intervalIntegral.integral_of_le (by linarith : 0 ≤ x),
    setIntegral_eq_integral_of_forall_compl_eq_zero, p.norm]
  intro t ht
  apply p.out
  simp only [mem_Ioc, not_and, not_le] at ht
  exact (le_or_gt t 0).imp_right fun h => hx.trans (ht h).le

def tent (x : ℝ) := p.ramp (x+1) - p.ramp x

theorem tent_c1 : ContDiff ℝ 1 p.tent :=
  (p.ramp_c1.comp (contDiff_id.add contDiff_const)).sub p.ramp_c1

theorem tent_d (x : ℝ) : HasDerivAt p.tent (p.density (x+1) - p.density x) x := by
  have ht := (p.dramp (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  simp only [mul_one] at ht
  exact ht.sub (p.dramp x)

theorem tent_nn (x : ℝ) : 0 ≤ p.tent x := sub_nonneg.mpr (p.ramp_mono (by linarith : x ≤ x+1))

theorem tent_out {x : ℝ} (h : x ≤ -1 ∨ 1 ≤ x) : p.tent x = 0 := by
  unfold tent
  rcases h with h | h
  · rw [p.ramp_low (by linarith), p.ramp_low (by linarith), sub_self]
  · rw [p.ramp_high (by linarith), p.ramp_high h, sub_self]

theorem tent_partition {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    p.tent x + p.tent (x-1) = 1 := by
  rw [tent, tent, sub_add_cancel, p.ramp_high (show 1 ≤ x+1 by linarith), p.ramp_low (show x-1 ≤ 0 by linarith)]
  ring

theorem tent_norm : ∫ x, p.tent x = 1 := by
  have he : ∫ x in (-1:ℝ)..1, p.tent x = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (p.tent_c1.continuous.intervalIntegrable (μ := volume) (-1) 0)
      (p.tent_c1.continuous.intervalIntegrable 0 1), add_comm]
    have h (x : ℝ) : x + -1 = x - 1 := by ring
    have hs := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) p.tent (-1)
    rw [zero_add, add_neg_cancel] at hs
    have hcc : Continuous fun x : ℝ => p.tent (x + -1) :=
      p.tent_c1.continuous.comp (by fun_prop : Continuous fun x : ℝ => x + -1)
    rw [← hs, ← intervalIntegral.integral_add
      (p.tent_c1.continuous.intervalIntegrable 0 1) (hcc.intervalIntegrable 0 1)]
    have hc : EqOn (fun x => p.tent x + p.tent (x + -1)) (fun _ => 1) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro x hx
      simpa only [h] using p.tent_partition hx.1 hx.2
    rw [intervalIntegral.integral_congr hc]
    simp
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    setIntegral_eq_integral_of_forall_compl_eq_zero] at he
  · exact he
  · intro x hx
    exact p.tent_out (or_iff_not_imp_left.mpr fun h =>
      le_of_not_ge fun h' => hx ⟨not_le.mp h, h'⟩)

end Profile
end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
