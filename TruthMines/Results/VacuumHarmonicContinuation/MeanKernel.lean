module

public import TruthMines.Results.VacuumHarmonicContinuation.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The short and long parts of the past time integrals -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {k r a b : ℝ} {F : ℝ → ℝ}

theorem span_rpow (hk : 0 < k) (b : ℝ) : span k ^ b = k ^ (-(2*b)) := by
  rw [span,Real.inv_rpow (sq_nonneg _),← Real.rpow_natCast_mul hk.le,Real.rpow_neg hk.le]
  norm_num

theorem span_decay (hk : 0 < k) : span k ^ (-3/2:ℝ) = k^3 := by
  rw [span_rpow hk,show -(2*(-3/2:ℝ)) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]

theorem short_kernel (hk : 0 < k) (hc : ContinuousOn F (Icc 0 (span k)))
    (hb : ∀ s ∈ Ioc 0 (span k), F s ≤ a*k^4*s^(-3/2:ℝ)) :
    (∫ s in (0:ℝ)..span k, s*F s) ≤ 2*a*k^3 := by
  refine le_trans (kernel_bound (span_pos hk) (continuousOn_id.mul hc)
    (c := a*k^4) (b := -1/2) (by norm_num) ?_) ?_
  swap
  · rw [span_rpow hk,show -(2*(-1/2+1:ℝ)) = -1 by norm_num,Real.rpow_neg_one]
    field_simp
    exact le_of_eq (by ring)
  · intro s hs
    refine (mul_le_mul_of_nonneg_left (hb s (Ioo_subset_Ioc_self hs)) hs.1.le).trans_eq ?_
    rw [show (-1/2:ℝ) = 1 + -3/2 by norm_num,Real.rpow_add hs.1,Real.rpow_one]
    ring

theorem long_kernel (hk : 0 < k) (hr : span k ≤ r) (ha : 0 ≤ a)
    (hc : ContinuousOn F (Icc (span k) r))
    (hb : ∀ s ∈ Icc (span k) r, F s ≤ a*s^(-3/2:ℝ)) :
    (∫ s in span k..r, F s) ≤ 2*a*k := by
  have hp := span_pos hk
  have hd : ContinuousOn (fun s : ℝ => s^(-3/2:ℝ)) (Icc (span k) r) :=
    continuousOn_id.rpow_const fun _ hs => Or.inl (hp.trans_le hs.1).ne'
  refine (intervalIntegral.integral_mono_on hr (hc.intervalIntegrable_of_Icc hr)
    ((hd.const_mul a).intervalIntegrable_of_Icc hr) hb).trans ?_
  have hh : (0:ℝ) ∉ uIcc (span k) r := by rw [uIcc_of_le hr]; exact fun h => hp.not_ge h.1
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by norm_num,hh⟩),
    span_rpow hk,show -(2*(-3/2+1:ℝ)) = 1 by norm_num,Real.rpow_one]
  rw [show (-3/2+1:ℝ) = -1/2 by norm_num]
  linarith only [mul_nonneg ha (Real.rpow_nonneg (hp.le.trans hr) (-1/2))]

theorem both_kernels (hk : 0 < k) (hr : span k ≤ r) (ha : 0 ≤ a)
    (hc : ContinuousOn F (Icc 0 r)) (h₀ : ∀ s ∈ Icc 0 (span k), F s ≤ b*k^3)
    (h₁ : ∀ s ∈ Ioc 0 r, F s ≤ a*s^(-3/2:ℝ)) :
    (∫ s in (0:ℝ)..r, F s) ≤ (b+2*a)*k := by
  have hp := span_pos hk
  have hc₀ : IntervalIntegrable F volume 0 (span k) := (hc.mono (Icc_subset_Icc_right hr)).intervalIntegrable_of_Icc hp.le
  have hc₁ := hc.mono (Icc_subset_Icc_left hp.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hc₀ (hc₁.intervalIntegrable_of_Icc hr)]
  refine (add_le_add (intervalIntegral.integral_mono_on hp.le hc₀ intervalIntegrable_const h₀)
    (long_kernel hk hr ha hc₁ (fun s hs => h₁ s ⟨hp.trans_le hs.1,hs.2⟩))).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,span]
  field_simp

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
