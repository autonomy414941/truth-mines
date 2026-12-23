/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight

/-! # The common local Tate doubling orbit

The affine point and its actual homogeneous duplication lift define the
same local Tate height in logarithmic orbit form. This interface is used
by both the quasi-parallelogram law and the real AGM.
-/

@[expose] public section

set_option autoImplicit false

open Filter WeierstrassCurve
open scoped Classical Topology BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateKummer

noncomputable section

variable {K : Type*} [Field K]

/-- The iterated quartic lifts represent the native doubling orbit, up to a nonzero scalar. -/
theorem iterate_duplicationLift_eq_smul {W : WeierstrassCurve K} [DecidableEq K]
    (P : W.toAffine.Point) (n : ℕ) :
    ∃ a : K, a ≠ 0 ∧ (duplicationLift W)^[n] P.xRep = a • ((2 ^ n : ℕ) • P).xRep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa only [smul_smul, ← pow_succ'] using
      duplicationLift_eq_smul_of_rep W (P := (2 ^ n : ℕ) • P) ih

/-- The normalization for an iterated degree-four homogeneous map. -/
def orbitFactor (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n

/-- The scaled log-radius along the genuine homogeneous doubling orbit. -/
def orbitLog (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (n : ℕ) : ℝ := orbitFactor n * Real.log (radius v ((duplicationLift W)^[n] P.xRep))

/-- The scaled orbit converges to the full-x local Tate height. -/
theorem orbitLog_tendsto (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (P : W.toAffine.Point) :
    Tendsto (orbitLog v W P) atTop (𝓝 (2 * localNumberFieldNeronTateHeight v W P)) := by
  have hStep (n : ℕ) :
      orbitLog v W P (n + 1) = orbitLog v W P n + localTateSeriesTerm v W P n := by
    have hRep := iterate_duplicationLift_eq_smul P n
    have hRatio := logDuplicationRatio_eq_of_scaled_representative v W ((2 ^ n : ℕ) • P) hRep
    simp only [orbitLog, orbitFactor, localTateSeriesTerm, hRatio,
      Function.iterate_succ_apply', pow_succ]
    ring
  have hSum (n : ℕ) : orbitLog v W P n =
      Real.log (radius v P.xRep) + ∑ j ∈ Finset.range n, localTateSeriesTerm v W P j := by
    induction n with
    | zero => simp [orbitLog, orbitFactor]
    | succ n ih => rw [hStep, ih, Finset.sum_range_succ, add_assoc]
  change Tendsto (fun n ↦ orbitLog v W P n) atTop (𝓝 (2 * localNumberFieldNeronTateHeight v W P))
  simp_rw [hSum]
  have hLimit := (summable_localTateSeriesTerm v W P).hasSum.tendsto_sum_nat
  have hc : Tendsto (fun _ : ℕ ↦ Real.log (radius v P.xRep)) atTop
      (𝓝 (Real.log (radius v P.xRep))) := tendsto_const_nhds
  have hEq : 2 * localNumberFieldNeronTateHeight v W P =
      Real.log (radius v P.xRep) + ∑' j, localTateSeriesTerm v W P j := by
    unfold localNumberFieldNeronTateHeight
    change (2 : ℝ) * ((1 / 2 : ℝ) * (Real.log (radius v P.xRep) +
      ∑' j, localTateSeriesTerm v W P j)) = _
    ring
  rw [hEq]
  exact hc.add hLimit

/-- No genuine doubling iterate of a native point gives the zero homogeneous vector. -/
theorem iterate_duplicationLift_xRep_ne_zero (W : WeierstrassCurve K) (P : W.toAffine.Point) (n : ℕ) :
    (duplicationLift W)^[n] P.xRep ≠ 0 := by
  obtain ⟨a, ha, he⟩ := iterate_duplicationLift_eq_smul P n
  rw [he]
  exact smul_ne_zero ha ((2 ^ n : ℕ) • P).xRep_ne_zero

/-- Bounded logarithmic errors vanish under the homogeneous duplication normalization. -/
theorem scaled_error_tendsto_zero {g : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, |g n| ≤ C) :
    Tendsto (fun n ↦ orbitFactor n * g n) atTop (𝓝 0) := by
  have hp : Tendsto orbitFactor atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun n ↦ orbitFactor n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const C
  refine Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)
  filter_upwards [hu.eventually (Iio_mem_nhds hε)] with n hn
  have hNonneg : 0 ≤ orbitFactor n := by unfold orbitFactor; positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hNonneg]
  exact (mul_le_mul_of_nonneg_left (hC n) hNonneg).trans_lt hn

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateKummer

end
