module

public import TruthMines.Results.VacuumCurvatureContinuation.KasnerTetrad
public import TruthMines.Results.VacuumCurvatureContinuation.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Critical curvature integral for the nonflat example -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.Results.VacuumCumulativeContinuation
namespace Kasner

theorem regular : Region gK univ := by
  have hm : kasnerDevelopment4.pullbackMetric kasnerWindowMap4 = gK := metric
  have hu : windowAdmOpen4 kasnerWindow4 = univ := by
    refine eq_univ_of_forall fun p => ⟨mem_univ _,?_⟩
    change (admSpatialBlock4 (kasnerDevelopment4.pullbackMetric kasnerWindowMap4) p).PosDef
    rw [hm]
    exact (diagonalTimeMetric4_adm_props positive p).2.1
  have h := window_region kasnerDevelopment4 kasnerWindow4
  rwa [hu,hm] at h

theorem ongoing : Continuous (size gK legs) := by
  rw [← Frame.start]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp := mem_univ p
  have hd := differentiableAt_genObserverInner4 regular.domain
    (fun i j => (regular.smooth i j).of_le (by simp)) regular.vacuum.lorentzian
    (u := fun q => legs q 0) hp (fun i => (smooth 0 i).differentiable (by simp) p)
    (A := iteratedCovRiemannGen4 gK 0) (B := iteratedCovRiemannGen4 gK 0)
    (regular.diff_jet hp 0) (regular.diff_jet hp 0)
  exact hd.continuousAt.sqrt

theorem budget : finiteCurvature gK legs 1 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) 2).exists_bound_of_continuousOn
    (ongoing.pow 4).continuousOn
  let B := Metric.closedBall (0:Space) 1
  let D := Real.sqrt (Real.sqrt (|C| * volume.real B))
  refine ⟨D,fun a ha => ?_⟩
  have ha' := neg_le_neg ha.2
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) ?_).trans ?_
  · rw [uIoc_of_le ha']
    intro t ht
    have h0 : 0 ≤ -t := by linarith [ht.2,ha.1]
    have h1 : -t ≤ 1 := by linarith [ht.1]
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) h0).trans ?_
    rw [← Real.norm_eq_abs]
    have hB := Metric.closedBall_subset_closedBall (x := (0:Space)) h1
    rw [← one_mul (|C| * volume.real B)]
    refine mul_le_mul h1 ?_ (norm_nonneg _) zero_le_one
    refine (norm_setIntegral_le_of_norm_le_const (C := |C|)
      measure_closedBall_lt_top ?_).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono hB measure_closedBall_lt_top.ne) (abs_nonneg _))
    intro x hx
    refine (hC (event t x) ?_).trans (le_abs_self _)
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    have he := norm_event t x
    nlinarith [norm_nonneg x]
  rw [abs_of_nonneg (sub_nonneg.mpr ha')]
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  nlinarith [ha.1]

end Kasner

end TruthMines.Results.VacuumCurvatureContinuation
