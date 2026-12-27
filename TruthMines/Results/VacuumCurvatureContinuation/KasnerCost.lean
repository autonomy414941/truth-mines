module

public import TruthMines.Results.VacuumCurvatureContinuation.KasnerTetrad
public import TruthMines.Results.VacuumCurvatureContinuation.Amplitude
public import TruthMines.Results.VacuumCurvatureContinuation.Profile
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

open Average

theorem budget : finiteCurvature gK legs 1 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) 2).exists_bound_of_continuousOn
    ongoing.continuousOn
  let D := 2 * (coverCost * |C|)
  have hp := cover_pos
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,fun a ha => ?_⟩
  have ha' := neg_le_neg ha.2
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) ?_).trans ?_
  · rw [uIoc_of_le ha']
    intro t ht
    have h0 : -t > 0 := by linarith [ht.2,ha.1]
    have h1 : -t ≤ 1 := by linarith [ht.1]
    have hc := profile_cont (f := size gK legs) ongoing.continuousOn
      (show t ∈ Time.span 1 from ⟨ht.1.le,neg_pos.mp h0⟩)
    change ‖(-t)*scales (profile (size gK legs) t)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0.le (scales_nn hc))]
    refine (mul_le_of_le_one_left (scales_nn hc) h1).trans ?_
    refine scales_sup hc (abs_nonneg C) fun x hx => ?_
    rw [← Real.norm_eq_abs]
    refine (hC (location t x) ?_).trans (le_abs_self _)
    rw [Metric.mem_closedBall,dist_zero_right,location]
    have he := norm_event t ((-t) • x)
    have hn : ‖(-t) • x‖ ≤ 1 := in_ball.mp (shrink_into hx ⟨h0.le,h1⟩)
    nlinarith [norm_nonneg ((-t) • x)]
  rw [abs_of_nonneg (sub_nonneg.mpr ha')]
  nlinarith [ha.1]

end Kasner

end TruthMines.Results.VacuumCurvatureContinuation
