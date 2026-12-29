module

public import TruthMines.Results.VacuumCurvatureContinuation.LocalBall

/-! # Closedness of the first-exit test on the complete parameter interval -/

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
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
namespace Terminal

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {E : Tetrad} {R Λ M C N s t : ℝ} {q : V}
  (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (B : GoodTimelikeChartBall4 dev)

variable {δ : ℝ} (c : Control (dev.pullbackMetric Φ) E R Λ M)

def spread (q : V) (s : ℝ) := center (q 0) + s • (q - center (q 0))

@[simp] theorem spread_zero (q : V) : spread q 0 = center (q 0) := by simp [spread]
@[simp] theorem spread_one (q : V) : spread q 1 = q := by simp [spread]

theorem spread_speed (q : V) (s : ℝ) :
    HasDerivAt (spread q) (q - center (q 0)) s := by
  have h := (((hasDerivAt_id' s).smul_const (q - center (q 0))).const_add
    (center (q 0)))
  rw [one_smul] at h
  exact h

theorem span_dist (hq : q ∈ cone R) : ‖q - center (q 0)‖ ≤ -q 0 := by
  have he : q - center (q 0) = includeSpace (space q) := by
    exact sub_eq_iff_eq_add'.mpr ((reassemble q).symm.trans (event_sum _ _))
  rw [he,norm_includeSpace]
  exact hq.2.2

theorem spread_mem (hq : q ∈ cone R) (hs : s ∈ Icc (0:ℝ) 1) : spread q s ∈ cone R :=
  (cone_convex _).add_smul_sub_mem (center_mem ⟨hq.1,hq.2.1⟩) hq hs

include c

theorem closed_test [T2Space X] (hδ : δ ≤ 4*B.r) (hq : q ∈ cone R) (N : ℝ) :
    IsClosed (spread q ⁻¹' confined W B E δ N ∩ Icc (0:ℝ) 1) := by
  let U := carried E (place W B)
  let S := Icc (0:ℝ) 1 ∩ (Φ ∘ spread q) ⁻¹' region B δ
  have hc : ContinuousOn (Φ ∘ spread q) (Icc (0:ℝ) 1) := fun s hs =>
    ((overlap_continuous W (spread_mem hq hs)).comp
      (spread_speed q s).continuousAt).continuousWithinAt
  have hs : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc (region_closed B hδ)
  have hu : ContinuousOn (fun s => ‖U (spread q s)‖) S := by
    intro s ht
    have h := spread_mem hq ht.1
    have hm := common_mem W B h (region_mem B hδ ht.2).1
    exact (((carry_smooth c.data h (place_smooth W B hm)).continuousAt.comp
      (spread_speed q s).continuousAt).norm).continuousWithinAt
  have he : spread q ⁻¹' confined W B E δ N ∩ Icc (0:ℝ) 1 =
      S ∩ (fun s => ‖U (spread q s)‖) ⁻¹' Iic (2*N) := by
    ext s
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  rw [he]
  exact hu.preimage_isClosed_of_isClosed hs isClosed_Iic

theorem open_test (hq : q ∈ cone R) (hm : q ∈ common W B)
    (hy : dist (place W B q) B.x₀ < δ) (hu : ‖carried E (place W B) q‖ < 2*N) :
    confined W B E δ N ∈ 𝓝 q := by
  have hf := place_smooth W B hm
  have ht := (carry_smooth c.data hq hf).continuousAt.norm
  filter_upwards [(common_open W B).mem_nhds hm,hf.continuousAt.eventually
    (Metric.isOpen_ball.eventually_mem (Metric.mem_ball.mpr hy)),ht.eventually
      (gt_mem_nhds hu)] with p hp h₁ h₂
  refine ⟨region_intro B (source_mem W B hp) ?_,h₂.le⟩
  rw [W.eq_symm_on_target _ hp.2]
  exact Metric.ball_subset_closedBall h₁

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
