module

public import TruthMines.Results.VacuumCurvatureContinuation.AxisBound
import Mathlib.Tactic.Positivity

/-! # Compact subsets of the regular chart and first-exit control -/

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

variable {δ : ℝ} {x : X}

def region (δ : ℝ) := B.e.symm '' Metric.closedBall B.x₀ δ

theorem region_mem (hδ : δ ≤ 4*B.r) (hx : x ∈ region B δ) :
    x ∈ B.e.source ∧ B.e x ∈ Metric.closedBall B.x₀ δ := by
  obtain ⟨y,hy,rfl⟩ := hx
  have ht := B.hball_sub (Metric.closedBall_subset_closedBall hδ hy)
  exact ⟨B.e.map_target ht,by rwa [B.e.right_inv ht]⟩

theorem region_intro (hx : x ∈ B.e.source) (hy : B.e x ∈ Metric.closedBall B.x₀ δ) :
    x ∈ region B δ := ⟨B.e x,hy,B.e.left_inv hx⟩

theorem region_closed [T2Space X] (hδ : δ ≤ 4*B.r) : IsClosed (region B δ) :=
  ((isCompact_closedBall B.x₀ δ).image_of_continuousOn
    (B.e.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall hδ).trans B.hball_sub))).isClosed

theorem region_small (he : x ∈ B.e.source) (hb : B.x₀ = B.e x) {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ δ, 0 < δ ∧ δ ≤ 4*B.r ∧ region B δ ⊆ O := by
  have ht := B.e.map_source he
  have hh : B.e.symm ⁻¹' O ∈ 𝓝 B.x₀ := by
    rw [hb]
    apply (B.e.continuousOn_symm.continuousAt (B.e.open_target.mem_nhds ht)).preimage_mem_nhds
    rwa [B.e.left_inv he]
  have hr := B.hr_pos
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  exact ⟨min δ (4*B.r),lt_min hδ (by positivity),min_le_right _ _,
    Set.image_subset_iff.mpr ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hs)⟩

include W in
theorem overlap_continuous (hq : q ∈ cone R) : ContinuousAt Φ q := by
  have hm := W.cone_subset_target hq
  apply (W.chart.continuousOn_symm.continuousAt (W.chart.open_target.mem_nhds hm)).congr
  exact (W.chart.open_target.eventually_mem hm).mono fun _ hx => (W.eq_symm_on_target _ hx).symm

def confined (E : Tetrad) (δ N : ℝ) :=
  {p : V | Φ p ∈ region B δ ∧ ‖carried E (place W B) p‖ ≤ 2*N}

theorem confined_mem (hδ : δ ≤ 4*B.r) (hq : q ∈ cone R) (hh : q ∈ confined W B E δ N) :
    q ∈ common W B ∧ place W B q ∈ Metric.closedBall B.x₀ (4*B.r) ∧
    ‖carried E (place W B) q‖ ≤ 2*N := by
  obtain ⟨hx,hy⟩ := region_mem B hδ hh.1
  refine ⟨common_mem W B hq hx,?_,hh.2⟩
  rw [place_eq W B hq]
  exact Metric.closedBall_subset_closedBall hδ hy

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
