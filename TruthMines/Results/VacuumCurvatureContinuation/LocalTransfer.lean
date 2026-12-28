module

public import TruthMines.Results.VacuumCurvatureContinuation.CarryBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Passing to an atlas chart around the limit point -/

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

def common := W.chart.symm ⁻¹' B.e.source ∩ W.chart.target
def place := B.e ∘ W.chart.symm

theorem common_open : IsOpen (common W B) := by
  unfold common
  rw [inter_comm]
  exact W.chart.continuousOn_symm.isOpen_inter_preimage W.chart.open_target B.e.open_source

theorem common_mem (hq : q ∈ cone R) (hs : Φ q ∈ B.e.source) : q ∈ common W B := by
  have ht := W.cone_subset_target hq
  exact ⟨show W.chart.symm q ∈ B.e.source by rwa [← W.eq_symm_on_target _ ht],ht⟩

theorem source_mem (hq : q ∈ common W B) : Φ q ∈ B.e.source := by
  rw [W.eq_symm_on_target _ hq.2]
  exact hq.1

theorem place_eq (hq : q ∈ cone R) : place W B q = B.e (Φ q) :=
  congrArg B.e (W.eq_symm_on_target _ (W.cone_subset_target hq)).symm

theorem place_smooth (hq : q ∈ common W B) : ContDiffAt ℝ ∞ (place W B) q :=
  (W.compatible_chart.contDiff_to_atlas B.e B.he).contDiffAt ((common_open W B).mem_nhds hq)

theorem place_regular (hq : q ∈ common W B) : IsUnit (jacMatrix4 (place W B) q).det := by
  rw [jacMatrix4_det_eq_linearMap_det ((place_smooth W B hq).differentiableAt (by simp))]
  exact isUnit_iff_ne_zero.mpr (W.compatible_chart.orient_to_atlas B.e B.he q hq).ne'

theorem place_metric (hq : q ∈ common W B) :
    dev.pullbackMetric Φ q = pullbackSym2Field4 (dev.gChart B.e) (place W B) q :=
  pullbackMetric_eq_chart_pullback dev W.compatible_chart W.chart.open_target
    Subset.rfl W.eq_symm_on_target hq.2 B.he (source_mem W B hq)

theorem transfer (hq : q ∈ common W B) :
    transforms (dev.pullbackMetric Φ) (dev.gChart B.e) (place W B) q :=
  transport_symbols B.e.open_target (dev.smooth_g _ B.he) (dev.vacuum_g _ B.he).lorentzian
    (common_open W B) (fun _ h => place_smooth W B h) (fun _ h => place_regular W B h)
    (fun _ h => B.e.map_source h.1) hq
    (((common_open W B).eventually_mem hq).mono fun _ h => place_metric W B h)

theorem symbols : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Metric.closedBall B.x₀ (4*B.r),
    ‖symbol (dev.gChart B.e) p‖ ≤ C := by
  have hc : ContinuousOn (symbol (dev.gChart B.e)) (Metric.closedBall B.x₀ (4*B.r)) := by
    intro p hp
    suffices hh : ContDiffAt ℝ ∞ (symbol (dev.gChart B.e)) p from
      hh.continuousAt.continuousWithinAt
    unfold symbol
    apply smooth_directions
    intro μ
    apply smooth_columns
    intro j i
    exact (Coordinate.smooth_christoffel d B.e.open_target (dev.smooth_g _ B.he)
      (fun _ h => (isUnit_det_of_lorentzian (dev.vacuum_g _ B.he).lorentzian h).ne_zero)
      i μ j).contDiffAt (B.e.open_target.mem_nhds (B.hball_sub hp))
  obtain ⟨K,hk⟩ := (isCompact_closedBall B.x₀ (4*B.r)).exists_bound_of_continuousOn
    (E := V →L[ℝ] End) (f := symbol (dev.gChart B.e)) hc
  exact ⟨1+|K|,by positivity,fun p hp => (hk p hp).trans (by linarith [le_abs_self K])⟩

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
