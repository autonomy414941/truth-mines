module

public import TruthMines.Results.VacuumCurvatureContinuation.NoExit
public import TruthMines.Results.VacuumCurvatureContinuation.AxisEndpoint
import Mathlib.Tactic.Positivity

/-! # Uniform convergence of the original closed shrinking cone -/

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

variable [T2Space X] (c : Control (dev.pullbackMetric Φ) E R Λ M)
include W c

theorem all_labels (hc : clearance (dev.pullbackMetric Φ) R Λ)
    {x : X} (hx : Tendsto (Φ ∘ center) (𝓝[<] 0) (𝓝 x)) (O : Set X) (hO : O ∈ 𝓝 x) :
    ∃ a : ℝ, 0 < a ∧ ∀ q ∈ cone R, -a < q 0 → Φ q ∈ O := by
  obtain ⟨B,he,hb⟩ := exists_goodTimelikeChartBall4 dev x
  obtain ⟨δ,hδ,hδ',hsub⟩ := region_small B he hb hO
  obtain ⟨N,hN,hu⟩ := axis_bound W B c hc hx he hb
  obtain ⟨C,hC,hc'⟩ := symbols B
  obtain ⟨hpos,hm⟩ := local_limit W B c.data.pos hx he hb
  have hs : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).neg
  have hu₁ : ∀ᶠ t in Time.edge, 2*N*M*(-t) < δ/2 :=
    ((tendsto_const_nhds (x := 2*N*M)).mul hs).eventually
      (gt_mem_nhds (by rw [mul_zero]; positivity))
  have hu₂ : ∀ᶠ t in Time.edge, slope M C (2*N)*(-t) < N :=
    ((tendsto_const_nhds (x := slope M C (2*N))).mul hs).eventually
      (gt_mem_nhds (by simpa using hN))
  have htail : ∀ᶠ t in Time.edge, ∀ q ∈ cone R, q 0 = t → Φ q ∈ O := by
    filter_upwards [hm,hu,hpos.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ/2)),
      hu₁,hu₂] with t ha hU hy hv hw
    rintro q hq rfl
    exact hsub (stays W B c hC hN hδ' hc' hq ha (Metric.mem_ball.mp hy) hU hv hw)
  obtain ⟨a,ha,_,hh⟩ := Time.choose_tail c.data.pos htail
  exact ⟨a,ha,fun q hq ht => hh (q 0) ⟨ht.le,hq.2.1⟩ q hq rfl⟩

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
