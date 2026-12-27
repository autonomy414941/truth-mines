module

public import TruthMines.Results.VacuumCurvatureContinuation.LocalTransfer
public import TruthMines.Results.VacuumCurvatureContinuation.SmallVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The limiting curve has a clock controlling its coordinate speed -/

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

theorem clock_speed (hq : q ∈ cone R) (hm : q ∈ common W B)
    (hb : place W B q ∈ Metric.closedBall B.x₀ (4*B.r)) {v : V}
    (hv : causal (dev.pullbackMetric Φ) q v) :
    B.c₀ * ‖fderiv ℝ (place W B) q v‖ ≤ B.timeCovec (fderiv ℝ (place W B) q v) := by
  have hd := (place_smooth W B hm).differentiableAt (by simp)
  apply B.hcone_lower _ hb
  · change formAt (dev.gChart B.e (place W B q))
      (fderiv ℝ (place W B) q v) (fderiv ℝ (place W B) q v) ≤ 0
    rw [← pulled _ hd,← place_metric W B hm]
    exact hv.2
  have ht : dev.pullbackTimePairing Φ q (flat v) < 0 :=
    (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
      W.chart.open_target Subset.rfl W.eq_symm_on_target hm.2 (W.spatial_posDef q hq)
      (W.t_future_increasing q hq) hv.2).mpr hv.1
  rw [pullbackTimePairing_eq_chart_pullback dev W.compatible_chart W.chart.open_target
    Subset.rfl W.eq_symm_on_target hm.2 B.he (source_mem W B hm),
    show B.e ∘ W.chart.symm = place W B from rfl,derivative_column hd] at ht
  exact ht.le

omit W in
theorem vertical_causal (hl : 0 < Λ) (hc : clearance (dev.pullbackMetric Φ) R Λ)
    (hq : q ∈ cone R) : causal (dev.pullbackMetric Φ) q timeUnit := by
  refine ⟨by change (0:ℝ) < 1; norm_num,?_⟩
  change formAt (dev.pullbackMetric Φ q) (d 0) (d 0) ≤ 0
  rw [Model.entry]
  exact (hc.1 q hq).trans (neg_nonpos.mpr (inv_pos.mpr hl).le)

theorem local_limit {x : X} (hr : 0 < R) (hx : Tendsto (Φ ∘ center) (𝓝[<] 0) (𝓝 x))
    (he : x ∈ B.e.source) (hb : B.x₀ = B.e x) :
    Tendsto (place W B ∘ center) (𝓝[<] 0) (𝓝 B.x₀) ∧
      ∀ᶠ u in 𝓝[<] 0, center u ∈ common W B := by
  have hh := (B.e.continuousOn.continuousAt (B.e.open_source.mem_nhds he)).tendsto.comp hx
  constructor
  · rw [hb]
    apply hh.congr'
    filter_upwards [Time.on_tail hr] with u hu
    exact (place_eq W B (center_mem hu)).symm
  filter_upwards [hx.eventually (B.e.open_source.eventually_mem he),Time.on_tail hr] with u hu ht
  exact common_mem W B (center_mem ht) hu

def watch (M C t : ℝ) := M*t + (2*C/B.c₀)*B.timeCovec (place W B (center t))

def pace (M C t : ℝ) := M + (2*C/B.c₀)*B.timeCovec
  (fderiv ℝ (place W B) (center t) timeUnit)

theorem watch_rate (hm : center t ∈ common W B) :
    HasDerivAt (watch W B M C) (pace W B M C t) t := by
  have hd : HasDerivAt center timeUnit t := by
    have he : center 1 = timeUnit := one_smul ℝ timeUnit
    exact he ▸ center.hasDerivAt
  have hh := ((place_smooth W B hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  have hp : HasDerivAt (fun t => M*t) M t := by simpa using (hasDerivAt_id' t).const_mul M
  exact hp.add ((B.timeCovec.hasFDerivAt.comp_hasDerivAt t hh).const_mul _)

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
