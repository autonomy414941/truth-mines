module

public import TruthMines.Results.VacuumCurvatureContinuation.TimeCovector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # No unbounded boost on the original axis -/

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

variable (c : Control (dev.pullbackMetric Φ) E R Λ M)
  (hc : clearance (dev.pullbackMetric Φ) R Λ)

theorem watch_limit (M C : ℝ) (h : Tendsto (place W B ∘ center) (𝓝[<] 0) (𝓝 B.x₀)) :
    Tendsto (watch W B M C) (𝓝[<] 0) (𝓝 (M*0+(2*C/B.c₀)*B.timeCovec B.x₀)) :=
  (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add
    (tendsto_const_nhds.mul ((B.timeCovec.continuous.tendsto _).comp h))

include hc

theorem axis_speed (hC : 0 < C) (ht : t ∈ Time.span R) (hm : center t ∈ common W B)
    (hb : place W B (center t) ∈ Metric.closedBall B.x₀ (4*B.r)) :
    M * ‖timeUnit‖ + 2*C*‖fderiv ℝ (place W B) (center t) timeUnit‖ ≤ pace W B M C t := by
  have h := clock_speed W B (center_mem ht) hm hb
    (vertical_causal hc (center_mem ht) (by simp [center_eq]))
  rw [pace,show ‖timeUnit‖ = 1 from d_len 0,mul_one]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ B.hc₀_pos,mul_assoc,mul_comm _ B.c₀]
  exact mul_le_mul_of_nonneg_left h (by positivity)

include c

theorem axis_bound {x : X} (hx : Tendsto (Φ ∘ center) (𝓝[<] 0) (𝓝 x))
    (he : x ∈ B.e.source) (hb : B.x₀ = B.e x) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ t in 𝓝[<] 0, ‖carried E (place W B) (center t)‖ ≤ N := by
  obtain ⟨hpos,hs⟩ := local_limit W B c.data.pos hx he hb
  obtain ⟨C,hp,hC⟩ := symbols B
  let U := carried E (place W B)
  let dx := fun t => fderiv ℝ U (center t) timeUnit
  apply bounded_tail (x := U ∘ center) (dx := dx) (df := pace W B M C) (watch_limit W B M C hpos)
  have hr := B.hr_pos
  have hM := c.positive
  filter_upwards [Time.on_tail c.data.pos,hs,
    hpos.eventually (Metric.closedBall_mem_nhds _ (by positivity : 0 < 4*B.r))] with t ht hm hq
  have hv := axis_speed (M := M) W B hc hp ht hm hq
  have hf := place_smooth W B hm
  have hd : HasDerivAt center timeUnit t := by
    simpa only [show center 1 = timeUnit from one_smul ℝ timeUnit] using
      (center.hasDerivAt (x := t))
  have hu := (carry_smooth c.data (center_mem ht) hf).differentiableAt (by simp)
  refine ⟨hu.hasFDerivAt.comp_hasDerivAt t hd,watch_rate W B hm,
    le_trans (by positivity) hv,?_⟩
  exact (carry_bound c (center_mem ht) hf (transfer W B hm) (hC _ hq) timeUnit).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
