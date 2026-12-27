module

public import TruthMines.Results.VacuumCurvatureContinuation.ExitSet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! # Uniform travel of points and frames before any exit -/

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

theorem displacement {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : V → Y}
    (ht : t ∈ Icc (0:ℝ) 1) (hq : q ∈ cone R)
    (h : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ f (spread q s) ∧
      ∀ v, ‖fderiv ℝ f (spread q s) v‖ ≤ C*‖v‖) (hc : 0 ≤ C) :
    ‖f (spread q t) - f (center (q 0))‖ ≤ C*(-q 0) := by
  let y := f ∘ spread q
  let dy := fun s => fderiv ℝ f (spread q s) (q-center (q 0))
  have hd (s) (hs : s ∈ Icc 0 t) : HasDerivAt y (dy s) s :=
    (h _ hs).1.hasFDerivAt.comp_hasDerivAt s (spread_speed q s)
  have hb (s) (hs : s ∈ Ico 0 t) : ‖dy s‖ ≤ C*(-q 0) :=
    ((h _ (Ico_subset_Icc_self hs)).2 _).trans (mul_le_mul_of_nonneg_left (span_dist hq) hc)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd s hs).hasDerivWithinAt) hb t (right_mem_Icc.mpr ht.1)
  have hm : y 0 = f (center (q 0)) := by simp [y]
  rw [hm,sub_zero] at he
  exact he.trans (mul_le_of_le_one_right (mul_nonneg hc (neg_pos.mpr hq.2.1).le) ht.2)

include c

theorem travel_both (hC : 0 < C) (hN : 0 < N) (hδ : δ ≤ 4*B.r)
    (hb : ∀ p ∈ Metric.closedBall B.x₀ (4*B.r), ‖symbol (dev.gChart B.e) p‖ ≤ C)
    (ht : t ∈ Icc (0:ℝ) 1) (hq : q ∈ cone R)
    (hh : Icc 0 t ⊆ spread q ⁻¹' confined W B E δ N) :
    let F := place W B
    let U := carried E F
    ‖F (spread q t) - F (center (q 0))‖ ≤ (2*N*M)*(-q 0) ∧
    ‖U (spread q t) - U (center (q 0))‖ ≤ slope M C (2*N)*(-q 0) := by
  intro F U
  have hm := c.positive
  have hs (s) (hs : s ∈ Icc 0 t) := spread_mem hq (Icc_subset_Icc le_rfl ht.2 hs)
  have hi (s) (hx : s ∈ Icc 0 t) := confined_mem W B hδ (hs s hx) (hh hx)
  constructor
  · apply displacement ht hq _ (by positivity)
    intro s hx
    obtain ⟨ha,_,hu⟩ := hi s hx
    refine ⟨(place_smooth W B ha).differentiableAt (by simp),fun v => ?_⟩
    exact (carry_speed c (hs s hx) F v).trans
      ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  apply displacement ht hq _ (by unfold slope; positivity)
  intro s hx
  obtain ⟨ha,hv,hu⟩ := hi s hx
  have hf := place_smooth W B ha
  exact ⟨(carry_smooth c.data (hs s hx) hf).differentiableAt (by simp),
    carry_spatial c (hs s hx) hf (transfer W B ha) (hb _ hv) hu⟩

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
