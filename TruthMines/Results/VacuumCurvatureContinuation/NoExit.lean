module

public import TruthMines.Results.VacuumCurvatureContinuation.ExitEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closing the two simultaneous exit tests -/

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

variable [T2Space X] {δ : ℝ} (c : Control (dev.pullbackMetric Φ) E R Λ M)

include c

theorem stays (hC : 0 < C) (hN : 0 < N) (hδ : δ ≤ 4*B.r)
    (hb : ∀ p ∈ Metric.closedBall B.x₀ (4*B.r), ‖symbol (dev.gChart B.e) p‖ ≤ C)
    (hq : q ∈ cone R)
    (hm : center (q 0) ∈ common W B)
    (hp : dist (place W B (center (q 0))) B.x₀ < δ/2)
    (hu : ‖carried E (place W B) (center (q 0))‖ ≤ N)
    (hv : 2*N*M*(-q 0) < δ/2) (hw : slope M C (2*N)*(-q 0) < N) :
    Φ q ∈ region B δ := by
  let y := spread q
  let F := place W B
  let U := carried E F
  have hi : center (q 0) ∈ cone R := center_mem ⟨hq.1,hq.2.1⟩
  have h0 : 0 ∈ y ⁻¹' confined W B E δ N := by
    change spread q 0 ∈ confined W B E δ N
    rw [spread_zero]
    exact mem_of_mem_nhds (open_test W B c hi hm
      (by linarith [show 0 ≤ dist (place W B (center (q 0))) B.x₀ from dist_nonneg]) (by linarith))
  have hs : Icc (0:ℝ) 1 ⊆ y ⁻¹' confined W B E δ N := by
    refine (closed_test W B c hδ hq N).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0 ?_
    intro a ha hh
    have ha' := Ico_subset_Icc_self ha
    have hq' := spread_mem hq ha'
    have hma := (confined_mem W B hδ hq' (hh (right_mem_Icc.mpr ha.1))).1
    obtain ⟨h₁,h₂⟩ := travel_both W B c hC hN hδ hb ha' hq hh
    have hf : dist (F (y a)) B.x₀ < δ := by
      refine (dist_triangle _ (F (center (q 0))) _).trans_lt ?_
      have hk : dist (F (y a)) (F (center (q 0))) < δ/2 := by
        rw [dist_eq_norm]
        exact h₁.trans_lt hv
      exact (add_lt_add hk hp).trans_eq (by ring)
    have hx : ‖U (y a)‖ < 2*N :=
      (norm_le_norm_sub_add _ (U (center (q 0)))).trans_lt
        ((add_lt_add_of_lt_of_le (h₂.trans_lt hw) hu).trans_eq (by ring))
    exact mem_nhdsWithin_of_mem_nhds ((spread_speed q a).continuousAt.preimage_mem_nhds
      (open_test W B c hq' hma hf hx))
  have he : spread q 1 ∈ confined W B E δ N := hs (right_mem_Icc.mpr zero_le_one)
  rw [spread_one] at he
  exact he.1

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
