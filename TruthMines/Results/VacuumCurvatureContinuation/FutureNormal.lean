module

public import TruthMines.Results.VacuumCurvatureContinuation.LapseShift
import Mathlib.Tactic.Positivity

/-! # Time orientation in the new chart -/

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
namespace Fermi

namespace Setup

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {E : Tetrad} {R Λ M r A T d S : ℝ} {q : V}
  {c : Setup (dev.pullbackMetric Φ) E R Λ M r} (w : c.Width A T)
  (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

include w W

theorem Width.target (hd : dilation r d) :
    ((w.change hd).chart W.chart).target = wedge T r :=
  (w.change hd).chart_target
    (fun _ hx => W.cone_subset_target (interior_subset (c.patch_at hd (w.full hx))))

theorem Width.rep (hd : dilation r d) :
    ∀ x ∈ ((w.change hd).chart W.chart).target,
      (Φ ∘ c.patch d) x = ((w.change hd).chart W.chart).symm x :=
  fun _ hx => W.eq_symm_on_target _ hx.2

theorem Width.temporal (hd : dilation r d) (he : slopeCost Λ M*T ≤ r/256)
    (hq : q ∈ wedge T r) :
    let g := dev.pullbackMetric (Φ ∘ c.patch d)
    dev.pullbackTimePairing (Φ ∘ c.patch d) q (admObserverVec4 g q) < 0 := by
  intro g
  let v := vec (normal (g q))
  let L := fderiv ℝ (c.patch d) q
  let p := c.patch d q
  let m := dev.pullbackMetric Φ
  let x := localize m E p (L v)
  have hp : p ∈ cone R := interior_subset (c.patch_at hd (w.full hq))
  have ht := W.cone_subset_target hp
  have h := w.model W hd he hq
  have h₀ : 0 < x 0 ∧ forward x := h.preserved h.normal_time
    (h.normal_unit.trans_le (by norm_num))
  have hf : DifferentiableAt ℝ (c.patch d) q :=
    (c.patch_smooth hd (w.full hq)).differentiableAt (by simp)
  have hc : formAt (m p) (L v) (L v) ≤ 0 := by
    dsimp only [m,p,L]
    rw [← pulled _ hf,← w.agree W hd hq]
    exact h.normal_unit.trans_le (by norm_num)
  have hl := c.ctrl.data.positive
  have hj := h₀.2.pair (c.facing.unit p hp) (c.facing.time p hp)
  have hy : 0 < -mink (localize m E p (L v)) (north m E p) :=
    (mul_pos (inv_pos.mpr (by positivity : 0 < 2*Λ)) h₀.1).trans_le hj
  rw [c.facing.reading p hp] at hy
  have hx : 0 < L v 0 := pos_of_mul_pos_right hy
    ((inv_pos.mpr hl).trans_le (c.facing.bounds _ hp).1).le
  change dev.pullbackTimePairing (Φ ∘ c.patch d) q (flat v) < 0
  rw [pullbackTimePairing_comp_of_compatible dev W.compatible_chart W.chart.open_target
    Subset.rfl W.eq_symm_on_target ht hf,derivative_column hf]
  exact (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
    W.chart.open_target Subset.rfl W.eq_symm_on_target ht
    (W.spatial_posDef _ hp) (W.t_future_increasing _ hp) hc).mpr hx

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
