module

public import TruthMines.Results.VacuumCurvatureContinuation.FutureNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A new vacuum window with fixed ADM constants -/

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

theorem Width.side (hd : dilation r d) (he : slopeCost Λ M*T ≤ r/256)
    (ho : direct (wedge T r) (c.patch d)) (hq : q ∈ wedge T r)
    (v : Col) (hv : dotProduct v ((dev.pullbackMetric (Φ ∘ c.patch d) q).mulVec v) ≤ 0)
    (ht : dev.pullbackTimePairing (Φ ∘ c.patch d) q v < 0) :
    0 ≤ v 0 + ∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * v (spatialIdx4 i) := by
  have h := w.model W hd he hq
  have hx := (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev
    ((w.change hd).compatible W.compatible_chart ho)
    ((w.change hd).chart W.chart).open_target Subset.rfl (w.rep W hd)
    ((w.target W hd).symm ▸ hq) h.positive (w.temporal W hd he hq) hv).mp ht
  have hs : ‖space (vec v)‖ ≤ v 0 := (h.light (vec v) hv).trans_eq (abs_of_pos hx)
  linarith [probe_radial q v]

def Width.window [T2Space X] (hd : dilation r d) (he : slopeCost Λ M*T ≤ r/256)
    (ho : direct (wedge T r) (c.patch d)) (hs : 0 < S) (ht : S < T) :
    ShrinkingVacuumEndWindow4 dev S 4 (Φ ∘ c.patch d) where
  chart := (w.change hd).chart W.chart
  compatible_chart := (w.change hd).compatible W.compatible_chart ho
  cone_subset_target := by rw [w.target W hd]; exact cone_wedge ht c.size.pos
  eq_symm_on_target := w.rep W hd
  δ_base := r*S/16
  δ_base_pos := div_pos (mul_pos c.size.pos hs) (by norm_num)
  base_subset_target := by rw [w.target W hd]; exact base_wedge hs ht c.size.pos
  base_acausal := w.base W hd hs ht
  base_in_causal_future := fun _ hq => w.future W hd (base_wedge hs ht c.size.pos hq)
  t_future_increasing := fun _ hq => w.temporal W hd he (cone_wedge ht c.size.pos hq)
  spatial_posDef := fun _ hq => (w.model W hd he (cone_wedge ht c.size.pos hq)).positive
  lapse_bounds := fun _ hq => (w.model W hd he (cone_wedge ht c.size.pos hq)).clock
  spatial_metric_bounds := by
    intro q hq x
    have hh := (w.model W hd he (cone_wedge ht c.size.pos hq)).block x
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩
  shift_norm_le := fun _ hq => (w.model W hd he
    (cone_wedge ht c.size.pos hq)).drift.trans (by norm_num)
  lateral_outflow := fun _ hq _ => w.side W hd he ho (cone_wedge ht c.size.pos hq)

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
