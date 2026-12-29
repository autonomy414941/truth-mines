module

public import TruthMines.Results.VacuumHarmonicContinuation.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Applying the two spatial interpolations to the same weight -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

theorem third_paid (hp : p ∈ u.region) (hd : 0 < depth p) :
    density u.g p * (u.W p * u.S p^3) ≤ u.E p := by
  have hy := mag_nn u.g 2 p
  have hs := mag_nn u.g 3 p
  have hz : 0 ≤ u.Z p := (u.weights hp hd).pos
  have he : 0 ≤ remainder u.g (u.Z p) p := by unfold remainder; positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left he) (u.W_nn p)) (density_nn u.g p)).trans (u.paid hp hd)

theorem remainder_paid (hp : p ∈ u.region) (hd : 0 < depth p) :
    density u.g p * (u.W p * remainder u.g (u.Z p) p) ≤ u.E p :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (pow_nonneg (mag_nn u.g 3 p) 3)) (u.W_nn p))
      (density_nn u.g p)).trans (u.paid hp hd)

theorem localized (ht : t ∈ u.timespan) :
    Localized u.g t u.W (frozen u.g u.σ u.j t) u.E := by
  have hv := u.at_time ht
  refine ⟨fun _ hx => u.plan.cover_reg u.geom (point_outer hv hx),
    fun _ hx => u.plan.frozen_reg u.geom (u.member ht hx),
    fun om => ?_,onBall.of_cont (allowance_cont u.geom u.C u.σ u.A)
      (fun _ hx => point_outer hv hx),?_⟩
  · simp [W,cover,depth_rim hv.2]
  intro x hx
  have hp := u.member ht (Metric.ball_subset_closedBall hx)
  have hd := depth_pos hv.2 hx
  exact ⟨_,u.weights hp hd,u.remainder_paid hp hd⟩

theorem Q_slice (ht : t ∈ u.timespan) :
    cut t u.Q ≤ spatialK u.Λ * (cut t u.P + cut t u.E) := by
  refine le_trans ?_ ((u.localized ht).control_Q u.geom (u.at_time ht))
  exact (cut_eq (f := u.Q) (k := sizeQ u.g u.W (frozen u.g u.σ u.j t))
    (fun _ _ => rfl)).le

theorem P_slice (ht : t ∈ u.timespan) :
    cut t u.P ≤ 16*energyK u.Λ^2*trackK u.Λ*cut t u.M + midK u.Λ*cut t u.E :=
  (u.localized ht).control_P u.geom (u.at_time ht)

theorem E_slice (ht : t ∈ u.timespan) :
    cut t u.E ≤ allowanceK u.R u.C u.Λ u.σ*u.A^7 :=
  u.bounds.allowance_total u.geom (u.at_time ht) u.plan.pos u.cap.pos

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
