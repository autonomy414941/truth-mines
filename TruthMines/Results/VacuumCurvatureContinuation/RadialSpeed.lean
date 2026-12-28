module

public import TruthMines.Results.VacuumCurvatureContinuation.Control
public import TruthMines.Results.VacuumCurvatureContinuation.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Speed and connection bounds on a ray -/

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
namespace Radial

theorem op_le {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : X →L[ℝ] Y} {x : X} {A B : ℝ}
    (ha : ‖L‖ ≤ A) (hb : ‖x‖ ≤ B) : ‖L x‖ ≤ A*B :=
  (L.le_opNorm x).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

namespace Holds

variable {g : Tensor} {E : Tetrad} {R Λ M s : ℝ} {f : Family g E} {u : V}

theorem matrix (h : Holds f R u) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f.mat (s,u)‖ ≤ 2 := by
  have he := norm_sub_norm_le (f.mat (s,u)) 1
  rw [norm_one] at he
  linarith [h.near s hs]

theorem vel (h : Holds f R u) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f.vel (s,u)‖ ≤ 2 * ‖shot u‖ := op_le (h.matrix hs) le_rfl

theorem speed_bound (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖diff axis f.pos (s,u)‖ ≤ 2*M*‖shot u‖ := by
  rw [Family.speed (h.ok s hs)]
  exact (op_le (c.lift _ (h.inCone s hs)) (h.vel hs)).trans_eq (by ring)

theorem radial_link (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f.link axis (s,u)‖ ≤ 2*M^2*‖shot u‖ :=
  (op_le (c.connection _ (h.inCone s hs)) (h.speed_bound c hs)).trans_eq (by ring)

theorem drift_matrix (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f.mat (s,u) - 1‖ ≤ 4*M^2*‖shot u‖ := by
  have hd (a) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => f.mat (t,u)) (-(f.link axis (a,u)).comp (f.mat (a,u))) a := by
    rw [Family.link,Family.speed (h.ok a ha)]
    exact (ContinuousLinearMap.snd ℝ V End).hasFDerivAt.comp_hasDerivAt a
      (f.rate a u (h.ok a ha))
  rw [← f.mat_zero u]
  refine travel hd (fun a ha => ?_) hs
  rw [norm_neg]
  exact ((f.link axis (a,u)).opNorm_comp_le _).trans
    ((mul_le_mul (h.radial_link c ha) (h.matrix ha) (norm_nonneg _) (by positivity)).trans_eq
      (by ring))

theorem drift_pos (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f.pos (s,u) - orig u‖ ≤ 2*M*‖shot u‖ := by
  rw [← f.pos_zero u]
  exact travel (f := fun t => f.pos (t,u)) (F := fun t => diff axis f.pos (t,u))
    (fun t _ => axis_rate (f.pos_diff (t,u))) (fun t ht => h.speed_bound c ht) hs

theorem variation (h : Holds f R u) (c : Control g E R Λ M) (hs : s ∈ Icc (0:ℝ) 1)
    (i : Parcel) : ‖diff i f.pos (s,u)‖ ≤ M * ‖f.X i (s,u)‖ := by
  conv_lhs => rw [← push_co c.data (h.inCone s hs) (diff i _ _)]
  exact op_le (c.lift _ (h.inCone s hs)) le_rfl

end Holds

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
