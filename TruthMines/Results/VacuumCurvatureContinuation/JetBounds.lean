module

public import TruthMines.Results.VacuumCurvatureContinuation.InitialMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for label velocities and their derivatives -/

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

namespace Holds

variable {g : Tensor} {E : Tetrad} {R Λ M s : ℝ} {f : Family g E} {u : V}

variable {k : V}

theorem norm_from_sum (x y : Col) : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by
  simpa only [add_sub_cancel_right] using norm_sub_le (x+y) y

theorem primary (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : ‖k‖ ≤ 1) :
    ‖f.X (label k) (s,u)‖ ≤ 4*M ∧ ‖f.J (label k) (s,u)‖ ≤ 4*M := by
  have he := (h.first c hu hs k).1
  have hm := c.positive
  have hh := mul_le_of_le_one_right (by positivity : 0 ≤ 4*M) hk
  exact ⟨he.1.trans hh,he.2.trans hh⟩

theorem pos_k (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : ‖k‖ ≤ 1) :
    ‖diff (label k) f.pos (s,u)‖ ≤ M*(4*M) :=
  (h.variation c hs _).trans (mul_le_mul_of_nonneg_left (h.primary c hu hs hk).1 c.positive.le)

theorem link_k (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : ‖k‖ ≤ 1) :
    ‖f.link (label k) (s,u)‖ ≤ 4*M^3 :=
  (op_le (c.connection _ (h.inCone s hs)) (h.pos_k c hu hs hk)).trans_eq (by ring)

theorem vel_two (h : Holds f R u) (hu : short M u) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f.vel (s,u)‖ ≤ 2 := (h.vel hs).trans (by linarith [hu.1])

theorem vel_k (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : ‖k‖ ≤ 1) :
    ‖diff (label k) f.vel (s,u)‖ ≤ 4*M + 4*M^3*2 := by
  have he := (h.primary c hu hs hk).2
  rw [Family.J,Family.cov] at he
  exact (norm_from_sum _ _).trans (add_le_add he
    (op_le (h.link_k c hu hs hk) (h.vel_two hu hs)))

theorem curvature_k (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : ‖k‖ ≤ 1) :
    ‖f.curvatureTerm (label k) (s,u)‖ ≤ 2*M^3*(4*M) := by
  have hm := c.positive
  exact (h.force_le c hs _ (h.primary c hu hs hk).1).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) hu.1) (by positivity))

theorem potential_small (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f.potential (s,u)‖ ≤ 4*M^3*‖shot u‖ := by
  have hm := c.positive
  refine (tidal_estimate c (h.inCone s hs) (f.vel (s,u))).trans ?_
  rw [sq ‖f.vel _‖]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (h.vel hs) (h.vel_two hu hs)
    (norm_nonneg _) (by positivity)) (by positivity : 0 ≤ M^3)).trans_eq (by ring)

theorem potential_le (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) : ‖f.potential (s,u)‖ ≤ 4*M^3 := by
  have hm := c.positive
  exact (h.potential_small c hu hs).trans (mul_le_of_le_one_right (by positivity) hu.1)

end Holds

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
