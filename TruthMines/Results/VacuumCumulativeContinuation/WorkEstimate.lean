module

public import TruthMines.Results.VacuumCumulativeContinuation.Bounds
public import TruthMines.Results.VacuumCumulativeContinuation.DivergenceIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Bounds with one deformation factor and no loss from spatial rotation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {X Y : Pair} {x y z : ℝ} {u : Triple}

theorem Caps.work_le (hx : Caps X x) (hy : Caps Y y) (a : Idx) :
    |work X Y a| ≤ 18*x*y := by
  cases a using Fin.cases with
  | zero => exact (bound_add (hx.left.inn_le hy.left)
      (hx.right.inn_le hy.right)).trans_eq (by ring)
  | succ i =>
    simp only [work,Fin.cases_succ,abs_neg]
    refine (sum_abs3 fun j => bound_add (hy.left.cross_le hx.right i j)
      (hx.left.cross_le hy.right i j)).trans ?_
    nlinarith only [mul_nonneg hx.left.nonneg hy.left.nonneg]

theorem Caps.flow_le (hx : Caps X x) (a : Idx) : |flow X a| ≤ 9*x^2 := by
  rw [flow,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hx.work_le hx a]

theorem Caps.cubic_le (hx : Caps X x) : |cubic X| ≤ 108*x^3 :=
  (bound_add (hx.left.cycle_le hx.left hx.left)
    (bound_mul (le_of_eq (by norm_num : |(3:ℝ)| = 3))
      (hx.left.cycle_le hx.right hx.right))).trans_eq (by ring)

theorem Caps.change_le (hx : Caps X x) (hy : Caps Y y) :
    |changeCubic X Y| ≤ 324*y*x^2 :=
  (bound_mul (le_of_eq (by norm_num : |(3:ℝ)| = 3))
    (bound_add (bound_add (bound_add (hy.left.cycle_le hx.left hx.left)
      (hy.left.cycle_le hx.right hx.right)) (hy.right.cycle_le hx.left hx.right))
      (hy.right.cycle_le hx.right hx.left))).trans_eq (by ring)

theorem Caps.tilt_le (hx : Caps X x) (hu : ∀ j, |u j| ≤ z) :
    Caps (tilt u X) (4*z*x) := by
  refine ⟨hx.right.spin_le hu,fun i j => ?_⟩
  simp only [tilt,Pi.neg_apply,abs_neg]
  exact hx.left.spin_le hu _ _

theorem generator_le (hu : ∀ j, |u j| ≤ z) (a b : Idx) : |generator 0 u a b| ≤ z := by
  have hz := (abs_nonneg _).trans (hu 0)
  fin_cases a <;> fin_cases b <;> simp [generator,hu,hz]

theorem Caps.cost_le (hx : Caps X x) (hu : ∀ j, |u j| ≤ z) (a : Idx) :
    |cost X u a| ≤ 108*z*x^2 :=
  (bound_add (hx.work_le (hx.tilt_le hu) a) (sum_abs4 fun b =>
    bound_mul (generator_le hu b a) (hx.flow_le b))).trans_eq (by ring)

theorem Caps.volume_le (hx : Caps X x) (hu : ∀ j, |u j| ≤ z) (a : Idx) :
    |volumeCost X u a| ≤ 216*z*x^3 :=
  (bound_mul (generator_le hu 0 a) (bound_mul (le_of_eq (by norm_num : |(2:ℝ)| = 2))
    hx.cubic_le)).trans_eq (by ring)

theorem spectrum_le {D : Idx → Pair} (hd : ∀ d, Caps (D d) y)
    (hu : ∀ j, |u j| ≤ z) (a : Idx) : |spectrumCost D u a| ≤ 720*z*y^2 := by
  unfold spectrumCost
  simp_rw [work_mix]
  exact (bound_add (sum_abs4 fun d => sum_abs4 fun b =>
    bound_mul (generator_le hu d b) ((hd d).work_le (hd b) a))
      (sum_abs4 fun d => (hd d).cost_le hu a)).trans_eq (by ring)

theorem errors_le {D : Idx → Pair} {b : Idx → Triple} (hx : Caps X x)
    (hd : ∀ d, Caps (D d) y) (hb : ∀ a j, |b a j| ≤ z) :
    |errors X D b| ≤ 2880*z*y^2 + 3456*z*x^3 := by
  unfold errors
  exact (bound_add (bound_add (sum_abs4 fun a => spectrum_le hd (hb a) a)
    (sum_abs4 fun a => hx.volume_le (hb a) a))
    (bound_mul (le_of_eq (by norm_num : |(2:ℝ)| = 2))
      (hx.change_le (hx.tilt_le (hb 0))))).trans_eq (by ring)

end TruthMines.Results.VacuumCumulativeContinuation
