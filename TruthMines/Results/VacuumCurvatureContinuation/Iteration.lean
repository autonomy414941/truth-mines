module

public import TruthMines.Results.VacuumCurvatureContinuation.Compensation
public import TruthMines.Results.VacuumCurvatureContinuation.Estimate
public import TruthMines.Results.VacuumCurvatureContinuation.FourthDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A contracting correction on each time slice -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

def pole : Col := Pi.single 0 1

@[simp] theorem pole_norm : ‖pole‖ = 1 := by simp [pole,Pi.norm_single]

def step (A : Gauge) (w : V → Col) (p : V) := pole - correct (action A w) p

def iter (A : Gauge) : ℕ → V → Col
  | 0 => fun _ => pole
  | i+1 => step A (iter A i)

/-- The gauge can be extended smoothly off a compact strip before iteration. -/
structure Control (A : Gauge) (t : ℝ) (a f : Space → ℝ) : Prop where
  neg : t < 0
  reg : ContDiff ℝ 1 A
  cont : ContinuousOn a ball
  curvature : ContinuousOn f ball
  maj : ∀ x ∈ ball, ‖A (location t x)‖ ≤ a x
  sign : ∀ x ∈ ball, 0 ≤ f x
  field_le : ∀ x ∈ ball, ∀ v u : V,
    ‖field A (location t x) v u‖ ≤ f x * ‖v‖ * ‖u‖
  small : 512 * lineCost * (-t) * four a ≤ 1

variable {A : Gauge} {t : ℝ} {a f : Space → ℝ} {x : Space}

theorem iter_reg (h : ContDiff ℝ 1 A) (n : ℕ) : ContDiff ℝ 1 (iter A n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact contDiff_const.sub (regular (action_smooth h ih))

theorem Control.positive (h : Control A t a f) (x : Space) (hx : x ∈ ball) : 0 ≤ a x :=
  (norm_nonneg (A (location t x))).trans (h.maj x hx)

theorem Control.contract (h : Control A t a f) (hx : x ∈ ball)
    {w : V → Col} {m : ℝ} (hm : 0 ≤ m) (hw : ∀ y ∈ ball, ‖w (location t y)‖ ≤ m) :
    ‖correct (action A w) (location t x)‖ ≤ m/32 := by
  have hs : ∀ y ∈ ball, ‖action A w (location t y)‖ ≤ m*a y := by
    intro y hy
    rw [mul_comm]
    exact (action_norm _ _ _).trans (mul_le_mul (h.maj y hy) (hw y hy)
      (norm_nonneg _) (h.positive y hy))
  refine (correct_le h.neg hx (h.cont.const_mul _) hs).trans ?_
  rw [four_scale a hm]
  linarith only [mul_le_mul_of_nonneg_right h.small hm]

theorem Control.near (h : Control A t a f) (n : ℕ) (hx : x ∈ ball) :
    ‖iter A n (location t x) - pole‖ ≤ 1/16 := by
  induction n generalizing x with
  | zero => rw [iter,sub_self,norm_zero]; norm_num
  | succ n ih =>
    have hm (y : Space) (hy : y ∈ ball) : ‖iter A n (location t y)‖ ≤ 2 := by
      have hl := norm_le_norm_sub_add (iter A n (location t y)) pole
      linarith [pole_norm, ih hy]
    rw [iter,step,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (h.contract hx (by norm_num) hm).trans_eq (by norm_num)

theorem Control.bound (h : Control A t a f) (n : ℕ) (x : Space) (hx : x ∈ ball) :
    ‖iter A n (location t x)‖ ≤ 2 := by
  have hl := norm_le_norm_sub_add (iter A n (location t x)) pole
  linarith [pole_norm,h.near n hx]

end Average

end TruthMines.Results.VacuumCurvatureContinuation
