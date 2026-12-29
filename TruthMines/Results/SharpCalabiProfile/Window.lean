/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpCalabiProfile.Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpCalabiProfile
noncomputable section

theorem ray_open (r : ℝ) : IsOpen (ray r) :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const)

theorem ray_between {r x y : ℝ} (hr : 0 ≤ r) (hx : x ∈ ray r) (hy : y ∈ ray r) :
    Icc x y ⊆ ray r :=
  fun _ ht => ⟨hx.1.trans_le ht.1, (mul_le_mul_of_nonneg_left ht.2 hr).trans_lt hy.2⟩

structure Window where
  r : ℝ
  a : ℝ
  b : ℝ
  hr : 0 ≤ r
  ha : 0 < a
  hab : a < b
  hb : r * b < 1

namespace Window

variable (w : Window)

def band := Icc w.a w.b
def h := 1 + w.r * (w.b - w.a)
def A := w.a * (1 - w.r * w.b)
def B := w.b * (1 - w.r * w.a)
def p := √(w.b * (w.b - w.a) * (1 - w.r * w.a))
def P (x : ℝ) := 2 * w.b * x - w.h * x ^ 2 - w.a * w.b
def v (x : ℝ) := w.b - w.h * x
def m (x : ℝ) := w.p / w.P x
def u (x : ℝ) := w.v x / w.P x

theorem apos : 0 < 1 - w.r * w.a :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left w.hab.le w.hr).trans_lt w.hb)
theorem bpos : 0 < 1 - w.r * w.b := sub_pos.mpr w.hb
theorem b_pos : 0 < w.b := w.ha.trans w.hab
theorem atA : w.a ∈ w.band := left_mem_Icc.mpr w.hab.le
theorem atB : w.b ∈ w.band := right_mem_Icc.mpr w.hab.le
theorem sub : w.band ⊆ ray w.r :=
  ray_between w.hr ⟨w.ha, sub_pos.mp w.apos⟩ ⟨w.b_pos, w.hb⟩
theorem h_pos : 0 < w.h := add_pos_of_pos_of_nonneg one_pos
  (mul_nonneg w.hr (sub_nonneg.mpr w.hab.le))
theorem A_pos : 0 < w.A := mul_pos w.ha w.bpos
theorem B_pos : 0 < w.B := mul_pos w.b_pos w.apos
theorem BA : w.B - w.A = w.b - w.a := by unfold A B; ring
theorem p_pos : 0 < w.p :=
  Real.sqrt_pos.2 (mul_pos (mul_pos w.b_pos (sub_pos.2 w.hab)) w.apos)
theorem p_sq : w.p ^ 2 = w.B * (w.b - w.a) := by
  unfold p B
  rw [sq_sqrt (mul_pos (mul_pos w.b_pos (sub_pos.2 w.hab)) w.apos).le]
  ring

theorem P_left (x : ℝ) : w.P x - x * w.v x = w.b * (x - w.a) := by
  unfold P v; ring

theorem P_right (x : ℝ) :
    (1 - w.r * x) * w.v x + w.r * w.P x = (1 - w.r * w.a) * (w.b - x) := by
  unfold P v h; ring

theorem P_pos {x : ℝ} (hx : x ∈ w.band) : 0 < w.P x := by
  have h₁ := w.sub hx
  rw [show w.P x = (1 - w.r * x) * (w.b * (x - w.a)) +
      x * ((1 - w.r * w.a) * (w.b - x)) by
    rw [← w.P_left, ← w.P_right]; ring]
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h, sub_self, mul_zero, mul_zero, zero_add]
    exact mul_pos w.ha (mul_pos w.apos (sub_pos.mpr w.hab))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.2 h₁.2) (mul_pos w.b_pos (sub_pos.2 h)))
      (mul_nonneg h₁.1.le (mul_nonneg w.apos.le (sub_nonneg.2 hx.2)))

theorem m_pos {x : ℝ} (hx : x ∈ w.band) : 0 < w.m x := div_pos w.p_pos (w.P_pos hx)

theorem disc (x : ℝ) : w.h * w.P x = w.p ^ 2 - w.v x ^ 2 := by
  rw [w.p_sq]; unfold B P v h; ring

theorem bounds_v {x : ℝ} (hx : x ∈ w.band) :
    0 < w.p - w.v x ∧ 0 < w.p + w.v x := by
  have d := w.disc x
  have hp := mul_pos w.h_pos (w.P_pos hx)
  have hp' := w.p_pos
  constructor
  · by_contra! h
    nlinarith [sq_le_sq₀ hp'.le (show 0 ≤ w.v x by linarith) |>.mpr (by linarith)]
  · by_contra! h
    nlinarith [sq_le_sq₀ hp'.le (show 0 ≤ -w.v x by linarith) |>.mpr (by linarith)]

theorem dP (x : ℝ) : HasDerivAt w.P (2 * w.v x) x := by
  unfold P v
  convert (((hasDerivAt_id' x).const_mul (2 * w.b)).sub
    (((hasDerivAt_id' x).pow 2).const_mul w.h)).sub_const (w.a * w.b) using 1
  ring

theorem dv (x : ℝ) : HasDerivAt w.v (-w.h) x := by
  unfold v
  simpa using (((hasDerivAt_id' x).const_mul w.h).const_sub w.b)

theorem du {x : ℝ} (hx : x ∈ w.band) :
    HasDerivAt w.u (-(w.u x ^ 2) - w.m x ^ 2) x := by
  have hP := (w.P_pos hx).ne'
  convert (w.dv x).div (w.dP x) hP using 1
  · rfl
  · unfold u m
    field_simp
    linarith [w.disc x]

theorem u_smooth {x : ℝ} (hx : x ∈ w.band) : ContDiffAt ℝ ∞ w.u x := by
  have hp := (w.P_pos hx).ne'
  unfold u
  exact ContDiffAt.div (by unfold v; fun_prop) (by unfold P; fun_prop) hp

theorem m_cts : ContinuousOn w.m w.band :=
  continuousOn_const.div (fun x _ => (w.dP x).continuousAt.continuousWithinAt)
    (fun _ hx => (w.P_pos hx).ne')

theorem u_bounds {x : ℝ} (hx : x ∈ w.band) :
    -w.r / (1 - w.r * x) ≤ w.u x ∧ w.u x ≤ 1 / x := by
  have ht := w.sub hx
  unfold u
  rw [div_le_div_iff₀ (sub_pos.2 ht.2) (w.P_pos hx),
    div_le_div_iff₀ (w.P_pos hx) ht.1]
  constructor
  · nlinarith [w.P_right x, mul_nonneg w.apos.le (sub_nonneg.2 hx.2)]
  · nlinarith [w.P_left x, mul_nonneg w.b_pos.le (sub_nonneg.2 hx.1)]

end Window

end
end TruthMines.Results.SharpCalabiProfile
