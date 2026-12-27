module

public import TruthMines.Results.RingSpinMoments.Statement.Symbol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A null-pair rotation and its rescaled limit. -/
@[expose] public noncomputable section
open Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {x y : Vec} {r : ℂ}

lemma Dual.turn_left (h : Dual x y) (r : ℂ) : turn x y r x = r • x := by
  rw [turn, h.xx, h.xy, mul_zero, zero_smul, add_zero, mul_one, sub_smul, one_smul,
    add_sub_cancel]

lemma Dual.turn_right (h : Dual x y) (r : ℂ) : turn x y r y = r⁻¹ • y := by
  rw [turn, h.yy, dotProduct_comm y x, h.xy, mul_zero, zero_smul, add_zero, mul_one,
    sub_smul, one_smul, add_sub_cancel]

lemma turn_fixed {v : Vec} (hv : v ⬝ᵥ x = 0) (hw : v ⬝ᵥ y = 0) (r : ℂ) :
    turn x y r v = v := by simp [turn,hv,hw]

lemma extend_fixed {v : Vec} (hv : v ⬝ᵥ x = 0) (hw : v ⬝ᵥ y = 0) (r : ℂ) :
    extendTurn x y r (embed v) = embed v := by
  funext i
  cases i with
  | none => rfl
  | some i => exact congrFun (turn_fixed hv hw r) i

/-- Rescale the rotation by r, removing its pole at zero. -/
def scaled (x y : Vec) (a : Lifted) (r : ℂ) : Lifted :=
  r • a + (r*(r-1)*(spatial a ⬝ᵥ y)) • embed x +
    ((1-r)*(spatial a ⬝ᵥ x)) • embed y

lemma scaled_eq (x y : Vec) (a : Lifted) (hr : r ≠ 0) :
    scaled x y a r = r • extendTurn x y r a := by
  funext p
  cases p with
  | none => simp [scaled, embed, extendTurn]
  | some p =>
    simp only [scaled,extendTurn,turn,Pi.smul_apply,Pi.add_apply,smul_eq_mul,embed]
    change _ = r * (a (some p) + (r-1)*(spatial a ⬝ᵥ y)*x p +
      (r⁻¹-1)*(spatial a ⬝ᵥ x)*y p)
    field_simp

lemma scaled_zero (x y : Vec) (a : Lifted) :
    scaled x y a 0 = (spatial a ⬝ᵥ x) • embed y := by simp [scaled]

lemma scaled_continuous (x y : Vec) (a : Lifted) : Continuous (scaled x y a) := by
  unfold scaled
  exact ((continuous_id.smul continuous_const).add
    (((continuous_id.mul (continuous_id.sub continuous_const)).mul continuous_const).smul
      continuous_const)).add
    (((continuous_const.sub continuous_id).mul continuous_const).smul continuous_const)

end Kelvin

end TruthMines.Results.RingSpinMoments
