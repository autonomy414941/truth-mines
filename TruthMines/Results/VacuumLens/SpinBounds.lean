module

public import TruthMines.Results.VacuumLens.RightSpin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict lower bound for the opposite spin
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

private theorem spinFloor {T b s q k : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hb : 0 < b)
    (hq : 1 < q) (hperiod : s^2 ≤ (1-s)*(q^2-1))
    (ht : q^2*b ≤ T)
    (h : (q^2-1+s)*k^2 + (q*(T+s*b)-k)^2 ≤
      (q^2-1+s)*(T*(T+s*b))) :
    b < k := by
  by_contra! hc
  have h₀ : 0 < q := by linarith
  have h₁ : (q^2+s)*b ≤ q*(T+s*b) := by
    have ht' : (q^2+s)*b ≤ T+s*b := by linarith only [ht]
    exact ht'.trans (le_mul_of_one_le_left
      ((show 0 < (q^2+s)*b by positivity).le.trans ht') hq.le)
  have h₂ : (q^2-1+s)*b^2 + (q*(T+s*b)-b)^2 ≤
      (q^2-1+s)*(T*(T+s*b)) := by
    have hu : 0 ≤ 2*q*(T+s*b) - (q^2+s)*(k+b) := by
      linarith only [h₁, mul_le_mul_of_nonneg_left hc (show 0 ≤ q^2+s by positivity)]
    linarith only [h, mul_nonneg (sub_nonneg.mpr hc) hu]
  have hd : 0 ≤ ((1-s)*(q^2-1)-s^2+(q-1)^2)*b*(T-q^2*b) :=
    mul_nonneg (mul_nonneg (add_nonneg (sub_nonneg.mpr hperiod)
      (sq_nonneg _)) hb.le) (sub_nonneg.mpr ht)
  have hm : 0 < (q^2+s)*(q-1)^2*b^2 := by
    have := sub_pos.mpr hq
    positivity
  linarith only [h₂, hd, hm, mul_nonneg (sub_nonneg.mpr hs₁.le) (sq_nonneg (T-q^2*b))]

namespace Exterior
variable {e : Exterior}

theorem Regular.right_large (p : e.Regular) :
    e.B.r^2 ≤ (1-e.B.r)*(e.B.p^2-1) := by
  have h := p.right.lower p.left
  have h' := mul_le_mul_of_nonneg_right p.orientation (p.right.u_pos p.left).le
  unfold Chain.u at h h'
  linarith only [h,h',p.orientation]

theorem Regular.right_gt (p : e.Regular) : 1 < e.B.p^2 := by
  have hl := p.right.lapse_lt p.left.toMoments p.length
  exact sub_pos.mp (pos_of_mul_pos_right
    ((sq_pos_of_pos p.right.pos).trans_le p.right_large) (sub_nonneg.mpr hl.le))

theorem Regular.tip_le (p : e.Regular) :
    e.B.tip/e.B.r ≤ e.B.energy := by
  have hr := p.right.pos
  have ht := p.length.trans_lt p.right.separated
  have h := p.right.energy_lower p.length
  exact le_trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right ht.le p.right_gt.le) hr.le) h

theorem Regular.energy_pos (p : e.Regular) : 0 < e.B.energy :=
  (div_pos (p.length.trans_lt p.right.separated) p.right.pos).trans_le p.tip_le

theorem Regular.spin_gt (p : e.Regular) :
    e.B.tip/e.B.r < |e.B.spin| := by
  have hr := p.right.pos
  have hs := p.right.lapse_lt p.left.toMoments p.length
  have ht := p.length.trans_lt p.right.separated
  have hc := add_pos p.energy_pos ht
  have hq : 1 < |e.B.p| := by nlinarith [sq_abs e.B.p,p.right_gt,abs_nonneg e.B.p]
  refine spinFloor (T := e.B.energy) hr hs (div_pos ht hr) hq
    (by rw [sq_abs]; exact p.right_large) ?_ ?_
  · rw [sq_abs,← mul_div_assoc,mul_comm]
    exact p.right.energy_lower p.length
  rw [sq_abs,sq_abs,mul_div_cancel₀ _ hr.ne']
  have h₁ : (|e.B.p| * (e.B.energy+e.B.tip)-|e.B.spin|)^2 ≤
      (e.B.p*(e.B.energy+e.B.tip)-e.B.spin)^2 := by
    have hm := abs_sub_abs_le_abs_sub (e.B.p*(e.B.energy+e.B.tip)) e.B.spin
    rw [abs_mul,abs_of_pos hc] at hm
    have hn := abs_sub_abs_le_abs_sub e.B.spin (e.B.p*(e.B.energy+e.B.tip))
    rw [abs_mul,abs_of_pos hc,abs_sub_comm] at hn
    rw [← sq_abs (_-_)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [hn],hm⟩) 2).trans
      (sq_abs _).le
  have h₂ := p.right.spin_control p.left p.length
  unfold Chain.u at h₂
  linarith only [h₁,h₂]

theorem Regular.spin_le_sq (p : e.Regular) :
    e.B.spin^2 ≤ e.B.energy^2 := by
  have hr := p.right.pos
  have ht := p.energy_pos
  have htip : e.B.tip ≤ e.A.r*e.B.energy := by
    have hx := (div_le_iff₀ hr).mp p.tip_le
    linarith only [hx, mul_le_mul_of_nonneg_right p.orientation ht.le]
  have h₁ := p.right.spin_ceiling p.left p.length
  have hu := sub_nonneg.mpr (p.left.lapse_lt p.far p.length).le
  linarith only [h₁, mul_le_mul_of_nonneg_left htip (mul_nonneg hu ht.le),
    sq_nonneg (e.A.r*e.B.energy)]

end Exterior

end TruthMines.Results.VacuumLens
