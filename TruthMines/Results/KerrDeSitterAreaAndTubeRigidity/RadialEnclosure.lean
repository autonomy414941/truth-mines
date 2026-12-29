module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.VietaChart
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.DyadicSoundness
import Mathlib.Tactic

/-! # Both compactified radial branches are enclosed by the interval tests -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace Radial

/-- Uniform bounded root for the region not already controlled by the large-field estimate. -/
theorem bounded_root {p a h x t R : ℝ} (c : Chart p a h x t R) (rr : R≤4) :
    0 < lead p a ∧ t≤32 := by
  have hp := c.p_pos
  have pp : p^2 ≤ 1 := by simpa using pow_le_pow_left₀ c.p_pos.le c.p_lt.le 2
  have ppp : p^3≤1 := by
    calc p^3 = p^2*p := by ring
         _ ≤ 1*1 := mul_le_mul pp c.p_lt.le c.p_pos.le (by norm_num)
         _ = 1 := by norm_num
  have aa : a^2≤1 := by simpa using pow_le_pow_left₀ c.a_nonneg c.a_lt.le 2
  have ap := sq_nonneg a
  have p2 := sq_nonneg p
  have fl : 3 ≤ lead p a := by
    unfold lead
    linarith [mul_nonneg (mul_nonneg ap p2) (show 0≤2-p by linarith [c.p_lt.le])]
  have nl : 0≤denom p a := by unfold denom; positivity
  have nu : denom p a ≤4 := by
    unfold denom
    have ht := mul_le_mul (by linarith only [aa] : 1+a^2≤2) pp p2 (by norm_num : (0:ℝ)≤2)
    linarith [c.p_lt.le]
  have gl : -3 ≤ tail p a := by
    unfold tail
    have e := mul_nonneg (mul_nonneg ap c.p_pos.le)
      (show 0≤3+2*p+p^2*(1+a^2) by positivity)
    linarith [c.p_lt.le]
  have nr : denom p a *R≤16 := by calc
    _ ≤ denom p a*4 := mul_le_mul_of_nonneg_left rr nl
    _ ≤ 16 := by linarith
  refine ⟨by linarith, ?_⟩
  by_contra! contra
  have e := c.radial
  nlinarith only [e,gl,mul_nonneg (sub_nonneg.mpr fl) (sq_nonneg t),
    mul_nonneg (sub_nonneg.mpr nr) c.t_pos.le, mul_pos (sub_pos.mpr contra) (show 0<3*t+32 by linarith)]

end Radial
namespace Enclosure

def selected (plus : Bool) (b d : ℝ) : ℝ :=
  if plus then b+Real.sqrt d else b-Real.sqrt d

theorem rootRange_sound {fi gi bi di : I} {f g b t : ℝ} {plus : Bool}
    (hf : fi.Holds f) (hg : gi.Holds g) (hb : bi.Holds b)
    (hd : di.Holds (b^2-f*g)) (dpos : 0 ≤ b^2-f*g) (flow : 0 < fi.lo)
    (ht0 : 0≤t) (ht : t≤32) (h : t=selected plus b (b^2-f*g)/f) :
    (rootRange plus fi gi bi di).Holds t := by
  let D := b^2-f*g
  let s : ℝ := if plus then Real.sqrt D else -(Real.sqrt D)
  let u := I.smul (if plus then 1 else -1) di.root
  have hu : u.Holds s := by
    cases plus
    · simpa [u,s,D] using I.holds_smul (I.holds_root hd dpos) (-1)
    · simpa [u,s,D] using I.holds_smul (I.holds_root hd dpos) 1
  have ss : s^2=b^2-f*g := by cases plus <;> simpa [s,D] using Real.sq_sqrt dpos
  have ht' : t=(b+s)/f := by cases plus <;> simpa [s,selected,D,sub_eq_add_neg] using h
  have fpos' : (0:ℝ)<fi.lo := by exact_mod_cast flow
  have fpos : 0<f := by nlinarith only [hf.1, fpos']
  have prod : t*(b-s)=g := by
    have eq := (eq_div_iff fpos.ne').mp ht'
    apply (mul_left_cancel₀ fpos.ne' : f*_ = f*_ → _)
    linear_combination (b-s)*eq - ss
  let k := I.meet ⟨0,32*scale⟩ ((bi.add u).quot fi)
  have hk : k.Holds t := by
    apply I.holds_meet
    · change ((0:ℤ):ℝ) ≤ S*t ∧ S*t ≤ (((32*scale:ℤ)):ℝ)
      norm_num [scale]; constructor <;> linarith
    · rw [ht']; exact I.holds_quot (I.holds_add hb hu) hf flow
  have other := I.holds_sub hb hu
  unfold rootRange
  change (if 0 < (bi.sub u).lo then k.meet (gi.quot (bi.sub u))
    else if (bi.sub u).hi < 0 then k.meet (gi.neg.quot (bi.sub u).neg) else k).Holds t
  split
  next hi =>
    have lc : (0:ℝ)<(bi.sub u).lo := by exact_mod_cast hi
    have hp : 0<b-s := by nlinarith only [other.1,lc]
    exact I.holds_meet hk (by rw [(eq_div_iff hp.ne').2 prod]; exact I.holds_quot hg other hi)
  next hi =>
    split
    next hupp =>
      have lc : ((bi.sub u).hi:ℝ)<0 := by exact_mod_cast hupp
      have hp : 0< -(b-s) := by nlinarith only [other.2,lc]
      have ih : 0 < (bi.sub u).neg.lo := by change 0 < -_; omega
      have e : t=(-g)/(-(b-s)) := (eq_div_iff hp.ne').2 (by linear_combination -prod)
      exact I.holds_meet hk (by rw [e]; exact I.holds_quot (I.holds_neg hg) (I.holds_neg other) ih)
    next => exact hk

end Enclosure
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
