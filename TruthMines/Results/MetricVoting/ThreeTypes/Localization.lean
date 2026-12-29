module

public import TruthMines.Results.MetricVoting.ThreeTypes.LocalSign
public import TruthMines.Results.MetricVoting.TwoLevel.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Any parameter triple beating the rational comparison is in the box -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open TwoLevel

structure Region (x y z : ℝ) : Prop where
  xlo : 0.210742 ≤ x
  xhi : x ≤ 0.211142
  ylo : 0.201274 ≤ y
  yhi : y ≤ 0.201674
  zlo : 0.120647 ≤ z
  zhi : z ≤ 0.121047

variable {x y z v a b c : ℝ}

private theorem clear (p : Point x y z v 0 a b c) (m l : ℝ) :
    form m l 0 x y z v 0 = 2*(1-x)*(z+v) *
      (m*(1-z-(x-z)*a-(y-z)*b) - l*(1-x^2-y^2-z^2)) := by
  have he : y+z+v = 1-x := by linarith [p.total]
  have ha := p.ea
  have hb := p.eb
  simp only [zero_mul,add_zero] at ha hb
  simp only [form,p.total,he,one_mul,one_pow,mul_zero,zero_mul,add_zero,sub_zero,← ha,← hb]
  ring

private theorem close {x n : ℝ} (h : (1000000*x-n)^2 < (200:ℝ)^2) :
    n-200 ≤ 1000000*x ∧ 1000000*x ≤ n+200 := by
  have he := abs_lt_of_sq_lt_sq' h (by norm_num)
  constructor <;> linarith

theorem localize (p : Point x y z v 0 a b c)
    (h : 1.11263537*(1-z-(x-z)*a-(y-z)*b) < 1-x^2-y^2-z^2) : Region x y z := by
  have sign := local_sign p.vn p.zp.le p.zy p.yx
  rw [clear p,p.total,show y+z+v=1-x by linarith [p.total]] at sign
  obtain ⟨he,ht⟩ := p.pos
  have neg : penalty x y z 1 < 0 := by
    by_contra! h'
    have hpos : 0 < (1-x)*(z+v) := by positivity
    linarith only [sign,mul_nonneg hpos.le h',mul_lt_mul_of_pos_left h hpos]
  simp only [penalty,mul_one] at neg
  have xx := sq_nonneg (1000000*x-210942)
  have yy := sq_nonneg (1000000*y-201474)
  have zz := sq_nonneg (1000000*z-120847)
  have hx := close (x:=x) (n:=210942) (by linarith only [neg,yy,zz])
  have hy := close (x:=y) (n:=201474) (by linarith only [neg,xx,zz])
  have hz := close (x:=z) (n:=120847) (by linarith only [neg,xx,yy])
  constructor <;> linarith only [hx,hy,hz]

end TruthMines.MetricVoting.ThreeTypes
