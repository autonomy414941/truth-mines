module

public import TruthMines.Results.MetricVoting.TwoLevel.Projection
import TruthMines.Results.MetricVoting.TwoLevel.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Excluding impossible lower-bound parameters

The split between k ≤ 2 and k ≥ 3 permits two fixed rational comparisons.
In the first case move to r = 1/2, in the second to r = 0. Decreasing r
preserves a violation and only makes the condition a+b+c ≥ 1 harder.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

variable {x y z v r a b c D : ℝ}

theorem lower_small (hr : 0 ≤ r) (hr' : r ≤ 1) (h : Family r D) : 2.0495 < D := by
  have w : Weights 0.33 0.316 0.226 0.128 r :=
    ⟨hr,by linarith,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨a,b,c,p⟩ := w.point
  have ha := p.ea
  have hb := p.eb
  have hc := p.ec
  have H := p.apply_family h (by linarith)
  apply lt_of_mul_lt_mul_right _ p.denom.le
  linarith

private theorem lower_large (hr : 0 ≤ r) (hr' : r ≤ 1/3) (h : Family r D) :
    2.072 < D := by
  have w : Weights 0.288 0.275 0.189 0.248 r :=
    ⟨hr,by linarith,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨a,b,c,p⟩ := w.point
  have ha := p.ea
  have hb := p.eb
  have hc := p.ec
  have H := p.apply_family h (by linarith)
  apply lt_of_mul_lt_mul_right _ p.denom.le
  linarith

theorem lower_decimal (h : Family 0 D) : 2.11263537 < D := by
  have w : Weights 0.210942 0.201474 0.120847 0.466737 0 :=
    ⟨le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨a,b,c,p⟩ := w.point
  have ha := p.ea
  have hb := p.eb
  have hc := p.ec
  have H := p.apply_family h (by linarith)
  apply lt_of_mul_lt_mul_right _ p.denom.le
  linarith

private theorem from_sign (p : Point x y z v r a b c) (m l j : ℝ)
    (sg : 0 ≤ form m l j x y z v (r*v)) :
    0 ≤ m*(1-z-(x-z)*a-(y-z)*b) - l*(2*(1-x)*(1-a)) - j*(1-a-b-c) := by
  have he : y+z+v = 1-x := by linarith [p.total]
  have hy : v*(r*v) = r*v^2 := by ring
  have eq : form m l j x y z v (r*v) =
      2*(1-x)*(z+v) * (m*(1-z-(x-z)*a-(y-z)*b) -
        l*(2*(1-x)*(1-a)) - j*(1-a-b-c)) := by
    simp only [form,p.total,he,one_mul,one_pow,hy,← p.ea,← p.eb]
    linear_combination -j*(1-x)*p.ec - l*(2*(1-x)*(z+v))*p.ea
  obtain ⟨he',ht⟩ := p.pos
  exact nonneg_of_mul_nonneg_right (eq ▸ sg) (by positivity)

theorem upper_decimal : Family 0 2.11263538 := by
  intro x y z v a b c hv hz hu hy hx ht _ _ _ _ _ _ ha hb hc
  have p : Point x y z v 0 a b c := ⟨⟨le_rfl,hu,hv,hz,hy,hx,ht⟩,ha,hb,hc⟩
  have H := from_sign p 111263538 100000000 0
    (by rw [zero_mul]; exact numeric_sign hv hz.le hy hx)
  rw [p.mean]
  linarith

private theorem half_bound (p : Point x y z v (1/2) a b c)
    (hd : 2.0495 < D) (hbad : a+b+c < 1) :
    2*(1-x)*(1-a) ≤ (D-1)*(1-z-(x-z)*a-(y-z)*b) := by
  have h := from_sign p 10495 10000 870 (by
    rw [show (1:ℝ)/2*v = v/2 by ring]
    exact half_sign p.vn (by linarith [p.rv]) p.zy p.yx)
  have hh := mul_lt_mul_of_pos_right hd p.denom
  linarith

private theorem diffuse_bound (p : Point x y z v 0 a b c)
    (hd : 2.072 < D) (hbad : a+b+c < 1) :
    2*(1-x)*(1-a) ≤ (D-1)*(1-z-(x-z)*a-(y-z)*b) := by
  have h := from_sign p 1072 1000 209
    (by rw [zero_mul]; exact diffuse_sign p.vn p.zp.le p.zy p.yx)
  have hh := mul_lt_mul_of_pos_right hd p.denom
  linarith

theorem family_envelope (h : Family r D) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (range : 1/2 ≤ r ∨ r ≤ 1/3) : Envelope r D := by
  have hd := lower_small hr hr' h
  intro x y z v a b c p
  rcases le_or_gt 1 (a+b+c) with hok | hbad
  · exact p.apply_family h hok
  by_contra! hlt
  rcases range with hsmall | hlarge
  · obtain ⟨d,f,g,q⟩ := (p.reduce (by norm_num) hsmall).point
    obtain ⟨h₁,h₂,h₃⟩ := p.ordered q hsmall
    exact (p.propagate q hsmall (by linarith) hlt).not_ge (half_bound q hd (by linarith))
  · obtain ⟨d,f,g,q⟩ := (p.reduce le_rfl hr).point
    obtain ⟨h₁,h₂,h₃⟩ := p.ordered q hr
    exact (p.propagate q hr (by linarith) hlt).not_ge
      (diffuse_bound q (lower_large hr hlarge h) (by linarith))

end TruthMines.MetricVoting.TwoLevel
