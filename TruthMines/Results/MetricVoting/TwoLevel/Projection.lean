module

public import TruthMines.Results.MetricVoting.TwoLevel.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projecting a dual witness to the three parameters of equation (3)

Let M be the least mean weight ahead of a candidate and G the mean weight
of the favorite. The largest two weights are x and y. The bounds on G from
one and two columns are affine functions of M. They meet where a+b = 1,
at which point the distortion factor is at most two. A strict violation must
therefore persist along the second line as M increases to its moment bound.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

variable {x y z v D r a b c : ℝ}

/-- The simplified upper-bound condition, before requiring realizability. -/
def Envelope (r D : ℝ) : Prop :=
  ∀ x y z v a b c : ℝ, Point x y z v r a b c →
    2*(1-x)*(1-a) ≤ (D-1)*(1-z-(x-z)*a-(y-z)*b)

private theorem crossing {s : ℝ} (hd : 2 ≤ D)
    (ht : x+y+z+v = 1) (he : (1+(z+v))*s = 1-x) (hx : x < 1) (hy : y ≤ x) :
    2*(1-x)*(1-s) ≤ (D-1)*(1-y-(x-y)*s) := by
  have hp : 0 < 1+(z+v) := by linarith
  have hs₁ : s ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have hpos : 0 ≤ 1-y-(x-y)*s := by
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hy) hs₁]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ D-1 by linarith) hpos)
  apply le_of_mul_le_mul_left _ hp
  linear_combination sq_nonneg (x-y) - (2*(1-x)-(x-y))*he + (1+y-2*x)*ht

private theorem to_left {s A : ℝ}
    (hd : 2 ≤ D) (ht : x+y+z+v = 1) (hx : x < 1) (hy : y ≤ x)
    (he : (1+(z+v))*s = 1-x)
    (ha : A ≤ 1) (hh : (D-1)*(1-y-(x-y)*A) < 2*(1-x)*(1-A)) : A < s := by
  have h := crossing hd ht he hx hy
  by_contra! hle
  have h₀ : 0 < 1-s := by nlinarith
  have h₁ : 0 ≤ (D-1)*(1-x) := by
    have := sub_nonneg.mpr (show 1 ≤ D by linarith)
    positivity
  have h₂ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha)
  have h₃ := mul_nonneg (sub_nonneg.mpr hle) h₁
  linarith only [h₂,h₃,mul_lt_mul_of_pos_left hh h₀]

private theorem extend {s A B : ℝ}
    (hd : 2 ≤ D) (ht : x+y+z+v = 1) (hx : x < 1) (hy : y ≤ x)
    (he : (1+(z+v))*s = 1-x)
    (hp : 0 < z+v) (ha : A < s) (hb : (z+v)*B = A-y)
    (hh : (D-1)*(1-z-(x-z)*A-(y-z)*B) < 2*(1-x)*(1-A))
    (ha' : a ≤ A) (hb' : (z+v)*b = a-y) :
    (D-1)*(1-z-(x-z)*a-(y-z)*b) < 2*(1-x)*(1-a) := by
  have h := crossing hd ht he hx hy
  have rel : (z+v)*(1-s) = s-y := by linarith
  have hsum : (s-a)*B = (s-A)*b+(A-a)*(1-s) := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination (s-a)*hb - (s-A)*hb' - (A-a)*rel
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha')
  have h₂ := mul_lt_mul_of_pos_left hh (sub_pos.mpr (ha' |>.trans_lt ha))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ha.le)
  linear_combination h₂ + h₁ + ((D-1)*(y-z))*hsum

/-- Decreasing the second moment in an ordered block preserves a strict
violation of the second affine bound. -/
theorem Point.propagate (p : Point x y z v r a b c)
    {s d f g : ℝ} (q : Point x y z v s d f g) (hs : s ≤ r) (hd : 2 ≤ D)
    (hh : (D-1)*(1-z-(x-z)*a-(y-z)*b) < 2*(1-x)*(1-a)) :
    (D-1)*(1-z-(x-z)*d-(y-z)*f) < 2*(1-x)*(1-d) := by
  obtain ⟨he,hp⟩ := p.pos
  have hx : x < 1 := by linarith
  let u := (1-x)/(1+(z+v))
  have heq : (1+(z+v))*u = 1-x := mul_div_cancel₀ _ (by positivity)
  have hlt : a < u := by
    by_contra! h
    obtain ⟨_,ha,_,hb,_⟩ := p.bounds
    have h₁ : a+b = 1 := by
      apply le_antisymm (by linarith)
      apply le_of_mul_le_mul_left _ hp
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+(z+v) by linarith),p.total,p.link]
    have h₂ : u = a := by
      apply mul_left_cancel₀ (show 1+(z+v) ≠ 0 by positivity)
      linarith [p.total,p.link,congrArg (fun t => (z+v)*t) h₁]
    have H := crossing hd p.total heq hx p.yx
    rw [h₂] at H
    rw [show b = 1-a by linarith] at hh
    linarith
  exact extend hd p.total hx p.yx heq hp hlt p.link hh (p.ordered q hs).1 q.link

/-- A, U are respectively the frequency of the heaviest candidate at the top
and the contribution to G of the two heaviest candidates together. -/
theorem no_separation {M G A U : ℝ} (hd : 2 ≤ D) (h : Envelope r D)
    (hr : 0 < r) (hv : 0 ≤ v) (hz : 0 ≤ z) (hu : r*v ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) (ht : x+y+z+v = 1) (hg : G ≤ 1)
    (h₁ : G ≤ y+(x-y)*A) (h₂ : y*(G-z) ≤ z*(x-y)*A+(y-z)*U)
    (hc : M ≤ (1-x)*(1-A))
    (hp : (z+v)*U ≤ x*y+(x+y)*(z+v-M))
    (hm : 2*M ≤ 1-x^2-y^2-z^2-r*v^2) :
    2*M ≤ (D-1)*(1-G) := by
  by_contra! hbad
  have hd' : 0 < D-1 := by linarith
  have hM : 0 < M := by linarith [mul_nonneg hd'.le (sub_nonneg.mpr hg)]
  have he : 0 < 1-x := by
    by_contra! hle
    have : x = 1 := by linarith
    rw [this] at hc
    linarith
  let i := 1-M/(1-x)
  let s := (1-x)/(1+(z+v))
  have hse : (1+(z+v))*s = 1-x := mul_div_cancel₀ _ (by positivity)
  have hi : (1-x)*(1-i) = M := by
    unfold i
    rw [sub_sub_cancel,mul_div_cancel₀ _ he.ne']
  have hi' : i ≤ 1 := by unfold i; linarith [div_pos hM he]
  have hAi : A ≤ i := by
    apply le_of_mul_le_mul_left _ he
    linarith
  have his : i < s := by
    refine to_left hd ht (by linarith) hx hse hi' ?_
    have hG := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left hAi (sub_nonneg.mpr hx)) _)
    linarith [mul_le_mul_of_nonneg_left hG hd'.le]
  have hz' : 0 < z := by
    by_contra! hn
    have hv' : v = 0 := by nlinarith
    have hz' : z = 0 := by linarith
    rw [hv',hz'] at hse ht hm
    have hs' : s = y := by linarith
    rw [hs'] at his
    nlinarith [mul_lt_mul_of_pos_left his he,congrArg (fun t => t^2) ht]
  have ht' : 0 < z+v := by positivity
  let j := (i-y)/(z+v)
  have hj : (z+v)*j = i-y := mul_div_cancel₀ _ ht'.ne'
  have hu' : U ≤ x*i+y*j := by
    apply le_of_mul_le_mul_left _ ht'
    linear_combination hp - y*hj + (x+y)*hi + (x+y-x*i)*ht
  have hg' : G ≤ z+(x-z)*i+(y-z)*j := by
    apply le_of_mul_le_mul_left _ (hz'.trans_le hy)
    linear_combination h₂ + (z*(x-y))*hAi + (y-z)*hu'
  have hi₂ : (D-1)*(1-z-(x-z)*i-(y-z)*j) < 2*(1-x)*(1-i) := by
    linarith [mul_le_mul_of_nonneg_left hg' hd'.le]
  have w : Weights x y z v r := ⟨hr.le,hu,hv,hz',hy,hx,ht⟩
  obtain ⟨a,b,c,p⟩ := w.point
  have ha : a ≤ i := by
    apply le_of_mul_le_mul_left _ he
    linarith [p.mean]
  exact (extend hd ht (by linarith) hx hse ht' his hj hi₂ ha p.link).not_ge (h _ _ _ _ _ _ _ p)

end TruthMines.MetricVoting.TwoLevel
