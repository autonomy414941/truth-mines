module

public import TruthMines.Results.MetricVoting.TwoLevel.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters of the extremal election

The dual weights are x,y,z and a tail of total mass v. Its second moment
is r*v². For finite k take r = 1/k. The same identities apply at r = 0.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

structure Weights (x y z v r : ℝ) : Prop where
  rn : 0 ≤ r
  rv : r*v ≤ z
  vn : 0 ≤ v
  zp : 0 < z
  zy : z ≤ y
  yx : y ≤ x
  total : x+y+z+v = 1

structure Point (x y z v r a b c : ℝ) : Prop extends Weights x y z v r where
  ea : 2*(1-x)*a = (1-x)^2+y^2+z^2+r*v^2
  eb : 2*(1-x)*(z+v)*b = (z+v)^2+z^2+r*v^2
  ec : 2*(z+v)*c = v+r*v

variable {x y z v r a b c : ℝ}

theorem Weights.pos (w : Weights x y z v r) : 0 < 1-x ∧ 0 < z+v := by
  constructor <;> linarith [w.zp,w.zy,w.vn,w.total]

theorem Weights.point (w : Weights x y z v r) : ∃ a b c, Point x y z v r a b c := by
  obtain ⟨he,ht⟩ := w.pos
  exact ⟨_,_,_,w,
    mul_div_cancel₀ _ (show 2*(1-x) ≠ 0 by positivity),
    mul_div_cancel₀ _ (show 2*(1-x)*(z+v) ≠ 0 by positivity),
    mul_div_cancel₀ _ (show 2*(z+v) ≠ 0 by positivity)⟩

theorem Weights.reduce (w : Weights x y z v r) {s : ℝ} (hs : 0 ≤ s) (hle : s ≤ r) :
    Weights x y z v s :=
  { w with rn := hs, rv := (mul_le_mul_of_nonneg_right hle w.vn).trans w.rv }

namespace Point

theorem link (h : Point x y z v r a b c) : (z+v)*b = a-y := by
  apply mul_left_cancel₀ h.pos.1.ne'
  linear_combination h.eb/2 - h.ea/2 + (1-x-y+z+v)*h.total/2

theorem mean (h : Point x y z v r a b c) :
    1-x^2-y^2-z^2-r*v^2 = 2*(1-x)*(1-a) := by
  linear_combination h.ea

theorem bounds (h : Point x y z v r a b c) :
    0 < a ∧ a ≤ 1/2 ∧ 0 ≤ b ∧ b ≤ 1/2 ∧ 0 ≤ c ∧ c ≤ 1/2 := by
  obtain ⟨he,ht⟩ := h.pos
  have hr := h.rn
  have hv := h.vn
  have hz := h.zp
  have hy := hz.le.trans h.zy
  have h₁ := mul_le_mul_of_nonneg_right h.yx hy
  have h₂ := mul_le_mul_of_nonneg_right (h.zy.trans h.yx) hz.le
  have h₃ := mul_le_mul_of_nonneg_right h.rv hv
  have h₄ := mul_le_mul_of_nonneg_right (h.zy.trans h.yx) hv
  have h₅ := mul_le_mul_of_nonneg_right h.zy hz.le
  have h₆ := mul_le_mul_of_nonneg_right h.zy hv
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply pos_of_mul_pos_right (a := 2*(1-x)) _ (by positivity)
    rw [h.ea]
    positivity
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(1-x) by positivity)
    rw [h.ea]
    linear_combination h₁ + h₂ + h₃ + h₄ + x*h.total
  · apply nonneg_of_mul_nonneg_right (a := 2*(1-x)*(z+v)) _ (by positivity)
    rw [h.eb]
    positivity
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(1-x)*(z+v) by positivity)
    rw [h.eb]
    linear_combination h₃ + h₅ + h₆ + (z+v)*h.total
  · apply nonneg_of_mul_nonneg_right (a := 2*(z+v)) _ (by positivity)
    rw [h.ec]
    positivity
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(z+v) by positivity)
    rw [h.ec]
    linarith [h.rv]

theorem ordered (h : Point x y z v r a b c) {s d f g : ℝ}
    (j : Point x y z v s d f g) (hs : s ≤ r) : d ≤ a ∧ f ≤ b ∧ g ≤ c := by
  obtain ⟨he,ht⟩ := h.pos
  have hv := h.vn
  have H := mul_le_mul_of_nonneg_right hs (sq_nonneg v)
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(1-x) by positivity)
    rw [h.ea,j.ea]
    linarith
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(1-x)*(z+v) by positivity)
    rw [h.eb,j.eb]
    linarith
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(z+v) by positivity)
    rw [h.ec,j.ec]
    linarith [mul_le_mul_of_nonneg_right hs hv]

theorem denom (h : Point x y z v r a b c) :
    0 < 1-z-(x-z)*a-(y-z)*b := by
  obtain ⟨_,ha,_,hb,_⟩ := h.bounds
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (h.zy.trans h.yx))
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.zy)
  linarith [h.yx,h.pos.1]

theorem apply_family (h : Point x y z v r a b c) {D : ℝ} (hd : Family r D)
    (hok : 1 ≤ a+b+c) :
    2*(1-x)*(1-a) ≤ (D-1)*(1-z-(x-z)*a-(y-z)*b) := by
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := h.bounds
  rw [← h.mean]
  have H := hd x y z v a b c h.vn h.zp h.rv h.zy h.yx h.total
    ha.le hb (by linarith) hc (by linarith) hok h.ea h.eb h.ec
  linarith

end Point
end TruthMines.MetricVoting.TwoLevel
