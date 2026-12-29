module

public import TruthMines.Results.RamseyPriceBarrier.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certifying an entire interval from its two endpoints

Use reductions q Y/h and (1-q) Y/h where Y is an affine upper bound
for the polygon on the interval and h is a lower bound for entropy(q).
A second entropy inequality, at z, makes the required condition concave.
-/

@[expose] public section

open Real Set

namespace TruthMines.Results.RamseyPriceBarrier

def Endpoint (P : Plane) (q h z k x y : ℝ) : Prop :=
  0 < y ∧ q*y < x*h ∧ (1-q)*y < (1-x)*h ∧
  z*(1-q) * (h*y - P (x*h-q*y) ((1-x)*h)) +
  (1-z)*q * (h*y - P (x*h) ((1-x)*h-(1-q)*y)) ≤ q*(1-q)*k*y

variable {P : Plane} {q h z k x y : ℝ}

private theorem entropy_reduction (hp : Shape P) (hq : q ∈ Ioo (0 : ℝ) 1) (hh : 0 < h)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hk : k ≤ entropy z)
    (he : Endpoint P q h z k x y) {r s : ℝ}
    (hr : h*r = q*y) (hs : h*s = (1-q)*y) (hr₀ : 0 < r) (hs₀ : 0 < s) :
    ∃ p ∈ Ioo (0 : ℝ) 1, y ≤ P (x-r) (1-x) - r*log p ∧
      y ≤ P x (1-x-s) - s*log (1-p) := by
  obtain ⟨hy,_,_,hb⟩ := he
  have E₁ : P (x*h-q*y) ((1-x)*h) = h*P (x-r) (1-x) := by
    rw [← hp.scale _ _ _ hh.le, mul_sub h x, hr, mul_comm h x, mul_comm h (1-x)]
  have E₂ : P (x*h) ((1-x)*h-(1-q)*y) = h*P x (1-x-s) := by
    rw [← hp.scale _ _ _ hh.le, mul_sub h (1-x), hs, mul_comm h x, mul_comm h (1-x)]
  rw [E₁,E₂] at hb
  have H : z*((y-P (x-r) (1-x))/r) + (1-z)*((y-P x (1-x-s))/s) ≤ entropy z := by
    apply le_trans _ hk
    have hpos := mul_pos (mul_pos hq.1 (sub_pos.mpr hq.2)) hy
    apply le_of_mul_le_mul_left _ hpos
    have H₁ : q*y*((y-P (x-r) (1-x))/r) = h*(y-P (x-r) (1-x)) := by
      rw [← hr, mul_assoc, mul_div_cancel₀ _ hr₀.ne']
    have H₂ : (1-q)*y*((y-P x (1-x-s))/s) = h*(y-P x (1-x-s)) := by
      rw [← hs, mul_assoc, mul_div_cancel₀ _ hs₀.ne']
    linear_combination hb + z*(1-q)*H₁ + (1-z)*q*H₂
  obtain ⟨p,hp',h₁,h₂⟩ := choose_density hz H
  refine ⟨p,hp',?_,?_⟩
  · have H' := mul_le_mul_of_nonneg_left h₁ hr₀.le
    rw [mul_neg, mul_div_cancel₀ _ hr₀.ne'] at H'
    linarith
  · have H' := mul_le_mul_of_nonneg_left h₂ hs₀.le
    rw [mul_neg, mul_div_cancel₀ _ hs₀.ne'] at H'
    linarith

theorem Endpoint.witness (hp : Shape P) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hh : 0 < h) (hh' : h ≤ entropy q) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hk : k ≤ entropy z) (he : Endpoint P q h z k x y) (hu : P x (1-x) ≤ y) :
    Witness P x := by
  let r := q*y/h
  let s := (1-q)*y/h
  have hr₀ : 0 < r := div_pos (mul_pos hq.1 he.1) hh
  have hs₀ : 0 < s := div_pos (mul_pos (sub_pos.mpr hq.2) he.1) hh
  have hr : h*r = q*y := mul_div_cancel₀ _ hh.ne'
  have hs : h*s = (1-q)*y := mul_div_cancel₀ _ hh.ne'
  obtain ⟨p,hp',h₁,h₂⟩ := entropy_reduction hp hq hh hz hk he hr hs hr₀ hs₀
  refine ⟨q,hq,p,hp',r,⟨hr₀,(div_lt_iff₀ hh).mpr he.2.1⟩,
    s,⟨hs₀,(div_lt_iff₀ hh).mpr he.2.2.1⟩, ?_, ?_, hu.trans h₁, hu.trans h₂⟩
  · apply mul_left_cancel₀ hh.ne'
    linear_combination (q-1)*hr + q*hs
  · have eq : y = (r+s)*h := by linarith
    exact hu.trans (eq.le.trans (mul_le_mul_of_nonneg_left hh' (add_pos hr₀ hs₀).le))

variable {a b c d t : ℝ}

theorem Endpoint.interpolate (hp : Shape P) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (ha : Endpoint P q h z k a b) (hc : Endpoint P q h z k c d)
    (ht : t ∈ Icc (0 : ℝ) 1) : Endpoint P q h z k (t*a+(1-t)*c) (t*b+(1-t)*d) := by
  have mix {a b c d : ℝ} (h₁ : a < b) (h₂ : c < d) :
      t*a+(1-t)*c < t*b+(1-t)*d := by
    rcases ht.1.eq_or_lt with h | h
    · simpa [← h] using h₂
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ h)
      (mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr ht.2))
  obtain ⟨a₀,a₁,a₂,a₃⟩ := ha
  obtain ⟨c₀,c₁,c₂,c₃⟩ := hc
  refine ⟨by simpa using mix a₀ c₀, ?_, ?_, ?_⟩
  · linarith only [mix a₁ c₁]
  · linarith only [mix a₂ c₂]
  · have low₁ := hp.blend _ ht (a*h-q*b) ((1-a)*h) (c*h-q*d) ((1-c)*h)
    have low₂ := hp.blend _ ht (a*h) ((1-a)*h-(1-q)*b) (c*h) ((1-c)*h-(1-q)*d)
    rw [show (t*a+(1-t)*c)*h - q*(t*b+(1-t)*d) = t*(a*h-q*b)+(1-t)*(c*h-q*d) by ring,
      show (1-(t*a+(1-t)*c))*h = t*((1-a)*h)+(1-t)*((1-c)*h) by ring,
      show (t*a+(1-t)*c)*h = t*(a*h)+(1-t)*(c*h) by ring,
      show t*((1-a)*h)+(1-t)*((1-c)*h)-(1-q)*(t*b+(1-t)*d) =
        t*((1-a)*h-(1-q)*b)+(1-t)*((1-c)*h-(1-q)*d) by ring]
    linarith only [mul_le_mul_of_nonneg_left a₃ ht.1,
      mul_le_mul_of_nonneg_left c₃ (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left low₁ (mul_nonneg hz.1.le (sub_nonneg.mpr hq.2.le)),
      mul_le_mul_of_nonneg_left low₂ (mul_nonneg (sub_nonneg.mpr hz.2.le) hq.1.le)]

theorem segment (hp : Shape P) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hh : 0 < h) (hh' : h ≤ entropy q) (hz : z ∈ Ioo (0 : ℝ) 1) (hk : k ≤ entropy z)
    {A B : ℝ} (hu : ∀ t, P t (1-t) ≤ A*t+B*(1-t))
    (ha : Endpoint P q h z k a b) (hc : Endpoint P q h z k c d)
    (hl : A*a+B*(1-a) ≤ b) (hr : A*c+B*(1-c) ≤ d) (hac : a < c)
    (hx : x ∈ Icc a c) : Witness P x := by
  let t := (c-x)/(c-a)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hac.le),
      (div_le_one (sub_pos.mpr hac)).mpr (by linarith [hx.1])⟩
  have mix : t*a + (1-t)*c = x := by
    have e : t*(c-a) = c-x := div_mul_cancel₀ _ (sub_pos.mpr hac).ne'
    linarith
  have he := Endpoint.interpolate hp hq hz ha hc ht
  rw [mix] at he
  apply he.witness hp hq hh hh' hz hk
  apply (hu x).trans
  rw [← mix]
  linarith only [mul_le_mul_of_nonneg_left hl ht.1,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht.2)]

end TruthMines.Results.RamseyPriceBarrier
