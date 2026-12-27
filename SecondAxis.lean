module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The exact central test at the second directional step in four dimensions

w = 2-2cos(p_1) is the blocked momentum variable. The variable z
is the sum over the two unblocked directions other than the axis of the pin.
-/

@[expose] public section
namespace SecondAxis
noncomputable section

def den (z w : ℝ) := z^2 + 8*z + 12 + w
def weak (z w : ℝ) := (32*z-6*z*w+w^2-44*w+192)/(32*den z w)
def strong (z w : ℝ) := ((z+6)*(2*z-w+12))/(8*den z w)

theorem values {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    let w := 16*c*(1-c)
    weak z w = c^3/(z+2+4*(1-c))+(1-c)^3/(z+2+4*c) ∧
    strong z w = 1/4+c^2/(z+2+4*(1-c))+(1-c)^2/(z+2+4*c) := by
  have hc₁ : 0 ≤ 1-c := sub_nonneg.mpr hc'
  have hd : 0 < den z (16*c*(1-c)) := by unfold den; positivity
  dsimp only
  unfold weak strong
  constructor <;> field_simp <;> unfold den <;> ring

def poly (z w : ℝ) :=
  -8*z^3-6*z^2*w+32*z^2+5*z*w^2-48*z*w+480*z+22*w^2+120*w

theorem poly_nn {z w : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 8)
    (hw : 0 ≤ w) (hw' : w ≤ 4) : 0 ≤ poly z w := by
  have hz₁ : 0 ≤ 8-z := sub_nonneg.mpr hz'
  have hw₁ : 0 ≤ 4-w := sub_nonneg.mpr hw'
  rw [show poly z w =
    (8-z)/8*(22*w^2+120*w) + z/8*(192+152*(4-w)+62*(4-w)^2) +
      z*(8-z)*(8*z+32+6*w) by unfold poly; ring]
  positivity

theorem determinant {z w : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 8)
    (hw : 0 ≤ w) (hw' : w ≤ 4) :
    let d := 2 - 4 * weak z w
    let e := 2 - strong z w
    0 ≤ d ∧ 0 < e ∧ 0 ≤ d*e - strong z w/2*(w*e + z*d) := by
  have hd : 0 < den z w := by unfold den; positivity
  have hdv : 0 ≤ 60-w := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2-4*weak z w =
        (16*z^2+6*z*w+96*z+w*(60-w))/(8*den z w) by
          unfold weak
          field_simp
          unfold den
          ring]
    positivity
  · rw [show 2-strong z w =
        (14*z^2+z*w+104*z+22*w+120)/(8*den z w) by
          unfold strong
          field_simp
          unfold den
          ring]
    positivity
  · rw [show (2-4*weak z w)*(2-strong z w)-strong z w/2 *
          (w*(2-strong z w)+z*(2-4*weak z w)) =
        poly z w/(32*den z w) by
          unfold weak strong poly
          field_simp
          unfold den
          ring]
    exact div_nonneg (poly_nn hz hz' hw hw') (by positivity)

theorem test {z w x y s t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 8)
    (hw : 0 ≤ w) (hw' : w ≤ 4) (hs : s^2=w) (ht : t^2=z) :
    4*weak z w*x^2 + strong z w*y^2 + strong z w/2*(s*x+t*y)^2 ≤
      2*(x^2+y^2) := by
  obtain ⟨hd, he, hdet⟩ := determinant hz hz' hw hw'
  have hden : 0 < den z w := by unfold den; positivity
  have hnum : 0 < 2*z-w+12 := by linarith
  have hb : 0 ≤ strong z w := by unfold strong; positivity
  by_cases h : 2-4*weak z w = 0
  · have hx : z=0 ∧ w=0 := by
      have q : 2-4*weak z w =
          (16*z^2+6*z*w+96*z+w*(60-w))/(8*den z w) := by
        unfold weak
        field_simp
        unfold den
        ring
      rw [h] at q
      field_simp at q
      constructor <;> nlinarith [mul_nonneg hz hw, mul_nonneg hw (sub_nonneg.mpr hw')]
    obtain ⟨rfl,rfl⟩ := hx
    obtain rfl : s=0 := by nlinarith
    obtain rfl : t=0 := by nlinarith
    norm_num [strong,weak,den]
    nlinarith [sq_nonneg y]
  let d := 2-4*weak z w
  let e := 2-strong z w
  have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
  have he' : 0 < e := he
  have hquad : 0 ≤ d*e * (d*x^2 + e*y^2 - strong z w/2*(s*x+t*y)^2) := by
    have h1 : 0 ≤ (d*e-strong z w/2*(w*e+z*d))*(d*x^2+e*y^2) :=
      mul_nonneg hdet (by positivity)
    have h2 : 0 ≤ strong z w/2 * (d*t*x-e*s*y)^2 := by positivity
    rw [show w*e + z*d = s^2*e + t^2*d by rw [hs, ht]] at h1
    linarith only [h1,h2]
  have hv := nonneg_of_mul_nonneg_right hquad (mul_pos hd' he')
  unfold d e at hv
  linarith

end
end SecondAxis

