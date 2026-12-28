module

public import TruthMines.Results.MetricVoting.Four.Response
import TruthMines.Results.MetricVoting.Four.Signs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Realizability and the numerical enclosure

The ordered weights determine a and b in the comparison matrix. When c would
be too small for the required plurality, the boundary sign certificate gives
a strictly easier inequality. We also evaluate a rational interior example.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

theorem lower_decimal {D : ℝ} (h : FamilyBound D) : 2.0495737 < D := by
  have hh := h (3295/10000) (3157/10000) (2259/10000) (1289/10000)
    (15422069/33525000) (9676453/23789340) (1289/3548)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

variable {x y z u a b c : ℝ}

private theorem normalized_form (m l k : ℝ) (ht : x+y+z+u = 1)
    (ha : 2 * (1-x) * a = (1-x)^2 + y^2 + z^2 + u^2)
    (hb : 2 * (1-x) * (z+u) * b = (z+u)^2 + z^2 + u^2)
    (hc : (z+u) * c = u) :
    form m l k x y z u =
      2*(1-x)*(z+u) * (m*(1-z-(x-z)*a-(y-z)*b) -
        l*(1-x^2-y^2-z^2-u^2) - k*(1-a-b-c)) := by
  have he : y+z+u = 1-x := by linarith
  simp only [form,ht,he,one_mul,one_pow,← ha,← hb]
  linear_combination 2*k*(x-1)*hc

theorem upper_decimal : FamilyBound 2.049574 := by
  intro x y z u a b c hu hz hy hx ht hs _ _ _ _ _ _ ha hb hc
  have h := numeric_sign hu hz hy hx
  rw [normalized_form _ _ _ ht ha hb hc] at h
  have hr : 0 < 1-x := by linarith
  have hh := nonneg_of_mul_nonneg_right h (by positivity)
  linarith

theorem family_envelope {D : ℝ} (h : FamilyBound D) : Envelope ((D-1)/2) := by
  intro x y z u b hu hz hy hx ht hs hb
  let a := y + b*(z+u)
  let c := u/(z+u)
  have he : 1-x = y+z+u := by linarith
  have hr : 0 < 1-x := by linarith
  have Hc : (z+u)*c = u := mul_div_cancel₀ _ hs.ne'
  have Hb : 2*(1-x)*(z+u)*b = (z+u)^2+z^2+u^2 := by linear_combination 2*hb
  have Ha : 2*(1-x)*a = (1-x)^2+y^2+z^2+u^2 := by
    unfold a
    linear_combination Hb + (1-x-y+z+u)*ht
  have hy' := (hu.trans hz).trans hy
  have hz' := hu.trans hz
  have ha₀ : 0 ≤ a := by
    apply nonneg_of_mul_nonneg_right (a := 2*(1-x)) _ (by positivity)
    rw [Ha]
    positivity
  have hb₀ : 0 ≤ b := by
    apply nonneg_of_mul_nonneg_right (a := 2*(1-x)*(z+u)) _ (by positivity)
    rw [Hb]
    positivity
  have ha₁ : a ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1-x) by positivity)
    rw [Ha]
    have h₁ := mul_le_mul_of_nonneg_right hx hy'
    have h₂ := mul_le_mul_of_nonneg_right (hy.trans hx) hz'
    have h₃ := mul_le_mul_of_nonneg_right (hz.trans (hy.trans hx)) hu
    linear_combination h₁ + h₂ + h₃ + x * ht
  have hb₁ : b ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1-x)*(z+u) by positivity)
    rw [Hb,he]
    nlinarith only [mul_le_mul_of_nonneg_right hy hz',
      mul_le_mul_of_nonneg_right (hz.trans hy) hu]
  have hc₀ : 0 ≤ c := div_nonneg hu hs.le
  have hc₁ : c ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
  have hab : a+b ≤ 1 := by linarith
  change _ ≤ 2*((D-1)/2)*(1-z-(x-z)*a-(y-z)*b)
  rcases le_or_gt 1 (a+b+c) with hreal | hbad
  · have hh := h x y z u a b c hu hz hy hx ht hs ha₀ hb₀ hab hc₀ hc₁ hreal Ha Hb Hc
    linarith
  have H := boundary_sign hu hz hy hx
  rw [normalized_form _ _ _ ht Ha Hb Hc] at H
  have H' := nonneg_of_mul_nonneg_right H (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left ha₁ (sub_nonneg.mpr (hy.trans hx))
  have h₂ := mul_le_mul_of_nonneg_left hb₁ (sub_nonneg.mpr hy)
  have hpos : 0 ≤ 1-z-(x-z)*a-(y-z)*b := by linarith
  have hD : 1.04956 ≤ D - 1 := by linarith [lower_decimal h]
  linarith only [H', hbad, mul_le_mul_of_nonneg_right hD hpos]

end TruthMines.MetricVoting.Four
