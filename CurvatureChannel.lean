module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Scalar certificates for the dyadic linear curvature channel

The prediction of one fine curl, in units of the fine tree coupling,
is bounded using the variance inequality on each transverse alias class.
Only the scalar reduction and constants are checked here.
-/

@[expose] public section
namespace CurvatureChannel

noncomputable section

def small (x : ℝ) : ℝ :=
  9/4 * (2*x + (1-x)^3*((1-4*x/9)^4+x/2)) - (1+22*x/9)

def large (x : ℝ) : ℝ :=
  3/2 * (3*x/2 + (1-x)^3*(1-23*x/90)) - (1+17*x/45)

private theorem small_0 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ small ((0+t)/2) := by
  have hv : 0 ≤ 1-t := by linarith
  rw [show small ((0+t)/2) =
      (5/4) * (1-t)^7 +
      (715/144) * t^1 * (1-t)^6 +
      (773/96) * t^2 * (1-t)^5 +
      (36667/5184) * t^3 * (1-t)^4 +
      (388223/93312) * t^4 * (1-t)^3 +
      (67459/31104) * t^5 * (1-t)^2 +
      (29435/31104) * t^6 * (1-t)^1 +
      (18757/93312) * t^7 by unfold small; ring]
  positivity

private theorem small_1 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ small ((1+t)/2) := by
  have hv : 0 ≤ 1-t := by linarith
  rw [show small ((1+t)/2) =
      (18757/93312) * (1-t)^7 +
      (174293/93312) * t^1 * (1-t)^6 +
      (239435/31104) * t^2 * (1-t)^5 +
      (1589207/93312) * t^3 * (1-t)^4 +
      (1012211/46656) * t^4 * (1-t)^3 +
      (16) * t^5 * (1-t)^2 +
      (229/36) * t^6 * (1-t)^1 +
      (19/18) * t^7 by unfold small; ring]
  positivity

theorem small_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ small x := by
  by_cases h0 : x ≤ 1/2
  · have ht := small_0 (t := 2*x-0) (by linarith) (by linarith)
    rwa [show (0+(2*x-0))/2 = x by ring] at ht
  · have ht := small_1 (t := 2*x-1) (by linarith) (by linarith)
    rwa [show (1+(2*x-1))/2 = x by ring] at ht

private theorem large_0 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ large ((0+t)/3) := by
  have hv : 0 ≤ 1-t := by linarith
  rw [show large ((0+t)/3) =
      (1/2) * (1-t)^4 +
      (269/270) * t^1 * (1-t)^3 +
      (37/60) * t^2 * (1-t)^2 +
      (79/540) * t^3 * (1-t)^1 +
      (149/4860) * t^4 by unfold large; ring]
  positivity

private theorem large_1 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ large ((1+t)/3) := by
  have hv : 0 ≤ 1-t := by linarith
  rw [show large ((1+t)/3) =
      (149/4860) * (1-t)^4 +
      (481/4860) * t^1 * (1-t)^3 +
      (769/1620) * t^2 * (1-t)^2 +
      (1691/2430) * t^3 * (1-t)^1 +
      (143/486) * t^4 by unfold large; ring]
  positivity

private theorem large_2 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ large ((2+t)/3) := by
  have hv : 0 ≤ 1-t := by linarith
  rw [show large ((2+t)/3) =
      (143/486) * (1-t)^4 +
      (1343/810) * t^1 * (1-t)^3 +
      (121/36) * t^2 * (1-t)^2 +
      (1547/540) * t^3 * (1-t)^1 +
      (157/180) * t^4 by unfold large; ring]
  positivity

theorem large_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ large x := by
  by_cases h0 : x ≤ 1/3
  · have ht := large_0 (t := 3*x-0) (by linarith) (by linarith)
    rwa [show (0+(3*x-0))/3 = x by ring] at ht
  by_cases h1 : x ≤ 2/3
  · have ht := large_1 (t := 3*x-1) (by linarith) (by linarith)
    rwa [show (1+(3*x-1))/3 = x by ring] at ht
  · have ht := large_2 (t := 3*x-2) (by linarith) (by linarith)
    rwa [show (2+(3*x-2))/3 = x by ring] at ht

theorem small_gain {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hp : y * v ≤ 1+22*x/9) (hz : 2*x ≤ y)
    (hl : x ≤ 1 → 2*x + (1-x)^3*((1-4*x/9)^4+x/2) ≤ y) :
    v ≤ 9/4 := by
  apply le_of_mul_le_mul_left _ hy
  by_cases hu : x ≤ 1
  · have hc := small_nonneg hx hu
    unfold small at hc
    linarith [hl hu]
  · linarith

theorem large_gain {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hp : y * v ≤ 1+17*x/45) (hz : 3*x/2 ≤ y)
    (hl : x ≤ 1 → 3*x/2 + (1-x)^3*(1-23*x/90) ≤ y) :
    v ≤ 3/2 := by
  apply le_of_mul_le_mul_left _ hy
  by_cases hu : x ≤ 1
  · have hc := large_nonneg hx hu
    unfold large at hc
    linarith [hl hu]
  · linarith

/-- Envelope on the diagonal field propagator for low aliases.
The one-step alias sum of squared averaging masks is at most
(1 + z/8 + z²/128)⁻¹. -/
theorem low_prop {z : ℝ} (hz : 0 < z) (hu : z ≤ 4) :
    1/8 + (1/z + 1/32)/(1+z/8+z^2/128) ≤ 1/z + 1/20 := by
  have h : 0 < 1+z/8+z^2/128 := by positivity
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 4-z by linarith) (show 0 ≤ z+4 by linarith),
    mul_nonneg (show 0 ≤ 4-z by linarith) (show 0 ≤ z^2+4*z+16 by positivity)]

def diff (z : ℝ) : ℝ :=
    (220*z-400)*(8*(120-55*z)+3*z^2*(24-z)) + 3*(20+z)*(4-z)^3*(120-55*z)

theorem diff_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 2) :
    0 ≤ diff z := by
  by_cases hc : z ≤ 1
  · have ha : 0 ≤ 1-z := by linarith
    rw [show diff z =
      4545*z^5 + 37100*z^4*(1-z) + 145200*z^3*(1-z)^2 +
        273120*z^2*(1-z)^3 + 237440*z*(1-z)^4 + 76800*(1-z)^5 by unfold diff; ring]
    positivity
  · have ha : 0 ≤ z-1 := by linarith
    have hb : 0 ≤ 2-z := by linarith
    rw [show diff z =
      19040*(z-1)^5 + 63760*(z-1)^4*(2-z) + 71280*(z-1)^3*(2-z)^2 +
        30200*(z-1)^2*(2-z)^3 + 8350*(z-1)*(2-z)^4 + 4545*(2-z)^5 by unfold diff; ring]
    positivity

/-- After dividing by the fine tree coupling, the low-mode norm x, total
high-mode norm y and scaled coarse residual u satisfy the alias triangle
inequality. This yields a positive conditional Hessian on the quotient
without a product-box convexity assumption. -/
theorem conditional_gap {z x y u : ℝ} (hz : 0 ≤ z) (hu : z ≤ 2)
    (ha : (1-z/4)^3*x^2 ≤ (2*u+z*y/4)^2) :
    5/3*(x^2+y^2) ≤ 20*z/(20+z)*x^2 + 20*(4-z)/(24-z)*y^2 + 8*u^2 := by
  let k := (120-55*z)/(3*(24-z))
  have hp : 0 < 120-55*z := by linarith
  have hq : 0 < 24-z := by linarith
  have hk : 0 < k := by unfold k; positivity
  let C := 1/2 + z^2/(16*k)
  have hC : 0 < C := by unfold C; positivity
  have hc : (2*u+z*y/4)^2 ≤ C*(k*y^2+8*u^2) := by
    apply sub_nonneg.mp
    rw [show C*(k*y^2+8*u^2)-(2*u+z*y/4)^2 = (k*y-z*u)^2/(2*k) by
      unfold C; field_simp; ring]
    positivity
  have hform : C = (8*(120-55*z)+3*z^2*(24-z))/(16*(120-55*z)) := by
    unfold C k
    generalize 120-55*z = d at hp ⊢
    generalize 24-z = e at hq ⊢
    field_simp
    ring
  have hl : C * (5/3-20*z/(20+z)) ≤ (1-z/4)^3 := by
    apply sub_nonneg.mp
    rw [show (1-z/4)^3-C*(5/3-20*z/(20+z)) =
        diff z / (192*(20+z)*(120-55*z)) by
      rw [hform]; unfold diff
      generalize 120-55*z = d at hp ⊢
      field_simp
      ring]
    exact div_nonneg (diff_nonneg hz hu) (by positivity)
  have hi : (5/3-20*z/(20+z))*x^2 ≤ k*y^2+8*u^2 := by
    apply le_of_mul_le_mul_left _ hC
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg x)).trans (ha.trans hc)
  have he : k = 20*(4-z)/(24-z)-5/3 := by
    unfold k
    field_simp
    ring
  rw [he] at hi
  linarith

open Finset

/-- Normalized averaging of two orthogonal components at an alias class. -/
theorem alias_bound {ι : Type*} (s : Finset ι) (h w a b : ι → ℝ)
    {z L : ℝ} (hp : 0 < z)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hs : ∑ i ∈ s, h i = 1)
    (hw : ∀ i ∈ s, z ≤ w i) (hm : ∑ i ∈ s, h i * w i ≤ L)
    (hab : ∀ i ∈ s, a i ^ 2 + b i ^ 2 ≤ w i * (1 / w i + 1/6)^2) :
    (∑ i ∈ s, h i * a i)^2 + (∑ i ∈ s, h i * b i)^2 ≤ 1/z+1/3+L/36 := by
  let A := ∑ i ∈ s, h i * a i
  let B := ∑ i ∈ s, h i * b i
  have he : ∑ i ∈ s, ((h i * a i)*(2*A) + (h i * b i)*(2*B)
        - h i*(A^2+B^2)) ≤ ∑ i ∈ s, (h i * (1/z+1/3) + h i*w i*(1/36)) := by
    apply sum_le_sum
    intro i hi
    have hwi : 0 < w i := hp.trans_le (hw i hi)
    have h0 : w i * (1/w i + 1/6)^2 = 1/w i+1/3+w i/36 := by field_simp; ring
    have h1 := hab i hi
    rw [h0] at h1
    have h2 : a i * (2*A) + b i * (2*B) - (A^2+B^2) ≤ 1/z+1/3+w i/36 := by
      linarith [one_div_le_one_div_of_le hp (hw i hi), sq_nonneg (a i-A), sq_nonneg (b i-B)]
    linarith [mul_le_mul_of_nonneg_left h2 (hh i hi)]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hs, one_mul] at he
  unfold A B at he
  linarith

end
end CurvatureChannel

