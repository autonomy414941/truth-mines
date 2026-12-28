-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitVietaJacobian4

/-! # Three signature chamber lower bounds for the absolute Vandermonde

In real root coordinates the square of each of three independent gap
variables suffices. Thus an exponent q > -1/2 of the Vandermonde has
only one-dimensional singularities of exponents 2q > -1 after a finite
linear chamber decomposition.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Six pair differences on an ordered split chamber dominate the
square of the product of consecutive gaps. -/
theorem splitRootGap_bound4 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (a*b*c)^2≤a*b*c*(a+b)*(b+c)*(a+b+c) := by
  have h : a*c*b≤(a+b)*(b+c)*(a+b+c) := by
    apply mul_le_mul
    · exact mul_le_mul (by linarith) (by linarith) hc (by linarith)
    · linarith
    · exact hb
    · positivity
  calc _ = (a*b*c)*(a*c*b) := by ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left h (by positivity : 0≤a*b*c)
      linarith

/-- Two real roots with the real part of the complex pair between them.
The gaps are the two distances to the middle root and the imaginary
part, all genuine independent coordinates. -/
theorem mixedRootGap_middle_bound4 (a b y : ℝ) (ha : 0≤a) (hb : 0≤b) (hy : 0≤y) :
    (a*b*y)^2≤2*y*(a+b)*(a^2+y^2)*(b^2+y^2) := by
  have h₁ : a*y≤a^2+y^2 := by nlinarith [sq_nonneg (a-y)]
  have h₂ : b^2≤b^2+y^2 := by linarith [sq_nonneg y]
  have h₃ : a≤a+b := by linarith
  have h₄ : a*(a*y)*b^2≤(a+b)*(a^2+y^2)*(b^2+y^2) :=
    mul_le_mul (mul_le_mul h₃ h₁ (mul_nonneg ha hy) (by positivity)) h₂ (sq_nonneg b) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₄ hy
  have h₆ : 0≤y*(a+b)*(a^2+y^2)*(b^2+y^2) := by positivity
  calc _ = y*(a*(a*y)*b^2) := by ring
    _ ≤ y*((a+b)*(a^2+y^2)*(b^2+y^2)) := h₅
    _ ≤ _ := by linarith

/-- The two real roots lie on the same side of the real part of the
complex pair. The two real consecutive gaps are a,b. -/
theorem mixedRootGap_outside_bound4 (a b y : ℝ) (ha : 0≤a) (hb : 0≤b) (hy : 0≤y) :
    (a*b*y)^2≤2*y*b*(a^2+y^2)*((a+b)^2+y^2) := by
  have h₁ : a^2≤a^2+y^2 := by linarith [sq_nonneg y]
  have h₂ : b*y≤(a+b)^2+y^2 := by nlinarith [sq_nonneg (a+b-y),mul_nonneg ha hy]
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg hb hy) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hy hb)
  have h₅ : 0≤y*b*(a^2+y^2)*((a+b)^2+y^2) := by positivity
  calc _ = (y*b)*(a^2*(b*y)) := by ring
    _ ≤ (y*b)*((a^2+y^2)*((a+b)^2+y^2)) := h₄
    _ ≤ _ := by linarith

/-- Two nonreal conjugate pairs. Ordering the nonnegative imaginary parts
reduces min(y,v) to one coordinate, while their difference and the real
part difference give the other two. -/
theorem ellipticRootGap_bound4 (d y v : ℝ) (hy : 0≤y) (hv : 0≤v) :
    (min y v*d*(y-v))^2≤4*y*v*(d^2+(y-v)^2)*(d^2+(y+v)^2) := by
  have hm : 0≤min y v := le_min hy hv
  have hyv : (min y v)^2≤y*v := by
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm hy
  have h₁ : (y-v)^2≤d^2+(y-v)^2 := by linarith [sq_nonneg d]
  have h₂ : d^2≤d^2+(y+v)^2 := by linarith [sq_nonneg (y+v)]
  have h₃ := mul_le_mul (mul_le_mul hyv h₁ (sq_nonneg _) (by positivity)) h₂ (sq_nonneg _) (by positivity)
  have h₄ : 0≤y*v*(d^2+(y-v)^2)*(d^2+(y+v)^2) := by positivity
  calc _ = (min y v)^2*(y-v)^2*d^2 := by ring
    _ ≤ y*v*(d^2+(y-v)^2)*(d^2+(y+v)^2) := h₃
    _ ≤ _ := by linarith

end TruthMines.Results.GL4BeyondEndoscopy
