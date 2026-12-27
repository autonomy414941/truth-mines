module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

/-!
Scalar part of the argument on three vertices. Each direction uses a
different forward difference before centering. No geometric or arithmetic
inequality is asserted without a hypothesis.
-/

noncomputable section
set_option autoImplicit false

namespace Projection.Stair

/-- Horizontal step. D is the difference of the one-sided secants of the
base loss, R that of the excess from raising the other width. -/
theorem horizontal {B Y w v v' h h' U U' a e D R A z : ℝ}
    (hy : 0 < Y) (hw : Y ≤ w) (hB : 0 ≤ B)
    (hv : 0 ≤ v'-v) (hcap : v'-v ≤ Y*a) (hh : h ≤ h')
    (hdecomp : A = v'-v-e*D+e*R)
    (hvol : U'-U ≤ B/w*A)
    (hz : z = ((B+h-h')/Y)*(v'-v) - (U'-U)) :
    -a*(h'-h) + (e*B/w)*(D-R) ≤ z := by
  have hw' := hy.trans_le hw
  have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB hy hw) hv
  have h₂ : (h'-h)/Y*(v'-v) ≤ (h'-h)*a := by
    apply le_trans (mul_le_mul_of_nonneg_left hcap (div_nonneg (sub_nonneg.mpr hh) hy.le))
    apply le_of_eq
    field_simp
  rw [hdecomp] at hvol
  rw [hz, sub_div, add_div, mul_div_assoc]
  simp only [div_eq_mul_inv] at h₁ h₂ hvol ⊢
  linarith only [h₁,h₂,hvol]

/-- Vertical step at fixed K. B is now the increase of the second
two-vertex volume. -/
theorem vertical {B Y w v A K e f q U U' : ℝ}
    (hy : 0 < Y) (hw : Y ≤ w) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (he : 0 < e) (hc : A-v ≤ K*e*f)
    (hsec : B ≤ Y*q/e) (hc' : 0 ≤ K*f)
    (hvol : U'-U ≤ A/w*B) :
    -(K*f)*q ≤ v/Y*B-(U'-U) := by
  have hw' := hy.trans_le hw
  have hv' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hv hy hw) hB
  have he' : B/w*e ≤ q := by
    have hq := le_trans hB hsec
    have hB' : B*e ≤ Y*q := (le_div_iff₀ he).mp hsec
    have hq' : 0 ≤ q := nonneg_of_mul_nonneg_right (by simpa using (le_div_iff₀ he).mp hq) hy
    rw [div_mul_eq_mul_div, div_le_iff₀ hw']
    exact hB'.trans (by rw [mul_comm q]; exact mul_le_mul_of_nonneg_right hw hq')
  have h1 := mul_le_mul_of_nonneg_left hc (div_nonneg hB hw'.le)
  have h2 := mul_le_mul_of_nonneg_left he' hc'
  simp only [div_eq_mul_inv] at hv' hvol h1 h2 ⊢
  linarith only [h1,h2,hv',hvol]

/-- Move the boundary term w*(d-r) through one step. The concave
secant bound uses the *new* d, avoiding a mesh error on the first step. -/
theorem transfer {z z' w w' d d' r r' a q g Δh Δl F : ℝ}
    (hd : 0 ≤ d') (hr : 0 ≤ r')
    (hw : w ≤ w') (hq : w'-w ≤ q)
    (hsec : q*d' ≤ g*Δl)
    (hstep : z'-z ≥ -a*Δh + w*(d'-d-(r'-r))-F) :
    z'-w'*(d'-r') ≥ z-w*(d-r) - a*Δh - g*Δl - F := by
  have h1 := mul_le_mul_of_nonneg_right hq hd
  have h2 := mul_le_mul_of_nonneg_right hw hr
  linarith only [hstep,h1,h2,hsec]

theorem staircase {n : ℕ} {Z w d r h l : ℕ → ℝ}
    {a q g F I J : ℝ}
    (hi : w 0*(d 0-r 0) ≤ I) (hj : -J ≤ w n*(d n-r n))
    (hd : ∀ i, 0 ≤ d (i+1)) (hr : ∀ i, 0 ≤ r (i+1))
    (hw : ∀ i, w i ≤ w (i+1)) (hq : ∀ i, w (i+1)-w i ≤ q)
    (hsec : ∀ i, q*d (i+1) ≤ g*(l (i+1)-l i))
    (hstep : ∀ i < n, Z (i+1)-Z i ≥ -a*(h (i+1)-h i) +
      w i*(d (i+1)-d i-(r (i+1)-r i))-F) :
    Z n ≥ Z 0 - I - J - a*(h n-h 0) - g*(l n-l 0) - n*F := by
  have aux (j : ℕ) (hj' : j ≤ n) :
      Z j-w j*(d j-r j) ≥ Z 0-I-a*(h j-h 0)-g*(l j-l 0)-j*F := by
    induction j with
    | zero => simpa using (sub_le_sub_left hi (Z 0))
    | succ i ih =>
      have ht := transfer (hd i) (hr i) (hw i) (hq i) (hsec i)
        (hstep i (Nat.lt_of_succ_le hj'))
      push_cast
      linarith only [ht, ih (Nat.le_of_succ_le hj')]
  linarith only [aux n le_rfl, hj]

end Projection.Stair
