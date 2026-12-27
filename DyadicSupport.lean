module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# Straight-path comparison for symmetric dyadic averages

Write the relative average as Q a, where a is the relative straight path
and Q is an average of closed loops. Changes of Q are estimated from
plaquettes, independently of the observed link. No division by the length
of the second field's pin average is used. The last two inequalities take
the summed incidence estimates as input.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace DyadicSupport
open scoped Quaternion RealInnerProductSpace

theorem conjugation (u v x y : ℍ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hu' : u * star u = 1) (hv' : v * star v = 1) :
    ‖u*x*star u - v*y*star v‖ ≤ ‖x-y‖ + 2*‖x-1‖*‖u-v‖ := by
  have h : u*x*star u - v*y*star v = v*(x-y)*star v +
      (u-v)*(x-1)*star u + v*(x-1)*star (u-v) := by
    simp only [mul_sub,sub_mul,star_sub,mul_one,hu',hv']
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  simp only [norm_mul,norm_star,hu,hv]
  exact le_of_eq (by ring)

theorem straight {a b Q R n : ℍ} {m : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hn : ‖n‖=1) (hx : Q*a = m • n) (hm : 98/100 ≤ m) (hr : ‖R‖≤1) :
    ‖b-a‖ ≤ 2*Real.sqrt (‖R*b‖ - ⟪n,R*b⟫) + 21/10*‖R-Q‖ := by
  have hq : ‖Q‖ = m := by
    have h := congrArg norm hx
    rw [norm_mul,ha,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ m),hn,mul_one,mul_one] at h
    exact h
  let s := ‖R*b‖
  have hs : s ≤ 1 := by simpa only [s,norm_mul,hb,mul_one] using hr
  let χ := s - ⟪n,R*b⟫
  have hc : 0 ≤ χ := by
    have h := (abs_le.mp (abs_real_inner_le_norm n (R*b))).2
    rw [hn,one_mul] at h
    exact sub_nonneg.mpr h
  have hd : ‖R*b-s • n‖^2 = 2*s*χ := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hn,real_inner_smul_right,
      abs_of_nonneg (show 0 ≤ s from norm_nonneg _),real_inner_comm]
    unfold χ s
    ring
  have he : ‖R*b-s • n‖ ≤ 3/2*Real.sqrt χ := by
    have h := mul_le_mul_of_nonneg_right hs hc
    nlinarith [Real.sq_sqrt hc,Real.sqrt_nonneg χ]
  have hf : ‖s • n - Q*a‖ ≤ ‖R-Q‖ := by
    rw [hx,← sub_smul,norm_smul,hn,mul_one,Real.norm_eq_abs,← hq]
    simp only [s,norm_mul,hb,mul_one]
    exact abs_norm_sub_norm_le R Q
  have hg : ‖Q*(b-a)‖ ≤ ‖R-Q‖ + (3/2*Real.sqrt χ + ‖R-Q‖) := by
    rw [show Q*(b-a) = -(R-Q)*b+((R*b-s • n)+(s • n-Q*a)) by
      simp only [mul_sub,neg_mul,sub_mul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_neg,hb,mul_one]
    exact add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add he hf))
  rw [norm_mul,hq] at hg
  change _ ≤ 2*Real.sqrt χ + _
  nlinarith [Real.sqrt_nonneg χ,norm_nonneg (R-Q),norm_nonneg (b-a)]

theorem rectangle {t A F G δ X : ℝ} (hl : -(3/160) ≤ t) (ht : t ≤ 3/160)
    (ha : 0 ≤ A) (hd : 0 ≤ δ) (hx : 0 ≤ X) (hf : A/2 - 12*δ*X ≤ F)
    (hgl : -(108*δ*X) ≤ G) (hgu : G ≤ 4*A+108*δ*X) :
    17/40*A - 16*δ*X ≤ (1-8*t)*F+t*G := by
  have he := mul_le_mul_of_nonneg_left hf (show 0 ≤ 1-8*t by linarith)
  have hn := mul_nonneg hd hx
  rcases le_total 0 t with h|h
  · linarith only [he,hn,mul_le_mul_of_nonneg_left hgl h,
      mul_le_mul_of_nonneg_right ht ha, mul_le_mul_of_nonneg_right ht hn]
  · linarith only [he,hn,ha,mul_le_mul_of_nonpos_left hgu h,
      mul_le_mul_of_nonneg_right hl hn]

theorem pin_norm {z Q χ A X δ : ℝ} (ha : 0 ≤ A)
    (hx : 0 ≤ X) (hd : 0 ≤ δ) (hs : z ≤ 2*χ + 21/10*Q)
    (hq : Q ≤ 6*A+48*δ*X) :
    z ≤ 2*χ + 13*A + 105*δ*X := by
  linarith [mul_nonneg hd hx]

theorem two {δ X E z R : ℝ}
    (hd : δ ≤ 3/10^9) (hx : 0 ≤ X)
    (hz : z ≤ 15*E+105*δ*X)
    (hs : X ≤ 48*E+384*δ*X+3*z)
    (hr : 17/40*E^2-5428*δ*X^2 ≤ R) :
    X ≤ 100*E ∧ 25/10^6*X^2 ≤ R := by
  have ht : X ≤ 100*E := by linarith [mul_le_mul_of_nonneg_right hd hx]
  refine ⟨ht,?_⟩
  linarith [pow_le_pow_left₀ hx ht 2,mul_le_mul_of_nonneg_right hd (sq_nonneg X),sq_nonneg X]

theorem four {δ X Y E z w A v R : ℝ}
    (hd' : δ ≤ 8/10^14) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hz : z ≤ 15*E+105*δ*X)
    (ha : A ≤ 20*E+5*z+110*δ*X)
    (hw : w ≤ 2*E+13*A+105*δ*Y)
    (hv : v ≤ w+3/2*z+2*δ*Y)
    (hi : Y ≤ z+142/100*X)
    (hs : X ≤ 1152*E+27648*δ*X+8*v)
    (hr : 17/40*E^2-5428*δ*(X^2+Y^2) ≤ R) :
    X^2+Y^2 ≤ (21000*E)^2 ∧ 5/10^10*(X^2+Y^2) ≤ R := by
  have h₁ := mul_le_mul_of_nonneg_right hd' hx
  have h₂ := mul_le_mul_of_nonneg_right hd' hy
  have hm : X ≤ 11400*E := by linarith
  have hn : Y ≤ 17115*E := by linarith
  have ht : X^2+Y^2 ≤ (21000*E)^2 := by
    linarith [pow_le_pow_left₀ hx hm 2,pow_le_pow_left₀ hy hn 2,sq_nonneg E]
  have hq : 0 ≤ X^2+Y^2 := by positivity
  exact ⟨ht,by linarith only [hr,hq,ht,mul_le_mul_of_nonneg_right hd' hq]⟩

end DyadicSupport

