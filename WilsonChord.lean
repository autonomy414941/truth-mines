module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# A sharp all-angle supporting inequality for a Wilson word

The point of support has product P. After moving the old letters to
the right, a,b,c,d are the four transported relative increments.
Only the initial point is required to have small curvature.
-/

@[expose] public section
namespace WilsonChord
open scoped Quaternion RealInnerProductSpace
noncomputable section

def l (a : ℍ) : ℝ := 1-a.re
def err (p a b : ℍ) : ℝ := l (a*b*p) - l (a*p) - l (b*p) + l p
def dot (p a : ℍ) : ℝ := l (a*p) - l p - p.re*l a

theorem face {a : ℍ} (ha : ‖a‖ = 1) : ‖a-1‖^2 = 2*l a := by
  rw [norm_sub_sq_real, norm_one, ha, Quaternion.inner_def]
  simp [l]
  ring

theorem product (p a b : ℍ) : err p a b = -((a-1)*(b-1)*p).re := by
  simp only [err,l,sub_mul,mul_sub,one_mul,mul_one,Quaternion.re_sub]
  ring

theorem bound (p a b : ℍ) : ‖a-1‖*‖b-1‖*‖p‖ ≥ |err p a b| := by
  rw [product, abs_neg, ← norm_mul, ← norm_mul]
  simpa [Quaternion.inner_def] using abs_real_inner_le_norm ((a-1)*(b-1)*p) 1

theorem outer {p a b : ℍ} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    -l a - l b ≤ err p a b := by
  have e := (abs_le.mp (bound p a b)).1
  rw [hp] at e
  linarith only [e, face ha, face hb, sq_nonneg (‖a-1‖ - ‖b-1‖)]

theorem pair {p a b : ℍ} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    dot p a + dot p b - l p*(l a+l b) ≤ l (a*b*p) - l p := by
  have e := outer hp ha hb
  unfold err at e
  unfold dot
  rw [show l p = 1-p.re from rfl] at *
  linarith

theorem split (p a b : ℍ) :
    l (a*b)-l a-l b - ‖a-1‖*‖b-1‖*‖p-1‖ ≤ err p a b := by
  have h := (abs_le.mp (bound (p-1) a b)).1
  have r : err (p-1) a b = err p a b - err 1 a b := by
    rw [product, mul_sub, Quaternion.re_sub, product, product]
    ring
  rw [r] at h
  simp only [err,mul_one,show l 1=0 by simp [l]] at h
  unfold err
  linarith

theorem weighted {p a b : ℍ} {u v : ℝ}
    (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ‖p-1‖^2 ≤ u*v) :
    l (a*b)-l a-l b - u*l a-v*l b ≤ err p a b := by
  have ht : ‖p-1‖ ≤ Real.sqrt u * Real.sqrt v := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le h
  have hw := sq_nonneg (Real.sqrt u * ‖a-1‖ - Real.sqrt v * ‖b-1‖)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv,face ha,face hb] at hw
  have hf := mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg (a-1)) (norm_nonneg (b-1)))
  linarith only [split p a b, hw, hf]

theorem four {p a b c d : ℍ} {u v w z : ℝ}
    (hp : ‖p‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h : ‖p-1‖^2 ≤ u*v) (j : ‖p-1‖^2 ≤ w*z) :
    dot p a + dot p b + dot p c + dot p d -
      ((l p+u)*l a+(l p+v)*l b+(l p+w)*l c+(l p+z)*l d) ≤
    l (a*b*(c*d)*p)-l p := by
  have A := weighted ha hb hu hv h
  have B := weighted hc hd hw hz j
  have C := outer (p := p) (a := a*b) (b := c*d) hp
    (by rw [norm_mul,ha,hb,one_mul]) (by rw [norm_mul,hc,hd,one_mul])
  unfold err at A B C
  unfold dot
  rw [show l p = 1-p.re from rfl] at *
  linarith only [A,B,C]

end
end WilsonChord

