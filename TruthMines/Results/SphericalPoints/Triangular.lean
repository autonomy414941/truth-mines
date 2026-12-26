module

public import TruthMines.Results.SphericalPoints.Minimum

/-!
# Upper triangular changes of basis
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {K : Type*} [Field K]

lemma hom_axis (n : ℕ) (f : K[X]) (r : K) :
    hom n f (r,0) = r^n * eval 0 f := by
  simpa only [mul_zero, mul_one, hom_left, coeff_zero_eq_eval_zero] using
    hom_smul n f (1,0) r

lemma triangular {n : ℕ} (hn : 1 ≤ n) (f : K[X]) {r : K} (hr : r ≠ 0) (a : K) :
    r * eval 0 (derivative (slice n f (r,0) (a,r⁻¹))) =
      r^(n-1) * ((n : K)*a*r*eval 0 f + eval 0 (derivative f)) := by
  have hd : det (r,0) (a,r⁻¹) = 1 := by simp [det, hr]
  have h := congrArg (eval (0 : K)) (chain_first hn f _ _ hd)
  simp only [eval_mul, eval_line, zero_mul, add_zero, eval_add, eval_natCast,
    eval_C, slice_zero, hom_axis] at h
  rw [h, show r^n = r^(n-1)*r by rw [← pow_succ, Nat.sub_add_cancel hn]]
  ring

lemma shear_slope {n : ℕ} (hn : 1 ≤ n) (f : K[X]) (a : K) :
    eval 0 (derivative (slice n f (1,0) (a,1))) =
      (n : K)*a*eval 0 f + eval 0 (derivative f) := by
  simpa using triangular hn f (one_ne_zero : (1 : K) ≠ 0) a

lemma flatten {n : ℕ} (hn : 1 ≤ n) (f : K[X]) {r t : K} (hr : r ≠ 0)
    (ht : eval 0 (derivative f) = (n : K)*t*eval 0 f) :
    eval 0 (derivative (slice n f (r⁻¹,0) (-r*t,r))) = 0 := by
  have h := triangular hn f (inv_ne_zero hr) (-r*t)
  rw [inv_inv, ht, show (n : K)*(-r*t)*r⁻¹ = -(n*t) by field_simp,
    neg_mul ((n : K)*t),
    neg_add_cancel, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hr)

def shear (a : ℤ) : Frame := ⟨(1,0),(a,1), by simp [det]⟩

lemma shear_u (K : Type*) [CommRing K] (a : ℤ) :
    liftVec K (shear a).u = (1,0) := by simp [liftVec, shear]

lemma shear_v (K : Type*) [CommRing K] (a : ℤ) :
    liftVec K (shear a).v = ((a : K),1) := by simp [liftVec, shear]

lemma triangular_undo [Infinite K] (s : Signature) (F : Slot → K[X]) {r : K} (hr : r ≠ 0) (a t : K) :
    change s (change s F (r⁻¹,0) (-r*t,r)) (r,0) ((t+a)*r,r⁻¹) =
      change s F (1,0) (a,1) := by
  rw [change_act]
  congr 1
  · simp [act, hr]
  · ext <;> simp only [act] <;> field_simp <;> ring

end SphericalPoints
