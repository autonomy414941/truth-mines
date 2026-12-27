module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Recovering a single doubling from overlapping partition descents

The same scalar flux response is read in two calibrations, whose step sizes
are h and h+1.  The comparison is made on two common multiples of these
step sizes. A cubic Taylor error on the fixed comparison interval suffices
to preserve the coefficient of the inverse coupling.
-/

@[expose] public section
namespace FluxOverlap
open Set Real
noncomputable section

theorem quadratic_error {J : ℝ → ℝ} {q L E : ℝ} (hq : 0 < q) (hu : q ≤ L)
    (hJ : ∀ z ∈ Icc 0 L, ContDiffAt ℝ 3 J z)
    (h3 : ∀ z ∈ Icc 0 L, |iteratedDeriv 3 J z| * L^3 ≤ 6*E) :
    |J q - (J 0 + q * iteratedDeriv 1 J 0 + q^2 * (iteratedDeriv 2 J 0/2))| ≤ E := by
  have hs : uIcc 0 q ⊆ Icc 0 L := by
    rw [uIcc_of_le hq.le]
    exact Icc_subset_Icc_right hu
  have hf : ContDiffOn ℝ (↑(2:ℕ) + 1) J (uIcc 0 q) := by
    norm_num
    exact fun x hx => (hJ x (hs hx)).contDiffWithinAt
  obtain ⟨x, hx, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hq.ne hf
  have hx' : x ∈ Icc 0 L := hs (Ioo_subset_Icc_self hx)
  have h0 := hJ 0 ⟨le_rfl, hq.le.trans hu⟩
  have hi : (0:ℝ) ∈ uIcc 0 q := left_mem_uIcc
  have htaylor : taylorWithinEval J 2 (uIcc 0 q) 0 q =
      J 0 + q * iteratedDeriv 1 J 0 + q^2 * (iteratedDeriv 2 J 0/2) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hq.ne) (h0.of_le (by norm_num)) hi,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hq.ne) (h0.of_le (by norm_num)) hi]
    norm_num [smul_eq_mul, Nat.factorial]
    ring
  rw [← htaylor, ht, abs_div, abs_mul, sub_zero, abs_pow, abs_of_pos hq]
  norm_num [Nat.factorial]
  linarith [h3 x hx', mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hu 3)
    (abs_nonneg (iteratedDeriv 3 J x))]

theorem quadratic_at_one {h B C E : ℝ} (hh : 1 ≤ h)
    (hm : |h*B+h^2*C| ≤ 2*E) (hl : |(2*h)*B+(2*h)^2*C| ≤ 2*E) :
    |B+C| ≤ 8*E := by
  have hm' := abs_le.mp hm
  have hl' := abs_le.mp hl
  have hC : |h^2*C| ≤ 3*E := abs_le.mpr ⟨by linarith, by linarith⟩
  have hB : |h*B| ≤ 5*E := by
    have hc := abs_le.mp hC
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh' : 1 ≤ h^2 := by nlinarith
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ h)] at hB
  rw [abs_mul, abs_of_nonneg (sq_nonneg h)] at hC
  refine (abs_add_le _ _).trans ?_
  linarith [le_mul_of_one_le_left (abs_nonneg B) hh,
    le_mul_of_one_le_left (abs_nonneg C) hh']

theorem overlap {J : ℝ → ℝ} {h E : ℝ} (hh : 1 ≤ h)
    (hJ : ∀ z ∈ Icc 0 (2*h), ContDiffAt ℝ 3 J z)
    (h3 : ∀ z ∈ Icc 0 (2*h), |iteratedDeriv 3 J z| * (2*h)^3 ≤ 6*E)
    (hz : J 0 = 0) (hm : |J h| ≤ E) (hl : |J (2*h)| ≤ E) :
    |J 1| ≤ 9*E := by
  have he (q : ℝ) (hp : 0 < q) (hq : q ≤ 2*h) (hj : |J q| ≤ E) :
      |q * iteratedDeriv 1 J 0 + q^2 * (iteratedDeriv 2 J 0/2)| ≤ 2*E := by
    have hq' := quadratic_error hp hq hJ h3
    rw [hz, zero_add] at hq'
    have hd := abs_le.mp hq'
    have ha := abs_le.mp hj
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hi := quadratic_at_one hh (he h (by linarith) (by linarith) hm)
    (he (2*h) (by linarith) le_rfl hl)
  have ho := quadratic_error zero_lt_one (by linarith : 1 ≤ 2*h) hJ h3
  norm_num [hz] at ho hi
  have ht := abs_le.mp hi
  have hd := abs_le.mp ho
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- Removing h preceding steps from a comparison over h+1 steps.
The hypotheses at a,b need no ordering or bounded-difference premise. -/
theorem strip {a b u c h K : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 0 < u) (hc : 0 ≤ c) (hh : 1 ≤ h)
    (hsmall : 10 * (K/a^2) ≤ u/2)
    (hscale : 2*(h+1)*c ≤ a*b)
    (hm : |a + h*(u + c/a) - (b + (h+1)*(u+c/b))| ≤ 10*(K/a^2)) :
    u/2 ≤ a-b ∧ a-b ≤ 3*u+2*c ∧
    |a-b-u-c/a| ≤ (10*K + (h+1)*c*(3*u+2*c)*(1+3*u+2*c))/a^2 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hp : 0 < a*b := by positivity
  let r := (h+1)*c/(a*b)
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) hc) hp.le
  have hr' : r ≤ 1/2 := by
    rw [show r = _ from rfl, div_le_iff₀ hp]
    linarith
  have heq : a+h*(u+c/a) - (b+(h+1)*(u+c/b)) = (1-r)*(a-b) - (u+c/a) := by
    unfold r
    field_simp
    ring
  rw [heq] at hm
  have hmid := abs_le.mp hm
  have hmin : u/2 ≤ (1-r)*(a-b) := by
    linarith [div_nonneg hc ha'.le]
  have hmax : (1-r)*(a-b) ≤ 3*u/2+c := by
    linarith [div_le_self hc ha]
  have hd : 0 < a-b := by
    exact pos_of_mul_pos_right ((half_pos hu).trans_le hmin) (by linarith : 0 ≤ 1-r)
  have hlo : u/2 ≤ a-b := hmin.trans (mul_le_of_le_one_left hd.le (by linarith))
  have hup : a-b ≤ 3*u+2*c := by
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-r by linarith) hd.le]
  refine ⟨hlo,hup,?_⟩
  have hratio : a/b ≤ 1+3*u+2*c := by
    rw [div_le_iff₀ hb']
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 3*u+2*c by positivity)]
  have hcorr : r*(a-b) ≤ (h+1)*c*(3*u+2*c)*(1+3*u+2*c)/a^2 := by
    rw [show r*(a-b) = (h+1)*c*(a-b)*(a/b)/a^2 by unfold r; field_simp]
    gcongr
  have hc' : 0 ≤ r*(a-b) := mul_nonneg hr hd.le
  rw [add_div, mul_div_assoc]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two real response functions evaluated along the predicted
affine changes of their respective running couplings. -/
def test (F G : ℝ → ℝ) (b y U V z : ℝ) : ℝ :=
  F (b+z*U) - F b - (G (y+z*V) - G y)

theorem slope {F : ℝ → ℝ} {z w : ℝ}
    (hf : ∀ x ∈ uIcc z w, DifferentiableAt ℝ F x)
    (hs : ∀ x ∈ uIcc z w, 1 ≤ deriv F x) :
    |z-w| ≤ |F z-F w| := by
  have h : ∀ a ∈ uIcc z w, ∀ b ∈ uIcc z w, a ≤ b → b-a ≤ F b-F a := by
    intro a ha b hb hab
    have hd : DifferentiableOn ℝ F (uIcc z w) :=
      fun x hx => (hf x hx).differentiableWithinAt
    simpa using Convex.mul_sub_le_image_sub_of_le_deriv (convex_uIcc z w)
      hd.continuousOn (hd.mono interior_subset) (fun x hx => hs x (interior_subset hx))
      a ha b hb hab
  rcases le_total z w with hle|hle
  · rw [abs_sub_comm z, abs_sub_comm (F z), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h z left_mem_uIcc w right_mem_uIcc hle).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h w right_mem_uIcc z left_mem_uIcc hle).trans (le_abs_self _)

theorem doubling {F G : ℝ → ℝ} {a b y u c h K V : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 0 < u) (hc : 0 ≤ c) (hh : 1 ≤ h)
    (hsmall : 10 * (K/a^2) ≤ u/2) (hscale : 2*(h+1)*c ≤ a*b)
    (hJ : ∀ z ∈ Icc 0 (2*h), ContDiffAt ℝ 3 (test F G b y ((h+1)*(u+c/b)) V) z)
    (h3 : ∀ z ∈ Icc 0 (2*h),
      |iteratedDeriv 3 (test F G b y ((h+1)*(u+c/b)) V) z| * (2*h)^3 ≤ 6*(K/a^2))
    (hm : |test F G b y ((h+1)*(u+c/b)) V h| ≤ K/a^2)
    (hl : |test F G b y ((h+1)*(u+c/b)) V (2*h)| ≤ K/a^2)
    (hbridge : |F (a+h*(u+c/a)) - F b - (G (y+V)-G y)| ≤ K/a^2)
    (hf : ∀ x ∈ uIcc (a+h*(u+c/a)) (b+(h+1)*(u+c/b)), DifferentiableAt ℝ F x)
    (hs : ∀ x ∈ uIcc (a+h*(u+c/a)) (b+(h+1)*(u+c/b)), 1 ≤ deriv F x) :
    u/2 ≤ a-b ∧ a-b ≤ 3*u+2*c ∧
    |a-b-u-c/a| ≤ (10*K + (h+1)*c*(3*u+2*c)*(1+3*u+2*c))/a^2 := by
  apply strip ha hb hu hc hh hsmall hscale
  refine (slope hf hs).trans ?_
  have ho := overlap hh hJ h3 (by simp [test]) hm hl
  simp only [test, one_mul] at ho
  have h₁ := abs_le.mp ho
  have h₂ := abs_le.mp hbridge
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end FluxOverlap

