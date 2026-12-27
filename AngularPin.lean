module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Angular truncation of a spherical exponential on the unit three-sphere

Use the angle s to the cap axis and polar cosine u in the normal
two-sphere. Rotate the exponential parameter by α away from this
axis. The derivative of the cap integral is a boundary term.
-/

@[expose] public section
namespace AngularPin
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- Parametric derivative on a compact interval. -/
theorem diff_int {F D : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hd : Continuous (Function.uncurry D))
    (h : ∀ a x, HasDerivAt (fun t => F t x) (D a x) a) (l r a : ℝ) :
    HasDerivAt (fun t => ∫ x in l..r, F t x) (∫ x in l..r, D a x) a := by
  have hfc (t) : Continuous (F t) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hdc (t) : Continuous (D t) :=
    hd.comp (continuous_const.prodMk continuous_id)
  let s := Icc (a-1) (a+1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact (s ×ˢ uIcc l r) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) hs
    (Eventually.of_forall (fun t => (hfc t).aestronglyMeasurable))
    ((hfc a).intervalIntegrable l r) (hdc a).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall (fun u hu t ht => hC (t,u) ⟨ht, uIoc_subset_uIcc hu⟩)
  · exact Eventually.of_forall (fun x _ t _ => h t x)

def mass (t : ℝ) := ∫ u in (-1:ℝ)..1, exp (t*u)
def first (t : ℝ) := ∫ u in (-1:ℝ)..1, u*exp (t*u)
def second (t : ℝ) := ∫ u in (-1:ℝ)..1, u^2*exp (t*u)

theorem mass_deriv (t : ℝ) : HasDerivAt mass (first t) t := by
  refine diff_int (F := fun a u => exp (a*u)) (D := fun a u => u*exp (a*u))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ _ _ _
  intro a u
  convert! ((hasDerivAt_id' a).mul_const u).exp using 1
  ring

theorem first_deriv (t : ℝ) : HasDerivAt first (second t) t := by
  refine diff_int (F := fun a u => u*exp (a*u)) (D := fun a u => u^2*exp (a*u))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ _ _ _
  intro a u
  convert! (((hasDerivAt_id' a).mul_const u).exp.const_mul u) using 1
  ring

@[fun_prop] theorem mass_cont : Continuous mass :=
  continuous_iff_continuousAt.mpr fun a => (mass_deriv a).continuousAt

@[fun_prop] theorem first_cont : Continuous first :=
  continuous_iff_continuousAt.mpr fun a => (first_deriv a).continuousAt

/-- Integration by parts in the polar cosine. -/
theorem moments (t : ℝ) : 2 * first t = t * (mass t - second t) := by
  let D := fun u => t * (exp (t*u) - u^2*exp (t*u)) - 2 * (u*exp (t*u))
  let F := fun u => (1-u^2) * exp (t*u)
  have hd (u : ℝ) : HasDerivAt F (D u) u := by
    unfold F D
    convert! ((((hasDerivAt_id' u).pow 2).const_sub 1).mul
      ((hasDerivAt_id' u).const_mul t).exp) using 1
    simp only [Pi.pow_apply]
    ring
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun u _ => hd u) ((show Continuous D by unfold D; fun_prop).intervalIntegrable _ _)
  have h0 : IntervalIntegrable (fun u => exp (t*u)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun u => u*exp (t*u)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => u^2*exp (t*u)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  unfold D F at z
  rw [intervalIntegral.integral_sub ((h0.sub h2).const_mul t) (h1.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h0 h2] at z
  unfold first mass second
  norm_num at z
  linarith

theorem moment_ratio {t : ℝ} (ht : 0 ≤ t) : 3 * first t ≤ t * mass t := by
  let D := fun u => (exp (t*u) - 3 * (u^2*exp (t*u))) +
    t * (u*(1-u^2)*(exp (t*u)-1))
  let F := fun u => u*(1-u^2) * exp (t*u) - t*(u^2/2 - u^4/4)
  have hd (u : ℝ) : HasDerivAt F (D u) u := by
    unfold F D
    convert! ((((hasDerivAt_id' u).mul (((hasDerivAt_id' u).pow 2).const_sub 1)).mul
      ((hasDerivAt_id' u).const_mul t).exp).sub (((((hasDerivAt_id' u).pow 2).div_const 2).sub
      (((hasDerivAt_id' u).pow 4).div_const 4)).const_mul t)) using 1
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun u _ => hd u) ((show Continuous D by unfold D; fun_prop).intervalIntegrable _ _)
  have h0 : IntervalIntegrable (fun u => exp (t*u)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => u^2*exp (t*u)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  let G := fun u => t * (u*(1-u^2)*(exp (t*u)-1))
  have hG : 0 ≤ ∫ u in (-1:ℝ)..1, G u := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    have hsq : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2]
    apply mul_nonneg ht
    rcases le_total 0 u with hu'|hu'
    · exact mul_nonneg (mul_nonneg hu' hsq)
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hu')))
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu' hsq)
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hu')))
  unfold D F at z
  rw [intervalIntegral.integral_add (h0.sub (h2.const_mul 3))
      ((show Continuous G by unfold G; fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub h0 (h2.const_mul 3),
    intervalIntegral.integral_const_mul] at z
  have hf : mass t ≤ 3 * second t := by
    unfold mass second
    unfold G at hG
    norm_num at z
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hf ht, moments t]

def radial (k a s : ℝ) :=
  sin s ^ 2 * exp (k*cos a*cos s) * mass (k*sin a*sin s)

def boundary (k a s : ℝ) :=
  sin s ^ 2 * exp (k*cos a*cos s) * first (k*sin a*sin s)

def angular (k a s : ℝ) :=
  sin s ^ 2 * exp (k*cos a*cos s) *
    (k*cos a*sin s * first (k*sin a*sin s) - k*sin a*cos s * mass (k*sin a*sin s))

def sectionMass (r k a : ℝ) := ∫ s in (0:ℝ)..r, radial k a s

theorem radial_deriv (k a s : ℝ) :
    HasDerivAt (fun t => radial k t s) (angular k a s) a := by
  have hc := (((hasDerivAt_cos a).const_mul k).mul_const (cos s)).exp
  have hs := ((hasDerivAt_sin a).const_mul k).mul_const (sin s)
  unfold radial angular
  convert! ((hc.const_mul (sin s ^ 2)).mul ((mass_deriv _).comp a hs)) using 1
  simp only [Function.comp_apply]
  ring

/-- Conservation of the two angular derivatives before integration. -/
theorem boundary_deriv (k a s : ℝ) :
    HasDerivAt (boundary k a) (-angular k a s) s := by
  have hc := ((hasDerivAt_cos s).const_mul (k*cos a)).exp
  have hs := (hasDerivAt_sin s).const_mul (k*sin a)
  unfold boundary angular
  convert! ((((hasDerivAt_sin s).pow 2).mul hc).mul
    ((first_deriv _).comp s hs)) using 1
  simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination -(sin s*cos s * exp (k*cos a*cos s)) * moments (k*sin a*sin s)

/-- Rotation differentiates the normalized polar integral by a boundary flux. -/
theorem section_deriv (r k a : ℝ) :
    HasDerivAt (sectionMass r k) (-boundary k a r) a := by
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := r) (fun s _ => boundary_deriv k a s)
    ((show Continuous (fun s => -angular k a s) by unfold angular; fun_prop).intervalIntegrable _ _)
  have hz : boundary k a 0 = 0 := by simp [boundary]
  rw [intervalIntegral.integral_neg, hz, sub_zero, neg_eq_iff_eq_neg] at hd
  rw [← hd]
  exact diff_int (F := radial k) (D := angular k)
    (by unfold Function.uncurry radial; fun_prop)
    (by unfold Function.uncurry angular; fun_prop) (radial_deriv k) 0 r a

theorem mass_nonneg (t : ℝ) : 0 ≤ mass t :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (exp_pos _).le

/-- The polar average divided by its largest exponential decreases. -/
theorem mass_ratio {s t : ℝ} (hst : s ≤ t) :
    exp (s-t) * mass t ≤ mass s := by
  unfold mass
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
  intro u hu
  rw [← exp_add, exp_le_exp]
  nlinarith [hu.2]

def density (k a s : ℝ) := exp (k*cos a*cos s) * mass (k*sin a*sin s)

def lower (k a r s : ℝ) := sin s ^ 2 * exp (k*(cos (s-a) - cos (r-a)))

theorem lower_radial {k a r : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ sin a)
    {s : ℝ} (h : sin s ≤ sin r) :
    lower k a r s * density k a r ≤ radial k a s := by
  have hm := mass_ratio (mul_le_mul_of_nonneg_left h (mul_nonneg hk ha))
  have hs := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ sin s ^ 2 * exp (k*cos a*cos s))
  refine le_trans (le_of_eq ?_) hs
  unfold lower density
  rw [cos_sub, cos_sub]
  simp only [mul_assoc]
  congr 1
  conv_lhs => rw [← mul_assoc, ← exp_add]
  conv_rhs => rw [← mul_assoc, ← exp_add]
  ring_nf

/-- The remaining input is one real integral, with no quotient
singularity when the angular tilt vanishes. -/
theorem boundary_estimate {r k a : ℝ}
    (hr : 0 ≤ r) (hk : 0 ≤ k) (ha : 0 ≤ sin a) (hs : 0 ≤ sin r)
    (inc : ∀ s ∈ Icc 0 r, sin s ≤ sin r)
    (hd : 2 * sin r ^ 3 ≤ 3 * ∫ s in (0:ℝ)..r, lower k a r s) :
    2 * boundary k a r ≤ k * sin a * sectionMass r k a := by
  have hn : 0 ≤ density k a r :=
    mul_nonneg (exp_pos _).le (mass_nonneg _)
  have hi : (∫ s in (0:ℝ)..r, lower k a r s) * density k a r ≤ sectionMass r k a := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hr
      ((by unfold lower; fun_prop : Continuous _).intervalIntegrable _ _)
      ((by unfold radial; fun_prop : Continuous _).intervalIntegrable _ _)
      (fun s h => lower_radial hk ha (inc s h))
  have htop : 3 * boundary k a r ≤ k * sin a * (sin r ^ 3 * density k a r) := by
    have hm := moment_ratio (mul_nonneg (mul_nonneg hk ha) hs)
    unfold boundary density
    have hc := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ sin r ^ 2 * exp (k*cos a*cos r))
    linarith
  have hm : 2 * (sin r ^ 3 * density k a r) ≤ 3 * sectionMass r k a := by
    linarith [mul_le_mul_of_nonneg_right hd hn]
  linarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hk ha)]

/-- The small-angle regime in the pressure inequality. -/
theorem rotate {r k A : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hA : 0 ≤ A)
    (hs : 0 ≤ sin r) (ha : ∀ a ∈ Icc 0 A, 0 ≤ sin a)
    (inc : ∀ s ∈ Icc 0 r, sin s ≤ sin r)
    (hd : ∀ a ∈ Icc 0 A, 2 * sin r ^ 3 ≤ 3 * ∫ s in (0:ℝ)..r, lower k a r s) :
    sectionMass r k 0 ≤ exp (k*(1-cos A)/2) * sectionMass r k A := by
  let f := fun a => exp (k*(1-cos a)/2) * sectionMass r k a
  let d := fun a => exp (k*(1-cos a)/2) * (k*sin a / 2 * sectionMass r k a - boundary k a r)
  have hf (a) : HasDerivAt f (d a) a := by
    unfold f d
    convert! (((((hasDerivAt_cos a).const_sub 1).const_mul k).div_const 2).exp.mul
      (section_deriv r k a)) using 1
    ring
  have hm : MonotoneOn f (Icc 0 A) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      ((continuous_iff_continuousAt.mpr (fun a => (hf a).continuousAt)).continuousOn)
      (fun a _ => (hf a).hasDerivWithinAt)
    intro a ha'
    have hb := interior_subset ha'
    unfold d
    exact mul_nonneg (exp_pos _).le (by linarith [boundary_estimate hr hk (ha a hb) hs inc (hd a hb)])
  simpa [f] using hm (left_mem_Icc.mpr hA) (right_mem_Icc.mpr hA) hA

/-- Increasing the axial precision can only decrease the partition
after factoring off its maximum. -/
theorem axial {r k K : ℝ} (hr : 0 ≤ r) (hK : k ≤ K) :
    exp (-K) * sectionMass r K 0 ≤ exp (-k) * sectionMass r k 0 := by
  unfold sectionMass
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hr
    ((by unfold radial; fun_prop : Continuous _).intervalIntegrable _ _)
    ((by unfold radial; fun_prop : Continuous _).intervalIntegrable _ _)
  intro s _
  simp only [radial, sin_zero, cos_zero, mul_zero, zero_mul, mul_one]
  have hi := Real.exp_le_exp.mpr
    (show -K + K*cos s ≤ -k + k*cos s by nlinarith [cos_le_one s])
  rw [Real.exp_add, Real.exp_add] at hi
  have hn := mul_le_mul_of_nonneg_right hi
    (mul_nonneg (sq_nonneg (sin s)) (mass_nonneg 0))
  linarith

/-- The normalizer inequality in the small-angle regime. Both
lengths use the same cap. -/
theorem normalizer {r k K A : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hK : k ≤ K) (hA : 0 ≤ A)
    (hs : 0 ≤ sin r) (ha : ∀ a ∈ Icc 0 A, 0 ≤ sin a)
    (inc : ∀ s ∈ Icc 0 r, sin s ≤ sin r)
    (hd : ∀ a ∈ Icc 0 A, 2 * sin r ^ 3 ≤ 3 * ∫ s in (0:ℝ)..r, lower k a r s) :
    exp (-K) * sectionMass r K 0 ≤
      exp (-(k * (1 + cos A) / 2)) * sectionMass r k A := by
  refine (axial hr hK).trans ?_
  have h := mul_le_mul_of_nonneg_left (rotate hr hk hA hs ha inc hd) (exp_pos (-k)).le
  rw [← mul_assoc, ← Real.exp_add, show -k + k*(1-cos A)/2 = -(k*(1+cos A)/2) by ring] at h
  exact h

/-- After the flat scalar is removed, the pin pays the chordal floor
including the normalization. Here d is the projection onto the even
link, v the observed projection and h the largest allowed projection. -/
theorem floor {K b d h v Z Z₀ χ : ℝ}
    (hK : K = 8*b)
    (hz : 0 < Z₀) (hc : 0 < χ) (hc' : χ ≤ 1)
    (pressure : exp (K*((d+h)/2-1)) * Z₀ ≤ Z) :
    4*b*(1-d) + (K*(1-v) + log Z - log Z₀ - log χ) ≥ 4*b*(1-v) + 4*b*(h-v) := by
  have hh := log_le_log (mul_pos (exp_pos _) hz) pressure
  rw [Real.log_mul (exp_pos _).ne' hz.ne', Real.log_exp] at hh
  rw [hK] at *
  linarith [log_nonpos hc.le hc']

end
end AngularPin

