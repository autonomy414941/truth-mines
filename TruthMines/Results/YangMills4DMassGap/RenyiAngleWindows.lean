module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Rényi angle and the five-window arithmetic

The angle is the order-two purity angle, with its analytic derivative on
strictly positive log-purity defect. Rational window constants are proved
using elementary exponential Taylor bounds and the alternating arctangent
derivative polynomial; no floating-point premise is used.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open Set Finset
open scoped BigOperators Topology

noncomputable section

/-- Equivalent arctangent coordinate for the purity angle. -/
def angle (a : ℝ) : ℝ := 2 * Real.arctan (Real.sqrt (Real.exp (a/2)-1))

theorem angle_eq_arccos {a : ℝ} (ha : 0≤a) :
    angle a = 2*Real.arccos (Real.exp (-a/4)) := by
  let y := Real.sqrt (Real.exp (a/2)-1)
  have he : 1 ≤ Real.exp (a/2) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hy := Real.sq_sqrt (sub_nonneg.mpr he)
  have hs : Real.sqrt (1+y^2) = Real.exp (a/4) := by
    rw [show 1+y^2=Real.exp (a/2) by dsimp [y]; linarith]
    have heq : Real.exp (a/2) = Real.exp (a/4)^2 := by rw [sq,← Real.exp_add]; congr 1; ring
    rw [heq,Real.sqrt_sq (Real.exp_pos _).le]
  have hc : Real.cos (Real.arctan y) = Real.exp (-a/4) := by
    rw [Real.cos_arctan,hs,show -a/4=-(a/4) by ring, Real.exp_neg, one_div]
  have h0 : 0≤Real.arctan y := by
    rw [← Real.arctan_zero]; exact Real.arctan_mono (Real.sqrt_nonneg _)
  have hπ : Real.arctan y ≤ Real.pi := (Real.arctan_lt_pi_div_two y).le.trans (by linarith [Real.pi_pos])
  rw [← hc,Real.arccos_cos h0 hπ]
  rfl

theorem hasDerivAt_angle {a : ℝ} (ha : 0<a) :
    HasDerivAt angle (1/(2*Real.sqrt (Real.exp (a/2)-1))) a := by
  have he : 0<Real.exp (a/2)-1 := by
    rw [sub_pos,← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h := ((((hasDerivAt_id a).div_const 2).exp).sub_const 1).sqrt he.ne'
  have hh := ((Real.hasDerivAt_arctan _).comp a h).const_mul 2
  convert hh using 1
  · rfl
  · dsimp only [id,Function.comp_apply]
    have hs := Real.sq_sqrt he.le
    field_simp [(Real.sqrt_pos.2 he).ne', (Real.exp_pos (a/2)).ne']
    nlinarith

/-- Chain rule at strictly positive log purity. -/
theorem angle_rate_bound {α : ℝ→ℝ} {b D K : ℝ}
    (hα : HasDerivAt α D b) (ha : 0<α b)
    (hD : |D| ≤ 2*Real.sqrt (Real.exp (α b/2)-1)*K) :
    HasDerivAt (angle ∘ α) (D/(2*Real.sqrt (Real.exp (α b/2)-1))) b ∧
    |D/(2*Real.sqrt (Real.exp (α b/2)-1))|≤K := by
  have he : 0<Real.exp (α b/2)-1 := by
    rw [sub_pos,← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  constructor
  · convert (hasDerivAt_angle ha).comp b hα using 1
    ring
  · rw [abs_div, abs_of_pos (by positivity : 0<2*Real.sqrt (Real.exp (α b/2)-1))]
    exact (div_le_iff₀ (by positivity : 0<2*Real.sqrt (Real.exp (α b/2)-1))).mpr
      (by linarith [hD] : |D| ≤ K * (2*Real.sqrt (Real.exp (α b/2)-1)))

private theorem rational_y_lower :
    (174512/1000000:ℝ) ≤ Real.sqrt (Real.exp (3/100)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0≤(3/100:ℝ)) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem rational_y_upper :
    Real.sqrt (Real.exp (23/2000)-1) ≤ (107548/1000000:ℝ) := by
  have h := Real.exp_bound' (x:=23/2000) (by norm_num) (by norm_num) (n:=7) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

/-- Kernel-checked upper factor throughout the 0.060 log-purity window. -/
theorem window_covariance_factor {a : ℝ} (ha : a≤3/50) :
    2*Real.sqrt (Real.exp (a/2)-1) ≤ (3491/10000:ℝ) := by
  have h := Real.exp_bound' (x:=3/100) (by norm_num) (by norm_num) (n:=7) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have h1 := Real.exp_le_exp.mpr (show a/2≤3/100 by linarith)
  have h2 : Real.sqrt (Real.exp (a/2)-1) ≤ (3491/20000:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  linarith

private def atanLowerPrimitive (x : ℝ) : ℝ := x-x^3/3+x^5/5-x^7/7

private theorem atan_remainder_monotone :
    Monotone (fun x => Real.arctan x - atanLowerPrimitive x) := by
  have hd (x : ℝ) : HasDerivAt (fun x => Real.arctan x-atanLowerPrimitive x)
      (1/(1+x^2)-(1-x^2+x^4-x^6)) x := by
    have h := (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 3)).add
      (((hasDerivAt_id x).pow 5).div_const 5)).sub (((hasDerivAt_id x).pow 7).div_const 7)
    convert (Real.hasDerivAt_arctan x).sub h using 1
    · rfl
    · simp
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  have he : 1/(1+x^2)-(1-x^2+x^4-x^6) = x^8/(1+x^2) := by
    field_simp
    ring
  rw [he]
  positivity

/-- The rigorous angular separation is at least 0.13125, the exact
constant needed for the factor 0.02625 after five-window summation. -/
theorem window_angle_separation :
    (13125/100000:ℝ) ≤ angle (3/50)-angle (23/1000) := by
  let x : ℝ := 107548/1000000
  let y : ℝ := 174512/1000000
  have hm := atan_remainder_monotone (show x≤y by norm_num [x,y])
  have hl := Real.arctan_mono rational_y_lower
  have hu := Real.arctan_mono rational_y_upper
  change Real.arctan x-atanLowerPrimitive x ≤ Real.arctan y-atanLowerPrimitive y at hm
  change Real.arctan y ≤ _ at hl
  change _ ≤ Real.arctan x at hu
  have hr : (13125/100000:ℝ) ≤ 2*(atanLowerPrimitive y-atanLowerPrimitive x) := by
    norm_num [atanLowerPrimitive,x,y]
  unfold angle
  have hx : (23/1000:ℝ)/2=23/2000 := by norm_num
  have hy : (3/50:ℝ)/2=3/100 := by norm_num
  rw [hx,hy]
  have hm' : atanLowerPrimitive y-atanLowerPrimitive x ≤ Real.arctan y-Real.arctan x := by
    linarith only [hm]
  have hdiff := sub_le_sub hl hu
  have hmul := mul_le_mul_of_nonneg_left (hm'.trans hdiff) (by norm_num : (0:ℝ)≤2)
  linarith only [hr,hmul]

/-- Actual finite-window estimate under the log-purity and insertion
derivative hypotheses. Continuity and the endpoint crossing are explicit. -/
theorem window_width_lower {α D : ℝ→ℝ} {b c K : ℝ} (hbc : b<c) (hK : 0<K)
    (hα : ContinuousOn α (Icc b c))
    (ha : ∀ x∈Ioo b c, 0<α x)
    (hD : ∀ x∈Ioo b c, HasDerivAt α (D x) x)
    (hcov : ∀ x∈Ioo b c, |D x|≤2*Real.sqrt (Real.exp (α x/2)-1)*K)
    (hb : α b=23/1000) (hc : α c=3/50) :
    (13125/100000:ℝ)/K ≤ c-b := by
  have hcont : Continuous angle := by unfold angle; fun_prop
  let f : ℝ→ℝ := fun x => K*x-angle (α x)
  have hmono : MonotoneOn f (Icc b c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b c)
    · exact (continuous_const.mul continuous_id).continuousOn.sub (hcont.comp_continuousOn hα)
    · intro x hx
      rw [interior_Icc] at hx
      have h := (angle_rate_bound (hD x hx) (ha x hx) (hcov x hx)).1
      exact (((hasDerivAt_id x).const_mul K).sub h).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h := angle_rate_bound (hD x hx) (ha x hx) (hcov x hx)
      have hd : HasDerivAt f (K-D x/(2*Real.sqrt (Real.exp (α x/2)-1))) x := by
        have hf : f = ((fun y => K*id y)-angle∘α) := by
          funext y; rfl
        rw [hf]
        simpa only [mul_one] using ((hasDerivAt_id x).const_mul K).sub h.1
      rw [hd.deriv]
      exact sub_nonneg.mpr ((abs_le.mp h.2).2)
  have h := hmono ⟨le_rfl,hbc.le⟩ ⟨hbc.le,le_rfl⟩ hbc.le
  change K*b-angle (α b) ≤ K*c-angle (α c) at h
  rw [hb,hc] at h
  apply (div_le_iff₀ hK).mpr
  nlinarith [window_angle_separation]

/-- Exact finite telescoping of the five-step windows. -/
theorem five_window_sum {b K : ℕ→ℝ} {B : ℝ}
    (_hK : ∀ n,0<K n)
    (hlo : ∀ n, (102/100:ℝ)≤b n) (hhi : ∀ n,b n≤B)
    (hwidth : ∀ n,(13125/100000:ℝ)/K n≤b (n+5)-b n)
    (N : ℕ) :
    (102/100:ℝ)+(2625/100000:ℝ)*(∑ n ∈ range N,(K n)⁻¹)≤B := by
  have h1 := Finset.sum_le_sum (s:=range N) (fun n _ => hwidth n)
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum] at h1
  have hsplit1 := Finset.sum_range_add b N 5
  have hsplit2 := Finset.sum_range_add b 5 N
  rw [Nat.add_comm 5 N] at hsplit2
  simp_rw [Nat.add_comm 5] at hsplit2
  rw [Finset.sum_sub_distrib] at h1
  have h2 : (∑ n ∈ range 5,b (N+n)) ≤ 5*B := by
    simpa using (Finset.sum_le_sum (s:=range 5) (fun n _ => hhi (N+n)))
  have h3 : 5*(102/100:ℝ)≤(∑ n ∈ range 5,b n) := by
    simpa using (Finset.sum_le_sum (s:=range 5) (fun n _ => hlo n))
  linarith

/-- Uniform factor cap for any actual contrast in the log-purity window. -/
theorem window_contrast_cap {a D K : ℝ} (ha : a≤3/50) (hK : 0≤K)
    (h : |D|≤2*Real.sqrt (Real.exp (a/2)-1)*K) : |D|≤(3491/10000:ℝ)*K :=
  h.trans (mul_le_mul_of_nonneg_right (window_covariance_factor ha) hK)

/-- If the upper endpoint of the five-step sequence is finite, the
reciprocal covariance bounds form a summable sequence, with the same
quantitative lower bound on that endpoint. -/
theorem five_window_tsum {b K : ℕ→ℝ} {B : ℝ}
    (hK : ∀ n,0<K n)
    (hlo : ∀ n,(102/100:ℝ)≤b n) (hhi : ∀ n,b n≤B)
    (hwidth : ∀ n,(13125/100000:ℝ)/K n≤b (n+5)-b n) :
    Summable (fun n => (K n)⁻¹) ∧
    (102/100:ℝ)+(2625/100000:ℝ)*(∑' n,(K n)⁻¹)≤B := by
  have hnn (n : ℕ) : 0≤(K n)⁻¹ := inv_nonneg.mpr (hK n).le
  have hs (N : ℕ) : (∑ n∈range N,(K n)⁻¹)≤(B-102/100)/(2625/100000) := by
    apply (le_div_iff₀ (by norm_num : 0<(2625/100000:ℝ))).2
    linarith [five_window_sum hK hlo hhi hwidth N]
  refine ⟨summable_of_sum_range_le hnn hs,?_⟩
  have he := Real.tsum_le_of_sum_range_le hnn hs
  have he' := (le_div_iff₀ (by norm_num : 0<(2625/100000:ℝ))).1 he
  linarith

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
