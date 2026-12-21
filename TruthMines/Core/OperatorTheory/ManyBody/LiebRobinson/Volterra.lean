module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc

/-!
# Linear Volterra evolution on a compact interval

The factorial estimate for iterates makes some iterate of the affine Picard
operator contractive on the space of continuous paths. This gives the
nonautonomous evolution without piecing together short-time solutions.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology NNReal

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.Volterra

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
variable {a b : ℝ}

/-- The affine Picard operator on continuous paths in the time interval. -/
noncomputable def picard (hab : a ≤ b) (K : C(ℝ, E)) (x₀ : E)
    (f : C(Icc a b, E)) : C(Icc a b, E) where
  toFun t := x₀ + ∫ r in a..(t : ℝ), K r * f (projIcc a b hab r)
  continuous_toFun := continuous_const.add <|
    (intervalIntegral.differentiable_integral_of_continuous
      (K.continuous.mul (f.continuous.comp continuous_projIcc))).continuous.comp
      continuous_subtype_val

@[simp]
theorem picard_apply (hab : a ≤ b) (K : C(ℝ, E)) (x₀ : E)
    (f : C(Icc a b, E)) (t : Icc a b) :
    picard hab K x₀ f t = x₀ + ∫ r in a..(t : ℝ), K r * f (projIcc a b hab r) :=
  rfl

/-- Elementary time-simplex factor, in the form needed for iteration. -/
theorem integral_elapsed_pow (a t : ℝ) (n : ℕ) :
    (∫ r in a..t, (r - a) ^ n) = (t - a) ^ (n + 1) / (n + 1 : ℝ) := by
  calc
    _ = ∫ r in a - a..t - a, r ^ n :=
      intervalIntegral.integral_comp_sub_right (f := fun r : ℝ => r ^ n) a
    _ = _ := by rw [sub_self, integral_pow]; simp

/-- The pointwise estimate for differences of iterated Picard paths. -/
theorem iterate_sub_le (hab : a ≤ b) (K : C(ℝ, E)) (x₀ : E)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ r ∈ Icc a b, ‖K r‖ ≤ M)
    (f g : C(Icc a b, E)) (n : ℕ) (t : Icc a b) :
    ‖(picard hab K x₀)^[n] f t - (picard hab K x₀)^[n] g t‖ ≤
      (M * ((t : ℝ) - a)) ^ n / (n.factorial : ℝ) * ‖f - g‖ := by
  induction n generalizing t with
  | zero =>
    simpa using ContinuousMap.norm_coe_le_norm (f - g) t
  | succ n ih =>
    let F := (picard hab K x₀)^[n] f
    let G := (picard hab K x₀)^[n] g
    simp only [Function.iterate_succ_apply']
    change ‖picard hab K x₀ F t - picard hab K x₀ G t‖ ≤ _
    have hF : Continuous (fun r : ℝ => K r * F (projIcc a b hab r)) :=
      K.continuous.mul (F.continuous.comp continuous_projIcc)
    have hG : Continuous (fun r : ℝ => K r * G (projIcc a b hab r)) :=
      K.continuous.mul (G.continuous.comp continuous_projIcc)
    have hdiff : Continuous
        (fun r : ℝ => K r * (F (projIcc a b hab r) - G (projIcc a b hab r))) :=
      K.continuous.mul ((F.continuous.comp continuous_projIcc).sub
        (G.continuous.comp continuous_projIcc))
    let D := ‖f - g‖
    let major : ℝ → ℝ := fun r => M * ((M * (r - a)) ^ n / (n.factorial : ℝ) * D)
    have hmaj : Continuous major := by
      dsimp [major]
      fun_prop
    have heq : picard hab K x₀ F t - picard hab K x₀ G t =
        ∫ r in a..(t : ℝ), K r * (F (projIcc a b hab r) - G (projIcc a b hab r)) := by
      simp only [picard_apply, add_sub_add_left_eq_sub, mul_sub]
      exact (intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _)).symm
    rw [heq]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
    refine (intervalIntegral.integral_mono_on t.2.1 (hdiff.norm.intervalIntegrable _ _)
      (hmaj.intervalIntegrable _ _) fun r hr => ?_).trans ?_
    · have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans t.2.2⟩
      have hc : projIcc a b hab r = ⟨r, hr'⟩ := projIcc_of_mem hab hr'
      rw [hc]
      exact (norm_mul_le _ _).trans <|
        mul_le_mul (hK r hr') (ih ⟨r, hr'⟩) (norm_nonneg _) hM
    · apply le_of_eq
      have hm : major = fun r : ℝ => (r - a) ^ n * (M ^ (n + 1) / (n.factorial : ℝ) * D) := by
        funext r
        dsimp [major]
        rw [mul_pow, pow_succ]
        ring
      rw [hm, intervalIntegral.integral_mul_const, integral_elapsed_pow, mul_pow,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      dsimp [D]
      field_simp [ne_of_gt hn, ne_of_gt hnfac]

/-- A finite iterate has Lipschitz constant strictly less than one. -/
theorem hasContractingIterate (hab : a ≤ b) (K : C(ℝ, E)) (x₀ : E)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ r ∈ Icc a b, ‖K r‖ ≤ M) :
    ∃ (n : ℕ) (q : ℝ≥0), ContractingWith q (picard hab K x₀)^[n] := by
  have hlim : Tendsto (fun n : ℕ => (M * (b - a)) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (M * (b - a))).tendsto_atTop_zero
  have hh : ∀ᶠ n : ℕ in atTop, (M * (b - a)) ^ n / (n.factorial : ℝ) ∈ Iio (1 : ℝ) :=
    hlim (Iio_mem_nhds zero_lt_one)
  obtain ⟨n, hn⟩ := hh.exists
  let q : ℝ≥0 := ⟨(M * (b - a)) ^ n / (n.factorial : ℝ),
    div_nonneg (pow_nonneg (mul_nonneg hM (sub_nonneg.mpr hab)) _) (by positivity)⟩
  refine ⟨n, q, ?_, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  · exact hn
  · simp only [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg q.2 (norm_nonneg _))).2
    intro t
    rw [ContinuousMap.sub_apply]
    refine (iterate_sub_le hab K x₀ hM hK f g n t).trans ?_
    change (M * ((t : ℝ) - a)) ^ n / (n.factorial : ℝ) * ‖f - g‖ ≤
      (M * (b - a)) ^ n / (n.factorial : ℝ) * ‖f - g‖
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (mul_nonneg hM (sub_nonneg.mpr t.2.1))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hM) _

/-- The initial value problem with a continuous bounded generator on a compact
interval has a solution obtained by a contracting iterate. The extension
outside that interval is used only to state ordinary x-derivatives at its endpoints. -/
theorem exists_linear_evolution (hab : a ≤ b) (K : C(ℝ, E)) (x₀ : E)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ r ∈ Icc a b, ‖K r‖ ≤ M) :
    ∃ u : ℝ → E, Continuous u ∧ u a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivAt u (K t * u t) t := by
  obtain ⟨n, q, hq⟩ := hasContractingIterate hab K x₀ hM hK
  let f := (ContractingWith.fixedPoint _ hq : C(Icc a b, E))
  have hf : picard hab K x₀ f = f := hq.isFixedPt_fixedPoint_iterate
  let integrand := fun r : ℝ => K r * f (projIcc a b hab r)
  have hcontinuous : Continuous integrand :=
    K.continuous.mul (f.continuous.comp continuous_projIcc)
  let u := fun t : ℝ => x₀ + ∫ r in a..t, integrand r
  have hrestriction (t : Icc a b) : u t = f t :=
    DFunLike.congr_fun hf t
  refine ⟨u, continuous_const.add
    (intervalIntegral.differentiable_integral_of_continuous hcontinuous).continuous, ?_, ?_⟩
  · simp [u]
  · intro t ht
    have hFTC := intervalIntegral.integral_hasDerivAt_right
      (hcontinuous.intervalIntegrable a t)
      hcontinuous.aestronglyMeasurable.stronglyMeasurableAtFilter hcontinuous.continuousAt
    have hv : HasDerivAt u (integrand t) t := hFTC.const_add x₀
    have hrite : f (projIcc a b hab t) = u t := by
      rw [projIcc_of_mem hab ht]
      exact (hrestriction ⟨t, ht⟩).symm
    simpa only [integrand, hrite] using hv

/-- A linear evolution with skew-adjoint generator preserves the initial
star-product. This is proved in the same normed algebra used for the evolution. -/
theorem star_mul_self_of_skew [StarRing E] [ContinuousStar E] [StarModule ℝ E]
    (K : ℝ → E) (u : ℝ → E) (hua : u a = 1)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (K t * u t) t)
    (hKstar : ∀ t ∈ Icc a b, star (K t) = -K t)
    (t : ℝ) (ht : t ∈ Icc a b) : star (u t) * u t = 1 := by
  let w : ℝ → E := fun r => star (u r) * u r
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := w) (f' := fun _ => (0 : E)) (a := a) (b := t)
    (fun r hr => by
      rw [uIcc_of_le ht.1] at hr
      have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
      have hd : star (K r * u r) * u r + star (u r) * (K r * u r) = 0 := by
        simp [star_mul, hKstar r hr', mul_assoc]
      have hv := (hu r hr').star.mul (hu r hr')
      rw [hd] at hv
      exact hv)
    intervalIntegrable_const
  have hz : 0 = star (u t) * u t - 1 := by simpa [w, hua] using h0
  exact sub_eq_zero.mp hz.symm

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.Volterra
