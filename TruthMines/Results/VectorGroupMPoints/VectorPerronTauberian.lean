module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Results.VectorGroupMPoints.Statement

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TruthMines.Results.VectorGroupMPoints.VectorGroupAdeles
import TruthMines.Results.VectorGroupMPoints.UnramifiedVectorEuler

/-!
# Higher-Order Smoothed Perron Contour Shift, Exact Leading-Constant Extraction, and Rescaled Tauberian Theorem

This module proves Moerman's Conjecture 1.4 (`arXiv:2512.07654v3`)—including the exact §8
Tamagawa-measure leading constant `moermanVectorLeadingConstant` and strengthened to a full
log-polynomial main term `B^a P(log B)` with power-saving error `O(B^{a - δ})`—by applying a
`(d_growth + 2)`-fold smoothed Perron contour shift and `(d_growth + 2)` iterated adaptive-step
first-difference unsmoothing stages to the normalized height zeta regularization
`vector_group_m_point_zeta_meromorphic_regularization` (`H_1(x) = H_λ(x)^a`), preserving the exact
leading coefficient at every unsmoothing step and rescaling `X = B^a` (`log X = a log B`) back to
arbitrary height bounds `B ≥ 2`.
-/

open Filter Finset Function MeasureTheory NumberField intervalIntegral Set Topology
open scoped Classical Real Interval NumberField
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.VectorGroupMPoints

/-! ### Section 1: Iterated `dslope` Taylor decomposition and Cauchy rectangle residue formula -/

private def iterDslope (f : ℂ → ℂ) (c : ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | k + 1 => dslope (iterDslope f c k) c

private lemma differentiableOn_iterDslope {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ} (hc : c ∈ U) (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ (iterDslope f c n) U := by
  induction n with
  | zero => exact hf
  | succ k ih =>
    simpa only [iterDslope] using (Complex.differentiableOn_dslope (hU.mem_nhds hc)).mpr ih

private lemma differentiable_iterDslope {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c : ℂ) (n : ℕ) : Differentiable ℂ (iterDslope f c n) := by
  rw [← differentiableOn_univ] at hf ⊢
  exact differentiableOn_iterDslope isOpen_univ (mem_univ c) hf n

private lemma iterDslope_taylor (f : ℂ → ℂ) (c : ℂ) (n : ℕ) (z : ℂ) :
    f z = (∑ k ∈ range n, iterDslope f c k c * (z - c) ^ k) +
      (z - c) ^ n * iterDslope f c n z := by
  induction n with
  | zero => simp [iterDslope]
  | succ k ih =>
    have hstep : iterDslope f c k z =
        iterDslope f c k c + (z - c) * iterDslope f c (k + 1) z := by
      have h := sub_smul_dslope (iterDslope f c k) c z
      simp only [smul_eq_mul] at h
      change (z - c) * iterDslope f c (k + 1) z = iterDslope f c k z - iterDslope f c k c at h
      linear_combination -h
    rw [ih, hstep, Finset.sum_range_succ, pow_succ]
    ring

private lemma exp_taylor_holomorphic (c L : ℂ) (n : ℕ) :
    ∃ E_rem : ℂ → ℂ, Differentiable ℂ E_rem ∧
      ∀ z : ℂ, Complex.exp ((z - c) * L) =
        (∑ j ∈ range n, (L ^ j / (j.factorial : ℂ)) * (z - c) ^ j) +
          (z - c) ^ n * E_rem z := by
  let F_E (z : ℂ) : ℂ :=
    Complex.exp ((z - c) * L) - ∑ j ∈ range n, (L ^ j / (j.factorial : ℂ)) * (z - c) ^ j
  have hF_diff : Differentiable ℂ F_E := by
    refine (((differentiable_id.sub_const c).mul_const L).cexp).sub ?_
    intro z
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact ((differentiableAt_id.sub_const c).pow j).const_mul _
  have hzero : ∀ k < n, iterDslope F_E c k c = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkn
      have hFE_eq : ∀ z : ℂ, F_E z = (z - c) ^ k * iterDslope F_E c k z := by
        intro z
        have ht := iterDslope_taylor F_E c k z
        have hsum0 : ∑ r ∈ range k, iterDslope F_E c r c * (z - c) ^ r = 0 :=
          Finset.sum_eq_zero fun r hr => by
            rw [ih r (mem_range.mp hr) ((mem_range.mp hr).trans hkn), zero_mul]
        rw [hsum0, zero_add] at ht
        exact ht
      have hcont : ContinuousAt (iterDslope F_E c k) c :=
        (differentiable_iterDslope hF_diff c k).continuous.continuousAt
      have htend1 : Tendsto (iterDslope F_E c k) (𝓝[≠] c) (𝓝 (iterDslope F_E c k c)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htend0 : Tendsto (iterDslope F_E c k) (𝓝[≠] c) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        let K_bd : ℝ := ‖L‖ ^ n * Real.exp ‖L‖
        have hupper : Tendsto (fun z : ℂ => K_bd * ‖z - c‖ ^ (n - k)) (𝓝[≠] c) (𝓝 0) := by
          have hsub : Tendsto (fun z : ℂ => ‖z - c‖) (𝓝[≠] c) (𝓝 0) := by
            have h1 : Tendsto (fun z : ℂ => ‖z - c‖) (𝓝 c) (𝓝 ‖c - c‖) :=
              ((continuous_id.sub continuous_const).norm).tendsto c
            simpa using h1.mono_left nhdsWithin_le_nhds
          have hnk : n - k ≠ 0 := Nat.sub_ne_zero_of_lt hkn
          simpa only [zero_pow hnk, mul_zero] using (hsub.pow (n - k)).const_mul K_bd
        refine squeeze_zero_norm' ?_ hupper
        have hball : {z : ℂ | ‖z - c‖ < 1} ∈ 𝓝 c :=
          (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).mem_nhds
            (by simp)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with z hzne hz1
        rw [norm_norm]
        have hsub_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
        have hFE_bound : ‖F_E z‖ ≤ K_bd * ‖z - c‖ ^ n := by
          have hsum_eq :
              (∑ j ∈ range n, ((z - c) * L) ^ j / (j.factorial : ℂ)) =
                ∑ j ∈ range n, (L ^ j / (j.factorial : ℂ)) * (z - c) ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow]; ring
          have hexp := Complex.norm_exp_sub_sum_le_norm_mul_exp ((z - c) * L) n
          rw [hsum_eq] at hexp
          change ‖F_E z‖ ≤ _ at hexp
          refine hexp.trans ?_
          rw [norm_mul]
          have hexp_le : Real.exp (‖z - c‖ * ‖L‖) ≤ Real.exp ‖L‖ :=
            Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg L) hz1.le)
          calc
            (‖z - c‖ * ‖L‖) ^ n * Real.exp (‖z - c‖ * ‖L‖)
              ≤ (‖z - c‖ ^ n * ‖L‖ ^ n) * Real.exp ‖L‖ := by
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = K_bd * ‖z - c‖ ^ n := by dsimp only [K_bd]; ring
        have hmul_eq : ‖z - c‖ ^ k * ‖iterDslope F_E c k z‖ = ‖F_E z‖ := by
          rw [← norm_pow, ← norm_mul, ← hFE_eq z]
        have hpow_split : ‖z - c‖ ^ n = ‖z - c‖ ^ k * ‖z - c‖ ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn.le]
        rw [hpow_split] at hFE_bound
        have hineq : ‖z - c‖ ^ k * ‖iterDslope F_E c k z‖ ≤
            ‖z - c‖ ^ k * (K_bd * ‖z - c‖ ^ (n - k)) := by
          linarith
        exact le_of_mul_le_mul_left hineq (pow_pos hsub_pos k)
      exact tendsto_nhds_unique htend1 htend0
  refine ⟨iterDslope F_E c n, differentiable_iterDslope hF_diff c n, fun z => ?_⟩
  have ht := iterDslope_taylor F_E c n z
  have hsum0 : ∑ k ∈ range n, iterDslope F_E c k c * (z - c) ^ k = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hzero k (mem_range.mp hk), zero_mul]
  rw [hsum0, zero_add] at ht
  dsimp only [F_E] at ht
  linear_combination ht

private lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-r)) volume := by
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-r)) :=
    (continuous_const.add continuous_abs).rpow_const fun t =>
      Or.inl (by change (1 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t])
  have hIcc : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-r)) (Icc (-1 : ℝ) 1) volume :=
    hcont.integrableOn_Icc
  have hr_lt : -r < -1 := by linarith
  have hioi_dom : IntegrableOn (fun x : ℝ => x ^ (-r)) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt hr_lt zero_lt_one
  have hpos_int : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-r)) (Set.Ioi (1 : ℝ)) volume := by
    refine hioi_dom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg x]) _),
      abs_of_pos hx_pos, Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos r)
      (Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith))
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
  have hneg_int : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-r)) (Set.Iio (-1 : ℝ)) volume := by
    rw [← hpre]
    have hcomp : (fun x : ℝ => (1 + |x|) ^ (-r)) =
        (fun x : ℝ => (1 + |x|) ^ (-r)) ∘ (fun x : ℝ => -x) := by
      funext x; simp [abs_neg]
    rw [hcomp]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_int
  have hcompl_eq : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or,
      not_le]
  have hcompl : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-r)) (Icc (-1 : ℝ) 1)ᶜ volume := by
    rw [hcompl_eq]
    exact hneg_int.union hpos_int
  rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
  exact hIcc.union hcompl

private lemma norm_pm_add_mul_I_pow_ge {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 1 ≤ R)
    (x : ℝ) (hx : |x| = R) (t : ℝ) :
    (R / 4) * (1 + |t|) ^ 2 ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 1) := by
  set N := ‖(x : ℂ) + (t : ℂ) * Complex.I‖
  have h1 : R ≤ N := by
    have hre : (((x : ℂ) + (t : ℂ) * Complex.I).re) = x := by simp
    rw [← hx, ← hre]
    exact Complex.abs_re_le_norm _
  have h2 : |t| ≤ N := by
    have him : (((x : ℂ) + (t : ℂ) * Complex.I).im) = t := by simp
    rw [← him]
    exact Complex.abs_im_le_norm _
  have hhalf : (1 + |t|) / 2 ≤ N := by linarith
  have hsq : ((1 + |t|) / 2) ^ 2 ≤ N ^ 2 :=
    pow_le_pow_left₀ (by positivity) hhalf 2
  have hmul : R * (((1 + |t|) / 2) ^ 2) ≤ N * N ^ 2 :=
    mul_le_mul h1 hsq (by positivity) (zero_le_one.trans (hR.trans h1))
  have hcube : (R / 4) * (1 + |t|) ^ 2 ≤ N ^ 3 := by
    linarith [show R * (((1 + |t|) / 2) ^ 2) = (R / 4) * (1 + |t|) ^ 2 by ring,
      show N * N ^ 2 = N ^ 3 by ring]
  exact hcube.trans (pow_le_pow_right₀ (hR.trans h1) (by omega : 3 ≤ k + 1))

private def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I))

private def rectBorder (a b T : ℝ) : Set ℂ :=
  {z : ℂ | (z.re ∈ uIcc a b ∧ (z.im = -T ∨ z.im = T)) ∨
    ((z.re = a ∨ z.re = b) ∧ z.im ∈ uIcc (-T) T)}

private lemma not_mem_rectBorder_of_real {a b c T : ℝ}
    (hac : a < c) (hcb : c < b) (hT : 0 < T) :
    (c : ℂ) ∉ rectBorder a b T := by
  intro hmem
  rcases hmem with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
  · simp at him; linarith
  · simp at him; linarith
  · simp at hre; linarith
  · simp at hre; linarith

private lemma rectBoundary_eq_zero_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    {a b T : ℝ}
    (hsub : uIcc a b ×ℂ uIcc (-T) T ⊆ U) (hf : DifferentiableOn ℂ f U) :
    rectBoundary f a b T = 0 := by
  let z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hrect : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    rw [hz_re, hw_re, hz_im, hw_im]
    exact hf.mono hsub
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hrect
  simpa only [rectBoundary, hz_re, hz_im, hw_re, hw_im] using h0

private lemma continuousOn_horiz_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) (uIcc a b) ∧
      ContinuousOn (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * Complex.I)) (uIcc a b) := by
  have h1 : Continuous (fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have h2 : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine ⟨hf.comp h1.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩),
    hf.comp h2.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)⟩

private lemma continuousOn_vert_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) ∧
      ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) := by
  have h1 : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h2 : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ⟨hf.comp h1.continuousOn (fun y hy => Or.inr ⟨Or.inl (by simp), by simpa using hy⟩),
    hf.comp h2.continuousOn (fun y hy => Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)⟩

private lemma rectBoundary_congr {f g : ℂ → ℂ} {a b T : ℝ}
    (heq : ∀ z ∈ rectBorder a b T, f z = g z) :
    rectBoundary f a b T = rectBoundary g a b T := by
  unfold rectBoundary
  have hb1 : ∀ x ∈ uIcc a b,
      f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) = g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have hb2 : ∀ x ∈ uIcc a b,
      f ((x : ℂ) + (T : ℂ) * Complex.I) = g ((x : ℂ) + (T : ℂ) * Complex.I) :=
    fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hv1 : ∀ y ∈ uIcc (-T) T,
      f ((b : ℂ) + (y : ℂ) * Complex.I) = g ((b : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => heq _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
  have hv2 : ∀ y ∈ uIcc (-T) T,
      f ((a : ℂ) + (y : ℂ) * Complex.I) = g ((a : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => heq _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
  rw [intervalIntegral.integral_congr hb1, intervalIntegral.integral_congr hb2,
    intervalIntegral.integral_congr hv1, intervalIntegral.integral_congr hv2]

private lemma rectBoundary_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) (hg : ContinuousOn g (rectBorder a b T)) :
    rectBoundary (fun z => f z + g z) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  obtain ⟨hfh1, hfh2⟩ := continuousOn_horiz_of_rectBorder hf
  obtain ⟨hgh1, hgh2⟩ := continuousOn_horiz_of_rectBorder hg
  obtain ⟨hfv1, hfv2⟩ := continuousOn_vert_of_rectBorder hf
  obtain ⟨hgv1, hgv2⟩ := continuousOn_vert_of_rectBorder hg
  unfold rectBoundary
  rw [intervalIntegral.integral_add hfh1.intervalIntegrable hgh1.intervalIntegrable,
    intervalIntegral.integral_add hfh2.intervalIntegrable hgh2.intervalIntegrable,
    intervalIntegral.integral_add hfv2.intervalIntegrable hgv2.intervalIntegrable,
    intervalIntegral.integral_add hfv1.intervalIntegrable hgv1.intervalIntegrable]
  simp only [smul_eq_mul]
  ring

private lemma rectBoundary_const_mul (d : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary (fun z => d * f z) a b T = d * rectBoundary f a b T := by
  unfold rectBoundary
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private lemma rectBoundary_finset_sum {α : Type*} (S_idx : Finset α) (g : α → ℂ → ℂ)
    {a b T : ℝ} (hg : ∀ i ∈ S_idx, ContinuousOn (g i) (rectBorder a b T)) :
    rectBoundary (fun z => ∑ i ∈ S_idx, g i z) a b T =
      ∑ i ∈ S_idx, rectBoundary (g i) a b T := by
  induction S_idx using Finset.induction_on with
  | empty =>
    simp [rectBoundary]
  | insert i₀ S₀ hi₀ ih =>
    have hgi₀ : ContinuousOn (g i₀) (rectBorder a b T) :=
      hg i₀ (Finset.mem_insert_self i₀ S₀)
    have hsum : ContinuousOn (fun z => ∑ i ∈ S₀, g i z) (rectBorder a b T) :=
      continuousOn_finsetSum S₀ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfn : (fun z => ∑ i ∈ insert i₀ S₀, g i z) =
        fun z => g i₀ z + ∑ i ∈ S₀, g i z := by
      funext z; exact Finset.sum_insert hi₀
    rw [hfn, rectBoundary_add hgi₀ hsum, Finset.sum_insert hi₀,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

private lemma hasDerivAt_neg_inv_sub_pow {c : ℂ} {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hzc : z ≠ c) :
    HasDerivAt
      (fun w : ℂ => -((((k - 1 : ℕ) : ℂ))⁻¹ * ((w - c) ^ (k - 1))⁻¹))
      (((z - c) ^ k)⁻¹) z := by
  set m : ℕ := k - 1
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hu_ne : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have hpow_ne : (z - c) ^ m ≠ 0 := pow_ne_zero m hu_ne
  have h1 : HasDerivAt (fun w : ℂ => (w - c) ^ m) ((m : ℂ) * (z - c) ^ (m - 1)) z := by
    have hp : HasDerivAt (fun w : ℂ => (w - c) ^ m) ((m : ℂ) * (z - c) ^ (m - 1) * 1) z :=
      ((hasDerivAt_id' z).sub_const c).pow m
    rwa [mul_one] at hp
  have h2 : HasDerivAt (fun w : ℂ => -(((m : ℂ))⁻¹ * ((w - c) ^ m)⁻¹))
      (-((m : ℂ)⁻¹) * (-((m : ℂ) * (z - c) ^ (m - 1)) / ((z - c) ^ m) ^ 2)) z := by
    have hinv : HasDerivAt (fun w : ℂ => ((w - c) ^ m)⁻¹)
        (-((m : ℂ) * (z - c) ^ (m - 1)) / ((z - c) ^ m) ^ 2) z := h1.inv hpow_ne
    have hcm := hinv.const_mul (-((m : ℂ)⁻¹))
    have hfn : (fun w : ℂ => -((m : ℂ)⁻¹) * ((w - c) ^ m)⁻¹) =
        (fun w : ℂ => -(((m : ℂ))⁻¹ * ((w - c) ^ m)⁻¹)) := by
      funext w; ring
    rwa [hfn] at hcm
  refine h2.congr_deriv ?_
  have hpow_eq : (z - c) ^ (m - 1) * (z - c) ^ k = ((z - c) ^ m) ^ 2 := by
    rw [← pow_add, ← pow_mul, show m - 1 + k = m * 2 by omega]
  have hpowk_ne : (z - c) ^ k ≠ 0 := pow_ne_zero k hu_ne
  have hsq_ne : ((z - c) ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hpow_ne
  rw [← mul_div_assoc, inv_eq_one_div ((z - c) ^ k), div_eq_div_iff hsq_ne hpowk_ne]
  calc
    (-((m : ℂ)⁻¹) * -((m : ℂ) * (z - c) ^ (m - 1))) * (z - c) ^ k
      = ((m : ℂ)⁻¹ * (m : ℂ)) * ((z - c) ^ (m - 1) * (z - c) ^ k) := by ring
    _ = 1 * ((z - c) ^ m) ^ 2 := by rw [inv_mul_cancel₀ hm_ne, hpow_eq]

private lemma rectBoundary_sub_pow_inv_eq_zero {a b c T : ℝ}
    (hac : a < c) (hcb : c < b) (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    rectBoundary (fun z : ℂ => ((z - (c : ℂ)) ^ k)⁻¹) a b T = 0 := by
  let F (w : ℂ) : ℂ := -((((k - 1 : ℕ) : ℂ))⁻¹ * ((w - (c : ℂ)) ^ (k - 1))⁻¹)
  have hnot := not_mem_rectBorder_of_real hac hcb hT
  have hcont_f : ContinuousOn (fun z : ℂ => ((z - (c : ℂ)) ^ k)⁻¹) (rectBorder a b T) := by
    refine (((continuous_id'.sub continuous_const).pow k).continuousOn).inv₀ fun z hz => ?_
    refine pow_ne_zero k (sub_ne_zero.mpr fun hEq => hnot ?_)
    change z = (c : ℂ) at hEq
    rwa [← hEq]
  obtain ⟨hch1, hch2⟩ := continuousOn_horiz_of_rectBorder hcont_f
  obtain ⟨hcv1, hcv2⟩ := continuousOn_vert_of_rectBorder hcont_f
  have hbot :
      (∫ x : ℝ in a..b, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      (fun x hx => ?_) hch1.intervalIntegrable
    have hne : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
    have hc_raw :=
      (hasDerivAt_neg_inv_sub_pow hk hne).comp (x : ℂ)
        ((hasDerivAt_id' (x : ℂ)).add_const (((-T : ℝ) : ℂ) * Complex.I))
    rw [mul_one] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have htop :
      (∫ x : ℝ in a..b, (((x : ℂ) + (T : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + (T : ℂ) * Complex.I) - F ((a : ℂ) + (T : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * Complex.I))
      (fun x hx => ?_) hch2.intervalIntegrable
    have hne : (x : ℂ) + (T : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
    have hc_raw :=
      (hasDerivAt_neg_inv_sub_pow hk hne).comp (x : ℂ)
        ((hasDerivAt_id' (x : ℂ)).add_const ((T : ℂ) * Complex.I))
    rw [mul_one] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have hright :
      Complex.I • (∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + (T : ℂ) * Complex.I) - F ((b : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I))
      (fun y hy => ?_) (hcv2.intervalIntegrable.const_mul Complex.I)
    have hne : (b : ℂ) + (y : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
    have hlin : HasDerivAt (fun w : ℂ => (b : ℂ) + w * Complex.I) (1 * Complex.I) (y : ℂ) :=
      ((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (b : ℂ)
    rw [one_mul] at hlin
    have hc_raw := (hasDerivAt_neg_inv_sub_pow hk hne).comp (y : ℂ) hlin
    rw [mul_comm _ Complex.I] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have hleft :
      Complex.I • (∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((a : ℂ) + (T : ℂ) * Complex.I) - F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I))
      (fun y hy => ?_) (hcv1.intervalIntegrable.const_mul Complex.I)
    have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
    have hlin : HasDerivAt (fun w : ℂ => (a : ℂ) + w * Complex.I) (1 * Complex.I) (y : ℂ) :=
      ((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (a : ℂ)
    rw [one_mul] at hlin
    have hc_raw := (hasDerivAt_neg_inv_sub_pow hk hne).comp (y : ℂ) hlin
    rw [mul_comm _ Complex.I] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  unfold rectBoundary
  rw [hbot, htop, hright, hleft]
  ring

private lemma vertical_inv_integral {δ : ℝ} (hδ : δ ≠ 0) (T : ℝ) :
    (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
  have hden_pos : ∀ y : ℝ, 0 < δ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (sq_nonneg y)
  have hinv_eq : ∀ y : ℝ,
      ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro y
    have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
    have hden_ne_c : ((δ ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    have hmul :
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
          (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
            Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 1 := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
            ((δ : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) -
              Complex.I * ((y : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ))))
          = ((δ : ℂ) ^ 2 - (y : ℂ) ^ 2 * (Complex.I * Complex.I)) /
              ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) := by ring
        _ = ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
            rw [hI2]; ring
        _ = 1 := div_self (by simpa using hden_ne_c)
    have hne_z : (δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    apply mul_left_cancel₀ hne_z
    rw [mul_inv_cancel₀ hne_z, hmul]
  simp_rw [hinv_eq]
  have hc1 : Continuous (fun y : ℝ => ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne')
  have hc2 : Continuous (fun y : ℝ => Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_id.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne'))
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hint_re :
      (∫ y : ℝ in (-T)..T, ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
    have hreal :
        (∫ y : ℝ in (-T)..T, δ / (δ ^ 2 + y ^ 2)) = 2 * Real.arctan (T / δ) := by
      have hInt : IntervalIntegrable (fun y : ℝ => δ / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_const.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Real.arctan (y / δ))
        (f' := fun y : ℝ => δ / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hd := ((hasDerivAt_id' y).div_const δ).arctan
          refine hd.congr_deriv ?_
          have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
          field_simp [hδ, hden_ne])
        hInt
      rw [hftc, neg_div, Real.arctan_neg]
      ring
    rw [intervalIntegral.integral_ofReal, hreal]
  have hint_im :
      (∫ y : ℝ in (-T)..T, ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 0 := by
    have hreal : (∫ y : ℝ in (-T)..T, y / (δ ^ 2 + y ^ 2)) = 0 := by
      have hInt : IntervalIntegrable (fun y : ℝ => y / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_id.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (1 / 2 : ℝ) * Real.log (δ ^ 2 + y ^ 2))
        (f' := fun y : ℝ => y / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hpoly : HasDerivAt (fun u : ℝ => δ ^ 2 + u ^ 2) (2 * y) y := by
            simpa using ((hasDerivAt_pow 2 y).const_add (δ ^ 2))
          have hd := (hpoly.log (hden_pos y).ne').const_mul (1 / 2 : ℝ)
          refine hd.congr_deriv ?_
          have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
          field_simp [hden_ne])
        hInt
      rw [hftc, neg_sq, sub_self]
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  rw [hint_re, hint_im, mul_zero, sub_zero]

private lemma tendsto_rectBoundary_sub_inv {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    Tendsto (fun T : ℝ => rectBoundary (fun z : ℂ => (z - (c : ℂ))⁻¹) a b T)
      atTop (𝓝 ((2 * Real.pi : ℂ) * Complex.I)) := by
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto
        (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ))⁻¹))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun T : ℝ => T⁻¹ * |b - a|) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const |b - a|
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_norm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [norm_inv]
    have him : |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)).im)| = T := by
      simp [abs_mul, hsgn, abs_of_pos hT]
    have hle : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)‖ := by
      calc
        T = |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)).im)| := him.symm
        _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)‖ :=
          Complex.abs_im_le_norm _
    exact inv_anti₀ hT hle
  have hbot : Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 0) := by
    simpa using hhoriz (-1) (by norm_num)
  have htop : Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + (T : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 0) := by
    simpa using hhoriz 1 (by norm_num)
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hδR_pos : 0 < b - c := sub_pos.mpr hcb
  have hδL_pos : 0 < c - a := sub_pos.mpr hac
  have hright : Tendsto
      (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 (Complex.I * (Real.pi : ℂ))) := by
    have heq : ∀ T : ℝ,
        Complex.I • (∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹)) =
          Complex.I * ((2 * Real.arctan (T / (b - c)) : ℝ) : ℂ) := by
      intro T
      rw [smul_eq_mul]
      congr 1
      have hcongr : ∀ y : ℝ,
          ((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹ =
            (((b - c : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
        intro y; push_cast; ring_nf
      simp_rw [hcongr]
      exact vertical_inv_integral hδR_pos.ne' T
    simp_rw [heq]
    have ht1 : Tendsto (fun T : ℝ => T / (b - c)) atTop atTop :=
      tendsto_id.atTop_div_const hδR_pos
    have ht2 : Tendsto (fun T : ℝ => 2 * Real.arctan (T / (b - c))) atTop (𝓝 Real.pi) := by
      have h := (harc_top.comp ht1).const_mul (2 : ℝ)
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h
    exact ((Complex.continuous_ofReal.tendsto Real.pi).comp ht2).const_mul Complex.I
  have hleft : Tendsto
      (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 (Complex.I * ((-Real.pi : ℝ) : ℂ))) := by
    have heq : ∀ T : ℝ,
        Complex.I • (∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹)) =
          Complex.I * ((-2 * Real.arctan (T / (c - a)) : ℝ) : ℂ) := by
      intro T
      rw [smul_eq_mul]
      congr 1
      have hcongr : ∀ y : ℝ,
          ((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹ =
            (((a - c : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
        intro y; push_cast; ring_nf
      simp_rw [hcongr]
      rw [vertical_inv_integral (sub_ne_zero.mpr hac.ne) T]
      have hneg : T / (a - c) = -(T / (c - a)) := by
        rw [← div_neg, neg_sub]
      rw [hneg, Real.arctan_neg]
      push_cast; ring
    simp_rw [heq]
    have ht1 : Tendsto (fun T : ℝ => T / (c - a)) atTop atTop :=
      tendsto_id.atTop_div_const hδL_pos
    have ht2 : Tendsto (fun T : ℝ => -2 * Real.arctan (T / (c - a))) atTop (𝓝 (-Real.pi)) := by
      have h := (harc_top.comp ht1).const_mul (-2 : ℝ)
      have hpi : (-2 : ℝ) * (Real.pi / 2) = -Real.pi := by ring
      rwa [hpi] at h
    exact ((Complex.continuous_ofReal.tendsto (-Real.pi)).comp ht2).const_mul Complex.I
  have hcomb := ((hbot.sub htop).add hright).sub hleft
  have hlim : (0 : ℂ) - 0 + Complex.I * (Real.pi : ℂ) -
      Complex.I * ((-Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hlim] at hcomb
  exact hcomb

private theorem shifted_line_laurent_integral
    {U : Set ℂ} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hsub : ∀ T : ℝ, 0 ≤ T → uIcc a b ×ℂ uIcc (-T) T ⊆ U)
    {M R_hol : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℂ)
    (hR : DifferentiableOn ℂ R_hol U)
    (hM_eq : ∀ {z : ℂ}, z ∈ U → z ≠ (c : ℂ) →
      M z = (∑ k ∈ range n, d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) + R_hol z)
    (hint_a : Integrable (fun t : ℝ => M ((a : ℂ) + (t : ℂ) * Complex.I)) volume)
    (hint_b : Integrable (fun t : ℝ => M ((b : ℂ) + (t : ℂ) * Complex.I)) volume)
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, M ((x : ℂ) + (T : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, M ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * d (n - 1) := by
  have hborder_sub : ∀ {T : ℝ}, 0 ≤ T → rectBorder a b T ⊆ uIcc a b ×ℂ uIcc (-T) T := by
    intro T _ z hz
    have hT_mem1 : (-T : ℝ) ∈ uIcc (-T) T := left_mem_uIcc
    have hT_mem2 : T ∈ uIcc (-T) T := right_mem_uIcc
    have ha_mem : a ∈ uIcc a b := left_mem_uIcc
    have hb_mem : b ∈ uIcc a b := right_mem_uIcc
    rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
    · exact ⟨hre, him ▸ hT_mem1⟩
    · exact ⟨hre, him ▸ hT_mem2⟩
    · exact ⟨hre ▸ ha_mem, him⟩
    · exact ⟨hre ▸ hb_mem, him⟩
  have hrect_T : ∀ {T : ℝ}, 0 < T →
      rectBoundary M a b T =
        d (n - 1) * rectBoundary (fun z : ℂ => (z - (c : ℂ))⁻¹) a b T := by
    intro T hT
    have hnot := not_mem_rectBorder_of_real hac hcb hT
    have hsub_border : rectBorder a b T ⊆ U :=
      (hborder_sub hT.le).trans (hsub T hT.le)
    have hcongr_M : rectBoundary M a b T =
        rectBoundary
          (fun z : ℂ => (∑ k ∈ range n, d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) + R_hol z)
          a b T :=
      rectBoundary_congr fun z hz => hM_eq (hsub_border hz) (fun hEq => hnot (hEq ▸ hz))
    have hcont_term : ∀ k ∈ range n,
        ContinuousOn (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) (rectBorder a b T) := by
      intro k _
      refine continuousOn_const.mul ?_
      refine (((continuous_id'.sub continuous_const).pow (n - k)).continuousOn).inv₀ fun z hz => ?_
      refine pow_ne_zero _ (sub_ne_zero.mpr fun hEq => hnot ?_)
      change z = (c : ℂ) at hEq
      rwa [← hEq]
    have hcont_sum : ContinuousOn
        (fun z : ℂ => ∑ k ∈ range n, d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) (rectBorder a b T) :=
      continuousOn_finsetSum (range n) fun k hk => hcont_term k hk
    have hcont_R : ContinuousOn R_hol (rectBorder a b T) :=
      hR.continuousOn.mono hsub_border
    rw [hcongr_M, rectBoundary_add hcont_sum hcont_R,
      rectBoundary_eq_zero_of_differentiableOn (hsub T hT.le) hR, add_zero,
      rectBoundary_finset_sum (range n) _ hcont_term]
    have hsplit_sum :
        (∑ k ∈ range n, rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T) =
          (∑ k ∈ range (n - 1),
            rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T) +
            rectBoundary (fun z : ℂ => d (n - 1) * ((z - (c : ℂ)) ^ (n - (n - 1)))⁻¹) a b T := by
      have h := Finset.sum_range_succ
        (fun k => rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T) (n - 1)
      rwa [Nat.sub_add_cancel hn] at h
    rw [hsplit_sum]
    have hlow : ∑ k ∈ range (n - 1),
        rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : 2 ≤ n - k := by
        have hlt : k < n - 1 := mem_range.mp hk
        omega
      rw [rectBoundary_const_mul, rectBoundary_sub_pow_inv_eq_zero hac hcb hT hk2, mul_zero]
    rw [hlow, zero_add, Nat.sub_sub_self hn, rectBoundary_const_mul]
    simp only [pow_one]
  have htend_rhs : Tendsto (fun T : ℝ => rectBoundary M a b T)
      atTop (𝓝 (d (n - 1) * ((2 * Real.pi : ℂ) * Complex.I))) := by
    refine ((tendsto_rectBoundary_sub_inv hac hcb).const_mul (d (n - 1))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hrect_T hT).symm
  have htend_vert_b :
      Tendsto (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, M ((b : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I • ∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have htend_vert_a :
      Tendsto (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, M ((a : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I • ∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have htend_lhs : Tendsto (fun T : ℝ => rectBoundary M a b T) atTop
      (𝓝 ((0 : ℂ) - 0 +
        Complex.I • (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)))) :=
    ((hbot.sub htop).add htend_vert_b).sub htend_vert_a
  have heq_lim := tendsto_nhds_unique htend_lhs htend_rhs
  simp only [smul_eq_mul, sub_zero, zero_add] at heq_lim
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc
    Complex.I * ((∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)))
      = Complex.I * (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)) := by ring
    _ = d (n - 1) * ((2 * Real.pi : ℂ) * Complex.I) := heq_lim
    _ = Complex.I * ((2 * Real.pi : ℂ) * d (n - 1)) := by ring

/-! ### Section 2: `(k + 1)`-fold Perron kernel and Fubini interchange on `T(K)` -/

private def truncPow (k : ℕ) (u : ℝ) : ℝ :=
  if 0 ≤ u then u ^ k / (k.factorial : ℝ) else 0

private lemma ofReal_cpow_eq_exp {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp (s * (Real.log y : ℂ)) := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy.le, mul_comm]

private lemma norm_ofReal_cpow_line {y : ℝ} (hy : 0 < y) (x t : ℝ) :
    ‖(y : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)‖ = y ^ x := by
  rw [ofReal_cpow_eq_exp hy, Complex.norm_exp]
  have hre : ((((x : ℂ) + (t : ℂ) * Complex.I) * (Real.log y : ℂ)).re) = x * Real.log y := by
    simp
  rw [hre, Real.rpow_def_of_pos hy, mul_comm]

private lemma ofReal_cpow_neg_mul_ofReal_cpow {H X : ℝ} (hH : 0 < H) (hX : 0 < X) (s : ℂ) :
    (H : ℂ) ^ (-s) * (X : ℂ) ^ s = ((X / H : ℝ) : ℂ) ^ s := by
  have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hXH : 0 < X / H := div_pos hX hH
  have hXHc : ((X / H : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXH.ne'
  rw [Complex.cpow_def_of_ne_zero hHc, Complex.cpow_def_of_ne_zero hXc,
    Complex.cpow_def_of_ne_zero hXHc, ← Complex.ofReal_log hH.le,
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hXH.le,
    Real.log_div hX.ne' hH.ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_exp_line_mul_real (x t u : ℝ) :
    ‖Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))‖ = Real.exp (x * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma continuous_exp_div_pow_line {k : ℕ} {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    Continuous (fun t : ℝ =>
      Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)) := by
  have hL : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ((hL.mul continuous_const).cexp).div (hL.pow (k + 1)) fun t =>
    pow_ne_zero (k + 1) fun h0 => ?_
  have hre := congrArg Complex.re h0
  simp at hre
  exact hx hre

private lemma integrable_exp_div_pow_line {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)) volume := by
  have hax : 0 < |x| := abs_pos.mpr hx
  let m_x : ℝ := min |x| 1 / 2
  have hm_pos : 0 < m_x := half_pos (lt_min hax zero_lt_one)
  have hk1_gt : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
  have hdom : Integrable
      (fun t : ℝ => (Real.exp (x * u) / m_x ^ (k + 1)) * (1 + |t|) ^ (-((k + 1 : ℕ) : ℝ)))
      volume :=
    (integrable_one_add_abs_rpow hk1_gt).const_mul _
  refine hdom.mono' (continuous_exp_div_pow_line hx u).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_pow, norm_exp_line_mul_real]
  have hN_ge : m_x * (1 + |t|) ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
    have h1 : |x| ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hre : |(((x : ℂ) + (t : ℂ) * Complex.I).re)| = |x| := by simp
      exact hre ▸ Complex.abs_re_le_norm _
    have h2 : |t| ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
      have him : |(((x : ℂ) + (t : ℂ) * Complex.I).im)| = |t| := by simp
      exact him ▸ Complex.abs_im_le_norm _
    have hm1 : min |x| 1 ≤ |x| := min_le_left _ _
    have hm2 : min |x| 1 ≤ 1 := min_le_right _ _
    have hmt : (min |x| 1) * |t| ≤ |t| := mul_le_of_le_one_left (abs_nonneg t) hm2
    dsimp only [m_x]; linarith
  have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have hpow_ge : m_x ^ (k + 1) * (1 + |t|) ^ (k + 1) ≤
      ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 1) := by
    calc
      m_x ^ (k + 1) * (1 + |t|) ^ (k + 1) = (m_x * (1 + |t|)) ^ (k + 1) :=
        (mul_pow _ _ (k + 1)).symm
      _ ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 1) :=
        pow_le_pow_left₀ (mul_pos hm_pos h1t_pos).le hN_ge (k + 1)
  have hrpow : (1 + |t|) ^ (-((k + 1 : ℕ) : ℝ)) = ((1 + |t|) ^ (k + 1))⁻¹ := by
    rw [Real.rpow_neg h1t_pos.le, Real.rpow_natCast]
  rw [hrpow, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mul_pos (pow_pos hm_pos (k + 1)) (pow_pos h1t_pos (k + 1))) hpow_ge

private lemma norm_integral_exp_div_pow_le {k : ℕ} (hk : 2 ≤ k) {R u : ℝ} (hR : 1 ≤ R)
    {x : ℝ} (hx : |x| = R) (hxu : x * u ≤ 0) :
    ‖∫ t : ℝ, Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)‖ ≤
      (4 / R) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hdom : Integrable (fun t : ℝ => (4 / R) * (1 + |t|) ^ (-(2 : ℝ))) volume :=
    (integrable_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)).const_mul (4 / R)
  have hpt : ∀ t : ℝ,
      ‖Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)‖ ≤
        (4 / R) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t
    rw [norm_div, norm_pow, norm_exp_line_mul_real]
    have hexp1 : Real.exp (x * u) ≤ 1 := Real.exp_le_one_iff.mpr hxu
    have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hpow := norm_pm_add_mul_I_pow_ge hk hR x hx t
    have hrpow : (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h1t_pos.le]
      norm_cast
    rw [hrpow]
    have hden_pos : 0 < (R / 4) * (1 + |t|) ^ 2 := by positivity
    calc
      Real.exp (x * u) / ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 1)
        ≤ 1 / ((R / 4) * (1 + |t|) ^ 2) :=
          div_le_div₀ zero_le_one hexp1 hden_pos hpow
      _ = (4 / R) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hR_pos.ne', h1t_pos.ne']
  calc
    ‖∫ t : ℝ, Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)‖
      ≤ ∫ t : ℝ, (4 / R) * (1 + |t|) ^ (-(2 : ℝ)) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt)
    _ = (4 / R) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) :=
        MeasureTheory.integral_const_mul (4 / R) _

private lemma tendsto_horiz_exp_div_pow {k : ℕ} (a b u : ℝ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b,
        Complex.exp (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) ^ (k + 1))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let M_hor : ℝ := Real.exp ((max |a| |b|) * |u|)
  have hupper : Tendsto (fun T : ℝ => (M_hor / T ^ (k + 1)) * |b - a|) atTop (𝓝 0) := by
    have hinv : Tendsto (fun T : ℝ => (T ^ (k + 1))⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow (Nat.succ_ne_zero k)] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (k + 1)
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      (hinv.const_mul M_hor).mul_const |b - a|
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [norm_norm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [norm_div, norm_pow, norm_exp_line_mul_real]
  have hx_abs : |x| ≤ max |a| |b| := by
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hx) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le]; constructor <;>
        linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
          le_max_left |a| |b|, le_max_right |a| |b|]
    · rw [abs_le]; constructor <;>
        linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
          le_max_left |a| |b|, le_max_right |a| |b|]
  have hexp_le : Real.exp (x * u) ≤ M_hor := by
    refine Real.exp_le_exp.mpr ?_
    calc
      x * u ≤ |x * u| := le_abs_self _
      _ = |x| * |u| := abs_mul x u
      _ ≤ max |a| |b| * |u| := mul_le_mul_of_nonneg_right hx_abs (abs_nonneg u)
  have him : |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im)| = T := by
    simp [abs_mul, hsgn, abs_of_pos hT]
  have hT_le : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
    calc
      T = |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im)| := him.symm
      _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  exact div_le_div₀ (by positivity) hexp_le (pow_pos hT (k + 1))
    (pow_le_pow_left₀ hT.le hT_le (k + 1))

private lemma perron_k_fold_kernel {k : ℕ} (hk : 2 ≤ k) {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    (∫ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1))) =
      (2 * Real.pi : ℂ) * (truncPow k (Real.log y) : ℂ) := by
  set u : ℝ := Real.log y
  let g (z : ℂ) : ℂ := Complex.exp (z * (u : ℂ)) / z ^ (k + 1)
  have hrew : (fun t : ℝ => ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
      (((σ : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1))) =
      fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    dsimp only [g, u]
    rw [ofReal_cpow_eq_exp hy]
  rw [hrew]
  let C_int : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
  by_cases hy1 : y ≤ 1
  · have hu_le : u ≤ 0 := Real.log_nonpos hy.le hy1
    have hrhs0 : truncPow k u = 0 := by
      unfold truncPow
      by_cases hu0 : 0 ≤ u
      · rw [ite_eq_left hu0, le_antisymm hu_le hu0, zero_pow (by omega : k ≠ 0), zero_div]
      · exact ite_eq_right hu0
    rw [hrhs0, Complex.ofReal_zero, mul_zero]
    let U : Set ℂ := {z : ℂ | σ / 2 < z.re}
    have hg_diff : DifferentiableOn ℂ g U := by
      refine (((differentiable_id.mul_const (u : ℂ)).cexp).differentiableOn).div
        (differentiable_id.pow (k + 1)).differentiableOn fun z hz =>
          pow_ne_zero (k + 1) fun h0 => ?_
      change σ / 2 < z.re at hz
      rw [h0, Complex.zero_re] at hz
      linarith
    have hshift_eq : ∀ {R : ℝ}, max (σ + 1) 1 ≤ R →
        (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I) := by
      intro R hR_max
      have hσR : σ < R := by linarith [le_max_left (σ + 1) 1]
      have h1R : 1 ≤ R := (le_max_right (σ + 1) 1).trans hR_max
      have hc1 : σ < (σ + R) / 2 := by linarith
      have hc2 : (σ + R) / 2 < R := by linarith
      have hsub : ∀ T : ℝ, 0 ≤ T → uIcc σ R ×ℂ uIcc (-T) T ⊆ U := by
        intro T _ z hz
        have hre : z.re ∈ Icc σ R := by
          have := hz.1
          rwa [uIcc_of_le hσR.le] at this
        change σ / 2 < z.re
        linarith [hre.1]
      have hzero := shifted_line_laurent_integral hc1 hc2 hsub
        (M := g) (R_hol := g) (n := 1) le_rfl (fun _ => (0 : ℂ)) hg_diff
        (fun {_} _ _ => by simp)
        (integrable_exp_div_pow_line hk hσ.ne' u)
        (integrable_exp_div_pow_line hk (zero_lt_one.trans_le h1R).ne' u)
        (by simpa [g] using tendsto_horiz_exp_div_pow (k := k) σ R u 1 (by norm_num))
        (by simpa [g] using tendsto_horiz_exp_div_pow (k := k) σ R u (-1) (by norm_num))
      simp only [mul_zero, sub_eq_zero] at hzero
      exact hzero.symm
    have htend0 : Tendsto (fun R : ℝ => ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun R : ℝ => (4 / R) * C_int) atTop (𝓝 0) := by
        simpa [id] using (tendsto_const_nhds.div_atTop tendsto_id).mul_const C_int
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h1R
      rw [norm_norm]
      have hR_pos : 0 < R := zero_lt_one.trans_le h1R
      exact norm_integral_exp_div_pow_le hk h1R (abs_of_pos hR_pos)
        (mul_nonpos_of_nonneg_of_nonpos hR_pos.le hu_le)
    have htend_const : Tendsto (fun R : ℝ => ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (σ + 1) 1)] with R hR
      exact hshift_eq hR
    exact tendsto_nhds_unique htend_const htend0
  · have hy_gt : 1 < y := not_le.mp hy1
    have hu_pos : 0 < u := Real.log_pos hy_gt
    obtain ⟨E_rem, hE_diff, hE_eq⟩ := exp_taylor_holomorphic 0 (u : ℂ) (k + 1)
    let d (j : ℕ) : ℂ := (u : ℂ) ^ j / (j.factorial : ℂ)
    have hdk : d k = (truncPow k u : ℂ) := by
      unfold truncPow
      rw [ite_eq_left hu_pos.le]
      dsimp only [d]
      push_cast
      rfl
    have hg_laur : ∀ {z : ℂ}, z ∈ (Set.univ : Set ℂ) → z ≠ ((0 : ℝ) : ℂ) →
        g z = (∑ j ∈ range (k + 1), d j * ((z - ((0 : ℝ) : ℂ)) ^ (k + 1 - j))⁻¹) + E_rem z := by
      intro z _ hz0
      have hz : z ≠ 0 := by simpa using hz0
      have hzk1 : z ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hz
      have hexp := hE_eq z
      simp only [Complex.ofReal_zero, sub_zero] at hexp ⊢
      dsimp only [g, d]
      rw [hexp, add_div, mul_div_cancel_left₀ _ hzk1, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ k + 1 := (mem_range.mp hj).le
      have hpow_split : z ^ (k + 1) = z ^ j * z ^ (k + 1 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
      have hzkj : z ^ (k + 1 - j) ≠ 0 := pow_ne_zero (k + 1 - j) hz
      rw [hpow_split, mul_div_assoc]
      congr 1
      field_simp [hzj, hzkj]
    have hshift_L : ∀ {R : ℝ}, 1 ≤ R →
        (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          (2 * Real.pi : ℂ) * (truncPow k u : ℂ) := by
      intro R h1R
      have hR_neg : -R < (0 : ℝ) := by linarith
      have h := shifted_line_laurent_integral hR_neg hσ
        (U := Set.univ) (fun _ _ => Set.subset_univ _)
        (M := g) (R_hol := E_rem) (n := k + 1) (Nat.le_add_left 1 k) d
        hE_diff.differentiableOn hg_laur
        (integrable_exp_div_pow_line hk (by linarith : (-R : ℝ) ≠ 0) u)
        (integrable_exp_div_pow_line hk hσ.ne' u)
        (by simpa [g] using tendsto_horiz_exp_div_pow (k := k) (-R) σ u 1 (by norm_num))
        (by simpa [g] using tendsto_horiz_exp_div_pow (k := k) (-R) σ u (-1) (by norm_num))
      rwa [Nat.add_sub_cancel, hdk] at h
    have htendL : Tendsto (fun R : ℝ => ∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun R : ℝ => (4 / R) * C_int) atTop (𝓝 0) := by
        simpa [id] using (tendsto_const_nhds.div_atTop tendsto_id).mul_const C_int
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h1R
      rw [norm_norm]
      have hR_pos : 0 < R := zero_lt_one.trans_le h1R
      have habs : |-R| = R := by rw [abs_neg, abs_of_pos hR_pos]
      have hprod : (-R) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu_pos.le
      exact norm_integral_exp_div_pow_le hk h1R habs hprod
    have htend_diff : Tendsto
        (fun R : ℝ => (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 ((∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) - 0)) :=
      tendsto_const_nhds.sub htendL
    have htend_val : Tendsto
        (fun R : ℝ => (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 ((2 * Real.pi : ℂ) * (truncPow k u : ℂ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h1R
      exact (hshift_L h1R).symm
    have heq := tendsto_nhds_unique htend_diff htend_val
    simpa only [sub_zero] using heq

/-! ### Normalized Height `H_1(x) = H_λ(x)^a`, Northcott Finiteness, and Smoothed Perron Identity -/

private def normVectorHeight {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) (a : ℝ)
    (x : VectorGroupPoint V) : ℝ :=
  (vectorAdelicHeight V lam x) ^ a

private lemma one_le_vectorAdelicHeight_of_pol {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a) (x : VectorGroupPoint V) :
    1 ≤ vectorAdelicHeight V lam x := by
  rw [← adelicVectorHeight_principal V h_pol.2.2.1 x]
  exact one_le_adelicVectorHeight V (fun i => (h_pol.2.1 i).le) (principalToAdelic V x)

private lemma normVectorHeight_pos {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a) (x : VectorGroupPoint V) :
    0 < normVectorHeight V lam a x :=
  Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (one_le_vectorAdelicHeight_of_pol V h_pol x)) a

private lemma finite_normVectorHeight_le {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a) (X : ℝ) :
    {x : VectorGroupPoint V | normVectorHeight V lam a x ≤ X}.Finite := by
  by_cases hX : X ≤ 0
  · refine Set.finite_empty.subset fun x hx => ?_
    exact absurd (lt_of_lt_of_le (normVectorHeight_pos V h_pol x) ( hx.trans hX)) (lt_irrefl 0)
  · push Not at hX
    have ha_pos : 0 < a := h_pol.1
    refine (finite_vectorAdelicHeight_le V h_pol.2.1 (X ^ a⁻¹)).subset fun x hx => ?_
    change vectorAdelicHeight V lam x ≤ X ^ a⁻¹
    have hH_pos : 0 < vectorAdelicHeight V lam x :=
      lt_of_lt_of_le zero_lt_one (one_le_vectorAdelicHeight_of_pol V h_pol x)
    have h1 : ((vectorAdelicHeight V lam x) ^ a) ^ a⁻¹ ≤ X ^ a⁻¹ :=
      Real.rpow_le_rpow (normVectorHeight_pos V h_pol x).le hx (inv_nonneg.mpr ha_pos.le)
    rwa [← Real.rpow_mul hH_pos.le, mul_inv_cancel₀ ha_pos.ne', Real.rpow_one] at h1

private lemma countable_vectorGroupPoint {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a) :
    Countable (VectorGroupPoint V) := by
  rw [← Set.countable_univ_iff]
  have hcov : (Set.univ : Set (VectorGroupPoint V)) ⊆
      ⋃ n : ℕ, {x : VectorGroupPoint V | normVectorHeight V lam a x ≤ (n : ℝ)} := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_ge (normVectorHeight V lam a x)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  exact (Set.countable_iUnion fun n : ℕ =>
    (finite_normVectorHeight_le V h_pol (n : ℝ)).countable).mono hcov

private def normVectorMPointCount {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) (a : ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (X : ℝ) : ℕ :=
  {x : VectorGroupPoint V | IsVectorMPoint V M_mult S x ∧
    normVectorHeight V lam a x ≤ X}.ncard

private lemma normVectorMPointCount_rpow_eq {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) {B : ℝ} (hB : 0 < B) :
    normVectorMPointCount V lam a M_mult S (B ^ a) =
      vectorMPointCount V lam M_mult S B := by
  unfold normVectorMPointCount vectorMPointCount normVectorHeight
  congr 1
  ext x
  refine and_congr_right fun _ => ?_
  have hH_pos : 0 < vectorAdelicHeight V lam x :=
    lt_of_lt_of_le zero_lt_one (one_le_vectorAdelicHeight_of_pol V h_pol x)
  exact Real.rpow_le_rpow_iff hH_pos.le hB.le h_pol.1

private def smoothedVectorCount {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (k : ℕ) (w : ℝ) : ℝ :=
  ∑ x ∈ (finite_normVectorHeight_le V h_pol (Real.exp w)).toFinset.filter
      (IsVectorMPoint V M_mult S),
    truncPow k (w - Real.log (normVectorHeight V lam a x))

private lemma smoothedVectorCount_zero {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) {X : ℝ} (hX : 0 < X) :
    smoothedVectorCount V h_pol M_mult S 0 (Real.log X) =
      (normVectorMPointCount V lam a M_mult S X : ℝ) := by
  unfold smoothedVectorCount normVectorMPointCount
  have hexp : Real.exp (Real.log X) = X := Real.exp_log hX
  let hfin_X := finite_normVectorHeight_le V h_pol X
  let hfin_sub :
      {x : VectorGroupPoint V | IsVectorMPoint V M_mult S x ∧
        normVectorHeight V lam a x ≤ X}.Finite :=
    hfin_X.subset fun _ hx => hx.2
  rw [Set.ncard_eq_toFinset_card _ hfin_sub]
  have hfinset_eq :
      (finite_normVectorHeight_le V h_pol (Real.exp (Real.log X))).toFinset.filter
        (IsVectorMPoint V M_mult S) = hfin_sub.toFinset := by
    ext x
    simp only [mem_filter, Set.Finite.mem_toFinset, hexp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  rw [hfinset_eq]
  have hsum1 : ∀ x ∈ hfin_sub.toFinset,
      truncPow 0 (Real.log X - Real.log (normVectorHeight V lam a x)) = 1 := by
    intro x hx
    have hle : normVectorHeight V lam a x ≤ X :=
      ((hfin_sub.mem_toFinset).mp hx).2
    have hlog_le : Real.log (normVectorHeight V lam a x) ≤ Real.log X :=
      Real.log_le_log (normVectorHeight_pos V h_pol x) hle
    unfold truncPow
    rw [ite_eq_left (sub_nonneg.mpr hlog_le)]
    norm_num [Nat.factorial]
  rw [Finset.sum_congr rfl hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma perron_smoothed_vector {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a)
    (M_mult : Set (R → ℕ)) (S : Set (Place F))
    {k : ℕ} (hk : 2 ≤ k)
    {σ_1 : ℝ} (hσ1_ge1 : 1 ≤ σ_1)
    (hsum_real : Summable (fun x : VectorGroupPoint V =>
      if IsVectorMPoint V M_mult S x then
        (normVectorHeight V lam a x : ℝ) ^ (-σ_1)
      else 0))
    {Z : ℂ → ℂ}
    (hZ : ∀ {s : ℂ}, σ_1 ≤ s.re →
      Z s = ∑' x : VectorGroupPoint V,
        if IsVectorMPoint V M_mult S x then
          (normVectorHeight V lam a x : ℂ) ^ (-s)
        else 0)
    (w : ℝ) :
    (∫ t : ℝ, Z ((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
        (((Real.exp w : ℂ) ^ ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)))) =
      (2 * Real.pi : ℂ) * (smoothedVectorCount V h_pol M_mult S k w : ℂ) := by
  have : Countable (VectorGroupPoint V) := countable_vectorGroupPoint V h_pol
  have hσ1_pos : 0 < σ_1 := zero_lt_one.trans_le hσ1_ge1
  let X : ℝ := Real.exp w
  have hX : 0 < X := Real.exp_pos w
  let sL (t : ℝ) : ℂ := (σ_1 : ℂ) + (t : ℂ) * Complex.I
  let F (x : VectorGroupPoint V) (t : ℝ) : ℂ :=
    if IsVectorMPoint V M_mult S x then
      (((X / normVectorHeight V lam a x : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ (k + 1))
    else 0
  have hint_eq : ∀ t : ℝ,
      Z (sL t) * (((X : ℂ) ^ (sL t)) / ((sL t) ^ (k + 1))) =
        ∑' x : VectorGroupPoint V, F x t := by
    intro t
    have hre : σ_1 ≤ (sL t).re := by simp [sL]
    rw [hZ hre, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    dsimp only [F]
    split_ifs with hmp
    · rw [mul_div_assoc',
        ofReal_cpow_neg_mul_ofReal_cpow (normVectorHeight_pos V h_pol x) hX (sL t)]
    · exact zero_mul _
  have hcongr_int :
      (fun t : ℝ => Z ((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
        (((Real.exp w : ℂ) ^ ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1)))) =
        fun t : ℝ => ∑' x : VectorGroupPoint V, F x t := by
    funext t
    simpa only [X, sL] using hint_eq t
  rw [hcongr_int]
  have hF_int : ∀ x : VectorGroupPoint V, Integrable (F x) volume := by
    intro x
    dsimp only [F]
    split_ifs with hmp
    · have hy : 0 < X / normVectorHeight V lam a x :=
        div_pos hX (normVectorHeight_pos V h_pol x)
      have hfn : (fun t : ℝ =>
          (((X / normVectorHeight V lam a x : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ (k + 1))) =
          fun t : ℝ =>
            Complex.exp (((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
              (Real.log (X / normVectorHeight V lam a x) : ℂ)) /
              ((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ (k + 1) := by
        funext t
        dsimp only [sL]
        rw [ofReal_cpow_eq_exp hy]
      rw [hfn]
      exact integrable_exp_div_pow_line hk hσ1_pos.ne' _
    · exact integrable_zero _ _ _
  have hF_sum : Summable (fun x : VectorGroupPoint V => ∫ t : ℝ, ‖F x t‖) := by
    let C_int : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
    have hdom_t : Integrable (fun t : ℝ => (4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) volume :=
      (integrable_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)).const_mul (4 / σ_1)
    let g_real (x : VectorGroupPoint V) : ℝ :=
      if IsVectorMPoint V M_mult S x then
        (normVectorHeight V lam a x : ℝ) ^ (-σ_1)
      else 0
    have hbase : Summable (fun x : VectorGroupPoint V =>
        (X ^ σ_1 * ((4 / σ_1) * C_int)) * g_real x) :=
      hsum_real.mul_left _
    refine .of_nonneg_of_le (fun x => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun x => ?_) hbase
    let c_x : ℝ := X ^ σ_1 * g_real x
    have hg_nn : 0 ≤ g_real x := by
      dsimp only [g_real]
      split_ifs
      · exact Real.rpow_nonneg (normVectorHeight_pos V h_pol x).le _
      · exact le_rfl
    have hcx_nn : 0 ≤ c_x := mul_nonneg (Real.rpow_nonneg hX.le σ_1) hg_nn
    have hpt : ∀ t : ℝ, ‖F x t‖ ≤ c_x * ((4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) := by
      intro t
      dsimp only [F]
      split_ifs with hmp
      · have hH_pos := normVectorHeight_pos V h_pol x
        have hy : 0 < X / normVectorHeight V lam a x := div_pos hX hH_pos
        rw [norm_div, norm_pow, norm_ofReal_cpow_line hy σ_1 t,
          Real.div_rpow hX.le hH_pos.le σ_1]
        have hfirst : X ^ σ_1 / (normVectorHeight V lam a x) ^ σ_1 = c_x := by
          dsimp only [c_x, g_real]
          rw [ite_eq_left hmp, Real.rpow_neg hH_pos.le, div_eq_mul_inv]
        have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
        have hpow := norm_pm_add_mul_I_pow_ge hk hσ1_ge1 σ_1 (abs_of_pos hσ1_pos) t
        have hrpow : (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
          rw [Real.rpow_neg h1t_pos.le]; norm_cast
        have hsecond : (‖sL t‖ ^ (k + 1))⁻¹ ≤ (4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ)) := by
          rw [hrpow]
          have hden_pos : 0 < (σ_1 / 4) * (1 + |t|) ^ 2 := by positivity
          calc
            (‖sL t‖ ^ (k + 1))⁻¹ = 1 / ‖(σ_1 : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 1) :=
              (one_div _).symm
            _ ≤ 1 / ((σ_1 / 4) * (1 + |t|) ^ 2) :=
              div_le_div₀ zero_le_one le_rfl hden_pos hpow
            _ = (4 / σ_1) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hσ1_pos.ne', h1t_pos.ne']
        rw [div_eq_mul_inv, hfirst]
        exact mul_le_mul_of_nonneg_left hsecond hcx_nn
      · rw [norm_zero]
        have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
        exact mul_nonneg hcx_nn
          (mul_nonneg (by positivity) (Real.rpow_nonneg h1t_pos.le _))
    calc
      (∫ t : ℝ, ‖F x t‖) ≤ ∫ t : ℝ, c_x * ((4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) :=
        MeasureTheory.integral_mono (hF_int x).norm (hdom_t.const_mul c_x) hpt
      _ = (X ^ σ_1 * ((4 / σ_1) * C_int)) * g_real x := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        dsimp only [c_x, C_int]
        ring
  rw [(MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm]
  let S_fin : Finset (VectorGroupPoint V) :=
    (finite_normVectorHeight_le V h_pol X).toFinset.filter (IsVectorMPoint V M_mult S)
  have hout : ∀ x ∉ S_fin, (∫ t : ℝ, F x t) = 0 := by
    intro x hx
    by_cases hmp : IsVectorMPoint V M_mult S x
    · have hH_pos := normVectorHeight_pos V h_pol x
      have hnot_le : ¬ (normVectorHeight V lam a x ≤ X) := fun hle =>
        hx (mem_filter.mpr ⟨(finite_normVectorHeight_le V h_pol X).mem_toFinset.mpr hle,
          hmp⟩)
      have hlt_one : X / normVectorHeight V lam a x < 1 :=
        (div_lt_one hH_pos).mpr (not_le.mp hnot_le)
      have hlog_neg : ¬ (0 ≤ Real.log (X / normVectorHeight V lam a x)) :=
        not_le.mpr (Real.log_neg (div_pos hX hH_pos) hlt_one)
      have hfn : F x = fun t : ℝ =>
          (((X / normVectorHeight V lam a x : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ (k + 1)) := by
        funext t; simp [F, hmp]
      rw [hfn]
      have hker := perron_k_fold_kernel hk (div_pos hX hH_pos) hσ1_pos
      simpa only [sL, truncPow, ite_eq_right hlog_neg, Complex.ofReal_zero, mul_zero] using hker
    · have hfn : F x = 0 := by funext t; simp [F, hmp]
      simp [hfn]
  rw [tsum_eq_sum hout]
  unfold smoothedVectorCount
  change _ = (2 * Real.pi : ℂ) *
    ((∑ x ∈ S_fin, truncPow k (w - Real.log (normVectorHeight V lam a x)) : ℝ) : ℂ)
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hH_pos := normVectorHeight_pos V h_pol x
  obtain ⟨_, hmp⟩ := mem_filter.mp hx
  have hfn : F x = fun t : ℝ =>
      (((X / normVectorHeight V lam a x : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ (k + 1)) := by
    funext t; simp [F, hmp]
  rw [hfn]
  have hker := perron_k_fold_kernel hk (div_pos hX hH_pos) hσ1_pos
  have hlog_div : Real.log (X / normVectorHeight V lam a x) =
      w - Real.log (normVectorHeight V lam a x) := by
    dsimp only [X]
    rw [Real.log_div (Real.exp_pos w).ne' hH_pos.ne', Real.log_exp]
  simpa only [sL, hlog_div] using hker

private lemma sum_range_lt_diag (b : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ r ∈ range b, ∑ j ∈ range b, if r + j < b then F r j else 0) =
      ∑ k ∈ range b, ∑ j ∈ range (k + 1), F (k - j) j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ (fun k => ∑ j ∈ range (k + 1), F (k - j) j) b, ← ih]
    have hexpand :
        (∑ r ∈ range b, ∑ j ∈ range b, if r + j < b then F r j else 0) =
          ∑ r ∈ range (b + 1), ∑ j ∈ range (b + 1), if r + j < b then F r j else 0 := by
      rw [Finset.sum_range_succ (fun r => ∑ j ∈ range (b + 1), if r + j < b then F r j else 0) b]
      have hlast0 : (∑ j ∈ range (b + 1), if b + j < b then F b j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
      rw [hlast0, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
    have hdiag :
        (∑ j ∈ range (b + 1), F (b - j) j) =
          ∑ r ∈ range (b + 1), ∑ j ∈ range (b + 1), if r + j = b then F r j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Finset.sum_eq_single (b - j)]
      · rw [ite_eq_left (Nat.sub_add_cancel hj_le)]
      · intro r _ hne
        exact ite_eq_right fun h => hne (by omega)
      · intro hnot
        exact (hnot (mem_range.mpr (by omega))).elim
    rw [hexpand, hdiag, ← Finset.sum_add_distrib]
    symm
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | ring

private lemma sum_range_mul_sum_range_split (b : ℕ) (α β : ℕ → ℂ) (u : ℂ) :
    (∑ r ∈ range b, α r * u ^ r) * (∑ j ∈ range b, β j * u ^ j) =
      (∑ k ∈ range b, (∑ j ∈ range (k + 1), α (k - j) * β j) * u ^ k) +
        u ^ b * ∑ r ∈ range b, ∑ j ∈ range b,
          if b ≤ r + j then (α r * β j) * u ^ (r + j - b) else 0 := by
  have hprod :
      (∑ r ∈ range b, α r * u ^ r) * (∑ j ∈ range b, β j * u ^ j) =
        ∑ r ∈ range b, ∑ j ∈ range b, (α r * β j) * u ^ (r + j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hsplit :
      (∑ r ∈ range b, ∑ j ∈ range b, (α r * β j) * u ^ (r + j)) =
        (∑ r ∈ range b, ∑ j ∈ range b,
          if r + j < b then (α r * β j) * u ^ (r + j) else 0) +
        (∑ r ∈ range b, ∑ j ∈ range b,
          if b ≤ r + j then (α r * β j) * u ^ (r + j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : r + j < b
    · rw [ite_eq_left hlt, ite_eq_right (not_le_of_gt hlt), add_zero]
    · rw [ite_eq_right hlt, ite_eq_left (not_lt.mp hlt), zero_add]
  have hlow :
      (∑ r ∈ range b, ∑ j ∈ range b,
        if r + j < b then (α r * β j) * u ^ (r + j) else 0) =
        ∑ k ∈ range b, (∑ j ∈ range (k + 1), α (k - j) * β j) * u ^ k := by
    rw [sum_range_lt_diag b (fun r j => (α r * β j) * u ^ (r + j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.sub_add_cancel hjk]
  have hhigh :
      (∑ r ∈ range b, ∑ j ∈ range b,
        if b ≤ r + j then (α r * β j) * u ^ (r + j) else 0) =
        u ^ b * ∑ r ∈ range b, ∑ j ∈ range b,
          if b ≤ r + j then (α r * β j) * u ^ (r + j - b) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hge
    · have hpow : u ^ (r + j) = u ^ b * u ^ (r + j - b) := by
        rw [← pow_add, Nat.add_sub_of_le hge]
      rw [hpow]
      ring
    · simp
  rw [hprod, hsplit, hlow, hhigh]

private lemma shifted_contour_of_vector_reg_zeta
    {b d_inf : ℕ} (hb1 : 1 ≤ b)
    {F_reg : ℂ → ℂ} {η σ_1 C_Z M_dir : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hσ1_gt1 : 1 < σ_1)
    (hCZ : 0 < C_Z) (hMdir : 0 ≤ M_dir)
    (hF_diff : DifferentiableOn ℂ F_reg {s : ℂ | 1 - (3 / 2) * η < s.re})
    (hF_pos : 0 < (F_reg 1).re)
    (hF_bd : ∀ {s : ℂ}, 1 - η ≤ s.re → s.re ≤ σ_1 → η ≤ ‖s - 1‖ →
      ‖F_reg s / (s - 1) ^ b‖ ≤ C_Z * (1 + |s.im|) ^ (d_inf + 1))
    (hF_right : ∀ t : ℝ,
      ‖F_reg ((σ_1 : ℂ) + (t : ℂ) * Complex.I) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b‖ ≤ M_dir)
    {N_sm : ℝ → ℝ}
    (hperron_line : ∀ w : ℝ,
      (∫ t : ℝ, (F_reg ((σ_1 : ℂ) + (t : ℂ) * Complex.I) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b) *
          (((Real.exp w : ℂ) ^ ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) /
            (((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ (d_inf + 3)))) =
        (2 * Real.pi : ℂ) * (N_sm w : ℂ)) :
    ∃ (Q_init : Polynomial ℝ) (C_init : ℝ),
      Q_init.natDegree = b - 1 ∧
      Q_init.leadingCoeff = (F_reg 1).re / ((b - 1).factorial : ℝ) ∧
      0 < Q_init.leadingCoeff ∧
      0 < C_init ∧
      ∀ ⦃w : ℝ⦄, 0 ≤ w →
        |N_sm w - Real.exp w * Q_init.eval w| ≤
          C_init * Real.exp ((1 - η) * w) := by
  let σ_0 : ℝ := 1 - η
  let σ_dom : ℝ := 1 - (3 / 2) * η
  have hdom_pos : 0 < σ_dom := by dsimp only [σ_dom]; linarith only [hη4]
  have hdom_lt : σ_dom < σ_0 := by dsimp only [σ_dom, σ_0]; linarith only [hη0]
  have hσ0_ge : 3 / 4 ≤ σ_0 := by dsimp only [σ_0]; linarith only [hη4]
  have hσ0_lt1 : σ_0 < 1 := by dsimp only [σ_0]; linarith only [hη0]
  let U_0 : Set ℂ := {z : ℂ | σ_dom < z.re}
  have hU0_open : IsOpen U_0 := isOpen_lt continuous_const Complex.continuous_re
  have h1_mem : (1 : ℂ) ∈ U_0 := by
    change σ_dom < (1 : ℂ).re
    simp only [Complex.one_re]
    exact hdom_lt.trans hσ0_lt1
  have hU0_ne0 : ∀ {z : ℂ}, z ∈ U_0 → z ≠ 0 := by
    intro z hz h0
    have hpos : 0 < z.re := hdom_pos.trans hz
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let G_base (z : ℂ) : ℂ := F_reg z / z ^ (d_inf + 3)
  have hG_diff : DifferentiableOn ℂ G_base U_0 :=
    hF_diff.div (differentiable_id.pow (d_inf + 3)).differentiableOn fun z hz =>
      pow_ne_zero (d_inf + 3) (hU0_ne0 hz)
  let c_coeff (r : ℕ) : ℂ := iterDslope G_base 1 r 1
  have hc0_eq : (c_coeff 0).re = (F_reg 1).re := by
    change (G_base 1).re = (F_reg 1).re
    have hG1 : G_base 1 = F_reg 1 := by simp [G_base]
    rw [hG1]
  have hc0_pos : 0 < (c_coeff 0).re := by rwa [hc0_eq]
  let Q_init : Polynomial ℝ :=
    ∑ j ∈ range b, Polynomial.monomial j ((c_coeff (b - 1 - j)).re / (j.factorial : ℝ))
  have hQ_coeff : ∀ i : ℕ,
      Q_init.coeff i =
        if i < b then (c_coeff (b - 1 - i)).re / (i.factorial : ℝ) else 0 := by
    intro i
    dsimp only [Q_init]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hi : i < b
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hne; exact ite_eq_right hne
      · intro hnot; exact (hnot (mem_range.mpr hi)).elim
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj =>
        ite_eq_right fun hji => hi (by simpa [hji] using mem_range.mp hj)
  have hQ_top_pos : 0 < Q_init.coeff (b - 1) := by
    rw [hQ_coeff (b - 1), ite_eq_left (by omega : b - 1 < b), Nat.sub_self]
    exact div_pos hc0_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hQ_deg_le : Q_init.natDegree ≤ b - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [hQ_coeff i, ite_eq_right (by omega)]
  have hQ_deg : Q_init.natDegree = b - 1 :=
    le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero hQ_top_pos.ne')
  have hQ_lead_eq : Q_init.leadingCoeff = (F_reg 1).re / ((b - 1).factorial : ℝ) := by
    rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff (b - 1),
      ite_eq_left (by omega : b - 1 < b), Nat.sub_self, hc0_eq]
  have hQ_lead : 0 < Q_init.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ_deg]
    exact hQ_top_pos
  have hQ_eval : ∀ w : ℝ,
      Q_init.eval w =
        ∑ j ∈ range b, ((c_coeff (b - 1 - j)).re / (j.factorial : ℝ)) * w ^ j := by
    intro w
    simp [Q_init, Polynomial.eval_finsetSum]
  let I_2 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
  have hI2_nn : 0 ≤ I_2 :=
    MeasureTheory.integral_nonneg fun t =>
      Real.rpow_nonneg (by linarith [abs_nonneg t]) _
  let K_strip : ℝ := C_Z * (4 : ℝ) ^ (d_inf + 3)
  have hK_strip_pos : 0 < K_strip := by dsimp only [K_strip]; positivity
  let C_init : ℝ := (2 * Real.pi)⁻¹ * (K_strip * I_2) + 1
  have hC_init_pos : 0 < C_init := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have : 0 ≤ (2 * Real.pi)⁻¹ * (K_strip * I_2) := by positivity
    dsimp only [C_init]; linarith
  refine ⟨Q_init, C_init, hQ_deg, hQ_lead_eq, hQ_lead, hC_init_pos, fun w hw0 => ?_⟩
  let X : ℝ := Real.exp w
  have hX_pos : 0 < X := Real.exp_pos w
  have hlogX : Real.log X = w := Real.log_exp w
  let A_w : ℂ := (Real.exp w : ℂ)
  let M_w (z : ℂ) : ℂ :=
    (F_reg z / (z - 1) ^ b) * (((X : ℂ) ^ z) / z ^ (d_inf + 3))
  have hnorm_z_pow : ∀ {z : ℂ}, σ_0 ≤ z.re →
      (1 + |z.im|) ^ (d_inf + 3) ≤ (4 : ℝ) ^ (d_inf + 3) * ‖z ^ (d_inf + 3)‖ ∧
      0 < ‖z ^ (d_inf + 3)‖ := by
    intro z hz0
    have hz_re_pos : 0 < z.re := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hσ0_ge.trans hz0)
    have h1 : 3 / 4 ≤ ‖z‖ := by
      have habs : 3 / 4 ≤ |z.re| := by rw [abs_of_pos hz_re_pos]; exact hσ0_ge.trans hz0
      exact habs.trans (Complex.abs_re_le_norm z)
    have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h4z : 1 + |z.im| ≤ 4 * ‖z‖ := by linarith
    have hpow : (1 + |z.im|) ^ (d_inf + 3) ≤ (4 : ℝ) ^ (d_inf + 3) * ‖z ^ (d_inf + 3)‖ := by
      rw [norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith [abs_nonneg z.im]) h4z (d_inf + 3)
    have hz_pos : 0 < ‖z ^ (d_inf + 3)‖ := by
      rw [norm_pow]
      exact pow_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans_le h1) (d_inf + 3)
    exact ⟨hpow, hz_pos⟩
  have hstrip_bd : ∀ {z : ℂ}, σ_0 ≤ z.re → z.re ≤ σ_1 → η ≤ ‖z - 1‖ →
      ‖M_w z‖ ≤ (K_strip * Real.exp (z.re * w)) * (1 + |z.im|) ^ (-(2 : ℝ)) := by
    intro z hz0 hz1 hzη
    have hzF := hF_bd hz0 hz1 hzη
    have hX_norm : ‖(X : ℂ) ^ z‖ = Real.exp (z.re * w) := by
      rw [ofReal_cpow_eq_exp hX_pos z, hlogX, Complex.norm_exp]
      congr 1
      simp
    set a : ℝ := 1 + |z.im|
    have ha_pos : 0 < a := by dsimp only [a]; linarith [abs_nonneg z.im]
    obtain ⟨hpow_a, hz_pow_pos⟩ := hnorm_z_pow hz0
    have hinv_z : 1 / ‖z ^ (d_inf + 3)‖ ≤ (4 : ℝ) ^ (d_inf + 3) / a ^ (d_inf + 3) := by
      rw [div_le_div_iff₀ hz_pow_pos (pow_pos ha_pos (d_inf + 3)), one_mul]
      exact hpow_a
    have hpow_split : a ^ (d_inf + 3) = a ^ (d_inf + 1) * a ^ 2 := by
      rw [← pow_add]
    have hrpow : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by
      rw [Real.rpow_neg ha_pos.le]; norm_cast
    dsimp only [M_w]
    rw [norm_mul, norm_div ((X : ℂ) ^ z) (z ^ (d_inf + 3)), hX_norm,
      show Real.exp (z.re * w) / ‖z ^ (d_inf + 3)‖ =
        Real.exp (z.re * w) * (1 / ‖z ^ (d_inf + 3)‖) by ring]
    calc
      ‖F_reg z / (z - 1) ^ b‖ * (Real.exp (z.re * w) * (1 / ‖z ^ (d_inf + 3)‖))
        ≤ (C_Z * a ^ (d_inf + 1)) *
            (Real.exp (z.re * w) * ((4 : ℝ) ^ (d_inf + 3) / a ^ (d_inf + 3))) := by
          refine mul_le_mul hzF
            (mul_le_mul_of_nonneg_left hinv_z (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (K_strip * Real.exp (z.re * w)) *
            ((a ^ (d_inf + 1) * 1) / (a ^ (d_inf + 1) * a ^ 2)) := by
          rw [hpow_split]; dsimp only [K_strip]; ring
      _ = (K_strip * Real.exp (z.re * w)) * a ^ (-(2 : ℝ)) := by
          rw [mul_div_mul_left _ _ (pow_ne_zero (d_inf + 1) ha_pos.ne'), one_div, hrpow]
  have hright_bd : ∀ t : ℝ,
      ‖M_w ((σ_1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (M_dir * (4 : ℝ) ^ (d_inf + 3) * Real.exp (σ_1 * w)) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t
    let z : ℂ := (σ_1 : ℂ) + (t : ℂ) * Complex.I
    have hz0 : σ_0 ≤ z.re := by simp [z]; exact (hσ0_lt1.trans hσ1_gt1).le
    have hX_norm : ‖(X : ℂ) ^ z‖ = Real.exp (σ_1 * w) := by
      rw [ofReal_cpow_eq_exp hX_pos z, hlogX, Complex.norm_exp]
      congr 1
      simp [z]
    set a : ℝ := 1 + |t|
    have ha_ge1 : 1 ≤ a := by dsimp only [a]; linarith [abs_nonneg t]
    have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge1
    obtain ⟨hpow_a, hz_pow_pos⟩ := hnorm_z_pow hz0
    have hzim : |z.im| = |t| := by simp [z]
    rw [hzim] at hpow_a
    have ha2_le : a ^ 2 ≤ (4 : ℝ) ^ (d_inf + 3) * ‖z ^ (d_inf + 3)‖ :=
      (pow_le_pow_right₀ ha_ge1 (by omega : 2 ≤ d_inf + 3)).trans hpow_a
    have hinv_z : 1 / ‖z ^ (d_inf + 3)‖ ≤ (4 : ℝ) ^ (d_inf + 3) * (a ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hz_pow_pos (pow_pos ha_pos 2), one_mul]
      exact ha2_le
    have hrpow : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by
      rw [Real.rpow_neg ha_pos.le]; norm_cast
    change ‖M_w z‖ ≤ (M_dir * (4 : ℝ) ^ (d_inf + 3) * Real.exp (σ_1 * w)) * a ^ (-(2 : ℝ))
    dsimp only [M_w]
    rw [norm_mul, norm_div ((X : ℂ) ^ z) (z ^ (d_inf + 3)), hX_norm,
      show Real.exp (σ_1 * w) / ‖z ^ (d_inf + 3)‖ =
        Real.exp (σ_1 * w) * (1 / ‖z ^ (d_inf + 3)‖) by ring]
    calc
      ‖F_reg z / (z - 1) ^ b‖ * (Real.exp (σ_1 * w) * (1 / ‖z ^ (d_inf + 3)‖))
        ≤ M_dir * (Real.exp (σ_1 * w) * ((4 : ℝ) ^ (d_inf + 3) * (a ^ 2)⁻¹)) := by
          refine mul_le_mul (hF_right t)
            (mul_le_mul_of_nonneg_left hinv_z (Real.exp_pos _).le)
            (by positivity) hMdir
      _ = (M_dir * (4 : ℝ) ^ (d_inf + 3) * Real.exp (σ_1 * w)) * a ^ (-(2 : ℝ)) := by
          rw [hrpow]; ring
  -- Laurent decomposition of `M_w` on `U_0 \ {1}`:
  let G_rem : ℂ → ℂ := iterDslope G_base 1 b
  have hGrem_diff : DifferentiableOn ℂ G_rem U_0 :=
    differentiableOn_iterDslope hU0_open h1_mem hG_diff b
  obtain ⟨E_rem, hErem_diff, hErem_eq⟩ := exp_taylor_holomorphic 1 (w : ℂ) b
  let e_coeff (j : ℕ) : ℂ := (w : ℂ) ^ j / (j.factorial : ℂ)
  let d_w (k : ℕ) : ℂ :=
    A_w * ∑ j ∈ range (k + 1), c_coeff (k - j) * e_coeff j
  let P_G (z : ℂ) : ℂ := ∑ r ∈ range b, c_coeff r * (z - 1) ^ r
  let P_E (z : ℂ) : ℂ := ∑ j ∈ range b, e_coeff j * (z - 1) ^ j
  let Q_high (z : ℂ) : ℂ :=
    ∑ r ∈ range b, ∑ j ∈ range b,
      if b ≤ r + j then (c_coeff r * e_coeff j) * (z - 1) ^ (r + j - b) else 0
  let R_hol (z : ℂ) : ℂ :=
    A_w * (Q_high z + P_G z * E_rem z + G_rem z * P_E z +
      (z - 1) ^ b * (G_rem z * E_rem z))
  have hPG_diff : DifferentiableOn ℂ P_G U_0 :=
    DifferentiableOn.fun_sum fun r _ =>
      ((differentiableOn_id.sub_const 1).pow r).const_mul _
  have hPE_diff : DifferentiableOn ℂ P_E U_0 :=
    DifferentiableOn.fun_sum fun j _ =>
      ((differentiableOn_id.sub_const 1).pow j).const_mul _
  have hQ_diff : DifferentiableOn ℂ Q_high U_0 := by
    refine DifferentiableOn.fun_sum fun r _ => DifferentiableOn.fun_sum fun j _ => ?_
    by_cases hge : b ≤ r + j
    · simp only [ite_eq_left hge]
      exact ((differentiableOn_id.sub_const 1).pow (r + j - b)).const_mul _
    · simp only [ite_eq_right hge]
      exact differentiableOn_const 0
  have hR_diff : DifferentiableOn ℂ R_hol U_0 := by
    refine (((hQ_diff.add (hPG_diff.mul hErem_diff.differentiableOn)).add
      (hGrem_diff.mul hPE_diff)).add
      (((differentiable_id.sub_const 1).pow b).differentiableOn.mul
        (hGrem_diff.mul hErem_diff.differentiableOn))).const_mul A_w
  have hM_laur : ∀ {z : ℂ}, z ∈ U_0 → z ≠ ((1 : ℝ) : ℂ) →
      M_w z = (∑ k ∈ range b, d_w k * ((z - ((1 : ℝ) : ℂ)) ^ (b - k))⁻¹) + R_hol z := by
    intro z hzU hz1_cast
    have hz1 : z ≠ 1 := by simpa using hz1_cast
    have hz_ne0 : z ≠ 0 := hU0_ne0 hzU
    have hzd_ne : z ^ (d_inf + 3) ≠ 0 := pow_ne_zero (d_inf + 3) hz_ne0
    have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hsub_b_ne : (z - 1) ^ b ≠ 0 := pow_ne_zero b hsub_ne
    have hXz_eq : (X : ℂ) ^ z = A_w * Complex.exp ((z - 1) * (w : ℂ)) := by
      rw [ofReal_cpow_eq_exp hX_pos z, hlogX]
      have hAw : A_w = Complex.exp (w : ℂ) := by
        dsimp only [A_w]
        exact Complex.ofReal_exp w
      rw [hAw, ← Complex.exp_add]
      congr 1
      ring
    have hM_fact : M_w z =
        A_w * ((G_base z * Complex.exp ((z - 1) * (w : ℂ))) / (z - 1) ^ b) := by
      dsimp only [M_w, G_base]
      rw [hXz_eq]
      field_simp [hsub_b_ne, hzd_ne]
    have hG_tay : G_base z = P_G z + (z - 1) ^ b * G_rem z :=
      iterDslope_taylor G_base 1 b z
    have hE_tay : Complex.exp ((z - 1) * (w : ℂ)) = P_E z + (z - 1) ^ b * E_rem z :=
      hErem_eq z
    have hPG_PE : P_G z * P_E z =
        (∑ k ∈ range b, (∑ j ∈ range (k + 1), c_coeff (k - j) * e_coeff j) * (z - 1) ^ k) +
          (z - 1) ^ b * Q_high z :=
      sum_range_mul_sum_range_split b c_coeff e_coeff (z - 1)
    have hnum_eq :
        G_base z * Complex.exp ((z - 1) * (w : ℂ)) =
          (∑ k ∈ range b, (∑ j ∈ range (k + 1), c_coeff (k - j) * e_coeff j) * (z - 1) ^ k) +
            (z - 1) ^ b * (Q_high z + P_G z * E_rem z + G_rem z * P_E z +
              (z - 1) ^ b * (G_rem z * E_rem z)) := by
      rw [hG_tay, hE_tay]
      linear_combination hPG_PE
    simp only [Complex.ofReal_one]
    rw [hM_fact, hnum_eq, add_div, mul_div_cancel_left₀ _ hsub_b_ne, mul_add,
      Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ b := (mem_range.mp hk).le
    have hpow_split : (z - 1) ^ b = (z - 1) ^ k * (z - 1) ^ (b - k) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hzk : (z - 1) ^ k ≠ 0 := pow_ne_zero k hsub_ne
    have hzbk : (z - 1) ^ (b - k) ≠ 0 := pow_ne_zero (b - k) hsub_ne
    dsimp only [d_w]
    rw [hpow_split]
    field_simp [hzk, hzbk]
  -- Contour integrability and horizontal vanishing on `[σ_0, σ_1]`:
  have hsub_rect : ∀ T : ℝ, 0 ≤ T → uIcc σ_0 σ_1 ×ℂ uIcc (-T) T ⊆ U_0 := by
    intro T _ z hz
    have hre : z.re ∈ Icc σ_0 σ_1 := by
      have := hz.1
      rwa [uIcc_of_le (hσ0_lt1.trans hσ1_gt1).le] at this
    change σ_dom < z.re
    exact hdom_lt.trans_le hre.1
  have hcont_line : ∀ {x : ℝ}, σ_0 ≤ x → x ≠ 1 →
      Continuous (fun t : ℝ => M_w ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    intro x hx0 hx_ne
    have hL_cont : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hF_line : Continuous (fun t : ℝ => F_reg ((x : ℂ) + (t : ℂ) * Complex.I)) := by
      refine hF_diff.continuousOn.comp_continuous hL_cont fun t => ?_
      change σ_dom < ((x : ℂ) + (t : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact hdom_lt.trans_le hx0
    have hden1 : Continuous (fun t : ℝ => (((x : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b) :=
      (hL_cont.sub continuous_const).pow b
    have hden1_ne : ∀ t : ℝ, (((x : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b ≠ 0 := by
      intro t
      refine pow_ne_zero b fun h0 => hx_ne ?_
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hXp_cont : Continuous (fun t : ℝ => (X : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)) := by
      have hfn : (fun t : ℝ => (X : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) := by
        funext t
        rw [ofReal_cpow_eq_exp hX_pos _, hlogX]
      rw [hfn]
      exact (hL_cont.mul continuous_const).cexp
    have hden2_ne : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I) ^ (d_inf + 3) ≠ 0 := by
      intro t
      refine pow_ne_zero (d_inf + 3) fun h0 => ?_
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [hσ0_ge, hx0]
    exact (hF_line.div hden1 hden1_ne).mul (hXp_cont.div (hL_cont.pow (d_inf + 3)) hden2_ne)
  have hη_σ0 : ∀ t : ℝ, η ≤ ‖((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
    intro t
    have hre : ((((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1).re) = -η := by
      simp [σ_0]
    calc
      η = |-η| := by rw [abs_neg, abs_of_pos hη0]
      _ = |((((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1).re)| := by rw [hre]
      _ ≤ ‖((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1‖ := Complex.abs_re_le_norm _
  have hdom_2 : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) volume :=
    integrable_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)
  have hint_0 : Integrable (fun t : ℝ => M_w ((σ_0 : ℂ) + (t : ℂ) * Complex.I)) volume := by
    refine (hdom_2.const_mul (K_strip * Real.exp (σ_0 * w))).mono'
      (hcont_line le_rfl hσ0_lt1.ne).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hbd := hstrip_bd (z := (σ_0 : ℂ) + (t : ℂ) * Complex.I)
      (by simp) (by simp; exact (hσ0_lt1.trans hσ1_gt1).le) (hη_σ0 t)
    simpa using hbd
  have hint_1 : Integrable (fun t : ℝ => M_w ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) volume := by
    refine (hdom_2.const_mul (M_dir * (4 : ℝ) ^ (d_inf + 3) * Real.exp (σ_1 * w))).mono'
      (hcont_line (hσ0_lt1.trans hσ1_gt1).le hσ1_gt1.ne').aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    exact hright_bd t
  have hhoriz_M : ∀ (sgn : ℝ), |sgn| = 1 →
      Tendsto (fun T : ℝ => ∫ x : ℝ in σ_0..σ_1,
        M_w ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let K_hor : ℝ := K_strip * Real.exp (σ_1 * w)
    have hupper : Tendsto (fun T : ℝ => (K_hor * T ^ (-(2 : ℝ))) * |σ_1 - σ_0|)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul K_hor).mul_const
          |σ_1 - σ_0|
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T h1T
    rw [norm_norm]
    have hT_pos : 0 < T := zero_lt_one.trans_le h1T
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx_mem : x ∈ Icc σ_0 σ_1 := by
      have := Set.uIoc_subset_uIcc hx
      rwa [uIcc_of_le (hσ0_lt1.trans hσ1_gt1).le] at this
    let z : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
    have hz_im : |z.im| = T := by simp [z, abs_mul, hsgn, abs_of_pos hT_pos]
    have hzη : η ≤ ‖z - 1‖ := by
      have him_eq : |((z - 1).im)| = T := by
        simp [z, abs_mul, hsgn, abs_of_pos hT_pos]
      calc
        η ≤ 1 := hη4.trans (by norm_num)
        _ ≤ T := h1T
        _ = |((z - 1).im)| := him_eq.symm
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm _
    have hbd := hstrip_bd (z := z) (by simp [z, hx_mem.1]) (by simp [z, hx_mem.2]) hzη
    have hz_re : z.re = x := by simp [z]
    rw [hz_re, hz_im] at hbd
    have hEx : Real.exp (x * w) ≤ Real.exp (σ_1 * w) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx_mem.2 hw0)
    have hT_pow : (1 + T) ^ (-(2 : ℝ)) ≤ T ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (by norm_num)
    calc
      ‖M_w z‖ ≤ (K_strip * Real.exp (x * w)) * (1 + T) ^ (-(2 : ℝ)) := hbd
      _ ≤ K_hor * T ^ (-(2 : ℝ)) := by
        dsimp only [K_hor]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hEx hK_strip_pos.le)
          hT_pow (Real.rpow_nonneg (by linarith) _) (by positivity)
  have hshift := shifted_line_laurent_integral hσ0_lt1 hσ1_gt1 hsub_rect
    (M := M_w) (R_hol := R_hol) hb1 d_w hR_diff hM_laur hint_0 hint_1
    (by simpa using hhoriz_M 1 (by norm_num))
    (by simpa using hhoriz_M (-1) (by norm_num))
  have hperron := hperron_line w
  change (∫ t : ℝ, M_w ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) =
    (2 * Real.pi : ℂ) * (N_sm w : ℂ) at hperron
  rw [hperron] at hshift
  let I_0 : ℂ := ∫ t : ℝ, M_w ((σ_0 : ℂ) + (t : ℂ) * Complex.I)
  have hI0_norm : ‖I_0‖ ≤ (K_strip * I_2) * Real.exp (σ_0 * w) := by
    have h1 : ‖I_0‖ ≤ ∫ t : ℝ, (K_strip * Real.exp (σ_0 * w)) * (1 + |t|) ^ (-(2 : ℝ)) := by
      refine MeasureTheory.norm_integral_le_of_norm_le
        (hdom_2.const_mul (K_strip * Real.exp (σ_0 * w))) (Eventually.of_forall fun t => ?_)
      simpa using hstrip_bd (z := (σ_0 : ℂ) + (t : ℂ) * Complex.I)
        (by simp) (by simp; exact (hσ0_lt1.trans hσ1_gt1).le) (hη_σ0 t)
    calc
      ‖I_0‖ ≤ ∫ t : ℝ, (K_strip * Real.exp (σ_0 * w)) * (1 + |t|) ^ (-(2 : ℝ)) := h1
      _ = (K_strip * Real.exp (σ_0 * w)) * I_2 := MeasureTheory.integral_const_mul _ _
      _ = (K_strip * I_2) * Real.exp (σ_0 * w) := by ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  have hdiff_c :
      (N_sm w : ℂ) - d_w (b - 1) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_0 := by
    apply mul_left_cancel₀ h2pi_ne
    have h1 : (2 * Real.pi : ℂ) * ((N_sm w : ℂ) - d_w (b - 1)) = I_0 := by
      dsimp only [I_0]
      linear_combination hshift
    have h2 : (2 * Real.pi : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_0) = I_0 := by
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
      rw [hcast, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
    exact h1.trans h2.symm
  have hd_re : (d_w (b - 1)).re = Real.exp w * Q_init.eval w := by
    dsimp only [d_w, A_w, e_coeff]
    rw [Nat.sub_add_cancel hb1, hQ_eval w, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have he_real : ((w : ℂ) ^ j / (j.factorial : ℂ)) =
        (((w ^ j / (j.factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [he_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hre_eq :
      N_sm w - Real.exp w * Q_init.eval w =
        (((N_sm w : ℂ) - d_w (b - 1)).re) := by
    rw [Complex.sub_re, Complex.ofReal_re, hd_re]
  rw [hre_eq]
  calc
    |(((N_sm w : ℂ) - d_w (b - 1)).re)|
      ≤ ‖(N_sm w : ℂ) - d_w (b - 1)‖ := Complex.abs_re_le_norm _
    _ = ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_0‖ := by rw [hdiff_c]
    _ = (2 * Real.pi)⁻¹ * ‖I_0‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
    _ ≤ (2 * Real.pi)⁻¹ * ((K_strip * I_2) * Real.exp (σ_0 * w)) :=
      mul_le_mul_of_nonneg_left hI0_norm (inv_nonneg.mpr h2pi_pos.le)
    _ ≤ C_init * Real.exp ((1 - η) * w) := by
      have hE0 : 0 < Real.exp ((1 - η) * w) := Real.exp_pos _
      dsimp only [C_init, σ_0]
      linarith

private lemma smoothed_vector_shifted_contour
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    let b : ℕ := moermanVectorLogExponent V m M_mult
    1 ≤ b ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (k_0 : ℕ) (Q_init : Polynomial ℝ) (η C_init : ℝ),
      Q_init.natDegree = b - 1 ∧
      Q_init.leadingCoeff =
        ((a ^ b)⁻¹ *
          (moermanAlphaConstant V hm_gal lam hM *
            moermanTamagawaConstant V hm_gal hM S)) /
        ((b - 1).factorial : ℝ) ∧
      0 < Q_init.leadingCoeff ∧
      0 < η ∧ η ≤ 1 / 4 ∧
      0 < C_init ∧
      ∀ ⦃w : ℝ⦄, 0 ≤ w →
        |smoothedVectorCount V h_pol M_mult S k_0 w -
            Real.exp w * Q_init.eval w| ≤
          C_init * Real.exp ((1 - η) * w) := by
  intro b
  obtain ⟨hb1, htam_pos, hlead_pos, F_reg, η, d_growth, C_Z, hη0, hη4, hCZ,
    hF_diff, hF_dir, hF_bd, hF1_eq⟩ :=
    vector_group_m_point_zeta_meromorphic_regularization V hm_pos hm_gal h_pol hM hS_fin hS_bad
  refine ⟨hb1, hlead_pos, ?_⟩
  let σ_1 : ℝ := 2
  have hσ1_gt1 : 1 < σ_1 := by norm_num [σ_1]
  let k_0 : ℕ := d_growth + 2
  have hF1_re :
      (F_reg 1).re =
        (a ^ b)⁻¹ *
          (moermanAlphaConstant V hm_gal lam hM *
            moermanTamagawaConstant V hm_gal hM S) := by
    rw [hF1_eq, Complex.ofReal_re]
  have hF_pos : 0 < (F_reg 1).re := by
    rw [hF1_re]
    have halpha_pos := moermanAlphaConstant_pos V hm_pos hm_gal h_pol.2.1 hM
    have ha_pos := h_pol.1
    positivity
  have hF_bd' : ∀ {s : ℂ}, 1 - η ≤ s.re → s.re ≤ σ_1 → η ≤ ‖s - 1‖ →
      ‖F_reg s / (s - 1) ^ b‖ ≤ C_Z * (1 + |s.im|) ^ (d_growth + 1) := by
    intro s hs0 hs1 hs_dist
    have h1 := hF_bd hs0 hs1 hs_dist
    have hpow : (1 + |s.im|) ^ d_growth ≤ (1 + |s.im|) ^ (d_growth + 1) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg s.im]) (Nat.le_succ d_growth)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hCZ.le)
  have hsum_σ1 : Summable (fun x : VectorGroupPoint V =>
      if IsVectorMPoint V M_mult S x then
        (normVectorHeight V lam a x : ℝ) ^ (-σ_1)
      else 0) := by
    simpa [normVectorHeight, σ_1] using (hF_dir (u := (σ_1 : ℂ)) (by norm_num [σ_1])).1
  have hZ_dir : ∀ {s : ℂ}, σ_1 ≤ s.re →
      F_reg s / (s - 1) ^ b =
        ∑' x : VectorGroupPoint V,
          if IsVectorMPoint V M_mult S x then
            (normVectorHeight V lam a x : ℂ) ^ (-s)
          else 0 := by
    intro s hs
    obtain ⟨_, hFeq⟩ := hF_dir hs
    have hs1_ne : (s - 1) ^ b ≠ 0 := by
      refine pow_ne_zero b fun h0 => ?_
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    rw [hFeq, mul_div_cancel_left₀ _ hs1_ne]
    rfl
  let M_dir : ℝ := ∑' x : VectorGroupPoint V,
    if IsVectorMPoint V M_mult S x then
      (normVectorHeight V lam a x : ℝ) ^ (-σ_1)
    else 0
  have hMdir_nn : 0 ≤ M_dir :=
    tsum_nonneg fun x => by
      split_ifs
      · exact Real.rpow_nonneg (normVectorHeight_pos V h_pol x).le _
      · exact le_rfl
  have hF_right : ∀ t : ℝ,
      ‖F_reg ((σ_1 : ℂ) + (t : ℂ) * Complex.I) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b‖ ≤ M_dir := by
    intro t
    let s : ℂ := (σ_1 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = σ_1 := by simp [s]
    rw [hZ_dir (s := s) (by rw [hs_re])]
    have hnorm_eq :
        (fun x : VectorGroupPoint V =>
          ‖if IsVectorMPoint V M_mult S x then
            (normVectorHeight V lam a x : ℂ) ^ (-s)
          else 0‖) =
        fun x : VectorGroupPoint V =>
          if IsVectorMPoint V M_mult S x then
            (normVectorHeight V lam a x : ℝ) ^ (-σ_1)
          else 0 := by
      funext x
      split_ifs with hmp
      · have hH := normVectorHeight_pos V h_pol x
        have hns : -s = ((-σ_1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
          dsimp only [s]; push_cast; ring
        rw [hns]
        exact norm_ofReal_cpow_line hH (-σ_1) (-t)
      · exact norm_zero
    have hsum_norm : Summable (fun x : VectorGroupPoint V =>
        ‖if IsVectorMPoint V M_mult S x then
          (normVectorHeight V lam a x : ℂ) ^ (-s)
        else 0‖) := by
      rwa [hnorm_eq]
    calc
      ‖∑' x : VectorGroupPoint V,
          if IsVectorMPoint V M_mult S x then
            (normVectorHeight V lam a x : ℂ) ^ (-s)
          else 0‖
        ≤ ∑' x : VectorGroupPoint V,
            ‖if IsVectorMPoint V M_mult S x then
              (normVectorHeight V lam a x : ℂ) ^ (-s)
            else 0‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = M_dir := by rw [hnorm_eq]
  obtain ⟨Q_init, C_init, hdeg, hlead_eq, hlead_pos', hC_init, hbd_sm⟩ :=
    shifted_contour_of_vector_reg_zeta
      (d_inf := d_growth)
      hb1 hη0 hη4 hσ1_gt1 hCZ hMdir_nn hF_diff hF_pos hF_bd' hF_right
      (N_sm := smoothedVectorCount V h_pol M_mult S k_0)
      (fun w => perron_smoothed_vector V h_pol M_mult S
        (by dsimp only [k_0]; omega : 2 ≤ k_0) hσ1_gt1.le hsum_σ1 hZ_dir w)
  rw [hF1_re] at hlead_eq
  exact ⟨k_0, Q_init, η, C_init, hdeg, hlead_eq, hlead_pos', hη0, hη4, hC_init, hbd_sm⟩

/-! ### Section 4: Iterated adaptive-step first-difference unsmoothing and Rescaled Tauberian Theorem -/

private lemma truncPow_sub_bounds (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (a ^ k / (k.factorial : ℝ)) ≤
      (b ^ (k + 1) / ((k + 1).factorial : ℝ)) - (a ^ (k + 1) / ((k + 1).factorial : ℝ)) ∧
    (b ^ (k + 1) / ((k + 1).factorial : ℝ)) - (a ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤
      (b - a) * (b ^ k / (k.factorial : ℝ)) := by
  let phi (t : ℝ) : ℝ := t ^ (k + 1) / ((k + 1).factorial : ℝ)
  let dphi (t : ℝ) : ℝ := t ^ k / (k.factorial : ℝ)
  have hderiv : ∀ t : ℝ, HasDerivAt phi (dphi t) t := by
    intro t
    have hd := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
    refine hd.congr_deriv ?_
    dsimp only [dphi]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact mul_div_mul_left (t ^ k) (k.factorial : ℝ) hk1
  have hdphi_int : IntervalIntegrable dphi volume a b :=
    ((continuous_pow k).div_const _).intervalIntegrable a b
  have hftc : phi b - phi a = ∫ t : ℝ in a..b, dphi t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hdphi_int).symm
  change (b - a) * dphi a ≤ phi b - phi a ∧ phi b - phi a ≤ (b - a) * dphi b
  rw [hftc]
  constructor
  · have hconst : (b - a) * dphi a = ∫ _ : ℝ in a..b, dphi a := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable a b)
      hdphi_int fun t ht => ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha ht.1 k) (Nat.cast_nonneg _)
  · have hconst : (b - a) * dphi b = ∫ _ : ℝ in a..b, dphi b := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab hdphi_int
      (continuous_const.intervalIntegrable a b) fun t ht => ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (ha.trans ht.1) ht.2 k)
      (Nat.cast_nonneg _)

private lemma truncPow_first_diff_sandwich (k : ℕ) {h : ℝ} (hh : 0 < h) (u : ℝ) :
    (truncPow (k + 1) u - truncPow (k + 1) (u - h)) / h ≤ truncPow k u ∧
    truncPow k u ≤ (truncPow (k + 1) (u + h) - truncPow (k + 1) u) / h := by
  constructor
  · rw [div_le_iff₀ hh]
    by_cases hu : 0 ≤ u
    · by_cases huh : 0 ≤ u - h
      · have hbd := (truncPow_sub_bounds k huh (by linarith : u - h ≤ u)).2
        unfold truncPow
        simp only [ite_eq_left hu, ite_eq_left huh]
        have hdiff : u - (u - h) = h := by ring
        rw [hdiff] at hbd
        linarith
      · have hu_le_h : u ≤ h := by linarith
        have hbd := (truncPow_sub_bounds k le_rfl hu).2
        rw [zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero, sub_zero] at hbd
        unfold truncPow
        simp only [ite_eq_left hu, ite_eq_right huh, sub_zero]
        have hnn : 0 ≤ u ^ k / (k.factorial : ℝ) :=
          div_nonneg (pow_nonneg hu k) (Nat.cast_nonneg _)
        calc
          u ^ (k + 1) / ((k + 1).factorial : ℝ)
            ≤ u * (u ^ k / (k.factorial : ℝ)) := hbd
          _ ≤ h * (u ^ k / (k.factorial : ℝ)) := mul_le_mul_of_nonneg_right hu_le_h hnn
          _ = (u ^ k / (k.factorial : ℝ)) * h := mul_comm _ _
    · have huh : ¬ (0 ≤ u - h) := by linarith
      unfold truncPow
      rw [ite_eq_right hu, ite_eq_right huh, ite_eq_right hu]
      linarith
  · rw [le_div_iff₀ hh]
    by_cases hu : 0 ≤ u
    · have huh : 0 ≤ u + h := by linarith
      have hbd := (truncPow_sub_bounds k hu (by linarith : u ≤ u + h)).1
      unfold truncPow
      simp only [ite_eq_left hu, ite_eq_left huh]
      have hdiff : (u + h) - u = h := by ring
      rw [hdiff] at hbd
      linarith
    · unfold truncPow
      rw [ite_eq_right hu, ite_eq_right hu, zero_mul, sub_zero]
      split_ifs with huh
      · exact div_nonneg (pow_nonneg huh (k + 1)) (Nat.cast_nonneg _)
      · exact le_rfl

private lemma smoothedVectorCount_first_diff_sandwich
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a)
    (M_mult : Set (R → ℕ)) (S : Set (Place F))
    (k : ℕ) (w : ℝ) {h : ℝ} (hh : 0 < h) :
    (smoothedVectorCount V h_pol M_mult S (k + 1) w -
        smoothedVectorCount V h_pol M_mult S (k + 1) (w - h)) / h ≤
      smoothedVectorCount V h_pol M_mult S k w ∧
    smoothedVectorCount V h_pol M_mult S k w ≤
      (smoothedVectorCount V h_pol M_mult S (k + 1) (w + h) -
        smoothedVectorCount V h_pol M_mult S (k + 1) w) / h := by
  let S_M : Finset (VectorGroupPoint V) :=
    (finite_normVectorHeight_le V h_pol (Real.exp (w + h))).toFinset.filter
      (IsVectorMPoint V M_mult S)
  have hsm_eq : ∀ (k' : ℕ) {w' : ℝ}, w' ≤ w + h →
      smoothedVectorCount V h_pol M_mult S k' w' =
        ∑ x ∈ S_M, truncPow k' (w' - Real.log (normVectorHeight V lam a x)) := by
    intro k' w' hw'
    let S_w' : Finset (VectorGroupPoint V) :=
      (finite_normVectorHeight_le V h_pol (Real.exp w')).toFinset.filter
        (IsVectorMPoint V M_mult S)
    have hsub : S_w' ⊆ S_M := by
      intro x hx
      obtain ⟨hxw', hmp⟩ := mem_filter.mp hx
      have hle : normVectorHeight V lam a x ≤ Real.exp w' :=
        (finite_normVectorHeight_le V h_pol (Real.exp w')).mem_toFinset.mp hxw'
      exact mem_filter.mpr
        ⟨(finite_normVectorHeight_le V h_pol (Real.exp (w + h))).mem_toFinset.mpr
          (hle.trans (Real.exp_le_exp.mpr hw')), hmp⟩
    unfold smoothedVectorCount
    change (∑ x ∈ S_w', truncPow k' (w' - Real.log (normVectorHeight V lam a x))) = _
    refine Finset.sum_subset hsub fun x hxM hxw' => ?_
    have hmp : IsVectorMPoint V M_mult S x := (mem_filter.mp hxM).2
    have hnot_le : ¬ (normVectorHeight V lam a x ≤ Real.exp w') := fun hle =>
      hxw' (mem_filter.mpr
        ⟨(finite_normVectorHeight_le V h_pol (Real.exp w')).mem_toFinset.mpr hle, hmp⟩)
    have hlog_gt : w' < Real.log (normVectorHeight V lam a x) := by
      rw [← Real.log_exp w']
      exact Real.log_lt_log (Real.exp_pos w') (not_le.mp hnot_le)
    unfold truncPow
    exact ite_eq_right (by linarith)
  rw [hsm_eq k (by linarith : w ≤ w + h),
    hsm_eq (k + 1) (by linarith : w ≤ w + h),
    hsm_eq (k + 1) (by linarith : w - h ≤ w + h),
    hsm_eq (k + 1) (le_rfl : w + h ≤ w + h)]
  constructor
  · have hlhs :
        ((∑ x ∈ S_M, truncPow (k + 1) (w - Real.log (normVectorHeight V lam a x))) -
          (∑ x ∈ S_M, truncPow (k + 1) ((w - h) - Real.log (normVectorHeight V lam a x)))) / h =
        ∑ x ∈ S_M,
          (truncPow (k + 1) (w - Real.log (normVectorHeight V lam a x)) -
            truncPow (k + 1) ((w - Real.log (normVectorHeight V lam a x)) - h)) / h := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      have heq : (w - h) - Real.log (normVectorHeight V lam a x) =
          (w - Real.log (normVectorHeight V lam a x)) - h := by ring
      rw [heq]
    rw [hlhs]
    exact Finset.sum_le_sum fun x _ =>
      (truncPow_first_diff_sandwich k hh (w - Real.log (normVectorHeight V lam a x))).1
  · have hrhs :
        ((∑ x ∈ S_M, truncPow (k + 1) ((w + h) - Real.log (normVectorHeight V lam a x))) -
          (∑ x ∈ S_M, truncPow (k + 1) (w - Real.log (normVectorHeight V lam a x)))) / h =
        ∑ x ∈ S_M,
          (truncPow (k + 1) ((w - Real.log (normVectorHeight V lam a x)) + h) -
            truncPow (k + 1) (w - Real.log (normVectorHeight V lam a x))) / h := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      have heq : (w + h) - Real.log (normVectorHeight V lam a x) =
          (w - Real.log (normVectorHeight V lam a x)) + h := by ring
      rw [heq]
    rw [hrhs]
    exact Finset.sum_le_sum fun x _ =>
      (truncPow_first_diff_sandwich k hh (w - Real.log (normVectorHeight V lam a x))).2

private def polyDiffOp (a : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C a * Q + Polynomial.derivative Q

private lemma polyDiffOp_natDegree_and_leadingCoeff {a : ℝ} (ha : 0 < a)
    {Q : Polynomial ℝ} (hQ : 0 < Q.leadingCoeff) :
    (polyDiffOp a Q).natDegree = Q.natDegree ∧ (polyDiffOp a Q).leadingCoeff = a * Q.leadingCoeff ∧ 0 < (polyDiffOp a Q).leadingCoeff := by
  set n : ℕ := Q.natDegree
  have htop : (polyDiffOp a Q).coeff n = a * Q.leadingCoeff := by
    unfold polyDiffOp
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self n), zero_mul, add_zero]
    rfl
  have htop_pos : 0 < (polyDiffOp a Q).coeff n := htop ▸ mul_pos ha hQ
  have hdeg_le : (polyDiffOp a Q).natDegree ≤ n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    unfold polyDiffOp
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt hi,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hi.trans (Nat.lt_succ_self i)),
      mul_zero, zero_mul, add_zero]
  have hdeg : (polyDiffOp a Q).natDegree = n :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero htop_pos.ne')
  refine ⟨hdeg, ?_, ?_⟩
  · rw [Polynomial.leadingCoeff, hdeg, htop]
  · rw [Polynomial.leadingCoeff, hdeg]
    exact htop_pos

private def expMulPoly (a : ℝ) (Q : Polynomial ℝ) (w : ℝ) : ℝ :=
  Real.exp (a * w) * Q.eval w

private lemma continuous_expMulPoly (a : ℝ) (Q : Polynomial ℝ) :
    Continuous (expMulPoly a Q) :=
  ((continuous_id.const_mul a).rexp).mul Q.continuous

private lemma hasDerivAt_expMulPoly (a : ℝ) (Q : Polynomial ℝ) (w : ℝ) :
    HasDerivAt (expMulPoly a Q) (expMulPoly a (polyDiffOp a Q) w) w := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (a * x)) (Real.exp (a * w) * (a * 1)) w :=
    ((hasDerivAt_id' w).const_mul a).exp
  have h2 : HasDerivAt (fun x : ℝ => Q.eval x) ((Polynomial.derivative Q).eval w) w :=
    Q.hasDerivAt w
  refine (h1.mul h2).congr_deriv ?_
  unfold expMulPoly polyDiffOp
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private lemma ftc_expMulPoly (a : ℝ) (Q : Polynomial ℝ) (x₁ x₂ : ℝ) :
    expMulPoly a Q x₂ - expMulPoly a Q x₁ =
      ∫ t : ℝ in x₁..x₂, expMulPoly a (polyDiffOp a Q) t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_expMulPoly a Q t)
    ((continuous_expMulPoly a (polyDiffOp a Q)).intervalIntegrable x₁ x₂)).symm

private lemma first_diff_expMulPoly_approx (Q : Polynomial ℝ)
    {w_0 w h M_2 : ℝ} (hh : 0 < h) (hM2_nn : 0 ≤ M_2)
    (hdist : ∀ u ∈ Icc (0 : ℝ) h, |u + w_0 - w| ≤ h)
    (hM2 : ∀ u ∈ Icc (0 : ℝ) h, ∀ ξ ∈ uIcc w (u + w_0),
      |expMulPoly 1 (polyDiffOp 1 (polyDiffOp 1 Q)) ξ| ≤ M_2) :
    |(expMulPoly 1 Q (w_0 + h) - expMulPoly 1 Q w_0) / h -
        expMulPoly 1 (polyDiffOp 1 Q) w| ≤
      M_2 * h := by
  let Q_1 := polyDiffOp 1 Q
  let Q_2 := polyDiffOp 1 Q_1
  let g (u : ℝ) : ℝ := expMulPoly 1 Q_1 (u + w_0) - expMulPoly 1 Q_1 w
  have hc1 : Continuous (fun u : ℝ => expMulPoly 1 Q_1 (u + w_0)) :=
    (continuous_expMulPoly 1 Q_1).comp (continuous_id.add continuous_const)
  have hnum_eq :
      (expMulPoly 1 Q (w_0 + h) - expMulPoly 1 Q w_0) - h * expMulPoly 1 Q_1 w =
        ∫ u : ℝ in (0 : ℝ)..h, g u := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h)
      (continuous_const.intervalIntegrable 0 h),
      intervalIntegral.integral_comp_add_right, ← ftc_expMulPoly,
      intervalIntegral.integral_const, smul_eq_mul]
    have h0 : (0 : ℝ) + w_0 = w_0 := by ring
    have h1 : h + w_0 = w_0 + h := by ring
    rw [h0, h1]
    ring
  have hg_bd : ∀ u ∈ Ι (0 : ℝ) h, |g u| ≤ M_2 * h := by
    intro u hu_ioc
    have hu : u ∈ Icc (0 : ℝ) h := by
      have := Set.uIoc_subset_uIcc hu_ioc
      rwa [uIcc_of_le hh.le] at this
    dsimp only [g]
    rw [ftc_expMulPoly 1 Q_1 w (u + w_0), ← Real.norm_eq_abs]
    have hξ_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := w) (b := u + w_0) (C := M_2) (f := expMulPoly 1 Q_2)
      fun ξ hξ_ioc => by
        rw [Real.norm_eq_abs]
        exact hM2 u hu ξ (Set.uIoc_subset_uIcc hξ_ioc)
    exact hξ_bd.trans (mul_le_mul_of_nonneg_left (hdist u hu) hM2_nn)
  have hint_bd : |∫ u : ℝ in (0 : ℝ)..h, g u| ≤ (M_2 * h) * h := by
    rw [← Real.norm_eq_abs]
    have hu_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := h) (C := M_2 * h) (f := g)
      fun u hu => by rw [Real.norm_eq_abs]; exact hg_bd u hu
    have hh_abs : |h - 0| = h := by rw [sub_zero, abs_of_pos hh]
    rwa [hh_abs] at hu_bd
  have hdiv_eq :
      (expMulPoly 1 Q (w_0 + h) - expMulPoly 1 Q w_0) / h - expMulPoly 1 Q_1 w =
        (∫ u : ℝ in (0 : ℝ)..h, g u) / h := by
    rw [← hnum_eq,
      sub_div (expMulPoly 1 Q (w_0 + h) - expMulPoly 1 Q w_0) (h * expMulPoly 1 Q_1 w) h,
      mul_div_cancel_left₀ _ hh.ne']
  change |(expMulPoly 1 Q (w_0 + h) - expMulPoly 1 Q w_0) / h - expMulPoly 1 Q_1 w| ≤ M_2 * h
  rw [hdiv_eq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hint_bd

private lemma exists_poly_abs_bound (R : Polynomial ℝ) :
    ∃ (C_R : ℝ) (D : ℕ), 0 < C_R ∧ ∀ ξ : ℝ, |R.eval ξ| ≤ C_R * (1 + |ξ|) ^ D := by
  refine Polynomial.induction_on R ?_ ?_ ?_
  · intro a
    refine ⟨|a| + 1, 0, by positivity, fun ξ => ?_⟩
    simp only [Polynomial.eval_C, pow_zero, mul_one]
    linarith [abs_nonneg a]
  · rintro p q ⟨Cp, Dp, hCp, hp⟩ ⟨Cq, Dq, hCq, hq⟩
    refine ⟨Cp + Cq, max Dp Dq, add_pos hCp hCq, fun ξ => ?_⟩
    have h1 : 1 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    have hp_le : (1 + |ξ|) ^ Dp ≤ (1 + |ξ|) ^ max Dp Dq :=
      pow_le_pow_right₀ h1 (le_max_left Dp Dq)
    have hq_le : (1 + |ξ|) ^ Dq ≤ (1 + |ξ|) ^ max Dp Dq :=
      pow_le_pow_right₀ h1 (le_max_right Dp Dq)
    rw [Polynomial.eval_add]
    calc
      |p.eval ξ + q.eval ξ| ≤ |p.eval ξ| + |q.eval ξ| := abs_add_le _ _
      _ ≤ Cp * (1 + |ξ|) ^ Dp + Cq * (1 + |ξ|) ^ Dq := add_le_add (hp ξ) (hq ξ)
      _ ≤ Cp * (1 + |ξ|) ^ max Dp Dq + Cq * (1 + |ξ|) ^ max Dp Dq :=
        add_le_add (mul_le_mul_of_nonneg_left hp_le hCp.le)
          (mul_le_mul_of_nonneg_left hq_le hCq.le)
      _ = (Cp + Cq) * (1 + |ξ|) ^ max Dp Dq := by ring
  · intro n a _
    refine ⟨|a| + 1, n + 1, by positivity, fun ξ => ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      abs_mul, abs_pow]
    have hpow : |ξ| ^ (n + 1) ≤ (1 + |ξ|) ^ (n + 1) :=
      pow_le_pow_left₀ (abs_nonneg ξ) (by linarith) (n + 1)
    calc
      |a| * |ξ| ^ (n + 1) ≤ (|a| + 1) * |ξ| ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg ξ) _)
      _ ≤ (|a| + 1) * (1 + |ξ|) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma add_one_pow_le_exp {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ ⦃w : ℝ⦄, 0 ≤ w →
      (w + 1) ^ D ≤ C_L * Real.exp (ε * w) := by
  let γ : ℝ := ε / ((D : ℝ) + 1)
  have hγ : 0 < γ := div_pos hε (by positivity)
  let C_L : ℝ := (1 / γ + 1) ^ D
  have hCL : 0 < C_L := pow_pos (by positivity) D
  refine ⟨C_L, hCL, fun w hw0 => ?_⟩
  have h1 : w + 1 ≤ (1 / γ + 1) * (γ * w + 1) := by
    have hγ_inv : (1 / γ) * γ = 1 := one_div_mul_cancel hγ.ne'
    have hprod : (1 / γ + 1) * (γ * w + 1) = w + 1 + (1 / γ + γ * w) := by
      linear_combination w * hγ_inv
    have hpos_extra : 0 ≤ 1 / γ + γ * w := by positivity
    linarith
  have h2 : γ * w + 1 ≤ Real.exp (γ * w) := Real.add_one_le_exp _
  have hbase : w + 1 ≤ (1 / γ + 1) * Real.exp (γ * w) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hpow : (w + 1) ^ D ≤ C_L * (Real.exp (γ * w)) ^ D := by
    calc
      (w + 1) ^ D ≤ ((1 / γ + 1) * Real.exp (γ * w)) ^ D :=
        pow_le_pow_left₀ (by positivity) hbase D
      _ = C_L * (Real.exp (γ * w)) ^ D := mul_pow _ _ D
  have hexp_D : (Real.exp (γ * w)) ^ D ≤ Real.exp (ε * w) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hDγ : (D : ℝ) * γ ≤ ε := by
      dsimp only [γ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) + 1)]
      linarith [hε]
    calc
      (D : ℝ) * (γ * w) = ((D : ℝ) * γ) * w := by ring
      _ ≤ ε * w := mul_le_mul_of_nonneg_right hDγ hw0
  exact hpow.trans (mul_le_mul_of_nonneg_left hexp_D hCL.le)

private lemma unsmooth_vector_one_step
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a)
    (M_mult : Set (R → ℕ)) (S : Set (Place F))
    {b k : ℕ} {w_min h_cap : ℝ}
    (hw_min : 0 ≤ w_min) (hh_pos : 0 < h_cap) (hh_le1 : h_cap ≤ 1)
    {Q : Polynomial ℝ} {δ C_prev : ℝ}
    (hQ_deg : Q.natDegree = b - 1) (hQ_lead : 0 < Q.leadingCoeff)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) (hC_prev : 0 < C_prev)
    (hprev : ∀ ⦃w : ℝ⦄, w_min ≤ w →
      |smoothedVectorCount V h_pol M_mult S (k + 1) w - Real.exp w * Q.eval w| ≤
        C_prev * Real.exp ((1 - δ) * w)) :
    ∃ (Q_next : Polynomial ℝ) (δ_next C_next : ℝ),
      Q_next.natDegree = b - 1 ∧
      Q_next.leadingCoeff = Q.leadingCoeff ∧
      0 < Q_next.leadingCoeff ∧
      0 < δ_next ∧ δ_next ≤ 1 / 2 ∧
      0 < C_next ∧
      ∀ ⦃w : ℝ⦄, w_min + h_cap ≤ w →
        |smoothedVectorCount V h_pol M_mult S k w - Real.exp w * Q_next.eval w| ≤
          C_next * Real.exp ((1 - δ_next) * w) := by
  let Q_1 : Polynomial ℝ := polyDiffOp 1 Q
  let Q_2 : Polynomial ℝ := polyDiffOp 1 Q_1
  obtain ⟨hQ1_deg1, hQ1_lead_eq1, hQ1_lead⟩ :=
    polyDiffOp_natDegree_and_leadingCoeff zero_lt_one hQ_lead
  have hQ1_deg : Q_1.natDegree = b - 1 := hQ1_deg1.trans hQ_deg
  have hQ1_lead_eq : Q_1.leadingCoeff = Q.leadingCoeff := by
    rw [hQ1_lead_eq1, one_mul]
  obtain ⟨C_R, D, hCR_pos, hCR_bd⟩ := exists_poly_abs_bound Q_2
  obtain ⟨C_L, hCL_pos, hCL_bd⟩ := add_one_pow_le_exp (show 0 < δ / 6 by positivity) D
  let K_2 : ℝ := Real.exp 1 * C_R * (2 : ℝ) ^ D * C_L
  have hK2_pos : 0 < K_2 := by dsimp only [K_2]; positivity
  let δ_next : ℝ := δ / 3
  have hδ_next_pos : 0 < δ_next := by dsimp only [δ_next]; positivity
  have hδ_next_le : δ_next ≤ 1 / 2 := by dsimp only [δ_next]; linarith only [hδ_le]
  let C_next : ℝ := (2 * C_prev * Real.exp 1) / h_cap + K_2
  have hC_next_pos : 0 < C_next := by dsimp only [C_next]; positivity
  refine ⟨Q_1, δ_next, C_next, hQ1_deg, hQ1_lead_eq, hQ1_lead, hδ_next_pos, hδ_next_le,
    hC_next_pos, fun w hw_lo => ?_⟩
  have hw0 : 0 ≤ w := (add_nonneg hw_min hh_pos.le).trans hw_lo
  let h : ℝ := min h_cap (Real.exp (-(δ / 2) * w))
  have hh0 : 0 < h := lt_min hh_pos (Real.exp_pos _)
  have hh_cap : h ≤ h_cap := min_le_left _ _
  have hh_exp : h ≤ Real.exp (-(δ / 2) * w) := min_le_right _ _
  have hh1 : h ≤ 1 := hh_cap.trans hh_le1
  have hinv_h : 1 / h ≤ (1 / h_cap) * Real.exp ((δ / 2) * w) := by
    rcases min_cases h_cap (Real.exp (-(δ / 2) * w)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · change h = h_cap at heq
      rw [heq]
      have h1e : 1 ≤ Real.exp ((δ / 2) * w) := Real.one_le_exp (by positivity)
      exact le_mul_of_one_le_right (by positivity) h1e
    · change h = Real.exp (-(δ / 2) * w) at heq
      rw [heq, one_div, ← Real.exp_neg, show -(-(δ / 2) * w) = (δ / 2) * w by ring]
      have h1c : 1 ≤ 1 / h_cap := (one_le_div hh_pos).mpr hh_le1
      exact le_mul_of_one_le_left (Real.exp_pos _).le h1c
  let err (x : ℝ) : ℝ :=
    smoothedVectorCount V h_pol M_mult S (k + 1) x - expMulPoly 1 Q x
  have herr_bd : ∀ {x : ℝ}, w - h ≤ x → x ≤ w + h →
      |err x| ≤ C_prev * Real.exp 1 * Real.exp ((1 - δ) * w) := by
    intro x hx_lo hx_hi
    have hx_min : w_min ≤ x := by linarith only [hw_lo, hh_cap, hx_lo]
    have hx_prev := hprev hx_min
    have hfx : expMulPoly 1 Q x = Real.exp x * Q.eval x := by
      unfold expMulPoly; rw [one_mul]
    dsimp only [err]
    rw [hfx]
    have hexp_x : Real.exp ((1 - δ) * x) ≤ Real.exp 1 * Real.exp ((1 - δ) * w) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx_w1 : x ≤ w + 1 := by linarith only [hx_hi, hh1]
      have h1δ_pos : 0 ≤ 1 - δ := by linarith only [hδ_le]
      have h1δ_le1 : 1 - δ ≤ 1 := by linarith only [hδ_pos]
      calc
        (1 - δ) * x ≤ (1 - δ) * (w + 1) := mul_le_mul_of_nonneg_left hx_w1 h1δ_pos
        _ = (1 - δ) * w + (1 - δ) := by ring
        _ ≤ 1 + (1 - δ) * w := by linarith only [h1δ_le1]
    calc
      |smoothedVectorCount V h_pol M_mult S (k + 1) x - Real.exp x * Q.eval x|
        ≤ C_prev * Real.exp ((1 - δ) * x) := hx_prev
      _ ≤ C_prev * (Real.exp 1 * Real.exp ((1 - δ) * w)) :=
        mul_le_mul_of_nonneg_left hexp_x hC_prev.le
      _ = C_prev * Real.exp 1 * Real.exp ((1 - δ) * w) := by ring
  let M_2 : ℝ := K_2 * Real.exp ((1 + δ / 6) * w)
  have hM2_nn : 0 ≤ M_2 := by dsimp only [M_2]; positivity
  have hM2_bd : ∀ {ξ : ℝ}, ξ ∈ Icc (w - h) (w + h) → |expMulPoly 1 Q_2 ξ| ≤ M_2 := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ w + 1 := by
      rw [abs_le]
      exact ⟨by linarith only [hw0, hh1, hξ.1], by linarith only [hh1, hξ.2]⟩
    have h1ξ : 1 + |ξ| ≤ 2 * (w + 1) := by linarith only [hw0, hξ_abs]
    have hpow_ξ : (1 + |ξ|) ^ D ≤ (2 : ℝ) ^ D * (w + 1) ^ D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [abs_nonneg ξ]) h1ξ D
    have hexp_ξ : Real.exp (1 * ξ) ≤ Real.exp 1 * Real.exp w := by
      rw [one_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hh1, hξ.2])
    unfold expMulPoly
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (1 * ξ) * |Q_2.eval ξ|
        ≤ (Real.exp 1 * Real.exp w) * (C_R * (1 + |ξ|) ^ D) :=
          mul_le_mul hexp_ξ (hCR_bd ξ) (abs_nonneg _) (by positivity)
      _ ≤ (Real.exp 1 * Real.exp w) * (C_R * ((2 : ℝ) ^ D * (w + 1) ^ D)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_ξ hCR_pos.le) (by positivity)
      _ ≤ (Real.exp 1 * Real.exp w) *
            (C_R * ((2 : ℝ) ^ D * (C_L * Real.exp ((δ / 6) * w)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hCL_bd hw0) (by positivity)) hCR_pos.le)
            (by positivity)
      _ = K_2 * (Real.exp w * Real.exp ((δ / 6) * w)) := by dsimp only [K_2]; ring
      _ = M_2 := by
          dsimp only [M_2]
          rw [← Real.exp_add]
          congr 2
          ring
  have hfwd_tay :
      |(expMulPoly 1 Q (w + h) - expMulPoly 1 Q w) / h - expMulPoly 1 Q_1 w| ≤ M_2 * h := by
    refine first_diff_expMulPoly_approx Q hh0 hM2_nn
      (fun u hu => by
        have heq : u + w - w = u := by ring
        rw [heq, abs_of_nonneg hu.1]
        exact hu.2)
      (fun u hu ξ hξ => hM2_bd ?_)
    have hsub : uIcc w (u + w) ⊆ Icc (w - h) (w + h) := by
      rw [Set.uIcc_of_le (by linarith only [hu.1])]
      exact fun z hz => ⟨by linarith only [hh0.le, hz.1], by linarith only [hu.2, hz.2]⟩
    exact hsub hξ
  have hbwd_tay :
      |(expMulPoly 1 Q w - expMulPoly 1 Q (w - h)) / h - expMulPoly 1 Q_1 w| ≤ M_2 * h := by
    have hwh : (w - h) + h = w := by ring
    simpa only [hwh] using
      first_diff_expMulPoly_approx (w_0 := w - h) Q hh0 hM2_nn
        (fun u hu => by
          have heq : u + (w - h) - w = -(h - u) := by ring
          rw [heq, abs_neg, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          linarith only [hu.1])
        (fun u hu ξ hξ => hM2_bd (by
          have hsub : uIcc w (u + (w - h)) ⊆ Icc (w - h) (w + h) := by
            rw [Set.uIcc_comm, Set.uIcc_of_le (by linarith only [hu.2])]
            exact fun z hz => ⟨by linarith only [hu.1, hz.1], by linarith only [hh0.le, hz.2]⟩
          exact hsub hξ))
  have herr_quot_bd : ∀ {x₁ x₂ : ℝ},
      w - h ≤ x₁ → x₁ ≤ w + h → w - h ≤ x₂ → x₂ ≤ w + h →
      |(err x₂ - err x₁) / h| ≤
        ((2 * C_prev * Real.exp 1) / h_cap) * Real.exp ((1 - δ_next) * w) := by
    intro x₁ x₂ hx1_lo hx1_hi hx2_lo hx2_hi
    have hsum_err : |err x₂ - err x₁| ≤ 2 * (C_prev * Real.exp 1 * Real.exp ((1 - δ) * w)) := by
      calc
        |err x₂ - err x₁| ≤ |err x₂| + |err x₁| := abs_sub _ _
        _ ≤ C_prev * Real.exp 1 * Real.exp ((1 - δ) * w) +
              C_prev * Real.exp 1 * Real.exp ((1 - δ) * w) :=
          add_le_add (herr_bd hx2_lo hx2_hi) (herr_bd hx1_lo hx1_hi)
        _ = 2 * (C_prev * Real.exp 1 * Real.exp ((1 - δ) * w)) := by ring
    rw [abs_div, abs_of_pos hh0, div_eq_mul_one_div]
    have hexp_comb :
        Real.exp ((1 - δ) * w) * Real.exp ((δ / 2) * w) ≤ Real.exp ((1 - δ_next) * w) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcoef : (1 - δ) + δ / 2 ≤ 1 - δ_next := by
        dsimp only [δ_next]; linarith only [hδ_pos]
      calc
        (1 - δ) * w + (δ / 2) * w = ((1 - δ) + δ / 2) * w := by ring
        _ ≤ (1 - δ_next) * w := mul_le_mul_of_nonneg_right hcoef hw0
    calc
      |err x₂ - err x₁| * (1 / h)
        ≤ (2 * (C_prev * Real.exp 1 * Real.exp ((1 - δ) * w))) *
            ((1 / h_cap) * Real.exp ((δ / 2) * w)) :=
          mul_le_mul hsum_err hinv_h (by positivity) (by positivity)
      _ = ((2 * C_prev * Real.exp 1) / h_cap) *
            (Real.exp ((1 - δ) * w) * Real.exp ((δ / 2) * w)) := by ring
      _ ≤ ((2 * C_prev * Real.exp 1) / h_cap) * Real.exp ((1 - δ_next) * w) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  have hM2h_bd : M_2 * h ≤ K_2 * Real.exp ((1 - δ_next) * w) := by
    calc
      M_2 * h ≤ (K_2 * Real.exp ((1 + δ / 6) * w)) * Real.exp (-(δ / 2) * w) :=
        mul_le_mul_of_nonneg_left hh_exp hM2_nn
      _ = K_2 * (Real.exp ((1 + δ / 6) * w) * Real.exp (-(δ / 2) * w)) := by ring
      _ = K_2 * Real.exp ((1 - δ_next) * w) := by
        rw [← Real.exp_add]
        congr 2
        dsimp only [δ_next]
        ring
  obtain ⟨hsand_lo, hsand_hi⟩ :=
    smoothedVectorCount_first_diff_sandwich V h_pol M_mult S k w hh0
  have hf1_eq : Real.exp w * Q_1.eval w = expMulPoly 1 Q_1 w := by
    unfold expMulPoly; rw [one_mul]
  rw [hf1_eq, abs_le]
  constructor
  · have hlo_id :
        (smoothedVectorCount V h_pol M_mult S (k + 1) w -
            smoothedVectorCount V h_pol M_mult S (k + 1) (w - h)) / h -
          expMulPoly 1 Q_1 w =
        (err w - err (w - h)) / h +
          ((expMulPoly 1 Q w - expMulPoly 1 Q (w - h)) / h - expMulPoly 1 Q_1 w) := by
      dsimp only [err]
      ring
    have he1 := (abs_le.mp (herr_quot_bd (x₁ := w - h) (x₂ := w)
      le_rfl (by linarith only [hh0]) (by linarith only [hh0]) (by linarith only [hh0]))).1
    have ht1 := (abs_le.mp hbwd_tay).1
    have hlo_sub :
        -(C_next * Real.exp ((1 - δ_next) * w)) ≤
          (smoothedVectorCount V h_pol M_mult S (k + 1) w -
              smoothedVectorCount V h_pol M_mult S (k + 1) (w - h)) / h -
            expMulPoly 1 Q_1 w := by
      rw [hlo_id]
      dsimp only [C_next]
      linarith only [he1, ht1, hM2h_bd]
    linarith only [hsand_lo, hlo_sub]
  · have hhi_id :
        (smoothedVectorCount V h_pol M_mult S (k + 1) (w + h) -
            smoothedVectorCount V h_pol M_mult S (k + 1) w) / h -
          expMulPoly 1 Q_1 w =
        (err (w + h) - err w) / h +
          ((expMulPoly 1 Q (w + h) - expMulPoly 1 Q w) / h - expMulPoly 1 Q_1 w) := by
      dsimp only [err]
      ring
    have he2 := (abs_le.mp (herr_quot_bd (x₁ := w) (x₂ := w + h)
      (by linarith only [hh0]) (by linarith only [hh0]) (by linarith only [hh0]) le_rfl)).2
    have ht2 := (abs_le.mp hfwd_tay).2
    have hhi_sub :
        (smoothedVectorCount V h_pol M_mult S (k + 1) (w + h) -
            smoothedVectorCount V h_pol M_mult S (k + 1) w) / h -
          expMulPoly 1 Q_1 w ≤
          C_next * Real.exp ((1 - δ_next) * w) := by
      rw [hhi_id]
      dsimp only [C_next]
      linarith only [he2, ht2, hM2h_bd]
    linarith only [hsand_hi, hhi_sub]

private lemma unsmooth_vector_iter
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ} {lam : R → ℝ} {a : ℝ}
    (h_pol : IsAdjointRigidPolarization V m lam a)
    (M_mult : Set (R → ℕ)) (S : Set (Place F))
    {b k_0 : ℕ} {h_cap : ℝ} (hh_pos : 0 < h_cap) (hh_le1 : h_cap ≤ 1)
    {Q_init : Polynomial ℝ} {η C_init : ℝ}
    (hQ_deg : Q_init.natDegree = b - 1) (hQ_lead : 0 < Q_init.leadingCoeff)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2) (hC_init : 0 < C_init)
    (hinit : ∀ ⦃w : ℝ⦄, 0 ≤ w →
      |smoothedVectorCount V h_pol M_mult S k_0 w - Real.exp w * Q_init.eval w| ≤
        C_init * Real.exp ((1 - η) * w)) :
    ∀ r ≤ k_0,
      ∃ (Q_r : Polynomial ℝ) (δ_r C_r : ℝ),
        Q_r.natDegree = b - 1 ∧
        Q_r.leadingCoeff = Q_init.leadingCoeff ∧
        0 < Q_r.leadingCoeff ∧
        0 < δ_r ∧ δ_r ≤ 1 / 2 ∧
        0 < C_r ∧
        ∀ ⦃w : ℝ⦄, (r : ℝ) * h_cap ≤ w →
          |smoothedVectorCount V h_pol M_mult S (k_0 - r) w - Real.exp w * Q_r.eval w| ≤
            C_r * Real.exp ((1 - δ_r) * w) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨Q_init, η, C_init, hQ_deg, rfl, hQ_lead, hη_pos, hη_le, hC_init, fun w hw => ?_⟩
    rw [Nat.sub_zero]
    rw [Nat.cast_zero, zero_mul] at hw
    exact hinit hw
  | succ r ih =>
    intro hr_succ
    obtain ⟨Q_r, δ_r, C_r, hdeg_r, hlead_eq_r, hlead_r, hδ_pos_r, hδ_le_r, hC_r, hbd_r⟩ :=
      ih (Nat.le_of_succ_le hr_succ)
    have hk_eq : k_0 - r = (k_0 - (r + 1)) + 1 := by omega
    rw [hk_eq] at hbd_r
    have hw_min_nn : 0 ≤ (r : ℝ) * h_cap := mul_nonneg (Nat.cast_nonneg r) hh_pos.le
    obtain ⟨Q_next, δ_next, C_next, hdeg_n, hlead_eq_n, hlead_n, hδ_pos_n, hδ_le_n, hC_n,
      hbd_n⟩ :=
      unsmooth_vector_one_step V h_pol M_mult S hw_min_nn hh_pos hh_le1
        hdeg_r hlead_r hδ_pos_r hδ_le_r hC_r hbd_r
    refine ⟨Q_next, δ_next, C_next, hdeg_n, hlead_eq_n.trans hlead_eq_r, hlead_n,
      hδ_pos_n, hδ_le_n, hC_n, fun w hw => ?_⟩
    have hw' : (r : ℝ) * h_cap + h_cap ≤ w := by
      have hcast : ((r + 1 : ℕ) : ℝ) * h_cap = (r : ℝ) * h_cap + h_cap := by
        push_cast; ring
      rwa [← hcast]
    exact hbd_n hw'

/-- **Shifted-Contour Tauberian Theorem with Exact §8 Tamagawa Leading Constant for Quasi-Campana
`𝓜`-Points on Multi-Projective Equivariant Vector-Group Compactifications**
(Boaz Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & §8 Definition 8.5, strengthened to a full
log-polynomial main term `B^a P(log B)` and power-saving error `O(B^{a - δ})`):
extracts `P : Polynomial ℝ` of exact degree `moermanVectorLogExponent V m M_mult - 1` with exact
leading coefficient `P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S > 0` and
constants `δ > 0`, `C > 0` such that
`|(vectorMPointCount V lam M_mult S B : ℝ) - B^a · P(log B)| ≤ C · B^{a - δ}` for all `B ≥ 2`. -/
theorem vector_group_m_point_tauberian_exact_constant
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    (∀ B : ℝ, {x : VectorGroupPoint V | vectorAdelicHeight V lam x ≤ B}.Finite) ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = moermanVectorLogExponent V m M_mult - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ) := by
  let b : ℕ := moermanVectorLogExponent V m M_mult
  have ha_pos : 0 < a := h_pol.1
  obtain ⟨hb1, hlead_const_pos, k_0, Q_init, η, C_init, hQ_deg, hQ_lead_eq, hQ_lead_pos,
    hη_pos, hη4, hC_init, hinit⟩ :=
    smoothed_vector_shifted_contour V hm_pos hm_gal h_pol hM hS_fin hS_bad
  refine ⟨fun B => finite_vectorAdelicHeight_le V h_pol.2.1 B, hlead_const_pos, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  let h_cap : ℝ := Real.log 2 / ((k_0 : ℝ) + 1)
  have hh_pos : 0 < h_cap := div_pos hlog2_pos (by positivity)
  have hh_le1 : h_cap ≤ 1 := by
    dsimp only [h_cap]
    rw [div_le_one (by positivity : (0 : ℝ) < (k_0 : ℝ) + 1)]
    have hk0_nn : (0 : ℝ) ≤ (k_0 : ℝ) := Nat.cast_nonneg k_0
    linarith
  obtain ⟨P₁, δ₁, C₁, hP₁_deg, hP₁_lead_eq, hP₁_lead_pos, hδ₁_pos, _, hC₁_pos, hbd_norm⟩ :=
    unsmooth_vector_iter V h_pol M_mult S hh_pos hh_le1 hQ_deg hQ_lead_pos
      hη_pos (hη4.trans (by norm_num)) hC_init hinit k_0 le_rfl
  rw [Nat.sub_self] at hbd_norm
  have hnorm_taub : ∀ {X : ℝ}, 2 ≤ X →
      |(normVectorMPointCount V lam a M_mult S X : ℝ) - X * P₁.eval (Real.log X)| ≤
        C₁ * X ^ (1 - δ₁) := by
    intro X hX2
    have hX_pos : 0 < X := (by norm_num : (0 : ℝ) < 2).trans_le hX2
    have hw_lo : (k_0 : ℝ) * h_cap ≤ Real.log X := by
      have h1 : (k_0 : ℝ) * h_cap ≤ Real.log 2 := by
        dsimp only [h_cap]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (k_0 : ℝ) + 1)]
        linarith [hlog2_pos]
      exact h1.trans (Real.log_le_log (by norm_num) hX2)
    have hstep := hbd_norm hw_lo
    rw [smoothedVectorCount_zero V h_pol M_mult S hX_pos, Real.exp_log hX_pos] at hstep
    have hrpow : Real.exp ((1 - δ₁) * Real.log X) = X ^ (1 - δ₁) := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm]
    rwa [hrpow] at hstep
  -- Rescale `X = B^a` (`log X = a · log B`): construct `P(t) := P₁(a · t)` explicitly
  let P : Polynomial ℝ := ∑ j ∈ range b, Polynomial.monomial j (P₁.coeff j * a ^ j)
  have hP_coeff : ∀ i : ℕ,
      P.coeff i = if i < b then P₁.coeff i * a ^ i else 0 := by
    intro i
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hi : i < b
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hne; exact ite_eq_right hne
      · intro hnot; exact (hnot (mem_range.mpr hi)).elim
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj =>
        ite_eq_right fun hji => hi (by simpa [hji] using mem_range.mp hj)
  have hP_top : P.coeff (b - 1) = moermanVectorLeadingConstant V hm_gal lam a hM S := by
    rw [hP_coeff (b - 1), ite_eq_left (by omega : b - 1 < b)]
    have hP₁_top : P₁.coeff (b - 1) = P₁.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hP₁_deg]
    rw [hP₁_top, hP₁_lead_eq, hQ_lead_eq]
    have hb_eq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb1).symm
    have hab_pow : a ^ b = a ^ (b - 1) * a := by
      conv_lhs => rw [hb_eq]
      exact pow_succ a (b - 1)
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hab1_ne : a ^ (b - 1) ≠ 0 := pow_ne_zero (b - 1) ha_ne
    have hfac_ne : (((b - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold moermanVectorLeadingConstant
    change (((a ^ b)⁻¹ *
        (moermanAlphaConstant V hm_gal lam hM *
          moermanTamagawaConstant V hm_gal hM S)) /
        ((b - 1).factorial : ℝ)) * a ^ (b - 1) =
      (moermanAlphaConstant V hm_gal lam hM *
        moermanTamagawaConstant V hm_gal hM S) /
        (a * ((b - 1).factorial : ℝ))
    rw [hab_pow]
    field_simp [ha_ne, hab1_ne, hfac_ne]
  have hP_top_pos : 0 < P.coeff (b - 1) := hP_top ▸ hlead_const_pos
  have hP_deg_le : P.natDegree ≤ b - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [hP_coeff i, ite_eq_right (by omega)]
  have hP_deg : P.natDegree = b - 1 :=
    le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero hP_top_pos.ne')
  have hP_lead : P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S := by
    rw [Polynomial.leadingCoeff, hP_deg, hP_top]
  have hP_eval : ∀ t : ℝ, P.eval t = P₁.eval (a * t) := by
    intro t
    have hdeg_lt : P₁.natDegree < b := by omega
    rw [Polynomial.eval_eq_sum_range' hdeg_lt (a * t)]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, mul_pow]
    ring
  let δ : ℝ := a * δ₁
  have hδ_pos : 0 < δ := mul_pos ha_pos hδ₁_pos
  -- Cover both `[B_min, ∞)` (`B^a ≥ 2`) and the compact prefix `[2, B_min]`
  let B_min : ℝ := max 2 ((2 : ℝ) ^ a⁻¹)
  have hBmin_ge2 : 2 ≤ B_min := le_max_left _ _
  have hBmin_pos : 0 < B_min := (by norm_num : (0 : ℝ) < 2).trans_le hBmin_ge2
  obtain ⟨C_P, D_P, hCP_pos, hP_abs_bd⟩ := exists_poly_abs_bound P
  let N_Bmin : ℝ := ((finite_vectorAdelicHeight_le V h_pol.2.1 B_min).toFinset.card : ℝ)
  let M_prefix : ℝ :=
    N_Bmin + B_min ^ a * (C_P * (1 + Real.log B_min) ^ D_P) + 1
  have hMpref_pos : 0 < M_prefix := by
    have hlog_Bmin_nn : 0 ≤ Real.log B_min :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans
        (Real.log_le_log (by norm_num) hBmin_ge2)
    have hterm_nn : 0 ≤ B_min ^ a * (C_P * (1 + Real.log B_min) ^ D_P) :=
      mul_nonneg (Real.rpow_nonneg hBmin_pos.le a)
        (mul_nonneg hCP_pos.le (pow_nonneg (by linarith only [hlog_Bmin_nn]) D_P))
    have hN_nn : 0 ≤ N_Bmin := Nat.cast_nonneg _
    dsimp only [M_prefix]; linarith only [hN_nn, hterm_nn]
  let m_low : ℝ := min ((2 : ℝ) ^ (a - δ)) (B_min ^ (a - δ))
  have hmlow_pos : 0 < m_low :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hBmin_pos _)
  let C : ℝ := max C₁ (M_prefix / m_low)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨P, δ, C, hP_deg, hP_lead, hδ_pos, hC_pos, fun B hB2 => ?_⟩
  have hB_pos : 0 < B := (by norm_num : (0 : ℝ) < 2).trans_le hB2
  by_cases hB_large : B_min ≤ B
  · have h2_inv_le : (2 : ℝ) ^ a⁻¹ ≤ B := (le_max_right 2 _).trans hB_large
    have hBa_ge2 : 2 ≤ B ^ a := by
      have h1 : ((2 : ℝ) ^ a⁻¹) ^ a ≤ B ^ a :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2_inv_le ha_pos.le
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ ha_pos.ne',
        Real.rpow_one] at h1
    have hstep := hnorm_taub hBa_ge2
    rw [normVectorMPointCount_rpow_eq V h_pol M_mult S hB_pos,
      Real.log_rpow hB_pos, ← hP_eval (Real.log B)] at hstep
    have hrpow_err : (B ^ a) ^ (1 - δ₁) = B ^ (a - δ) := by
      rw [← Real.rpow_mul hB_pos.le]
      congr 1
      dsimp only [δ]; ring
    rw [hrpow_err] at hstep
    exact hstep.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hB_pos.le _))
  · push Not at hB_large
    have hB_le : B ≤ B_min := hB_large.le
    have hcnt_le : (vectorMPointCount V lam M_mult S B : ℝ) ≤ N_Bmin := by
      unfold vectorMPointCount
      have hfin_Bmin := finite_vectorAdelicHeight_le V h_pol.2.1 B_min
      have hsub_set :
          {x : VectorGroupPoint V | IsVectorMPoint V M_mult S x ∧
            vectorAdelicHeight V lam x ≤ B} ⊆
          {x : VectorGroupPoint V | vectorAdelicHeight V lam x ≤ B_min} :=
        fun x hx => hx.2.trans hB_le
      have hncard := Set.ncard_le_ncard hsub_set hfin_Bmin
      rw [Set.ncard_eq_toFinset_card _ hfin_Bmin] at hncard
      dsimp only [N_Bmin]
      exact Nat.cast_le.mpr hncard
    have hlogB_pos : 0 < Real.log B := Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hB2)
    have hlog_le : Real.log B ≤ Real.log B_min := Real.log_le_log hB_pos hB_le
    have hmain_le :
        |B ^ a * P.eval (Real.log B)| ≤
          B_min ^ a * (C_P * (1 + Real.log B_min) ^ D_P) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hB_pos a)]
      have hBa_le : B ^ a ≤ B_min ^ a := Real.rpow_le_rpow hB_pos.le hB_le ha_pos.le
      have hPeval_le : |P.eval (Real.log B)| ≤ C_P * (1 + Real.log B_min) ^ D_P := by
        have h1 := hP_abs_bd (Real.log B)
        rw [abs_of_pos hlogB_pos] at h1
        have hpow : (1 + Real.log B) ^ D_P ≤ (1 + Real.log B_min) ^ D_P :=
          pow_le_pow_left₀ (by linarith only [hlogB_pos]) (by linarith only [hlog_le]) D_P
        exact h1.trans (mul_le_mul_of_nonneg_left hpow hCP_pos.le)
      exact mul_le_mul hBa_le hPeval_le (abs_nonneg _) (Real.rpow_nonneg hBmin_pos.le a)
    have hlhs_le :
        |(vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)| ≤ M_prefix := by
      calc
        |(vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)|
            ≤ |(vectorMPointCount V lam M_mult S B : ℝ)| + |B ^ a * P.eval (Real.log B)| :=
              abs_sub _ _
        _ = (vectorMPointCount V lam M_mult S B : ℝ) + |B ^ a * P.eval (Real.log B)| := by
              rw [abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ M_prefix := by
              dsimp only [M_prefix]
              linarith only [hcnt_le, hmain_le]
    have hmlow_le : m_low ≤ B ^ (a - δ) := by
      by_cases hexp_nn : 0 ≤ a - δ
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hB2 hexp_nn)
      · push Not at hexp_nn
        have h1 : B_min ^ (a - δ) ≤ B ^ (a - δ) := by
          rw [show a - δ = -(-(a - δ)) by ring,
            Real.rpow_neg hBmin_pos.le, Real.rpow_neg hB_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hB_pos _)
            (Real.rpow_le_rpow hB_pos.le hB_le (by linarith only [hexp_nn]))
        exact (min_le_right _ _).trans h1
    calc
      |(vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)|
          ≤ M_prefix := hlhs_le
      _ = (M_prefix / m_low) * m_low := (div_mul_cancel₀ _ hmlow_pos.ne').symm
      _ ≤ (M_prefix / m_low) * B ^ (a - δ) :=
            mul_le_mul_of_nonneg_left hmlow_le (div_nonneg hMpref_pos.le hmlow_pos.le)
      _ ≤ C * B ^ (a - δ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hB_pos.le _)

end TruthMines.Results.VectorGroupMPoints
