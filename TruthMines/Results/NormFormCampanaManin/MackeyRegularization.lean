module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Results.NormFormCampanaManin.NormTorusHeight
public import TruthMines.Results.NormFormCampanaManin.OrbitExponent
public import TruthMines.Results.NormFormCampanaManin.SphericalGrossenchar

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
import TruthMines.Results.NormFormCampanaManin.ChamberAndEuler

/-!
# Mackey-Regularized Harmonic Analysis and Shifted-Contour Perron Asymptotics

This module establishes the shifted-contour Perron asymptotic and quadratic second-difference
unsmoothing for the weak Campana height zeta function

`Z(ω, m, S; s) = ∑_{P ∈ T(K)} φ_m(P) H(P)^{-s}` (`Re(s) > 1/m`)

on the anisotropic Galois norm torus `T = R_{E/K} 𝔾_m / 𝔾_{m, K}` across **arbitrary** Galois
extensions `E / K` of degree `d = [E : K] ≥ 2` and **arbitrary** weights `m ≥ 2` (including the
composite non-coprime regime `gcd(d, m) > 1` where intermediate stabilizer subgroups
`1 ≠ H_o < Gal(E/K)` occur).

Combining the pole-removed meromorphic continuation, positive critical value at `s = 1 / m`, and
pole-punctured `(1 + |Im(s)|)^{1/4}` vertical-strip bound (`‖m s - 1‖ ≥ η` on `(1 - η) / m ≤ Re(s) ≤ σ_1`) from `ChamberAndEuler.lean`
(`campana_zeta_meromorphic_regularization`) with a self-contained two-fold smoothed Perron
contour shift to `Re(s) = (1 - η) / m` and quadratic second-difference unsmoothing yields
`weakCampanaCount ω m S B = B^{1/m} P(log B) + O(B^{1/m - δ})` with
`P.natDegree = orbitExponent Gal(E/K) m - 1` and `0 < P.leadingCoeff`.
-/

open Filter Finset Function MeasureTheory intervalIntegral Set Topology
open scoped Classical Real Interval NumberField
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.NormFormCampanaManin

/-! ### Iterated `dslope` Taylor/Laurent decomposition and exponential remainder -/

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

/-! ### Vertical-line `L¹` bounds and shifted-rectangle Laurent residue theorem -/

private lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-r)) volume := by
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-r)) :=
    (continuous_const.add continuous_abs).rpow_const fun t =>
      Or.inl (by change (1 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t])
  have hIcc : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-r)) (Icc (-1 : ℝ) 1) volume :=
    hcont.integrableOn_Icc
  have hcompl : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-r)) (Icc (-1 : ℝ) 1)ᶜ volume :=
    (integral_compl_Icc_one_add_abs_rpow_le hr zero_lt_one).1
  rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
  exact hIcc.union hcompl

private lemma norm_pm_add_mul_I_cube_ge {R : ℝ} (hR : 1 ≤ R) (x : ℝ) (hx : |x| = R) (t : ℝ) :
    (R / 4) * (1 + |t|) ^ 2 ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := by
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
  linarith [show R * (((1 + |t|) / 2) ^ 2) = (R / 4) * (1 + |t|) ^ 2 by ring,
    show N * N ^ 2 = N ^ 3 by ring]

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
              ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) := by ring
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
  have hab : a ≤ b := (hac.trans hcb).le
  have hborder_sub : ∀ {T : ℝ}, 0 ≤ T → rectBorder a b T ⊆ uIcc a b ×ℂ uIcc (-T) T := by
    intro T hT z hz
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


/-! ### Section 2: Two-fold smoothed Perron kernel and Fubini interchange on `T(K)` -/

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

private lemma continuous_exp_div_cube_line {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    Continuous (fun t : ℝ =>
      Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3) := by
  have hL : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ((hL.mul continuous_const).cexp).div (hL.pow 3) fun t => pow_ne_zero 3 fun h0 => ?_
  have hre := congrArg Complex.re h0
  simp at hre
  exact hx hre

private lemma integrable_exp_div_cube_line {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3) volume := by
  have hax : 0 < |x| := abs_pos.mpr hx
  let m_x : ℝ := min |x| 1 / 2
  have hm_pos : 0 < m_x := half_pos (lt_min hax zero_lt_one)
  have hdom : Integrable (fun t : ℝ => (Real.exp (x * u) / m_x ^ 3) * (1 + |t|) ^ (-(3 : ℝ)))
      volume :=
    (integrable_one_add_abs_rpow (by norm_num : (1 : ℝ) < 3)).const_mul _
  refine hdom.mono' (continuous_exp_div_cube_line hx u).aestronglyMeasurable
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
  have hcube_ge : m_x ^ 3 * (1 + |t|) ^ 3 ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := by
    calc
      m_x ^ 3 * (1 + |t|) ^ 3 = (m_x * (1 + |t|)) ^ 3 := (mul_pow _ _ 3).symm
      _ ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 :=
        pow_le_pow_left₀ (mul_pos hm_pos h1t_pos).le hN_ge 3
  have hrpow : (1 + |t|) ^ (-(3 : ℝ)) = ((1 + |t|) ^ 3)⁻¹ := by
    rw [Real.rpow_neg h1t_pos.le]
    norm_cast
  rw [hrpow, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mul_pos (pow_pos hm_pos 3) (pow_pos h1t_pos 3)) hcube_ge

private lemma norm_integral_exp_div_cube_le {R u : ℝ} (hR : 1 ≤ R) {x : ℝ}
    (hx : |x| = R) (hxu : x * u ≤ 0) :
    ‖∫ t : ℝ, Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ ≤
      (4 / R) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hdom : Integrable (fun t : ℝ => (4 / R) * (1 + |t|) ^ (-(2 : ℝ))) volume :=
    (integrable_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)).const_mul (4 / R)
  have hpt : ∀ t : ℝ,
      ‖Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ ≤
        (4 / R) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t
    rw [norm_div, norm_pow, norm_exp_line_mul_real]
    have hexp1 : Real.exp (x * u) ≤ 1 := Real.exp_le_one_iff.mpr hxu
    have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hcube := norm_pm_add_mul_I_cube_ge hR x hx t
    have hrpow : (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h1t_pos.le]
      norm_cast
    rw [hrpow]
    have hden_pos : 0 < (R / 4) * (1 + |t|) ^ 2 := by positivity
    calc
      Real.exp (x * u) / ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3
        ≤ 1 / ((R / 4) * (1 + |t|) ^ 2) :=
          div_le_div₀ zero_le_one hexp1 hden_pos hcube
      _ = (4 / R) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hR_pos.ne', h1t_pos.ne']
  calc
    ‖∫ t : ℝ, Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3‖
      ≤ ∫ t : ℝ, (4 / R) * (1 + |t|) ^ (-(2 : ℝ)) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt)
    _ = (4 / R) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) :=
        MeasureTheory.integral_const_mul (4 / R) _

private lemma tendsto_horiz_exp_div_cube (a b u : ℝ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b,
        Complex.exp (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) ^ 3)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let M_hor : ℝ := Real.exp ((max |a| |b|) * |u|)
  have hupper : Tendsto (fun T : ℝ => (M_hor / T ^ 3) * |b - a|) atTop (𝓝 0) := by
    have hinv3 : Tendsto (fun T : ℝ => (T ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow (by norm_num : 3 ≠ 0)] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      (hinv3.const_mul M_hor).mul_const |b - a|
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
  exact div_le_div₀ (by positivity) hexp_le (pow_pos hT 3)
    (pow_le_pow_left₀ hT.le hT_le 3)

private lemma perron_two_fold_kernel {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    (∫ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) =
      (2 * Real.pi : ℂ) *
        ((if 1 ≤ y then (1 / 2 : ℝ) * (Real.log y) ^ 2 else 0 : ℝ) : ℂ) := by
  set u : ℝ := Real.log y
  let g (z : ℂ) : ℂ := Complex.exp (z * (u : ℂ)) / z ^ 3
  have hrew : (fun t : ℝ => ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
      (((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) =
      fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    dsimp only [g, u]
    rw [ofReal_cpow_eq_exp hy]
  rw [hrew]
  let C_int : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
  by_cases hy1 : y ≤ 1
  · have hu_le : u ≤ 0 := Real.log_nonpos hy.le hy1
    have hrhs0 : (if 1 ≤ y then (1 / 2 : ℝ) * (Real.log y) ^ 2 else 0 : ℝ) = 0 := by
      split_ifs with h1y
      · have hy_eq : y = 1 := le_antisymm hy1 h1y
        simp [hy_eq]
      · rfl
    rw [hrhs0, Complex.ofReal_zero, mul_zero]
    let U : Set ℂ := {z : ℂ | σ / 2 < z.re}
    have hg_diff : DifferentiableOn ℂ g U := by
      refine (((differentiable_id.mul_const (u : ℂ)).cexp).differentiableOn).div
        (differentiable_id.pow 3).differentiableOn fun z hz => pow_ne_zero 3 fun h0 => ?_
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
        (integrable_exp_div_cube_line hσ.ne' u)
        (integrable_exp_div_cube_line (zero_lt_one.trans_le h1R).ne' u)
        (by simpa [g] using tendsto_horiz_exp_div_cube σ R u 1 (by norm_num))
        (by simpa [g] using tendsto_horiz_exp_div_cube σ R u (-1) (by norm_num))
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
      exact norm_integral_exp_div_cube_le h1R (abs_of_pos hR_pos)
        (mul_nonpos_of_nonneg_of_nonpos hR_pos.le hu_le)
    have htend_const : Tendsto (fun R : ℝ => ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (σ + 1) 1)] with R hR
      exact hshift_eq hR
    exact tendsto_nhds_unique htend_const htend0
  · have hy_gt : 1 < y := not_le.mp hy1
    have hu_pos : 0 < u := Real.log_pos hy_gt
    rw [ite_eq_left hy_gt.le]
    obtain ⟨E_rem, hE_diff, hE_eq⟩ := exp_taylor_holomorphic 0 (u : ℂ) 3
    let d (k : ℕ) : ℂ := (u : ℂ) ^ k / (k.factorial : ℂ)
    have hd2 : d 2 = (((1 / 2 : ℝ) * (Real.log y) ^ 2 : ℝ) : ℂ) := by
      dsimp only [d, u]
      norm_num [Nat.factorial]
      ring
    have hg_laur : ∀ {z : ℂ}, z ∈ (Set.univ : Set ℂ) → z ≠ ((0 : ℝ) : ℂ) →
        g z = (∑ k ∈ range 3, d k * ((z - ((0 : ℝ) : ℂ)) ^ (3 - k))⁻¹) + E_rem z := by
      intro z _ hz0
      have hz : z ≠ 0 := by simpa using hz0
      have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
      have hexp := hE_eq z
      simp only [Complex.ofReal_zero, sub_zero] at hexp ⊢
      dsimp only [g, d]
      rw [hexp, add_div, mul_div_cancel_left₀ _ hz3, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ 3 := (mem_range.mp hk).le
      have hpow_split : z ^ 3 = z ^ k * z ^ (3 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
      have hz3k : z ^ (3 - k) ≠ 0 := pow_ne_zero (3 - k) hz
      rw [hpow_split, mul_div_assoc]
      congr 1
      field_simp [hzk, hz3k]
    have hshift_L : ∀ {R : ℝ}, 1 ≤ R →
        (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          (2 * Real.pi : ℂ) * (((1 / 2 : ℝ) * (Real.log y) ^ 2 : ℝ) : ℂ) := by
      intro R h1R
      have hR_neg : -R < (0 : ℝ) := by linarith
      have h := shifted_line_laurent_integral hR_neg hσ
        (U := Set.univ) (fun _ _ => Set.subset_univ _)
        (M := g) (R_hol := E_rem) (n := 3) (by norm_num) d
        hE_diff.differentiableOn hg_laur
        (integrable_exp_div_cube_line (by linarith : (-R : ℝ) ≠ 0) u)
        (integrable_exp_div_cube_line hσ.ne' u)
        (by simpa [g] using tendsto_horiz_exp_div_cube (-R) σ u 1 (by norm_num))
        (by simpa [g] using tendsto_horiz_exp_div_cube (-R) σ u (-1) (by norm_num))
      rwa [show (3 : ℕ) - 1 = 2 by rfl, hd2] at h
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
      have hprod : (-R) * u ≤ 0 := by nlinarith
      exact norm_integral_exp_div_cube_le h1R habs hprod
    have htend_diff : Tendsto
        (fun R : ℝ => (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 ((∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) - 0)) :=
      tendsto_const_nhds.sub htendL
    have htend_val : Tendsto
        (fun R : ℝ => (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 ((2 * Real.pi : ℂ) * (((1 / 2 : ℝ) * (Real.log y) ^ 2 : ℝ) : ℂ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h1R
      exact (hshift_L h1R).symm
    have heq := tendsto_nhds_unique htend_diff htend_val
    simpa only [sub_zero] using heq

private lemma countable_torusPoint {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] :
    Countable (TorusPoint K E) := by
  let bE := Module.Free.chooseBasis ℚ E
  have : Countable E := bE.equivFun.injective.countable
  have : Countable Eˣ := Units.val_injective.countable
  exact Quotient.countable

private def smoothedCampanaCount {K E ι : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [Fintype ι]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K)) (X : ℝ) : ℝ :=
  ∑ P ∈ (finite_toricHeight_le (K := K) (E := E) X).toFinset.filter
      (IsWeakCampanaTorusPoint ω m S),
    (1 / 2 : ℝ) * (Real.log X - Real.log (toricHeight P)) ^ 2

private lemma perron_smoothed_campana
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    {σ_1 : ℝ} (hσ1_ge1 : 1 ≤ σ_1)
    (hσ1_card : (3 * Fintype.card Gal(E/K) : ℝ) ≤ σ_1)
    {Z : ℂ → ℂ}
    (hZ : ∀ {s : ℂ}, σ_1 ≤ s.re →
      Z s = ∑' P : TorusPoint K E,
        if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0)
    {X : ℝ} (hX : 0 < X) :
    (∫ t : ℝ, Z ((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
        (((X : ℂ) ^ ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ 3))) =
      (2 * Real.pi : ℂ) * (smoothedCampanaCount ω m S X : ℂ) := by
  have : Countable (TorusPoint K E) := countable_torusPoint
  have hσ1_pos : 0 < σ_1 := zero_lt_one.trans_le hσ1_ge1
  let sL (t : ℝ) : ℂ := (σ_1 : ℂ) + (t : ℂ) * Complex.I
  let F (P : TorusPoint K E) (t : ℝ) : ℂ :=
    if IsWeakCampanaTorusPoint ω m S P then
      (((X / toricHeight P : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3)
    else 0
  have hint_eq : ∀ t : ℝ,
      Z (sL t) * (((X : ℂ) ^ (sL t)) / ((sL t) ^ 3)) =
        ∑' P : TorusPoint K E, F P t := by
    intro t
    have hre : σ_1 ≤ (sL t).re := by simp [sL]
    rw [hZ hre, ← tsum_mul_right]
    refine tsum_congr fun P => ?_
    dsimp only [F]
    split_ifs with hcamp
    · rw [mul_div_assoc', ofReal_cpow_neg_mul_ofReal_cpow (toricHeight_pos P) hX (sL t)]
    · exact zero_mul _
  have hcongr_int :
      (fun t : ℝ => Z ((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
        (((X : ℂ) ^ ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ 3))) =
        fun t : ℝ => ∑' P : TorusPoint K E, F P t :=
    funext hint_eq
  rw [hcongr_int]
  have hF_int : ∀ P : TorusPoint K E, Integrable (F P) volume := by
    intro P
    dsimp only [F]
    split_ifs with hcamp
    · have hy : 0 < X / toricHeight P := div_pos hX (toricHeight_pos P)
      have hfn : (fun t : ℝ => (((X / toricHeight P : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3)) =
          fun t : ℝ =>
            Complex.exp (((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
              (Real.log (X / toricHeight P) : ℂ)) /
              ((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ 3 := by
        funext t
        dsimp only [sL]
        rw [ofReal_cpow_eq_exp hy]
      rw [hfn]
      exact integrable_exp_div_cube_line hσ1_pos.ne' _
    · exact integrable_zero _ _ _
  have hF_sum : Summable (fun P : TorusPoint K E => ∫ t : ℝ, ‖F P t‖) := by
    let N_card : ℕ := 3 * Fintype.card Gal(E/K)
    let C_int : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
    have hdom_t : Integrable (fun t : ℝ => (4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) volume :=
      (integrable_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)).const_mul (4 / σ_1)
    have hbase : Summable (fun P : TorusPoint K E =>
        ((X ^ σ_1 * ((4 / σ_1) * C_int)) * (toricHeight P ^ N_card)⁻¹)) :=
      (summable_toricHeight_inv_pow (K := K) (E := E)).mul_left _
    refine .of_nonneg_of_le (fun P => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun P => ?_) hbase
    let c_P : ℝ := X ^ σ_1 * (toricHeight P ^ N_card)⁻¹
    have hcP_nn : 0 ≤ c_P :=
      mul_nonneg (Real.rpow_nonneg hX.le σ_1)
        (inv_nonneg.mpr (pow_nonneg (toricHeight_pos P).le N_card))
    have hpt : ∀ t : ℝ, ‖F P t‖ ≤ c_P * ((4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) := by
      intro t
      dsimp only [F]
      split_ifs with hcamp
      · have hy : 0 < X / toricHeight P := div_pos hX (toricHeight_pos P)
        rw [norm_div, norm_pow, norm_ofReal_cpow_line hy σ_1 t,
          Real.div_rpow hX.le (toricHeight_pos P).le σ_1]
        have hH1 : 1 ≤ toricHeight P := one_le_toricHeight P
        have hN_le : (N_card : ℝ) ≤ σ_1 := by
          dsimp only [N_card]; push_cast; exact hσ1_card
        have hH_pow_le : toricHeight P ^ N_card ≤ toricHeight P ^ σ_1 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hH1 hN_le
        have hfirst : X ^ σ_1 / toricHeight P ^ σ_1 ≤ c_P := by
          dsimp only [c_P]
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hX.le σ_1)
            (pow_pos (toricHeight_pos P) N_card) hH_pow_le
        have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
        have hcube := norm_pm_add_mul_I_cube_ge hσ1_ge1 σ_1 (abs_of_pos hσ1_pos) t
        have hrpow : (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
          rw [Real.rpow_neg h1t_pos.le]; norm_cast
        have hsecond : (‖sL t‖ ^ 3)⁻¹ ≤ (4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ)) := by
          rw [hrpow]
          have hden_pos : 0 < (σ_1 / 4) * (1 + |t|) ^ 2 := by positivity
          calc
            (‖sL t‖ ^ 3)⁻¹ = 1 / ‖(σ_1 : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := (one_div _).symm
            _ ≤ 1 / ((σ_1 / 4) * (1 + |t|) ^ 2) :=
              div_le_div₀ zero_le_one le_rfl hden_pos hcube
            _ = (4 / σ_1) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hσ1_pos.ne', h1t_pos.ne']
        rw [div_eq_mul_inv]
        exact mul_le_mul hfirst hsecond (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)) hcP_nn
      · rw [norm_zero]
        have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
        exact mul_nonneg hcP_nn
          (mul_nonneg (by positivity) (Real.rpow_nonneg h1t_pos.le _))
    calc
      (∫ t : ℝ, ‖F P t‖) ≤ ∫ t : ℝ, c_P * ((4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) :=
        MeasureTheory.integral_mono (hF_int P).norm (hdom_t.const_mul c_P) hpt
      _ = (X ^ σ_1 * ((4 / σ_1) * C_int)) * (toricHeight P ^ N_card)⁻¹ := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        dsimp only [c_P, C_int]
        ring
  rw [(MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm]
  let S_fin : Finset (TorusPoint K E) :=
    (finite_toricHeight_le (K := K) (E := E) X).toFinset.filter (IsWeakCampanaTorusPoint ω m S)
  have hout : ∀ P ∉ S_fin, (∫ t : ℝ, F P t) = 0 := by
    intro P hP
    by_cases hcamp : IsWeakCampanaTorusPoint ω m S P
    · have hnot_le : ¬ (toricHeight P ≤ X) := fun hle =>
        hP (mem_filter.mpr ⟨(finite_toricHeight_le (K := K) (E := E) X).mem_toFinset.mpr hle,
          hcamp⟩)
      have hnot1 : ¬ (1 ≤ X / toricHeight P) := by
        rwa [one_le_div (toricHeight_pos P)]
      have hfn : F P = fun t : ℝ => (((X / toricHeight P : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3) := by
        funext t; simp [F, hcamp]
      rw [hfn]
      have hker := perron_two_fold_kernel (div_pos hX (toricHeight_pos P)) hσ1_pos
      simpa only [sL, ite_eq_right hnot1, Complex.ofReal_zero, mul_zero] using hker
    · have hfn : F P = 0 := by funext t; simp [F, hcamp]
      simp [hfn]
  rw [tsum_eq_sum hout]
  unfold smoothedCampanaCount
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hmem_le, hcamp⟩ := mem_filter.mp hP
  have hle : toricHeight P ≤ X :=
    (finite_toricHeight_le (K := K) (E := E) X).mem_toFinset.mp hmem_le
  have h1 : 1 ≤ X / toricHeight P := (one_le_div (toricHeight_pos P)).mpr hle
  have hfn : F P = fun t : ℝ => (((X / toricHeight P : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3) := by
    funext t; simp [F, hcamp]
  rw [hfn]
  have hker := perron_two_fold_kernel (div_pos hX (toricHeight_pos P)) hσ1_pos
  simpa only [sL, ite_eq_left h1, Real.log_div hX.ne' (toricHeight_pos P).ne'] using hker

/-! ### Section 3A: Shifted-contour asymptotic for `smoothedCampanaCount` -/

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

private lemma shifted_contour_of_reg_zeta
    {b m : ℕ} (hb1 : 1 ≤ b) (hm : 2 ≤ m)
    {F_reg : ℂ → ℂ} {η σ_dom σ_1 C_Z : ℝ}
    (hη0 : 0 < η) (hη2 : η < 1 / 2)
    (hdom0 : 0 < σ_dom) (hdom_lt : σ_dom < (1 - η) / (m : ℝ))
    (hσ0_lt : (1 - η) / (m : ℝ) < 1 / (m : ℝ)) (hinvm_lt : 1 / (m : ℝ) < σ_1)
    (hσ1_ge1 : 1 ≤ σ_1)
    (hCZ : 0 < C_Z)
    (hF_diff : DifferentiableOn ℂ F_reg {s : ℂ | σ_dom < s.re})
    (hF_im : (F_reg ((1 / (m : ℝ) : ℝ) : ℂ)).im = 0)
    (hF_pos : 0 < (F_reg ((1 / (m : ℝ) : ℝ) : ℂ)).re)
    (hF_bd : ∀ {s : ℂ}, (1 - η) / (m : ℝ) ≤ s.re → s.re ≤ σ_1 → η ≤ ‖(m : ℂ) * s - 1‖ →
      ‖F_reg s / ((m : ℂ) * s - 1) ^ b‖ ≤ C_Z * (1 + |s.im|) ^ (1 / 4 : ℝ))
    {N_sm : ℝ → ℝ}
    (hperron_line : ∀ {X : ℝ}, 1 ≤ X →
      (∫ t : ℝ, (F_reg ((σ_1 : ℂ) + (t : ℂ) * Complex.I) /
          ((m : ℂ) * ((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b) *
          (((X : ℂ) ^ ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) /
            (((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ 3))) =
        (2 * Real.pi : ℂ) * (N_sm X : ℂ)) :
    ∃ (P_2 : Polynomial ℝ) (C_2 : ℝ),
      P_2.natDegree = b - 1 ∧
      0 < P_2.leadingCoeff ∧
      0 < C_2 ∧
      ∀ ⦃X : ℝ⦄, 1 ≤ X →
        |N_sm X - X ^ (1 / (m : ℝ)) * P_2.eval (Real.log X)| ≤
          C_2 * X ^ ((1 - η) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le two_pos hm)
  have hm_ne_r : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let σ_0 : ℝ := (1 - η) / (m : ℝ)
  have hσ0_pos : 0 < σ_0 := hdom0.trans hdom_lt
  let s_0 : ℂ := ((1 / (m : ℝ) : ℝ) : ℂ)
  let σ_cut : ℝ := max σ_dom (σ_0 / 2)
  have hcut_lt : σ_cut < σ_0 := max_lt hdom_lt (half_lt_self hσ0_pos)
  let U_0 : Set ℂ := {z : ℂ | σ_cut < z.re}
  have hU0_open : IsOpen U_0 := isOpen_lt continuous_const Complex.continuous_re
  have hs0_mem : s_0 ∈ U_0 := by
    change σ_cut < s_0.re
    simp only [s_0, Complex.ofReal_re]
    exact hcut_lt.trans hσ0_lt
  have hU0_sub_dom : U_0 ⊆ {z : ℂ | σ_dom < z.re} := fun z hz =>
    lt_of_le_of_lt (le_max_left σ_dom (σ_0 / 2)) hz
  have hU0_ne0 : ∀ {z : ℂ}, z ∈ U_0 → z ≠ 0 := by
    intro z hz h0
    have hpos : 0 < z.re :=
      (half_pos hσ0_pos).trans (lt_of_le_of_lt (le_max_right σ_dom (σ_0 / 2)) hz)
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let G_base (z : ℂ) : ℂ := (((m : ℂ) ^ b)⁻¹ * F_reg z) / z ^ 3
  have hG_diff : DifferentiableOn ℂ G_base U_0 :=
    ((hF_diff.mono hU0_sub_dom).const_mul _).div
      (differentiable_id.pow 3).differentiableOn fun z hz => pow_ne_zero 3 (hU0_ne0 hz)
  let c_coeff (r : ℕ) : ℂ := iterDslope G_base s_0 r s_0
  have hc0_pos : 0 < (c_coeff 0).re := by
    change 0 < (G_base s_0).re
    have hF_real : F_reg s_0 = ((F_reg s_0).re : ℂ) := by
      have h := (Complex.re_add_im (F_reg s_0)).symm
      rw [hF_im, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h
    have hm_cast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
    have hG_real : G_base s_0 =
        (((((m : ℝ) ^ b)⁻¹ * (F_reg s_0).re) / (1 / (m : ℝ)) ^ 3 : ℝ) : ℂ) := by
      dsimp only [G_base, s_0]
      rw [hF_real, hm_cast]
      push_cast
      rfl
    rw [hG_real, Complex.ofReal_re]
    positivity
  let P_2 : Polynomial ℝ :=
    ∑ j ∈ range b, Polynomial.monomial j ((c_coeff (b - 1 - j)).re / (j.factorial : ℝ))
  have hP2_coeff : ∀ i : ℕ,
      P_2.coeff i =
        if i < b then (c_coeff (b - 1 - i)).re / (i.factorial : ℝ) else 0 := by
    intro i
    dsimp only [P_2]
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
  have hP2_top_pos : 0 < P_2.coeff (b - 1) := by
    rw [hP2_coeff (b - 1), ite_eq_left (by omega : b - 1 < b), Nat.sub_self]
    exact div_pos hc0_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hP2_deg_le : P_2.natDegree ≤ b - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [hP2_coeff i, ite_eq_right (by omega)]
  have hP2_deg : P_2.natDegree = b - 1 :=
    le_antisymm hP2_deg_le (Polynomial.le_natDegree_of_ne_zero hP2_top_pos.ne')
  have hP2_lead : 0 < P_2.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hP2_deg]
    exact hP2_top_pos
  have hP2_eval : ∀ L : ℝ,
      P_2.eval L =
        ∑ j ∈ range b, ((c_coeff (b - 1 - j)).re / (j.factorial : ℝ)) * L ^ j := by
    intro L
    simp [P_2, Polynomial.eval_finsetSum]
  let m_0 : ℝ := min σ_0 1 / 2
  have hm0_pos : 0 < m_0 := half_pos (lt_min hσ0_pos zero_lt_one)
  let I_11_4 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(11 / 4 : ℝ))
  have hI_nonneg : 0 ≤ I_11_4 :=
    MeasureTheory.integral_nonneg fun t =>
      Real.rpow_nonneg (by linarith [abs_nonneg t]) _
  let C_2 : ℝ := (2 * Real.pi)⁻¹ * (C_Z * m_0⁻¹ ^ 3 * I_11_4) + 1
  have hC2_pos : 0 < C_2 := by
    have : 0 ≤ (2 * Real.pi)⁻¹ * (C_Z * m_0⁻¹ ^ 3 * I_11_4) := by
      have hpi : 0 < 2 * Real.pi := by positivity
      positivity
    dsimp only [C_2]; linarith
  refine ⟨P_2, C_2, hP2_deg, hP2_lead, hC2_pos, fun X hX1 => ?_⟩
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  set L : ℝ := Real.log X
  let A_X : ℂ := ((X ^ (1 / (m : ℝ)) : ℝ) : ℂ)
  let M_X (z : ℂ) : ℂ :=
    (F_reg z / ((m : ℂ) * z - 1) ^ b) * (((X : ℂ) ^ z) / z ^ 3)
  have hstrip_bd : ∀ {z : ℂ}, σ_0 ≤ z.re → z.re ≤ σ_1 → η ≤ ‖(m : ℂ) * z - 1‖ →
      ‖M_X z‖ ≤ (C_Z * m_0⁻¹ ^ 3 * X ^ z.re) * (1 + |z.im|) ^ (-(11 / 4 : ℝ)) := by
    intro z hz0 hz1 hzη
    have hzF := hF_bd hz0 hz1 hzη
    have hX_norm : ‖(X : ℂ) ^ z‖ = X ^ z.re := by
      rw [ofReal_cpow_eq_exp hX_pos z, Complex.norm_exp, Real.rpow_def_of_pos hX_pos]
      congr 1
      simp [mul_comm]
    have h1t_pos : 0 < 1 + |z.im| := by linarith [abs_nonneg z.im]
    have hz_ge : m_0 * (1 + |z.im|) ≤ ‖z‖ := by
      have h1 : σ_0 ≤ ‖z‖ := by
        have habs : σ_0 ≤ |z.re| := by rw [abs_of_pos (hσ0_pos.trans_le hz0)]; exact hz0
        exact habs.trans (Complex.abs_re_le_norm z)
      have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hm1 : min σ_0 1 ≤ σ_0 := min_le_left _ _
      have hm2 : min σ_0 1 ≤ 1 := min_le_right _ _
      have hmt : (min σ_0 1) * |z.im| ≤ |z.im| :=
        mul_le_of_le_one_left (abs_nonneg z.im) hm2
      dsimp only [m_0]; linarith
    have hcube_ge : (m_0 * (1 + |z.im|)) ^ 3 ≤ ‖z ^ 3‖ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (mul_pos hm0_pos h1t_pos).le hz_ge 3
    have hinv_cube : (‖z ^ 3‖)⁻¹ ≤ m_0⁻¹ ^ 3 * (1 + |z.im|) ^ (-(3 : ℝ)) := by
      have hrpow : (1 + |z.im|) ^ (-(3 : ℝ)) = ((1 + |z.im|) ^ 3)⁻¹ := by
        rw [Real.rpow_neg h1t_pos.le]; norm_cast
      rw [hrpow, ← inv_pow, ← mul_pow, ← mul_inv, inv_pow]
      exact inv_anti₀ (pow_pos (mul_pos hm0_pos h1t_pos) 3) hcube_ge
    dsimp only [M_X]
    rw [norm_mul, norm_div ((X : ℂ) ^ z) (z ^ 3), hX_norm, div_eq_mul_inv]
    calc
      ‖F_reg z / ((m : ℂ) * z - 1) ^ b‖ * (X ^ z.re * (‖z ^ 3‖)⁻¹)
        ≤ (C_Z * (1 + |z.im|) ^ (1 / 4 : ℝ)) *
            (X ^ z.re * (m_0⁻¹ ^ 3 * (1 + |z.im|) ^ (-(3 : ℝ)))) := by
          refine mul_le_mul hzF
            (mul_le_mul_of_nonneg_left hinv_cube (Real.rpow_nonneg hX_pos.le _))
            (by positivity) (by positivity)
      _ = (C_Z * m_0⁻¹ ^ 3 * X ^ z.re) *
            ((1 + |z.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (-(3 : ℝ))) := by ring
      _ = (C_Z * m_0⁻¹ ^ 3 * X ^ z.re) * (1 + |z.im|) ^ (-(11 / 4 : ℝ)) := by
          rw [← Real.rpow_add h1t_pos]
          norm_num
  -- Laurent decomposition of `M_X` on `U_0 \ {s_0}`:
  let G_rem : ℂ → ℂ := iterDslope G_base s_0 b
  have hGrem_diff : DifferentiableOn ℂ G_rem U_0 :=
    differentiableOn_iterDslope hU0_open hs0_mem hG_diff b
  obtain ⟨E_rem, hErem_diff, hErem_eq⟩ := exp_taylor_holomorphic s_0 (L : ℂ) b
  let e_coeff (j : ℕ) : ℂ := (L : ℂ) ^ j / (j.factorial : ℂ)
  let d_X (k : ℕ) : ℂ :=
    A_X * ∑ j ∈ range (k + 1), c_coeff (k - j) * e_coeff j
  let P_G (z : ℂ) : ℂ := ∑ r ∈ range b, c_coeff r * (z - s_0) ^ r
  let P_E (z : ℂ) : ℂ := ∑ j ∈ range b, e_coeff j * (z - s_0) ^ j
  let Q_high (z : ℂ) : ℂ :=
    ∑ r ∈ range b, ∑ j ∈ range b,
      if b ≤ r + j then (c_coeff r * e_coeff j) * (z - s_0) ^ (r + j - b) else 0
  let R_hol (z : ℂ) : ℂ :=
    A_X * (Q_high z + P_G z * E_rem z + G_rem z * P_E z +
      (z - s_0) ^ b * (G_rem z * E_rem z))
  have hPG_diff : DifferentiableOn ℂ P_G U_0 :=
    DifferentiableOn.fun_sum fun r _ =>
      ((differentiableOn_id.sub_const s_0).pow r).const_mul _
  have hPE_diff : DifferentiableOn ℂ P_E U_0 :=
    DifferentiableOn.fun_sum fun j _ =>
      ((differentiableOn_id.sub_const s_0).pow j).const_mul _
  have hQ_diff : DifferentiableOn ℂ Q_high U_0 := by
    refine DifferentiableOn.fun_sum fun r _ => DifferentiableOn.fun_sum fun j _ => ?_
    by_cases hge : b ≤ r + j
    · simp only [ite_eq_left hge]
      exact ((differentiableOn_id.sub_const s_0).pow (r + j - b)).const_mul _
    · simp only [ite_eq_right hge]
      exact differentiableOn_const 0
  have hR_diff : DifferentiableOn ℂ R_hol U_0 := by
    refine (((hQ_diff.add (hPG_diff.mul hErem_diff.differentiableOn)).add
      (hGrem_diff.mul hPE_diff)).add
      (((differentiable_id.sub_const s_0).pow b).differentiableOn.mul
        (hGrem_diff.mul hErem_diff.differentiableOn))).const_mul A_X
  have hM_laur : ∀ {z : ℂ}, z ∈ U_0 → z ≠ s_0 →
      M_X z = (∑ k ∈ range b, d_X k * ((z - s_0) ^ (b - k))⁻¹) + R_hol z := by
    intro z hzU hzs0
    have hz_ne0 : z ≠ 0 := hU0_ne0 hzU
    have hz3_ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz_ne0
    have hsub_ne : z - s_0 ≠ 0 := sub_ne_zero.mpr hzs0
    have hsub_b_ne : (z - s_0) ^ b ≠ 0 := pow_ne_zero b hsub_ne
    have hmb_ne : (m : ℂ) ^ b ≠ 0 := pow_ne_zero b hm_ne_c
    have hms_eq : (m : ℂ) * z - 1 = (m : ℂ) * (z - s_0) := by
      have hms0 : (m : ℂ) * s_0 = 1 := by
        dsimp only [s_0]
        have hmc : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
        rw [hmc, ← Complex.ofReal_mul, mul_one_div_cancel hm_ne_r, Complex.ofReal_one]
      linear_combination hms0
    have hXz_eq : (X : ℂ) ^ z = A_X * Complex.exp ((z - s_0) * (L : ℂ)) := by
      rw [ofReal_cpow_eq_exp hX_pos z]
      have hAX : A_X = Complex.exp (s_0 * (L : ℂ)) := by
        dsimp only [A_X, s_0, L]
        rw [Real.rpow_def_of_pos hX_pos, Complex.ofReal_exp]
        push_cast
        ring_nf
      rw [hAX, ← Complex.exp_add]
      congr 1
      ring
    have hM_fact : M_X z =
        A_X * ((G_base z * Complex.exp ((z - s_0) * (L : ℂ))) / (z - s_0) ^ b) := by
      dsimp only [M_X, G_base]
      rw [hms_eq, mul_pow, hXz_eq]
      field_simp [hmb_ne, hsub_b_ne, hz3_ne]
    have hG_tay : G_base z = P_G z + (z - s_0) ^ b * G_rem z :=
      iterDslope_taylor G_base s_0 b z
    have hE_tay : Complex.exp ((z - s_0) * (L : ℂ)) = P_E z + (z - s_0) ^ b * E_rem z :=
      hErem_eq z
    have hPG_PE : P_G z * P_E z =
        (∑ k ∈ range b, (∑ j ∈ range (k + 1), c_coeff (k - j) * e_coeff j) * (z - s_0) ^ k) +
          (z - s_0) ^ b * Q_high z :=
      sum_range_mul_sum_range_split b c_coeff e_coeff (z - s_0)
    have hnum_eq :
        G_base z * Complex.exp ((z - s_0) * (L : ℂ)) =
          (∑ k ∈ range b, (∑ j ∈ range (k + 1), c_coeff (k - j) * e_coeff j) * (z - s_0) ^ k) +
            (z - s_0) ^ b * (Q_high z + P_G z * E_rem z + G_rem z * P_E z +
              (z - s_0) ^ b * (G_rem z * E_rem z)) := by
      rw [hG_tay, hE_tay]
      linear_combination hPG_PE
    rw [hM_fact, hnum_eq, add_div, mul_div_cancel_left₀ _ hsub_b_ne, mul_add,
      Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ b := (mem_range.mp hk).le
    have hpow_split : (z - s_0) ^ b = (z - s_0) ^ k * (z - s_0) ^ (b - k) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hzk : (z - s_0) ^ k ≠ 0 := pow_ne_zero k hsub_ne
    have hzbk : (z - s_0) ^ (b - k) ≠ 0 := pow_ne_zero (b - k) hsub_ne
    dsimp only [d_X]
    rw [hpow_split]
    field_simp [hzk, hzbk]
  -- Check contour hypotheses on `[σ_0, σ_1]`:
  have hsub_rect : ∀ T : ℝ, 0 ≤ T → uIcc σ_0 σ_1 ×ℂ uIcc (-T) T ⊆ U_0 := by
    intro T _ z hz
    have hre : z.re ∈ Icc σ_0 σ_1 := by
      have := hz.1
      rwa [uIcc_of_le (hσ0_lt.trans hinvm_lt).le] at this
    change σ_cut < z.re
    exact hcut_lt.trans_le hre.1
  have hcont_line : ∀ {x : ℝ}, σ_0 ≤ x → x ≠ 1 / (m : ℝ) →
      Continuous (fun t : ℝ => M_X ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    intro x hx0 hx_ne
    have hL_cont : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hF_line : Continuous (fun t : ℝ => F_reg ((x : ℂ) + (t : ℂ) * Complex.I)) := by
      refine hF_diff.continuousOn.comp_continuous hL_cont fun t => ?_
      change σ_dom < ((x : ℂ) + (t : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact hdom_lt.trans_le hx0
    have hden1 : Continuous (fun t : ℝ => ((m : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b) :=
      (((hL_cont.const_mul (m : ℂ)).sub continuous_const).pow b)
    have hden1_ne : ∀ t : ℝ, ((m : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I) - 1) ^ b ≠ 0 := by
      intro t
      refine pow_ne_zero b fun h0 => hx_ne ?_
      have hre := congrArg Complex.re h0
      have hmc : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
      rw [hmc] at hre
      simp at hre
      exact eq_one_div_of_mul_eq_one_right (by linarith)
    have hXp_cont : Continuous (fun t : ℝ => (X : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)) := by
      have hfn : (fun t : ℝ => (X : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (L : ℂ)) := by
        funext t; exact ofReal_cpow_eq_exp hX_pos _
      rw [hfn]
      exact (hL_cont.mul continuous_const).cexp
    have hden2_ne : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3 ≠ 0 := by
      intro t
      refine pow_ne_zero 3 fun h0 => ?_
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    exact (hF_line.div hden1 hden1_ne).mul (hXp_cont.div (hL_cont.pow 3) hden2_ne)
  have hη_σ0 : ∀ t : ℝ, η ≤ ‖(m : ℂ) * ((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
    intro t
    have hre : (((m : ℂ) * ((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1).re) = -η := by
      have hmc : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
      rw [hmc]
      simp only [σ_0, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.one_re, mul_div_cancel₀ _ hm_ne_r]
      ring
    calc
      η = |-η| := by rw [abs_neg, abs_of_pos hη0]
      _ = |(((m : ℂ) * ((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1).re)| := by rw [hre]
      _ ≤ ‖(m : ℂ) * ((σ_0 : ℂ) + (t : ℂ) * Complex.I) - 1‖ := Complex.abs_re_le_norm _
  have hη_σ1 : ∀ t : ℝ, η ≤ ‖(m : ℂ) * ((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
    intro t
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hre_ge : η ≤ (((m : ℂ) * ((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1).re) := by
      have hmc : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
      rw [hmc]
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.one_re]
      nlinarith
    calc
      η ≤ (((m : ℂ) * ((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1).re) := hre_ge
      _ ≤ |(((m : ℂ) * ((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1).re)| := le_abs_self _
      _ ≤ ‖(m : ℂ) * ((σ_1 : ℂ) + (t : ℂ) * Complex.I) - 1‖ := Complex.abs_re_le_norm _
  have hdom_11_4 : Integrable (fun t : ℝ => (1 + |t|) ^ (-(11 / 4 : ℝ))) volume :=
    integrable_one_add_abs_rpow (by norm_num : (1 : ℝ) < 11 / 4)
  have hint_0 : Integrable (fun t : ℝ => M_X ((σ_0 : ℂ) + (t : ℂ) * Complex.I)) volume := by
    refine (hdom_11_4.const_mul (C_Z * m_0⁻¹ ^ 3 * X ^ σ_0)).mono'
      (hcont_line le_rfl hσ0_lt.ne).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hbd := hstrip_bd (z := (σ_0 : ℂ) + (t : ℂ) * Complex.I)
      (by simp) (by simp; exact (hσ0_lt.trans hinvm_lt).le) (hη_σ0 t)
    simpa using hbd
  have hint_1 : Integrable (fun t : ℝ => M_X ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) volume := by
    refine (hdom_11_4.const_mul (C_Z * m_0⁻¹ ^ 3 * X ^ σ_1)).mono'
      (hcont_line (hσ0_lt.trans hinvm_lt).le hinvm_lt.ne').aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have hbd := hstrip_bd (z := (σ_1 : ℂ) + (t : ℂ) * Complex.I)
      (by simp; exact (hσ0_lt.trans hinvm_lt).le) (by simp) (hη_σ1 t)
    simpa using hbd
  have hhoriz_M : ∀ (sgn : ℝ), |sgn| = 1 →
      Tendsto (fun T : ℝ => ∫ x : ℝ in σ_0..σ_1,
        M_X ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let K_hor : ℝ := C_Z * m_0⁻¹ ^ 3 * X ^ σ_1
    have hupper : Tendsto (fun T : ℝ => (K_hor * T ^ (-(11 / 4 : ℝ))) * |σ_1 - σ_0|)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 4)).const_mul K_hor).mul_const
          |σ_1 - σ_0|
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T h1T
    rw [norm_norm]
    have hT_pos : 0 < T := zero_lt_one.trans_le h1T
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx_mem : x ∈ Icc σ_0 σ_1 := by
      have := Set.uIoc_subset_uIcc hx
      rwa [uIcc_of_le (hσ0_lt.trans hinvm_lt).le] at this
    let z : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
    have hz_im : |z.im| = T := by simp [z, abs_mul, hsgn, abs_of_pos hT_pos]
    have hzη : η ≤ ‖(m : ℂ) * z - 1‖ := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have him_eq : |(((m : ℂ) * z - 1).im)| = (m : ℝ) * T := by
        have hmc : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
        rw [hmc]
        simp [z, abs_mul, hsgn, abs_of_pos hm_pos, abs_of_pos hT_pos]
      have hge : η ≤ (m : ℝ) * T := by nlinarith
      calc
        η ≤ (m : ℝ) * T := hge
        _ = |(((m : ℂ) * z - 1).im)| := him_eq.symm
        _ ≤ ‖(m : ℂ) * z - 1‖ := Complex.abs_im_le_norm _
    have hbd := hstrip_bd (z := z) (by simp [z, hx_mem.1]) (by simp [z, hx_mem.2]) hzη
    have hz_re : z.re = x := by simp [z]
    rw [hz_re, hz_im] at hbd
    have hXx : X ^ x ≤ X ^ σ_1 := Real.rpow_le_rpow_of_exponent_le hX1 hx_mem.2
    have hT_pow : (1 + T) ^ (-(11 / 4 : ℝ)) ≤ T ^ (-(11 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (by norm_num)
    calc
      ‖M_X z‖ ≤ (C_Z * m_0⁻¹ ^ 3 * X ^ x) * (1 + T) ^ (-(11 / 4 : ℝ)) := hbd
      _ ≤ K_hor * T ^ (-(11 / 4 : ℝ)) := by
        dsimp only [K_hor]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hXx (by positivity))
          hT_pow (Real.rpow_nonneg (by linarith) _) (by positivity)
  have hshift := shifted_line_laurent_integral hσ0_lt hinvm_lt hsub_rect
    (M := M_X) (R_hol := R_hol) hb1 d_X hR_diff hM_laur hint_0 hint_1
    (by simpa using hhoriz_M 1 (by norm_num))
    (by simpa using hhoriz_M (-1) (by norm_num))
  have hperron := hperron_line hX1
  change (∫ t : ℝ, M_X ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) =
    (2 * Real.pi : ℂ) * (N_sm X : ℂ) at hperron
  rw [hperron] at hshift
  -- Divide by `2π` and take real parts:
  let I_0 : ℂ := ∫ t : ℝ, M_X ((σ_0 : ℂ) + (t : ℂ) * Complex.I)
  have hI0_norm : ‖I_0‖ ≤ (C_Z * m_0⁻¹ ^ 3 * I_11_4) * X ^ σ_0 := by
    have h1 : ‖I_0‖ ≤ ∫ t : ℝ, (C_Z * m_0⁻¹ ^ 3 * X ^ σ_0) * (1 + |t|) ^ (-(11 / 4 : ℝ)) := by
      refine MeasureTheory.norm_integral_le_of_norm_le
        (hdom_11_4.const_mul (C_Z * m_0⁻¹ ^ 3 * X ^ σ_0)) (Eventually.of_forall fun t => ?_)
      simpa using hstrip_bd (z := (σ_0 : ℂ) + (t : ℂ) * Complex.I)
        (by simp) (by simp; exact (hσ0_lt.trans hinvm_lt).le) (hη_σ0 t)
    calc
      ‖I_0‖ ≤ ∫ t : ℝ, (C_Z * m_0⁻¹ ^ 3 * X ^ σ_0) * (1 + |t|) ^ (-(11 / 4 : ℝ)) := h1
      _ = (C_Z * m_0⁻¹ ^ 3 * X ^ σ_0) * I_11_4 := MeasureTheory.integral_const_mul _ _
      _ = (C_Z * m_0⁻¹ ^ 3 * I_11_4) * X ^ σ_0 := by ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  have hdiff_c :
      (N_sm X : ℂ) - d_X (b - 1) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_0 := by
    apply mul_left_cancel₀ h2pi_ne
    have h1 : (2 * Real.pi : ℂ) * ((N_sm X : ℂ) - d_X (b - 1)) = I_0 := by
      dsimp only [I_0]
      linear_combination hshift
    have h2 : (2 * Real.pi : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_0) = I_0 := by
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
      rw [hcast, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
    exact h1.trans h2.symm
  have hd_re : (d_X (b - 1)).re = X ^ (1 / (m : ℝ)) * P_2.eval L := by
    dsimp only [d_X, A_X, e_coeff]
    rw [Nat.sub_add_cancel hb1, hP2_eval L, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have he_real : ((L : ℂ) ^ j / (j.factorial : ℂ)) =
        (((L ^ j / (j.factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [he_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hre_eq :
      N_sm X - X ^ (1 / (m : ℝ)) * P_2.eval L =
        (((N_sm X : ℂ) - d_X (b - 1)).re) := by
    rw [Complex.sub_re, Complex.ofReal_re, hd_re]
  rw [hre_eq]
  calc
    |(((N_sm X : ℂ) - d_X (b - 1)).re)|
      ≤ ‖(N_sm X : ℂ) - d_X (b - 1)‖ := Complex.abs_re_le_norm _
    _ = ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_0‖ := by rw [hdiff_c]
    _ = (2 * Real.pi)⁻¹ * ‖I_0‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
    _ ≤ (2 * Real.pi)⁻¹ * ((C_Z * m_0⁻¹ ^ 3 * I_11_4) * X ^ σ_0) :=
      mul_le_mul_of_nonneg_left hI0_norm (inv_nonneg.mpr h2pi_pos.le)
    _ ≤ C_2 * X ^ σ_0 := by
      have hX0 : 0 ≤ X ^ σ_0 := Real.rpow_nonneg hX_pos.le σ_0
      dsimp only [C_2]
      nlinarith

private lemma smoothed_campana_shifted_contour
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] [DecidableEq Gal(E/K)]
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : badBasisPlaces ω ⊆ S) :
    ∃ (P_2 : Polynomial ℝ) (η C_2 : ℝ),
      P_2.natDegree = orbitExponent Gal(E/K) m - 1 ∧
      0 < P_2.leadingCoeff ∧
      0 < η ∧ η < 1 / 2 ∧
      0 < C_2 ∧
      ∀ ⦃X : ℝ⦄, 1 ≤ X →
        |smoothedCampanaCount ω m S X -
            X ^ (1 / (m : ℝ)) * P_2.eval (Real.log X)| ≤
          C_2 * X ^ ((1 - η) / (m : ℝ)) := by
  have hdG : 2 ≤ Fintype.card Gal(E/K) := by
    have hcard : Fintype.card Gal(E/K) = Module.finrank K E :=
      Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K E)
    omega
  have hb1 : 1 ≤ orbitExponent Gal(E/K) m := orbitExponent_pos hdG m
  let σ_1 : ℝ := 3 * (Fintype.card Gal(E/K) : ℝ) + 1
  have hσ1_ge1 : 1 ≤ σ_1 := by
    dsimp only [σ_1]
    have : (0 : ℝ) ≤ (Fintype.card Gal(E/K) : ℝ) := Nat.cast_nonneg _
    linarith
  have hσ1_card : (3 * Fintype.card Gal(E/K) : ℝ) ≤ σ_1 := by
    dsimp only [σ_1]; linarith
  obtain ⟨F_reg, η, σ_dom, C_Z, hη0, hη2, hdom0, hdom_lt, hσ0_lt, hinvm_lt, hCZ,
    hF_diff, hF_im, hF_pos, hF_dir, hF_bd⟩ :=
    campana_zeta_meromorphic_regularization hd ω hm S hS_bad hS_fin
  have hZ_dir : ∀ {s : ℂ}, σ_1 ≤ s.re →
      F_reg s / ((m : ℂ) * s - 1) ^ orbitExponent Gal(E/K) m =
        ∑' P : TorusPoint K E,
          if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0 := by
    intro s hs
    obtain ⟨_, hFeq⟩ := hF_dir hs
    have hms_ne : ((m : ℂ) * s - 1) ^ orbitExponent Gal(E/K) m ≠ 0 := by
      refine pow_ne_zero _ fun h0 => ?_
      have hre := congrArg Complex.re h0
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmc : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
      rw [hmc] at hre
      simp at hre
      nlinarith
    rw [hFeq, mul_div_cancel_left₀ _ hms_ne]
  obtain ⟨P_2, C_2, hdeg, hlead, hC2, hbd_sm⟩ :=
    shifted_contour_of_reg_zeta hb1 hm hη0 hη2 hdom0 hdom_lt hσ0_lt hinvm_lt hσ1_ge1
      hCZ hF_diff hF_im hF_pos hF_bd
      (N_sm := smoothedCampanaCount ω m S)
      (fun {_} hX1 => perron_smoothed_campana ω m S hσ1_ge1 hσ1_card hZ_dir
        (zero_lt_one.trans_le hX1))
  exact ⟨P_2, η, C_2, hdeg, hlead, hη0, hη2, hC2, hbd_sm⟩

/-! ### Section 3B: Quadratic second-difference unsmoothing and Tauberian conclusion -/

private lemma weakCampanaCount_eq_card_torus
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K)) (B : ℝ) :
    weakCampanaCount ω m S B =
      ((finite_toricHeight_le (K := K) (E := E) B).toFinset.filter
        (IsWeakCampanaTorusPoint ω m S)).card := by
  unfold weakCampanaCount
  refine Finset.card_bij (fun Q _ => projEquivTorus ω Q) ?_ ?_ ?_
  · intro Q hQ
    obtain ⟨hQB, hQcamp⟩ := mem_filter.mp hQ
    have hB : projToricHeight ω Q ≤ B :=
      (finite_projToricHeight_le ω B).mem_toFinset.mp hQB
    exact mem_filter.mpr
      ⟨(finite_toricHeight_le (K := K) (E := E) B).mem_toFinset.mpr hB, hQcamp⟩
  · intro Q₁ _ Q₂ _ hEq
    exact (projEquivTorus ω).injective hEq
  · intro P hP
    obtain ⟨hPB, hPcamp⟩ := mem_filter.mp hP
    have hB : toricHeight P ≤ B :=
      (finite_toricHeight_le (K := K) (E := E) B).mem_toFinset.mp hPB
    let Q : ProjPoint K ι := (projEquivTorus ω).symm P
    have hQP : projEquivTorus ω Q = P := (projEquivTorus ω).apply_symm_apply P
    refine ⟨Q, mem_filter.mpr ⟨(finite_projToricHeight_le ω B).mem_toFinset.mpr ?_, ?_⟩, hQP⟩
    · change toricHeight (projEquivTorus ω Q) ≤ B
      rwa [hQP]
    · change IsWeakCampanaTorusPoint ω m S (projEquivTorus ω Q)
      rwa [hQP]

private def psiKernel (u : ℝ) : ℝ :=
  if 0 ≤ u then (1 / 2 : ℝ) * u ^ 2 else 0

private lemma psi_second_diff_lower {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    (psiKernel u - 2 * psiKernel (u - τ) + psiKernel (u - 2 * τ)) / τ ^ 2 ≤
      if 0 ≤ u then (1 : ℝ) else 0 := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  by_cases h0 : 0 ≤ u
  · rw [ite_eq_left h0, div_le_one hτ2]
    by_cases h1 : τ ≤ u
    · by_cases h2 : 2 * τ ≤ u
      · unfold psiKernel
        rw [ite_eq_left h0, ite_eq_left (by linarith), ite_eq_left (by linarith)]
        nlinarith
      · unfold psiKernel
        rw [ite_eq_left h0, ite_eq_left (by linarith), ite_eq_right (by linarith)]
        nlinarith [sq_nonneg (2 * τ - u)]
    · unfold psiKernel
      rw [ite_eq_left h0, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      nlinarith
  · rw [ite_eq_right h0]
    unfold psiKernel
    rw [ite_eq_right h0, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    norm_num

private lemma psi_second_diff_upper {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    (if 0 ≤ u then (1 : ℝ) else 0) ≤
      (psiKernel (u + 2 * τ) - 2 * psiKernel (u + τ) + psiKernel u) / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  by_cases h0 : 0 ≤ u
  · rw [ite_eq_left h0, one_le_div hτ2]
    unfold psiKernel
    rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left h0]
    nlinarith
  · rw [ite_eq_right h0]
    refine div_nonneg ?_ hτ2.le
    by_cases h1 : 0 ≤ u + τ
    · unfold psiKernel
      rw [ite_eq_left (by linarith), ite_eq_left h1, ite_eq_right h0]
      nlinarith [sq_nonneg u]
    · by_cases h2 : 0 ≤ u + 2 * τ
      · unfold psiKernel
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h0]
        nlinarith [sq_nonneg (u + 2 * τ)]
      · unfold psiKernel
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h0]
        norm_num

private lemma smoothed_count_second_diff_sandwich
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    {B τ : ℝ} (hB : 0 < B) (hτ : 0 < τ) :
    (smoothedCampanaCount ω m S B -
        2 * smoothedCampanaCount ω m S (B * Real.exp (-τ)) +
        smoothedCampanaCount ω m S (B * Real.exp (-2 * τ))) / τ ^ 2 ≤
      (weakCampanaCount ω m S B : ℝ) ∧
    (weakCampanaCount ω m S B : ℝ) ≤
      (smoothedCampanaCount ω m S (B * Real.exp (2 * τ)) -
        2 * smoothedCampanaCount ω m S (B * Real.exp τ) +
        smoothedCampanaCount ω m S B) / τ ^ 2 := by
  let S_M : Finset (TorusPoint K E) :=
    (finite_toricHeight_le (K := K) (E := E) (B * Real.exp (2 * τ))).toFinset.filter
      (IsWeakCampanaTorusPoint ω m S)
  have hsm_eq : ∀ {c : ℝ}, c ≤ 2 * τ →
      smoothedCampanaCount ω m S (B * Real.exp c) =
        ∑ P ∈ S_M, psiKernel (Real.log B + c - Real.log (toricHeight P)) := by
    intro c hc
    let X : ℝ := B * Real.exp c
    have hX_pos : 0 < X := mul_pos hB (Real.exp_pos c)
    have hlogX : Real.log X = Real.log B + c := by
      dsimp only [X]
      rw [Real.log_mul hB.ne' (Real.exp_pos c).ne', Real.log_exp]
    let S_X : Finset (TorusPoint K E) :=
      (finite_toricHeight_le (K := K) (E := E) X).toFinset.filter
        (IsWeakCampanaTorusPoint ω m S)
    have hsub : S_X ⊆ S_M := by
      intro P hP
      obtain ⟨hPX, hcamp⟩ := mem_filter.mp hP
      have hleX : toricHeight P ≤ X :=
        (finite_toricHeight_le (K := K) (E := E) X).mem_toFinset.mp hPX
      have hX_le : X ≤ B * Real.exp (2 * τ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) hB.le
      exact mem_filter.mpr
        ⟨(finite_toricHeight_le (K := K) (E := E) (B * Real.exp (2 * τ))).mem_toFinset.mpr
          (hleX.trans hX_le), hcamp⟩
    unfold smoothedCampanaCount
    change (∑ P ∈ S_X, (1 / 2 : ℝ) * (Real.log X - Real.log (toricHeight P)) ^ 2) = _
    have hcongr_in :
        (∑ P ∈ S_X, (1 / 2 : ℝ) * (Real.log X - Real.log (toricHeight P)) ^ 2) =
          ∑ P ∈ S_X, psiKernel (Real.log B + c - Real.log (toricHeight P)) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hleX : toricHeight P ≤ X :=
        (finite_toricHeight_le (K := K) (E := E) X).mem_toFinset.mp (mem_filter.mp hP).1
      have hlog_le : Real.log (toricHeight P) ≤ Real.log B + c := by
        rw [← hlogX]
        exact Real.log_le_log (toricHeight_pos P) hleX
      unfold psiKernel
      rw [ite_eq_left (sub_nonneg.mpr hlog_le), hlogX]
    rw [hcongr_in]
    refine Finset.sum_subset hsub fun P hPM hPX => ?_
    have hcamp : IsWeakCampanaTorusPoint ω m S P := (mem_filter.mp hPM).2
    have hnot_le : ¬ (toricHeight P ≤ X) := fun hle =>
      hPX (mem_filter.mpr ⟨(finite_toricHeight_le (K := K) (E := E) X).mem_toFinset.mpr hle,
        hcamp⟩)
    have hlog_gt : Real.log B + c < Real.log (toricHeight P) := by
      rw [← hlogX]
      exact Real.log_lt_log hX_pos (not_le.mp hnot_le)
    unfold psiKernel
    exact ite_eq_right (by linarith)
  have hsm_0 : smoothedCampanaCount ω m S B =
      ∑ P ∈ S_M, psiKernel (Real.log B - Real.log (toricHeight P)) := by
    have h := hsm_eq (c := 0) (by linarith : (0 : ℝ) ≤ 2 * τ)
    simpa only [Real.exp_zero, mul_one, add_zero] using h
  have hcnt_eq : (weakCampanaCount ω m S B : ℝ) =
      ∑ P ∈ S_M, (if 0 ≤ Real.log B - Real.log (toricHeight P) then (1 : ℝ) else 0) := by
    rw [weakCampanaCount_eq_card_torus]
    let S_B : Finset (TorusPoint K E) :=
      (finite_toricHeight_le (K := K) (E := E) B).toFinset.filter
        (IsWeakCampanaTorusPoint ω m S)
    have hsub : S_B ⊆ S_M := by
      intro P hP
      obtain ⟨hPB, hcamp⟩ := mem_filter.mp hP
      have hleB : toricHeight P ≤ B :=
        (finite_toricHeight_le (K := K) (E := E) B).mem_toFinset.mp hPB
      have hB_le : B ≤ B * Real.exp (2 * τ) :=
        le_mul_of_one_le_right hB.le (Real.one_le_exp (by linarith))
      exact mem_filter.mpr
        ⟨(finite_toricHeight_le (K := K) (E := E) (B * Real.exp (2 * τ))).mem_toFinset.mpr
          (hleB.trans hB_le), hcamp⟩
    change (S_B.card : ℝ) = _
    have hcard_sum : (S_B.card : ℝ) =
        ∑ P ∈ S_B, (if 0 ≤ Real.log B - Real.log (toricHeight P) then (1 : ℝ) else 0) := by
      have h1 : (S_B.card : ℝ) = ∑ _ ∈ S_B, (1 : ℝ) := by simp
      rw [h1]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hleB : toricHeight P ≤ B :=
        (finite_toricHeight_le (K := K) (E := E) B).mem_toFinset.mp (mem_filter.mp hP).1
      have hlog_le : Real.log (toricHeight P) ≤ Real.log B :=
        Real.log_le_log (toricHeight_pos P) hleB
      exact (ite_eq_left (sub_nonneg.mpr hlog_le)).symm
    rw [hcard_sum]
    refine Finset.sum_subset hsub fun P hPM hPB => ?_
    have hcamp : IsWeakCampanaTorusPoint ω m S P := (mem_filter.mp hPM).2
    have hnot_le : ¬ (toricHeight P ≤ B) := fun hle =>
      hPB (mem_filter.mpr ⟨(finite_toricHeight_le (K := K) (E := E) B).mem_toFinset.mpr hle,
        hcamp⟩)
    have hlog_gt : Real.log B < Real.log (toricHeight P) :=
      Real.log_lt_log hB (not_le.mp hnot_le)
    exact ite_eq_right (by linarith)
  rw [hcnt_eq, hsm_0,
    hsm_eq (c := -τ) (by linarith),
    hsm_eq (c := -2 * τ) (by linarith),
    hsm_eq (c := τ) (by linarith),
    hsm_eq (c := 2 * τ) le_rfl]
  constructor
  · have hlhs :
        ((∑ P ∈ S_M, psiKernel (Real.log B - Real.log (toricHeight P))) -
          2 * (∑ P ∈ S_M, psiKernel (Real.log B + -τ - Real.log (toricHeight P))) +
          (∑ P ∈ S_M, psiKernel (Real.log B + -2 * τ - Real.log (toricHeight P)))) / τ ^ 2 =
        ∑ P ∈ S_M,
          (psiKernel (Real.log B - Real.log (toricHeight P)) -
            2 * psiKernel (Real.log B - Real.log (toricHeight P) - τ) +
            psiKernel (Real.log B - Real.log (toricHeight P) - 2 * τ)) / τ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun P _ => ?_
      have h1 : Real.log B + -τ - Real.log (toricHeight P) =
          Real.log B - Real.log (toricHeight P) - τ := by ring
      have h2 : Real.log B + -2 * τ - Real.log (toricHeight P) =
          Real.log B - Real.log (toricHeight P) - 2 * τ := by ring
      rw [h1, h2]
    rw [hlhs]
    exact Finset.sum_le_sum fun P _ =>
      psi_second_diff_lower hτ (Real.log B - Real.log (toricHeight P))
  · have hrhs :
        ((∑ P ∈ S_M, psiKernel (Real.log B + 2 * τ - Real.log (toricHeight P))) -
          2 * (∑ P ∈ S_M, psiKernel (Real.log B + τ - Real.log (toricHeight P))) +
          (∑ P ∈ S_M, psiKernel (Real.log B - Real.log (toricHeight P)))) / τ ^ 2 =
        ∑ P ∈ S_M,
          (psiKernel (Real.log B - Real.log (toricHeight P) + 2 * τ) -
            2 * psiKernel (Real.log B - Real.log (toricHeight P) + τ) +
            psiKernel (Real.log B - Real.log (toricHeight P))) / τ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun P _ => ?_
      have h1 : Real.log B + 2 * τ - Real.log (toricHeight P) =
          Real.log B - Real.log (toricHeight P) + 2 * τ := by ring
      have h2 : Real.log B + τ - Real.log (toricHeight P) =
          Real.log B - Real.log (toricHeight P) + τ := by ring
      rw [h1, h2]
    rw [hrhs]
    exact Finset.sum_le_sum fun P _ =>
      psi_second_diff_upper hτ (Real.log B - Real.log (toricHeight P))

private def polyDiffOp (a : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C a * Q + Polynomial.derivative Q

private lemma polyDiffOp_natDegree_and_leadingCoeff {a : ℝ} (ha : 0 < a)
    {Q : Polynomial ℝ} (hQ : 0 < Q.leadingCoeff) :
    (polyDiffOp a Q).natDegree = Q.natDegree ∧ 0 < (polyDiffOp a Q).leadingCoeff := by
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
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg]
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

private lemma second_diff_expMulPoly_approx (a : ℝ) (Q : Polynomial ℝ)
    {w_0 w τ M_3 : ℝ} (hτ : 0 < τ) (hM3_nn : 0 ≤ M_3)
    (hdist : ∀ u ∈ Icc (0 : ℝ) τ, ∀ v ∈ Icc (0 : ℝ) τ, |v + (u + w_0) - w| ≤ 2 * τ)
    (hM3 : ∀ u ∈ Icc (0 : ℝ) τ, ∀ v ∈ Icc (0 : ℝ) τ,
      ∀ ξ ∈ uIcc w (v + (u + w_0)),
        |expMulPoly a (polyDiffOp a (polyDiffOp a (polyDiffOp a Q))) ξ| ≤ M_3) :
    |(expMulPoly a Q (w_0 + 2 * τ) - 2 * expMulPoly a Q (w_0 + τ) + expMulPoly a Q w_0) / τ ^ 2 -
        expMulPoly a (polyDiffOp a (polyDiffOp a Q)) w| ≤
      2 * M_3 * τ := by
  let Q_1 := polyDiffOp a Q
  let Q_2 := polyDiffOp a Q_1
  let Q_3 := polyDiffOp a Q_2
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  let g (u : ℝ) : ℝ :=
    (expMulPoly a Q_1 (u + (w_0 + τ)) - expMulPoly a Q_1 (u + w_0)) -
      τ * expMulPoly a Q_2 w
  have hi1 : (∫ u : ℝ in (0 : ℝ)..τ, expMulPoly a Q_1 (u + (w_0 + τ))) =
      expMulPoly a Q (w_0 + 2 * τ) - expMulPoly a Q (w_0 + τ) := by
    rw [intervalIntegral.integral_comp_add_right, ← ftc_expMulPoly]
    have h0 : (0 : ℝ) + (w_0 + τ) = w_0 + τ := by ring
    have h1 : τ + (w_0 + τ) = w_0 + 2 * τ := by ring
    rw [h0, h1]
  have hi2 : (∫ u : ℝ in (0 : ℝ)..τ, expMulPoly a Q_1 (u + w_0)) =
      expMulPoly a Q (w_0 + τ) - expMulPoly a Q w_0 := by
    rw [intervalIntegral.integral_comp_add_right, ← ftc_expMulPoly]
    have h0 : (0 : ℝ) + w_0 = w_0 := by ring
    have h1 : τ + w_0 = w_0 + τ := by ring
    rw [h0, h1]
  have hi3 : (∫ _ : ℝ in (0 : ℝ)..τ, τ * expMulPoly a Q_2 w) =
      τ ^ 2 * expMulPoly a Q_2 w := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hc1 : Continuous (fun u : ℝ => expMulPoly a Q_1 (u + (w_0 + τ))) :=
    (continuous_expMulPoly a Q_1).comp (continuous_id.add continuous_const)
  have hc2 : Continuous (fun u : ℝ => expMulPoly a Q_1 (u + w_0)) :=
    (continuous_expMulPoly a Q_1).comp (continuous_id.add continuous_const)
  have hc12 : Continuous (fun u : ℝ =>
      expMulPoly a Q_1 (u + (w_0 + τ)) - expMulPoly a Q_1 (u + w_0)) :=
    hc1.sub hc2
  have hnum_eq :
      (expMulPoly a Q (w_0 + 2 * τ) - 2 * expMulPoly a Q (w_0 + τ) + expMulPoly a Q w_0) -
          τ ^ 2 * expMulPoly a Q_2 w =
        ∫ u : ℝ in (0 : ℝ)..τ, g u := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hc12.intervalIntegrable 0 τ)
      (continuous_const.intervalIntegrable 0 τ),
      intervalIntegral.integral_sub (hc1.intervalIntegrable 0 τ)
        (hc2.intervalIntegrable 0 τ),
      hi1, hi2, hi3]
    ring
  have hg_bd : ∀ u ∈ Ι (0 : ℝ) τ, |g u| ≤ 2 * M_3 * τ ^ 2 := by
    intro u hu_ioc
    have hu : u ∈ Icc (0 : ℝ) τ := by
      have := Set.uIoc_subset_uIcc hu_ioc
      rwa [uIcc_of_le hτ.le] at this
    have hgu_eq : g u =
        ∫ v : ℝ in (0 : ℝ)..τ, (expMulPoly a Q_2 (v + (u + w_0)) - expMulPoly a Q_2 w) := by
      have hv1 : Continuous (fun v : ℝ => expMulPoly a Q_2 (v + (u + w_0))) :=
        (continuous_expMulPoly a Q_2).comp (continuous_id.add continuous_const)
      rw [intervalIntegral.integral_sub (hv1.intervalIntegrable 0 τ)
        (continuous_const.intervalIntegrable 0 τ),
        intervalIntegral.integral_comp_add_right, ← ftc_expMulPoly,
        intervalIntegral.integral_const, smul_eq_mul]
      have h0 : (0 : ℝ) + (u + w_0) = u + w_0 := by ring
      have h1 : τ + (u + w_0) = u + (w_0 + τ) := by ring
      rw [h0, h1]
      dsimp only [g]
      ring
    rw [hgu_eq, ← Real.norm_eq_abs]
    have hv_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := τ) (C := M_3 * (2 * τ))
      (f := fun v : ℝ => expMulPoly a Q_2 (v + (u + w_0)) - expMulPoly a Q_2 w)
      fun v hv_ioc => by
        have hv : v ∈ Icc (0 : ℝ) τ := by
          have := Set.uIoc_subset_uIcc hv_ioc
          rwa [uIcc_of_le hτ.le] at this
        rw [ftc_expMulPoly a Q_2 w (v + (u + w_0))]
        have hξ_bd := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := w) (b := v + (u + w_0)) (C := M_3) (f := expMulPoly a Q_3)
          fun ξ hξ_ioc => by
            rw [Real.norm_eq_abs]
            exact hM3 u hu v hv ξ (Set.uIoc_subset_uIcc hξ_ioc)
        exact hξ_bd.trans (mul_le_mul_of_nonneg_left (hdist u hu v hv) hM3_nn)
    have hτ_abs : |τ - 0| = τ := by rw [sub_zero, abs_of_pos hτ]
    rw [hτ_abs] at hv_bd
    exact hv_bd.trans_eq (by ring)
  have hint_bd : |∫ u : ℝ in (0 : ℝ)..τ, g u| ≤ (2 * M_3 * τ) * τ ^ 2 := by
    rw [← Real.norm_eq_abs]
    have hu_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := τ) (C := 2 * M_3 * τ ^ 2) (f := g)
      fun u hu => by rw [Real.norm_eq_abs]; exact hg_bd u hu
    have hτ_abs : |τ - 0| = τ := by rw [sub_zero, abs_of_pos hτ]
    rw [hτ_abs] at hu_bd
    exact hu_bd.trans_eq (by ring)
  have hdiv_eq :
      (expMulPoly a Q (w_0 + 2 * τ) - 2 * expMulPoly a Q (w_0 + τ) + expMulPoly a Q w_0) / τ ^ 2 -
          expMulPoly a Q_2 w =
        (∫ u : ℝ in (0 : ℝ)..τ, g u) / τ ^ 2 := by
    rw [← hnum_eq, sub_div, mul_div_cancel_left₀ _ hτ2.ne']
  change |(expMulPoly a Q (w_0 + 2 * τ) - 2 * expMulPoly a Q (w_0 + τ) +
      expMulPoly a Q w_0) / τ ^ 2 - expMulPoly a Q_2 w| ≤ 2 * M_3 * τ
  rw [hdiv_eq, abs_div, abs_of_pos hτ2, div_le_iff₀ hτ2]
  exact hint_bd

private lemma log_add_one_pow_le_rpow {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ ⦃B : ℝ⦄, 1 ≤ B →
      (Real.log B + 1) ^ D ≤ C_L * B ^ ε := by
  let γ : ℝ := ε / ((D : ℝ) + 1)
  have hγ : 0 < γ := div_pos hε (by positivity)
  let C_L : ℝ := (1 / γ + 1) ^ D
  have hCL : 0 < C_L := pow_pos (by positivity) D
  refine ⟨C_L, hCL, fun B hB1 => ?_⟩
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have h1 : Real.log B + 1 ≤ (1 / γ + 1) * (γ * Real.log B + 1) := by
    have hγ_inv : (1 / γ) * γ = 1 := one_div_mul_cancel hγ.ne'
    have hprod : (1 / γ + 1) * (γ * Real.log B + 1) =
        Real.log B + 1 + (1 / γ + γ * Real.log B) := by
      linear_combination (Real.log B) * hγ_inv
    have hpos_extra : 0 ≤ 1 / γ + γ * Real.log B := by positivity
    linarith
  have h2 : γ * Real.log B + 1 ≤ B ^ γ := by
    calc
      γ * Real.log B + 1 ≤ Real.exp (γ * Real.log B) := Real.add_one_le_exp _
      _ = B ^ γ := by rw [Real.rpow_def_of_pos hB_pos, mul_comm]
  have hbase : Real.log B + 1 ≤ (1 / γ + 1) * B ^ γ :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hpow : (Real.log B + 1) ^ D ≤ C_L * (B ^ γ) ^ D := by
    calc
      (Real.log B + 1) ^ D ≤ ((1 / γ + 1) * B ^ γ) ^ D :=
        pow_le_pow_left₀ (by positivity) hbase D
      _ = C_L * (B ^ γ) ^ D := mul_pow _ _ D
  have hexp_le : γ * (D : ℝ) ≤ ε := by
    dsimp only [γ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) + 1)]
    nlinarith
  have hrpow_D : (B ^ γ) ^ D ≤ B ^ ε := by
    rw [← Real.rpow_natCast (B ^ γ) D, ← Real.rpow_mul hB_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hB1 hexp_le
  exact hpow.trans (mul_le_mul_of_nonneg_left hrpow_D hCL.le)

/-- **Mackey-Regularized Shifted-Contour Tauberian Theorem for Weak Campana Points on General
Galois Norm-Form Varieties**:
extracts the exact degree-`(orbitExponent Gal(E/K) m - 1)` log-polynomial main term with strictly
positive leading coefficient and unconditional power-saving error `O(B^{1/m - δ})` from the
meromorphic regularization of `ChamberAndEuler.lean`. -/
theorem mackey_campana_tauberian_power_saving
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] [DecidableEq Gal(E/K)]
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E)
    {m : ℕ} (hm : 2 ≤ m)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : badBasisPlaces ω ⊆ S) :
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = orbitExponent Gal(E/K) m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(weakCampanaCount ω m S B : ℝ) -
            B ^ (1 / (m : ℝ)) * P.eval (Real.log B)| ≤
          C * B ^ (1 / (m : ℝ) - δ) := by
  obtain ⟨P_2, η, C_2, hP2_deg, hP2_lead, hη0, hη2, hC2_pos, hsm_bd⟩ :=
    smoothed_campana_shifted_contour hd ω hm hS_fin hS_bad
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le two_pos hm)
  let a : ℝ := 1 / (m : ℝ)
  have ha_pos : 0 < a := one_div_pos.mpr hm_pos
  let σ_0 : ℝ := (1 - η) / (m : ℝ)
  have hσ0_pos : 0 < σ_0 := div_pos (by linarith) hm_pos
  let Q_1 : Polynomial ℝ := polyDiffOp a P_2
  obtain ⟨hQ1_deg, hQ1_lead⟩ := polyDiffOp_natDegree_and_leadingCoeff ha_pos hP2_lead
  let P : Polynomial ℝ := polyDiffOp a Q_1
  obtain ⟨hP_deg1, hP_lead⟩ := polyDiffOp_natDegree_and_leadingCoeff ha_pos hQ1_lead
  have hP_deg : P.natDegree = orbitExponent Gal(E/K) m - 1 :=
    hP_deg1.trans (hQ1_deg.trans hP2_deg)
  let P_3 : Polynomial ℝ := polyDiffOp a P
  let δ : ℝ := η / (6 * (m : ℝ))
  have hδ_pos : 0 < δ := div_pos hη0 (by positivity)
  obtain ⟨C_L, hCL_pos, hCL_bd⟩ := log_add_one_pow_le_rpow hδ_pos P_3.natDegree
  let C_P3 : ℝ := (∑ i ∈ range (P_3.natDegree + 1), |P_3.coeff i|) + 1
  have hCP3_pos : 0 < C_P3 := by
    have : 0 ≤ ∑ i ∈ range (P_3.natDegree + 1), |P_3.coeff i| :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp only [C_P3]; linarith
  have hP3_eval_bd : ∀ {ξ R_ξ : ℝ}, 1 ≤ R_ξ → |ξ| ≤ R_ξ →
      |P_3.eval ξ| ≤ C_P3 * R_ξ ^ P_3.natDegree := by
    intro ξ R_ξ hR1 hξR
    rw [Polynomial.eval_eq_sum_range]
    calc
      |∑ i ∈ range (P_3.natDegree + 1), P_3.coeff i * ξ ^ i|
        ≤ ∑ i ∈ range (P_3.natDegree + 1), |P_3.coeff i * ξ ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (P_3.natDegree + 1), |P_3.coeff i| * R_ξ ^ P_3.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          have hi_le : i ≤ P_3.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have hp : |ξ| ^ i ≤ R_ξ ^ P_3.natDegree :=
            (pow_le_pow_left₀ (abs_nonneg ξ) hξR i).trans (pow_le_pow_right₀ hR1 hi_le)
          exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ = (∑ i ∈ range (P_3.natDegree + 1), |P_3.coeff i|) * R_ξ ^ P_3.natDegree :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_P3 * R_ξ ^ P_3.natDegree := by
          have hRp : 0 ≤ R_ξ ^ P_3.natDegree := pow_nonneg (zero_le_one.trans hR1) _
          dsimp only [C_P3]; nlinarith
  let C : ℝ := 256 * C_2 * Real.exp σ_0 + (1 / 4 : ℝ) * Real.exp a * C_P3 * C_L
  have hC_pos : 0 < C := by positivity
  refine ⟨P, δ, C, hP_deg, hP_lead, hδ_pos, hC_pos, fun B hB2 => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  set w : ℝ := Real.log B
  have hw_nn : 0 ≤ w := Real.log_nonneg hB1
  let τ : ℝ := (1 / 8 : ℝ) * B ^ (-(2 * δ))
  have hτ_pos : 0 < τ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hB_pos _)
  have hτ_le : τ ≤ 1 / 8 := by
    have hr1 : B ^ (-(2 * δ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hB1 (by linarith)
    dsimp only [τ]; linarith
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
  -- Shifted point error helper for `c ∈ [-2τ, 2τ]`:
  have herr_shift : ∀ {c : ℝ}, -2 * τ ≤ c → c ≤ 2 * τ →
      |smoothedCampanaCount ω m S (B * Real.exp c) - expMulPoly a P_2 (w + c)| ≤
        C_2 * Real.exp σ_0 * B ^ σ_0 := by
    intro c hc_lo hc_hi
    let X : ℝ := B * Real.exp c
    have hc_ge : (-1 / 4 : ℝ) ≤ c := by linarith
    have hc_le1 : c ≤ 1 := by linarith
    have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp c := by
      have h := Real.add_one_le_exp c
      linarith
    have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith
    have hX_pos : 0 < X := zero_lt_one.trans_le hX1
    have hlogX : Real.log X = w + c := by
      dsimp only [X, w]
      rw [Real.log_mul hB_pos.ne' (Real.exp_pos c).ne', Real.log_exp]
    have hXa : X ^ a = Real.exp (a * (w + c)) := by
      rw [Real.rpow_def_of_pos hX_pos, hlogX, mul_comm]
    have hmain_eq : X ^ (1 / (m : ℝ)) * P_2.eval (Real.log X) = expMulPoly a P_2 (w + c) := by
      change X ^ a * P_2.eval (Real.log X) = Real.exp (a * (w + c)) * P_2.eval (w + c)
      rw [hXa, hlogX]
    have hbd := hsm_bd hX1
    rw [hmain_eq] at hbd
    have hXσ0 : X ^ σ_0 ≤ Real.exp σ_0 * B ^ σ_0 := by
      dsimp only [X]
      rw [Real.mul_rpow hB_pos.le (Real.exp_pos c).le]
      have hexp_σ0 : (Real.exp c) ^ σ_0 ≤ Real.exp σ_0 := by
        rw [← Real.exp_mul]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc
        B ^ σ_0 * (Real.exp c) ^ σ_0 ≤ B ^ σ_0 * Real.exp σ_0 :=
          mul_le_mul_of_nonneg_left hexp_σ0 (Real.rpow_nonneg hB_pos.le σ_0)
        _ = Real.exp σ_0 * B ^ σ_0 := mul_comm _ _
    exact hbd.trans (by
      calc
        C_2 * X ^ σ_0 ≤ C_2 * (Real.exp σ_0 * B ^ σ_0) :=
          mul_le_mul_of_nonneg_left hXσ0 hC2_pos.le
        _ = C_2 * Real.exp σ_0 * B ^ σ_0 := by ring)
  -- Ratio `(4 * C_2 * Real.exp σ_0 * B ^ σ_0) / τ ^ 2 ≤ 256 * C_2 * Real.exp σ_0 * B ^ (a - δ)`:
  have hshift_div_bd :
      (4 * (C_2 * Real.exp σ_0 * B ^ σ_0)) / τ ^ 2 ≤
        (256 * C_2 * Real.exp σ_0) * B ^ (a - δ) := by
    have hτ2_eq : τ ^ 2 = (1 / 64 : ℝ) * B ^ (-(4 * δ)) := by
      dsimp only [τ]
      rw [mul_pow, ← Real.rpow_natCast (B ^ (-(2 * δ))) 2, ← Real.rpow_mul hB_pos.le]
      ring_nf
    have hquot_B : B ^ σ_0 / B ^ (-(4 * δ)) = B ^ (a - 2 * δ) := by
      rw [← Real.rpow_sub hB_pos]
      congr 1
      dsimp only [σ_0, a, δ]
      field_simp [hm_pos.ne']
      ring
    have hexp_mon : B ^ (a - 2 * δ) ≤ B ^ (a - δ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
    have hB4_pos : 0 < B ^ (-(4 * δ)) := Real.rpow_pos_of_pos hB_pos _
    calc
      (4 * (C_2 * Real.exp σ_0 * B ^ σ_0)) / τ ^ 2
        = (256 * C_2 * Real.exp σ_0) * (B ^ σ_0 / B ^ (-(4 * δ))) := by
          rw [hτ2_eq]
          field_simp [hB4_pos.ne']
          ring
      _ = (256 * C_2 * Real.exp σ_0) * B ^ (a - 2 * δ) := by rw [hquot_B]
      _ ≤ (256 * C_2 * Real.exp σ_0) * B ^ (a - δ) :=
        mul_le_mul_of_nonneg_left hexp_mon (by positivity)
  -- Uniform third-derivative bound `M_3` on `[w - 1, w + 1]`:
  let M_3 : ℝ := Real.exp a * B ^ a * C_P3 * (w + 1) ^ P_3.natDegree
  have hM3_nn : 0 ≤ M_3 := by positivity
  have hM3_on : ∀ {ξ : ℝ}, w - 1 ≤ ξ → ξ ≤ w + 1 →
      |expMulPoly a P_3 ξ| ≤ M_3 := by
    intro ξ hlo hhi
    unfold expMulPoly
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_ξ : Real.exp (a * ξ) ≤ Real.exp a * B ^ a := by
      have haξ : a * ξ ≤ a + a * w := by nlinarith
      calc
        Real.exp (a * ξ) ≤ Real.exp (a + a * w) := Real.exp_le_exp.mpr haξ
        _ = Real.exp a * Real.exp (a * w) := Real.exp_add a (a * w)
        _ = Real.exp a * B ^ a := by
          rw [Real.rpow_def_of_pos hB_pos, mul_comm (Real.log B) a]
    have hξ_abs : |ξ| ≤ w + 1 := abs_le.mpr ⟨by linarith, hhi⟩
    have hpoly_ξ : |P_3.eval ξ| ≤ C_P3 * (w + 1) ^ P_3.natDegree :=
      hP3_eval_bd (by linarith : 1 ≤ w + 1) hξ_abs
    calc
      Real.exp (a * ξ) * |P_3.eval ξ|
        ≤ (Real.exp a * B ^ a) * (C_P3 * (w + 1) ^ P_3.natDegree) :=
          mul_le_mul hexp_ξ hpoly_ξ (abs_nonneg _) (by positivity)
      _ = M_3 := by dsimp only [M_3]; ring
  have h2M3τ_bd :
      2 * M_3 * τ ≤ ((1 / 4 : ℝ) * Real.exp a * C_P3 * C_L) * B ^ (a - δ) := by
    have hlog_pow : (w + 1) ^ P_3.natDegree ≤ C_L * B ^ δ := hCL_bd hB1
    have hprod_B : B ^ a * B ^ δ * B ^ (-(2 * δ)) = B ^ (a - δ) := by
      rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      congr 1
      ring
    calc
      2 * M_3 * τ
        = ((1 / 4 : ℝ) * Real.exp a * C_P3) * (w + 1) ^ P_3.natDegree *
            (B ^ a * B ^ (-(2 * δ))) := by
          dsimp only [M_3, τ]; ring
      _ ≤ ((1 / 4 : ℝ) * Real.exp a * C_P3) * (C_L * B ^ δ) *
            (B ^ a * B ^ (-(2 * δ))) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_pow (by positivity)) (by positivity)
      _ = ((1 / 4 : ℝ) * Real.exp a * C_P3 * C_L) *
            (B ^ a * B ^ δ * B ^ (-(2 * δ))) := by ring
      _ = ((1 / 4 : ℝ) * Real.exp a * C_P3 * C_L) * B ^ (a - δ) := by rw [hprod_B]
  -- Upper and lower Taylor approximations for `Φ P_2`:
  have htay_hi :
      |(expMulPoly a P_2 (w + 2 * τ) - 2 * expMulPoly a P_2 (w + τ) + expMulPoly a P_2 w) /
          τ ^ 2 - expMulPoly a P w| ≤
        2 * M_3 * τ := by
    refine second_diff_expMulPoly_approx a P_2 hτ_pos hM3_nn
      (fun u hu v hv => ?_) (fun u hu v hv ξ hξ => ?_)
    · rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    · rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact hM3_on (by linarith [hu.1, hu.2, hv.1, hv.2])
          (by linarith [hu.1, hu.2, hv.1, hv.2])
  have htay_lo :
      |(expMulPoly a P_2 w - 2 * expMulPoly a P_2 (w - τ) + expMulPoly a P_2 (w - 2 * τ)) /
          τ ^ 2 - expMulPoly a P w| ≤
        2 * M_3 * τ := by
    have h := second_diff_expMulPoly_approx a P_2 (w_0 := w - 2 * τ) (w := w)
      hτ_pos hM3_nn (fun u hu v hv => ?_) (fun u hu v hv ξ hξ => ?_)
    · have h1 : w - 2 * τ + 2 * τ = w := by ring
      have h2 : w - 2 * τ + τ = w - τ := by ring
      rwa [h1, h2] at h
    · rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    · rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact hM3_on (by linarith [hu.1, hu.2, hv.1, hv.2])
          (by linarith [hu.1, hu.2, hv.1, hv.2])
  -- Combine sandwich bounds with shifted-point errors:
  obtain ⟨hsand_lo, hsand_hi⟩ := smoothed_count_second_diff_sandwich ω m S hB_pos hτ_pos
  let E_bd : ℝ := C_2 * Real.exp σ_0 * B ^ σ_0
  have he_0 : |smoothedCampanaCount ω m S B - expMulPoly a P_2 w| ≤ E_bd := by
    have h := herr_shift (c := 0) (by linarith) (by linarith)
    simpa only [Real.exp_zero, mul_one, add_zero] using h
  have he_p1 : |smoothedCampanaCount ω m S (B * Real.exp τ) - expMulPoly a P_2 (w + τ)| ≤ E_bd :=
    herr_shift (by linarith) (by linarith)
  have he_p2 :
      |smoothedCampanaCount ω m S (B * Real.exp (2 * τ)) - expMulPoly a P_2 (w + 2 * τ)| ≤ E_bd :=
    herr_shift (by linarith) le_rfl
  have he_m1 :
      |smoothedCampanaCount ω m S (B * Real.exp (-τ)) - expMulPoly a P_2 (w - τ)| ≤ E_bd := by
    simpa only [sub_eq_add_neg] using herr_shift (c := -τ) (by linarith) (by linarith)
  have he_m2 :
      |smoothedCampanaCount ω m S (B * Real.exp (-2 * τ)) -
          expMulPoly a P_2 (w - 2 * τ)| ≤ E_bd := by
    have h := herr_shift (c := -2 * τ) le_rfl (by linarith)
    have hsub : w + -2 * τ = w - 2 * τ := by ring
    rwa [hsub] at h
  have hmain_B : B ^ (1 / (m : ℝ)) * P.eval (Real.log B) = expMulPoly a P w := by
    unfold expMulPoly
    change B ^ a * P.eval w = Real.exp (a * w) * P.eval w
    rw [Real.rpow_def_of_pos hB_pos, mul_comm (Real.log B) a]
  rw [hmain_B]
  change |(weakCampanaCount ω m S B : ℝ) - expMulPoly a P w| ≤ C * B ^ (a - δ)
  rw [abs_le]
  constructor
  · -- Lower bound: `-(C * B ^ (a - δ)) ≤ weakCampanaCount - expMulPoly a P w`
    have hnum_lo :
        (expMulPoly a P_2 w - 2 * expMulPoly a P_2 (w - τ) + expMulPoly a P_2 (w - 2 * τ)) -
          4 * E_bd ≤
        smoothedCampanaCount ω m S B -
          2 * smoothedCampanaCount ω m S (B * Real.exp (-τ)) +
          smoothedCampanaCount ω m S (B * Real.exp (-2 * τ)) := by
      linarith [(abs_le.mp he_0).1, (abs_le.mp he_m1).2, (abs_le.mp he_m2).1]
    have hdiv_lo :
        (expMulPoly a P_2 w - 2 * expMulPoly a P_2 (w - τ) + expMulPoly a P_2 (w - 2 * τ)) /
            τ ^ 2 - (4 * E_bd) / τ ^ 2 ≤
          (weakCampanaCount ω m S B : ℝ) := by
      calc
        (expMulPoly a P_2 w - 2 * expMulPoly a P_2 (w - τ) + expMulPoly a P_2 (w - 2 * τ)) /
            τ ^ 2 - (4 * E_bd) / τ ^ 2
          = ((expMulPoly a P_2 w - 2 * expMulPoly a P_2 (w - τ) +
              expMulPoly a P_2 (w - 2 * τ)) - 4 * E_bd) / τ ^ 2 := (sub_div _ _ _).symm
        _ ≤ (smoothedCampanaCount ω m S B -
              2 * smoothedCampanaCount ω m S (B * Real.exp (-τ)) +
              smoothedCampanaCount ω m S (B * Real.exp (-2 * τ))) / τ ^ 2 :=
            div_le_div_of_nonneg_right hnum_lo hτ2.le
        _ ≤ (weakCampanaCount ω m S B : ℝ) := hsand_lo
    have ht1 : -(2 * M_3 * τ) ≤
        (expMulPoly a P_2 w - 2 * expMulPoly a P_2 (w - τ) + expMulPoly a P_2 (w - 2 * τ)) /
          τ ^ 2 - expMulPoly a P w := (abs_le.mp htay_lo).1
    have hsum_err : (4 * E_bd) / τ ^ 2 + 2 * M_3 * τ ≤ C * B ^ (a - δ) := by
      have h1 : (4 * E_bd) / τ ^ 2 ≤ (256 * C_2 * Real.exp σ_0) * B ^ (a - δ) := hshift_div_bd
      dsimp only [C]
      linarith [h2M3τ_bd]
    linarith
  · -- Upper bound: `weakCampanaCount - expMulPoly a P w ≤ C * B ^ (a - δ)`
    have hnum_hi :
        smoothedCampanaCount ω m S (B * Real.exp (2 * τ)) -
          2 * smoothedCampanaCount ω m S (B * Real.exp τ) +
          smoothedCampanaCount ω m S B ≤
        (expMulPoly a P_2 (w + 2 * τ) - 2 * expMulPoly a P_2 (w + τ) + expMulPoly a P_2 w) +
          4 * E_bd := by
      linarith [(abs_le.mp he_p2).2, (abs_le.mp he_p1).1, (abs_le.mp he_0).2]
    have hdiv_hi :
        (weakCampanaCount ω m S B : ℝ) ≤
          (expMulPoly a P_2 (w + 2 * τ) - 2 * expMulPoly a P_2 (w + τ) + expMulPoly a P_2 w) /
            τ ^ 2 + (4 * E_bd) / τ ^ 2 := by
      calc
        (weakCampanaCount ω m S B : ℝ)
          ≤ (smoothedCampanaCount ω m S (B * Real.exp (2 * τ)) -
              2 * smoothedCampanaCount ω m S (B * Real.exp τ) +
              smoothedCampanaCount ω m S B) / τ ^ 2 := hsand_hi
        _ ≤ ((expMulPoly a P_2 (w + 2 * τ) - 2 * expMulPoly a P_2 (w + τ) +
              expMulPoly a P_2 w) + 4 * E_bd) / τ ^ 2 :=
            div_le_div_of_nonneg_right hnum_hi hτ2.le
        _ = (expMulPoly a P_2 (w + 2 * τ) - 2 * expMulPoly a P_2 (w + τ) +
              expMulPoly a P_2 w) / τ ^ 2 + (4 * E_bd) / τ ^ 2 := add_div _ _ _
    have ht2 :
        (expMulPoly a P_2 (w + 2 * τ) - 2 * expMulPoly a P_2 (w + τ) + expMulPoly a P_2 w) /
          τ ^ 2 - expMulPoly a P w ≤ 2 * M_3 * τ := (abs_le.mp htay_hi).2
    have hsum_err : (4 * E_bd) / τ ^ 2 + 2 * M_3 * τ ≤ C * B ^ (a - δ) := by
      have h1 : (4 * E_bd) / τ ^ 2 ≤ (256 * C_2 * Real.exp σ_0) * B ^ (a - δ) := hshift_div_bd
      dsimp only [C]
      linarith [h2M3τ_bd]
    linarith

end TruthMines.Results.NormFormCampanaManin
