import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TruthMines.RealGrothendieckConstant.ArcsinSeriesAndKrivine

/-!
# Multivariate Hermite–Mehler Expansion for Multi-Stream Gaussian Sign Kernels

This module establishes the complete `L²` probabilists' Hermite expansion and Mehler covariance
power-series representation for multi-stream Gaussian sign-rounding kernels
`multiGaussianSignKernel Φ`:

1. **1D Probabilists' Hermite Orthonormality** (`integral_normHermite_mul_normHermite`):
   Via Gaussian Stein integration by parts (`integral_realHermite_succ_mul_eval`), the normalized
   Hermite polynomials `normHermite n x = He_n(x) / √(n!)` are orthonormal in
   `L²(gaussianReal 0 1)` and span all univariate polynomials (`eval_mem_span_normHermite`).

2. **1D and Multi-Stream Mehler Covariance Identity** (`integral_normHermite_bivarStdGaussian`,
   `integral_tensorHermite_multiStreamBivarGaussian`):
   For all `τ, σ ∈ [-1, 1]` (including the degenerate endpoints `±1`),
   `∫ p, normHermite j p.1 * normHermite k p.2 ∂(bivarStdGaussian τ) = δ_{j, k} τ^j`,
   and tensor products over `(1 + mAux)` streams have cross covariance `δ τ^j σ^{|β|}`.

3. **Multivariate Tensor Hermite Completeness & Exact Kernel Series**
   (`tensorHermiteBasis`, `hasSum_hermiteSignCoeff_sq`, `hasSum_multiGaussianSignKernel`):
   Using `MeasureTheory.Measure.ext_of_charFun` on `EuclideanSpace ℝ (Fin (mAux + 1))`, the tensor
   Hermite system forms a complete `HilbertBasis` of `L²(γ^{1+mAux})`, yielding Parseval identity
   `∑_{j, β} A_{j, β}² = 1` and exact bivariate power series on all of `[-1, 1]²`.

4. **Preprocessed Scalar Power-Series Transfer** (`multiGaussianPolyChannel_series`):
   Composing with any odd polynomial `P` satisfying `∑ |P_k| ≤ 1` produces an absolutely convergent
   odd power series `(∑' n, multiGaussianPolyCoeff Φ P n * t^n) = (π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t)`
   on `[-1, 1]`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Polynomial Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section

/-! ## 1D Probabilists' Hermite Polynomials and Gaussian Orthonormality -/

/-- Exact Appell derivative identity `He_{n+1}' = (n + 1) He_n` over `ℤ[X]`. -/
theorem derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C ((n + 1 : ℤ)) * Polynomial.hermite n := by
  induction n with
  | zero =>
      rw [Polynomial.hermite_one, Polynomial.derivative_X, Polynomial.hermite_zero]
      simp
  | succ n ih =>
      rw [Polynomial.hermite_succ (n + 1), map_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_C_mul]
      calc
        Polynomial.hermite (n + 1) + Polynomial.X * (Polynomial.C (↑n + 1) * Polynomial.hermite n) -
            Polynomial.C (↑n + 1) * Polynomial.derivative (Polynomial.hermite n)
            = Polynomial.hermite (n + 1) +
                Polynomial.C (↑n + 1) *
                  (Polynomial.X * Polynomial.hermite n - Polynomial.derivative (Polynomial.hermite n)) := by
              ring
        _ = Polynomial.hermite (n + 1) + Polynomial.C (↑n + 1) * Polynomial.hermite (n + 1) := by
              rw [← Polynomial.hermite_succ n]
        _ = Polynomial.C (↑(n + 1) + 1) * Polynomial.hermite (n + 1) := by
              push_cast
              simp only [map_add, map_one]
              ring

/-- Real-coefficient probabilists' Hermite polynomial `He_n ∈ ℝ[X]`. -/
def realHermite (n : ℕ) : Polynomial ℝ :=
  (Polynomial.hermite n).map (Int.castRingHom ℝ)

@[simp]
lemma realHermite_zero : realHermite 0 = 1 := by
  simp [realHermite]

lemma realHermite_one : realHermite 1 = Polynomial.X := by
  rw [realHermite, Polynomial.hermite_one, Polynomial.map_X]

lemma realHermite_succ (n : ℕ) :
    realHermite (n + 1) = Polynomial.X * realHermite n - Polynomial.derivative (realHermite n) := by
  unfold realHermite
  rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.derivative_map]

lemma derivative_realHermite_succ (n : ℕ) :
    Polynomial.derivative (realHermite (n + 1)) = Polynomial.C ((n + 1 : ℝ)) * realHermite n := by
  unfold realHermite
  rw [Polynomial.derivative_map, derivative_hermite_succ, Polynomial.map_mul, Polynomial.map_C]
  simp

@[simp]
lemma natDegree_realHermite (n : ℕ) : (realHermite n).natDegree = n := by
  unfold realHermite
  rw [(Polynomial.hermite_monic n).natDegree_map (Int.castRingHom ℝ), Polynomial.natDegree_hermite]

lemma monic_realHermite (n : ℕ) : (realHermite n).Monic := by
  unfold realHermite
  exact (Polynomial.hermite_monic n).map (Int.castRingHom ℝ)

/-- Orthonormal probabilists' Hermite function `ψ_n(x) = He_n(x) / √(n!)`. -/
def normHermite (n : ℕ) (x : ℝ) : ℝ :=
  (realHermite n).eval x / √(n.factorial : ℝ)

lemma eval_realHermite_neg (n : ℕ) (x : ℝ) :
    (realHermite n).eval (-x) = (-1 : ℝ) ^ n * (realHermite n).eval x := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases he : Even (n + k)
  · have hpow : (-x) ^ k = (-1 : ℝ) ^ n * x ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow]
      congr 1
      rcases he with ⟨m, hm⟩
      have h2 : (-1 : ℝ) ^ (n + k) = 1 := by
        rw [hm, ← two_mul, pow_mul]; norm_num
      have h3 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℝ) ^ k = 1 * (-1 : ℝ) ^ k := (one_mul _).symm
        _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ k := by rw [h3]
        _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + k) := by rw [mul_assoc, ← pow_add]
        _ = (-1 : ℝ) ^ n := by rw [h2, mul_one]
    rw [hpow]; ring
  · have hodd : Odd (n + k) := Nat.not_even_iff_odd.mp he
    have hc : (realHermite n).coeff k = 0 := by
      unfold realHermite
      rw [Polynomial.coeff_map, Polynomial.coeff_hermite_of_odd_add hodd, map_zero]
    simp [hc]

/-- Parity of the orthonormal Hermite basis: `ψ_n(-x) = (-1)^n ψ_n(x)`. -/
theorem normHermite_neg (n : ℕ) (x : ℝ) :
    normHermite n (-x) = (-1 : ℝ) ^ n * normHermite n x := by
  unfold normHermite
  rw [eval_realHermite_neg]
  ring

private lemma abs_pow_mul_exp_neg_half_sq_le (k : ℕ) (x : ℝ) :
    |x ^ k * Real.exp (-x ^ 2 / 2)| ≤
      ((k.factorial : ℝ) * Real.exp 1) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) (k + 1)
  have hterm : |x| ^ k / (k.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), |x| ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg (abs_nonneg x) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| :=
    ((div_le_iff₀ hfac).mp (hterm.trans hsum)).trans_eq (mul_comm _ _)
  have hquad : |x| - x ^ 2 / 2 ≤ 1 - (1 / 4 : ℝ) * x ^ 2 := by
    have hsq : 0 ≤ (|x| / 2 - 1) ^ 2 := sq_nonneg (|x| / 2 - 1)
    have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
    linarith
  calc
    |x| ^ k * Real.exp (-x ^ 2 / 2)
        ≤ ((k.factorial : ℝ) * Real.exp |x|) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
    _ = (k.factorial : ℝ) * Real.exp (|x| - x ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (k.factorial : ℝ) * Real.exp (1 - (1 / 4 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (Nat.cast_nonneg _)
    _ = ((k.factorial : ℝ) * Real.exp 1) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          have h1 : 1 - (1 / 4 : ℝ) * x ^ 2 = 1 + (-(1 / 4 : ℝ) * x ^ 2) := by ring
          rw [h1, Real.exp_add]; ring

private lemma integrable_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) := by
  have hdom : Integrable (fun x : ℝ =>
      ((√(2 * π))⁻¹ * ((k.factorial : ℝ) * Real.exp 1)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  dsimp [gaussianPDFReal]
  simp only [mul_one, sub_zero]
  calc
    |((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) * x ^ k|
        = (√(2 * π))⁻¹ * |x ^ k * Real.exp (-x ^ 2 / 2)| := by
          rw [mul_assoc, mul_comm (Real.exp _) (x ^ k), abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ ≤ (√(2 * π))⁻¹ * (((k.factorial : ℝ) * Real.exp 1) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_half_sq_le k x)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ((√(2 * π))⁻¹ * ((k.factorial : ℝ) * Real.exp 1)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          ring

lemma integrable_eval_mul_gaussianPDFReal (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) := by
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) =
      fun x : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (gaussianPDFReal 0 1 x * x ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ => (integrable_pow_mul_gaussianPDFReal k).const_mul _

lemma integrable_eval_gaussianReal (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x) (gaussianReal 0 1) := by
  have hne : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [gaussianReal_of_var_ne_zero 0 hne,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have heq : (fun x : ℝ => P.eval x * (gaussianPDF 0 (1 : ℝ≥0) x).toReal) =
      fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x := by
    ext x
    rw [toReal_gaussianPDF, mul_comm]
  rw [heq]
  exact integrable_eval_mul_gaussianPDFReal P

lemma memLp_eval_gaussianReal (P : Polynomial ℝ) :
    MemLp (fun x : ℝ => P.eval x) 2 (gaussianReal 0 1) := by
  refine (memLp_two_iff_integrable_sq
    (P.continuous.measurable.aestronglyMeasurable)).mpr ?_
  have heq : (fun x : ℝ => P.eval x ^ 2) = fun x : ℝ => (P ^ 2).eval x := by
    ext x; simp [Polynomial.eval_pow]
  rw [heq]
  exact integrable_eval_gaussianReal (P ^ 2)

private lemma tendsto_exp_neg_quarter_sq_atTop :
    Tendsto (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
    simpa [sq] using Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
  have h2 : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) * x ^ 2) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0) h1
  exact Real.tendsto_exp_atBot.comp h2

private lemma tendsto_pow_mul_gaussianPDFReal_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) atTop (nhds 0) := by
  refine squeeze_zero_norm (fun x => ?_)
    ((tendsto_exp_neg_quarter_sq_atTop.const_mul
      ((√(2 * π))⁻¹ * ((k.factorial : ℝ) * Real.exp 1))).trans (by simp))
  rw [Real.norm_eq_abs]
  dsimp [gaussianPDFReal]
  simp only [mul_one, sub_zero]
  calc
    |((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) * x ^ k|
        = (√(2 * π))⁻¹ * |x ^ k * Real.exp (-x ^ 2 / 2)| := by
          rw [mul_assoc, mul_comm (Real.exp _) (x ^ k), abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ ≤ (√(2 * π))⁻¹ * (((k.factorial : ℝ) * Real.exp 1) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_half_sq_le k x)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ((√(2 * π))⁻¹ * ((k.factorial : ℝ) * Real.exp 1)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          ring

private lemma tendsto_eval_mul_gaussianPDFReal_atTop (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) atTop (nhds 0) := by
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) =
      fun x : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (gaussianPDFReal 0 1 x * x ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  simpa using tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun k _ =>
    (tendsto_pow_mul_gaussianPDFReal_atTop k).const_mul (P.coeff k)

private lemma tendsto_eval_mul_gaussianPDFReal_atBot (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) atBot (nhds 0) := by
  let Q : Polynomial ℝ := P.comp (-Polynomial.X)
  have hcomp : (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) =
      (fun y : ℝ => gaussianPDFReal 0 1 y * Q.eval y) ∘ Neg.neg := by
    ext x
    dsimp [Q, gaussianPDFReal]
    simp [Polynomial.eval_comp]
  rw [hcomp]
  exact (tendsto_eval_mul_gaussianPDFReal_atTop Q).comp Filter.tendsto_neg_atBot_atTop

private lemma hasDerivAt_gaussianPDFReal_mul_eval (R : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => gaussianPDFReal 0 1 y * R.eval y)
      (gaussianPDFReal 0 1 x * (R.derivative.eval x - x * R.eval x)) x := by
  have hquad : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)) using 1
    ring
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (gaussianPDFReal 0 1 x * (-x)) x := by
    have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
      ext y; simp [gaussianPDFReal]
    rw [heq]
    convert (hquad.exp.const_mul (√(2 * π))⁻¹) using 1
    dsimp [gaussianPDFReal]; ring
  convert hpdf.mul (R.hasDerivAt x) using 1
  ring

/-- **Gaussian Stein Integration Identity**: for every `R ∈ ℝ[X]`,
`∫ x, x * R(x) dγ(x) = ∫ x, R'(x) dγ(x)`. -/
theorem integral_mul_id_eval_gaussianReal (R : Polynomial ℝ) :
    (∫ x : ℝ, (R.derivative.eval x - x * R.eval x) ∂(gaussianReal 0 1)) = 0 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  have h0 := integral_of_hasDerivAt_of_tendsto
    (hasDerivAt_gaussianPDFReal_mul_eval R)
    (by
      have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * (R.derivative.eval x - x * R.eval x)) =
          fun x : ℝ => gaussianPDFReal 0 1 x * (R.derivative - Polynomial.X * R).eval x := by
        ext x; simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      rw [heq]
      exact integrable_eval_mul_gaussianPDFReal _)
    (tendsto_eval_mul_gaussianPDFReal_atBot R)
    (tendsto_eval_mul_gaussianPDFReal_atTop R)
  linarith

/-- Integration-by-parts lowering identity for probabilists' Hermite polynomials:
`∫ He_{n+1}(x) Q(x) dγ(x) = ∫ He_n(x) Q'(x) dγ(x)`. -/
theorem integral_realHermite_succ_mul_eval (n : ℕ) (Q : Polynomial ℝ) :
    (∫ x : ℝ, (realHermite (n + 1)).eval x * Q.eval x ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, (realHermite n).eval x * Q.derivative.eval x ∂(gaussianReal 0 1) := by
  have hstein := integral_mul_id_eval_gaussianReal (realHermite n * Q)
  have hpt : (fun x : ℝ =>
      ((realHermite n * Q).derivative.eval x - x * (realHermite n * Q).eval x)) =
        fun x : ℝ =>
          (realHermite n).eval x * Q.derivative.eval x -
            (realHermite (n + 1)).eval x * Q.eval x := by
    ext x
    rw [Polynomial.derivative_mul, realHermite_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  rw [hpt] at hstein
  have hint1 : Integrable (fun x : ℝ => (realHermite n).eval x * Q.derivative.eval x)
      (gaussianReal 0 1) := by
    simpa [Polynomial.eval_mul] using integrable_eval_gaussianReal (realHermite n * Q.derivative)
  have hint2 : Integrable (fun x : ℝ => (realHermite (n + 1)).eval x * Q.eval x)
      (gaussianReal 0 1) := by
    simpa [Polynomial.eval_mul] using integrable_eval_gaussianReal (realHermite (n + 1) * Q)
  rw [integral_sub hint1 hint2] at hstein
  linarith

lemma integral_realHermite_mul_eval_iterate (n : ℕ) (Q : Polynomial ℝ) :
    (∫ x : ℝ, (realHermite n).eval x * Q.eval x ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, (Polynomial.derivative^[n] Q).eval x ∂(gaussianReal 0 1) := by
  induction n generalizing Q with
  | zero =>
      simp
  | succ n ih =>
      rw [integral_realHermite_succ_mul_eval, ih Q.derivative, Function.iterate_succ_apply]

private lemma iterate_derivative_realHermite (k : ℕ) :
    Polynomial.derivative^[k] (realHermite k) = Polynomial.C (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, derivative_realHermite_succ]
      have hlin : ∀ (m : ℕ) (c : ℝ) (Q : Polynomial ℝ),
          Polynomial.derivative^[m] (Polynomial.C c * Q) =
            Polynomial.C c * Polynomial.derivative^[m] Q := by
        intro m c Q
        induction m generalizing Q with
        | zero => rfl
        | succ m ihm =>
            rw [Function.iterate_succ_apply, Polynomial.derivative_C_mul, ihm,
              Function.iterate_succ_apply]
      rw [hlin, ih, ← Polynomial.C_mul, Nat.factorial_succ]
      push_cast
      ring_nf

/-- Orthogonality and factorial norm of `realHermite`:
`∫ He_j(x) He_k(x) dγ(x) = δ_{j, k} j!`. -/
theorem integral_realHermite_mul_realHermite (j k : ℕ) :
    (∫ x : ℝ, (realHermite j).eval x * (realHermite k).eval x ∂(gaussianReal 0 1)) =
      if j = k then (j.factorial : ℝ) else 0 := by
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have hneq : j ≠ k := ne_of_gt hkj
    rw [ite_eq_right hneq, integral_realHermite_mul_eval_iterate j (realHermite k)]
    have hdeg : (realHermite k).natDegree < j := by simp [hkj]
    have hzero : Polynomial.derivative^[j] (realHermite k) = 0 :=
      Polynomial.iterate_derivative_eq_zero hdeg
    simp [hzero]
  · rw [ite_eq_left rfl, integral_realHermite_mul_eval_iterate k (realHermite k),
      iterate_derivative_realHermite]
    simp
  · have hneq : j ≠ k := ne_of_lt hjk
    rw [ite_eq_right hneq]
    have hcomm : (fun x : ℝ => (realHermite j).eval x * (realHermite k).eval x) =
        fun x : ℝ => (realHermite k).eval x * (realHermite j).eval x := by
      ext x; ring
    rw [hcomm, integral_realHermite_mul_eval_iterate k (realHermite j)]
    have hdeg : (realHermite j).natDegree < k := by simp [hjk]
    have hzero : Polynomial.derivative^[k] (realHermite j) = 0 :=
      Polynomial.iterate_derivative_eq_zero hdeg
    simp [hzero]

/-- **1D Probabilists' Hermite Orthonormality**:
`∫ ψ_j(x) ψ_k(x) dγ(x) = δ_{j, k}` under `gaussianReal 0 1`. -/
theorem integral_normHermite_mul_normHermite (j k : ℕ) :
    (∫ x : ℝ, normHermite j x * normHermite k x ∂(gaussianReal 0 1)) =
      if j = k then 1 else 0 := by
  have heq : (fun x : ℝ => normHermite j x * normHermite k x) =
      fun x : ℝ => (√(j.factorial : ℝ) * √(k.factorial : ℝ))⁻¹ *
        ((realHermite j).eval x * (realHermite k).eval x) := by
    ext x
    unfold normHermite
    ring
  rw [heq, integral_const_mul, integral_realHermite_mul_realHermite]
  split_ifs with h
  · subst h
    have hpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    rw [Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  · simp

/-- Every polynomial `P` of degree `≤ N` lies in the `ℝ`-linear span of `{realHermite 0, …, realHermite N}`. -/
lemma mem_span_realHermite_of_natDegree_le :
    ∀ (N : ℕ) (P : Polynomial ℝ), P.natDegree ≤ N →
      P ∈ Submodule.span ℝ (Set.image realHermite (Set.Iic N))
  | 0, P, hP => by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)]
      have h1 : (1 : Polynomial ℝ) ∈ Submodule.span ℝ (Set.image realHermite (Set.Iic 0)) := by
        rw [← realHermite_zero]
        exact Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl, rfl⟩
      simpa [Algebra.smul_def] using Submodule.smul_mem _ (P.coeff 0) h1
  | N + 1, P, hP => by
      let c : ℝ := P.coeff (N + 1)
      let Q : Polynomial ℝ := P - Polynomial.C c * realHermite (N + 1)
      have hQ_le : Q.natDegree ≤ N := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · refine Nat.le_of_lt_succ (lt_of_le_of_ne ?_ ?_)
          · dsimp [Q]
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le hP ?_)
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            simp
          · intro hdeg
            have hcoeff : Q.coeff (N + 1) = 0 := by
              dsimp [Q, c]
              have hlead : (realHermite (N + 1)).coeff (N + 1) = 1 := by
                have hm := monic_realHermite (N + 1)
                rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, natDegree_realHermite] at hm
                exact hm
              simp [hlead]
            have hne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
            rw [hdeg] at hne
            exact hne hcoeff
      have hQ_mem : Q ∈ Submodule.span ℝ (Set.image realHermite (Set.Iic (N + 1))) :=
        Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ N)))
          (mem_span_realHermite_of_natDegree_le N Q hQ_le)
      have hH_mem : Polynomial.C c * realHermite (N + 1) ∈
          Submodule.span ℝ (Set.image realHermite (Set.Iic (N + 1))) := by
        have hb : realHermite (N + 1) ∈
            Submodule.span ℝ (Set.image realHermite (Set.Iic (N + 1))) :=
          Submodule.subset_span ⟨N + 1, Set.mem_Iic.mpr le_rfl, rfl⟩
        simpa [Algebra.smul_def] using Submodule.smul_mem _ c hb
      have hsum := Submodule.add_mem _ hQ_mem hH_mem
      simpa [Q] using hsum

/-! ## 1D and Multi-Stream Mehler Covariance Identity -/

/-- Exact Gaussian shear conditional expectation of probabilists' Hermite polynomials:
for every `t ∈ [-1, 1]`, `k : ℕ`, and `z₁ : ℝ`,
`∫ z₂, He_k(t z₁ + √(1 - t²) z₂) dγ(z₂) = t^k He_k(z₁)`. -/
theorem integral_realHermite_shear {t : ℝ} (ht : |t| ≤ 1) :
    ∀ (k : ℕ) (z₁ : ℝ),
      (∫ z₂ : ℝ, (realHermite k).eval (t * z₁ + √(1 - t ^ 2) * z₂) ∂(gaussianReal 0 1)) =
        t ^ k * (realHermite k).eval z₁
  | 0, z₁ => by simp
  | 1, z₁ => by
      have hz₂ : (∫ z₂ : ℝ, z₂ ∂(gaussianReal 0 1)) = 0 := by simp
      have hz₂_int : Integrable (fun z₂ : ℝ => z₂) (gaussianReal 0 1) := by
        have hi := integrable_eval_gaussianReal Polynomial.X
        simpa using hi
      have heq : (fun z₂ : ℝ => (realHermite 1).eval (t * z₁ + √(1 - t ^ 2) * z₂)) =
          fun z₂ : ℝ => (fun _ => t * z₁) z₂ + (fun a => √(1 - t ^ 2) * a) z₂ := by
        ext z₂; simp [realHermite_one]
      rw [heq, integral_add (integrable_const (t * z₁)) (hz₂_int.const_mul _),
        integral_const_mul (√(1 - t ^ 2)), hz₂]
      simp [realHermite_one]
  | k + 2, z₁ => by
      set s : ℝ := √(1 - t ^ 2)
      have ht2 : t ^ 2 ≤ 1 := by
        have hsq : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
        simpa [sq_abs] using hsq
      have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht2)
      let L : Polynomial ℝ := Polynomial.C (t * z₁) + Polynomial.C s * Polynomial.X
      let R : Polynomial ℝ := (realHermite (k + 1)).comp L
      have hL_deriv : L.derivative = Polynomial.C s := by
        dsimp [L]; simp
      have hR_deriv : R.derivative = Polynomial.C (s * ((k + 1 : ℝ))) * (realHermite k).comp L := by
        dsimp [R]
        rw [Polynomial.derivative_comp, derivative_realHermite_succ, hL_deriv, Polynomial.mul_comp,
          Polynomial.C_comp, ← mul_assoc, ← Polynomial.C_mul]
      have hstein := integral_mul_id_eval_gaussianReal R
      have hint_Rderiv : Integrable (fun z₂ : ℝ => R.derivative.eval z₂) (gaussianReal 0 1) :=
        integrable_eval_gaussianReal R.derivative
      have hint_zR : Integrable (fun z₂ : ℝ => z₂ * R.eval z₂) (gaussianReal 0 1) := by
        have hi := integrable_eval_gaussianReal (Polynomial.X * R)
        simpa [Polynomial.eval_mul, Polynomial.eval_X] using hi
      rw [integral_sub hint_Rderiv hint_zR] at hstein
      have hzR_eq : (∫ z₂ : ℝ, z₂ * R.eval z₂ ∂(gaussianReal 0 1)) =
          s * ((k + 1 : ℝ)) *
            ∫ z₂ : ℝ, (realHermite k).eval (t * z₁ + s * z₂) ∂(gaussianReal 0 1) := by
        have h1 : (∫ z₂ : ℝ, z₂ * R.eval z₂ ∂(gaussianReal 0 1)) =
            ∫ z₂ : ℝ, R.derivative.eval z₂ ∂(gaussianReal 0 1) := by linarith
        rw [h1, hR_deriv]
        have heval : (fun z₂ : ℝ =>
            (Polynomial.C (s * ((k + 1 : ℝ))) * (realHermite k).comp L).eval z₂) =
              fun z₂ : ℝ => (s * ((k + 1 : ℝ))) * (realHermite k).eval (t * z₁ + s * z₂) := by
          ext z₂; dsimp [L]; simp [Polynomial.eval_comp]
        rw [heval, integral_const_mul]
      have hrec_k2 : realHermite (k + 2) =
          Polynomial.X * realHermite (k + 1) - Polynomial.C ((k + 1 : ℝ)) * realHermite k := by
        rw [realHermite_succ (k + 1), derivative_realHermite_succ k]
      have hsplit : (fun z₂ : ℝ => (realHermite (k + 2)).eval (t * z₁ + s * z₂)) =
          fun z₂ : ℝ =>
            ((t * z₁) * R.eval z₂ + s * (z₂ * R.eval z₂)) -
              ((k + 1 : ℝ)) * (realHermite k).eval (t * z₁ + s * z₂) := by
        ext z₂
        dsimp [R, L]
        rw [hrec_k2]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_add]
        ring
      have hint1 : Integrable (fun z₂ : ℝ => (t * z₁) * R.eval z₂) (gaussianReal 0 1) :=
        (integrable_eval_gaussianReal R).const_mul _
      have hint2 : Integrable (fun z₂ : ℝ => s * (z₂ * R.eval z₂)) (gaussianReal 0 1) :=
        hint_zR.const_mul _
      have hint3 : Integrable
          (fun z₂ : ℝ => ((k + 1 : ℝ)) * (realHermite k).eval (t * z₁ + s * z₂))
          (gaussianReal 0 1) := by
        have hi := (integrable_eval_gaussianReal ((realHermite k).comp L)).const_mul ((k + 1 : ℝ))
        convert hi using 1
        ext z₂; dsimp [L]; simp [Polynomial.eval_comp]
      have hint12 : Integrable (fun z₂ : ℝ => (t * z₁) * R.eval z₂ + s * (z₂ * R.eval z₂))
          (gaussianReal 0 1) := hint1.add hint2
      rw [hsplit, integral_sub hint12 hint3, integral_add hint1 hint2,
        integral_const_mul, integral_const_mul, integral_const_mul, hzR_eq]
      have ih1 : (∫ z₂ : ℝ, R.eval z₂ ∂(gaussianReal 0 1)) =
          t ^ (k + 1) * (realHermite (k + 1)).eval z₁ := by
        have heq1 : (fun z₂ : ℝ => R.eval z₂) =
            fun z₂ : ℝ => (realHermite (k + 1)).eval (t * z₁ + s * z₂) := by
          ext z₂; dsimp [R, L]; simp [Polynomial.eval_comp]
        rw [heq1]
        exact integral_realHermite_shear ht (k + 1) z₁
      have ih0 := integral_realHermite_shear ht k z₁
      rw [ih1, ih0, hrec_k2]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      calc
        t * z₁ * (t ^ (k + 1) * (realHermite (k + 1)).eval z₁) +
            s * (s * (↑k + 1) * (t ^ k * (realHermite k).eval z₁)) -
              (↑k + 1) * (t ^ k * (realHermite k).eval z₁)
            = t ^ (k + 2) * (z₁ * (realHermite (k + 1)).eval z₁) +
                (s ^ 2 - 1) * (↑k + 1) * t ^ k * (realHermite k).eval z₁ := by ring
        _ = t ^ (k + 2) * (z₁ * (realHermite (k + 1)).eval z₁ - (↑k + 1) * (realHermite k).eval z₁) := by
              rw [hs2]; ring

private lemma integrable_bivar_monomial (a b : ℕ) (t : ℝ) :
    Integrable
      (fun z : ℝ × ℝ => z.1 ^ a * (t * z.1 + √(1 - t ^ 2) * z.2) ^ b)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let s : ℝ := √(1 - t ^ 2)
  have heq : (fun z : ℝ × ℝ => z.1 ^ a * (t * z.1 + s * z.2) ^ b) =
      fun z : ℝ × ℝ => ∑ r ∈ Finset.range (b + 1),
        ((b.choose r : ℝ) * t ^ r * s ^ (b - r)) * (z.1 ^ (a + r) * z.2 ^ (b - r)) := by
    ext ⟨z₁, z₂⟩
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, mul_pow]
    ring
  change Integrable (fun z : ℝ × ℝ => z.1 ^ a * (t * z.1 + s * z.2) ^ b) _
  rw [heq]
  refine integrable_finsetSum _ fun r _ => ?_
  have h1 : Integrable (fun x : ℝ => x ^ (a + r)) (gaussianReal 0 1) := by
    simpa using integrable_eval_gaussianReal (Polynomial.X ^ (a + r))
  have h2 : Integrable (fun y : ℝ => y ^ (b - r)) (gaussianReal 0 1) := by
    simpa using integrable_eval_gaussianReal (Polynomial.X ^ (b - r))
  exact (h1.mul_prod h2).const_mul _

private lemma integrable_bivar_eval_prod (P Q : Polynomial ℝ) (t : ℝ) :
    Integrable
      (fun z : ℝ × ℝ => P.eval z.1 * Q.eval (t * z.1 + √(1 - t ^ 2) * z.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have heq : (fun z : ℝ × ℝ => P.eval z.1 * Q.eval (t * z.1 + √(1 - t ^ 2) * z.2)) =
      fun z : ℝ × ℝ =>
        ∑ a ∈ Finset.range (P.natDegree + 1), ∑ b ∈ Finset.range (Q.natDegree + 1),
          (P.coeff a * Q.coeff b) * (z.1 ^ a * (t * z.1 + √(1 - t ^ 2) * z.2) ^ b) := by
    ext ⟨z₁, z₂⟩
    rw [P.eval_eq_sum_range, Q.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  exact integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (integrable_bivar_monomial a b t).const_mul _

/-- **1D Mehler Covariance Identity** (valid on the entire closed interval `t ∈ [-1, 1]`,
including the degenerate endpoints `t = ±1`):
`∫ p, ψ_j(p.1) * ψ_k(p.2) ∂(bivarStdGaussian t) = δ_{j, k} t^j`. -/
theorem integral_normHermite_bivarStdGaussian {t : ℝ} (ht : |t| ≤ 1) (j k : ℕ) :
    (∫ p : ℝ × ℝ, normHermite j p.1 * normHermite k p.2 ∂(bivarStdGaussian t)) =
      if j = k then t ^ j else 0 := by
  have hmeas : Measurable (fun p : ℝ × ℝ => normHermite j p.1 * normHermite k p.2) := by
    unfold normHermite
    exact (((realHermite j).continuous.measurable.comp measurable_fst).div_const _).mul
      (((realHermite k).continuous.measurable.comp measurable_snd).div_const _)
  unfold bivarStdGaussian
  rw [integral_map (measurable_bivarShear t).aemeasurable hmeas.aestronglyMeasurable]
  let c : ℝ := (√(j.factorial : ℝ) * √(k.factorial : ℝ))⁻¹
  have heq : (fun z : ℝ × ℝ => normHermite j (bivarShear t z).1 * normHermite k (bivarShear t z).2) =
      fun z : ℝ × ℝ => c * ((realHermite j).eval z.1 * (realHermite k).eval (t * z.1 + √(1 - t ^ 2) * z.2)) := by
    ext z
    dsimp [c, normHermite, bivarShear]
    ring
  rw [heq, integral_const_mul,
    integral_prod _ (integrable_bivar_eval_prod (realHermite j) (realHermite k) t)]
  have dinner : (fun z₁ : ℝ =>
      ∫ z₂ : ℝ, (realHermite j).eval z₁ * (realHermite k).eval (t * z₁ + √(1 - t ^ 2) * z₂)
        ∂(gaussianReal 0 1)) =
      fun z₁ : ℝ => t ^ k * ((realHermite j).eval z₁ * (realHermite k).eval z₁) := by
    ext z₁
    rw [integral_const_mul, integral_realHermite_shear ht k z₁]
    ring
  rw [dinner, integral_const_mul, integral_realHermite_mul_realHermite]
  dsimp [c]
  split_ifs with h
  · subst h
    have hpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    rw [Real.mul_self_sqrt (le_of_lt hpos)]
    field_simp [ne_of_gt hpos]
  · simp

/-- Standard `(1 + mAux)`-stream product Gaussian measure on `ℝ × (Fin mAux → ℝ)`. -/
def multiStreamStdGaussian (mAux : ℕ) : Measure (ℝ × (Fin mAux → ℝ)) :=
  (gaussianReal 0 1).prod (Measure.pi fun _ : Fin mAux => gaussianReal 0 1)

instance isProbabilityMeasure_multiStreamStdGaussian (mAux : ℕ) :
    IsProbabilityMeasure (multiStreamStdGaussian mAux) := by
  unfold multiStreamStdGaussian
  infer_instance

/-- Left coordinate projection `(q.1.1, fun r => (q.2 r).1)` of a multi-stream bivariate pair. -/
def multiStreamLeftProj {mAux : ℕ} (q : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) :
    ℝ × (Fin mAux → ℝ) :=
  (q.1.1, fun r => (q.2 r).1)

/-- Right coordinate projection `(q.1.2, fun r => (q.2 r).2)` of a multi-stream bivariate pair. -/
def multiStreamRightProj {mAux : ℕ} (q : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) :
    ℝ × (Fin mAux → ℝ) :=
  (q.1.2, fun r => (q.2 r).2)

@[fun_prop]
lemma measurable_multiStreamLeftProj (mAux : ℕ) :
    Measurable (@multiStreamLeftProj mAux) :=
  (measurable_fst.comp measurable_fst).prodMk
    (Measurable.of_eval fun r => measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))

@[fun_prop]
lemma measurable_multiStreamRightProj (mAux : ℕ) :
    Measurable (@multiStreamRightProj mAux) :=
  (measurable_snd.comp measurable_fst).prodMk
    (Measurable.of_eval fun r => measurable_snd.comp ((measurable_pi_apply r).comp measurable_snd))

lemma map_fst_bivarStdGaussian (t : ℝ) :
    (bivarStdGaussian t).map Prod.fst = gaussianReal 0 1 := by
  unfold bivarStdGaussian
  rw [Measure.map_map measurable_fst (measurable_bivarShear t)]
  have hcomp : Prod.fst ∘ bivarShear t = Prod.fst := by
    ext ⟨z₁, z₂⟩; rfl
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

lemma map_snd_bivarStdGaussian {t : ℝ} (ht : |t| ≤ 1) :
    (bivarStdGaussian t).map Prod.snd = gaussianReal 0 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : E := b 0
  let e₁ : E := b 1
  have ht2 : t ^ 2 ≤ 1 := by
    have hsq : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    simpa [sq_abs] using hsq
  set s : ℝ := √(1 - t ^ 2)
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht2)
  let v : E := t • e₀ + s • e₁
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 0
  have he₁ : ‖e₁‖ = 1 := b.orthonormal.1 1
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he₁₀ : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, he₀₁]
  have hv : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [v]
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        he₀₁, he₁₀,
        real_inner_self_eq_norm_sq e₀, real_inner_self_eq_norm_sq e₁, he₀, he₁]
      nlinarith [hs2]
    have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith [sq_nonneg (‖v‖ - 1)]
  have huv : ⟪e₀, v⟫ = t := by
    dsimp [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀, he₀₁]
    ring
  have hpair := map_inner_pair_stdGaussian_eq_bivarStdGaussian e₀ v he₀ hv
  rw [huv] at hpair
  have hp_meas : Measurable (fun ω : E => (⟪e₀, ω⟫, ⟪v, ω⟫)) :=
    (innerSL ℝ e₀).continuous.measurable.prodMk (innerSL ℝ v).continuous.measurable
  rw [← hpair, Measure.map_map measurable_snd hp_meas]
  exact map_inner_stdGaussian_eq_gaussianReal v hv

lemma map_leftProj_multiStreamBivarGaussian (mAux : ℕ) (τ σ : ℝ) :
    (multiStreamBivarGaussian mAux τ σ).map multiStreamLeftProj =
      multiStreamStdGaussian mAux := by
  let gAux : (Fin mAux → ℝ × ℝ) → (Fin mAux → ℝ) := fun f r => (f r).1
  have hgAux : Measurable gAux :=
    Measurable.of_eval fun r => measurable_fst.comp (measurable_pi_apply r)
  have heq : (@multiStreamLeftProj mAux) = Prod.map Prod.fst gAux := by
    ext ⟨p, f⟩ <;> rfl
  unfold multiStreamBivarGaussian multiStreamStdGaussian
  rw [heq, ← Measure.map_prod_map _ _ measurable_fst hgAux, map_fst_bivarStdGaussian τ]
  dsimp [gAux]
  rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
  simp [map_fst_bivarStdGaussian σ]

lemma map_rightProj_multiStreamBivarGaussian (mAux : ℕ) {τ σ : ℝ}
    (hτ : |τ| ≤ 1) (hσ : |σ| ≤ 1) :
    (multiStreamBivarGaussian mAux τ σ).map multiStreamRightProj =
      multiStreamStdGaussian mAux := by
  let gAux : (Fin mAux → ℝ × ℝ) → (Fin mAux → ℝ) := fun f r => (f r).2
  have hgAux : Measurable gAux :=
    Measurable.of_eval fun r => measurable_snd.comp (measurable_pi_apply r)
  have heq : (@multiStreamRightProj mAux) = Prod.map Prod.snd gAux := by
    ext ⟨p, f⟩ <;> rfl
  unfold multiStreamBivarGaussian multiStreamStdGaussian
  rw [heq, ← Measure.map_prod_map _ _ measurable_snd hgAux, map_snd_bivarStdGaussian hτ]
  dsimp [gAux]
  rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
  simp [map_snd_bivarStdGaussian hσ]

/-- Orthonormal `(1 + mAux)`-variable tensor Hermite polynomial
`Ψ_{j, β}(w, x) = ψ_j(w) ∏_{r=1}^{mAux} ψ_{β_r}(x_r)`. -/
def tensorHermite {mAux : ℕ} (jb : ℕ × (Fin mAux → ℕ)) (wx : ℝ × (Fin mAux → ℝ)) : ℝ :=
  normHermite jb.1 wx.1 * ∏ r : Fin mAux, normHermite (jb.2 r) (wx.2 r)

@[fun_prop]
lemma measurable_normHermite (n : ℕ) : Measurable (normHermite n) := by
  unfold normHermite
  exact (realHermite n).continuous.measurable.div_const _

@[fun_prop]
lemma measurable_tensorHermite {mAux : ℕ} (jb : ℕ × (Fin mAux → ℕ)) :
    Measurable (tensorHermite jb) := by
  unfold tensorHermite
  refine ((measurable_normHermite jb.1).comp measurable_fst).mul ?_
  exact Finset.measurable_prod Finset.univ fun r _ =>
    (measurable_normHermite (jb.2 r)).comp ((measurable_pi_apply r).comp measurable_snd)

lemma memLp_normHermite (n : ℕ) : MemLp (normHermite n) 2 (gaussianReal 0 1) := by
  unfold normHermite
  simpa [div_eq_inv_mul] using (memLp_eval_gaussianReal (realHermite n)).const_mul _

lemma memLp_tensorHermite {mAux : ℕ} (jb : ℕ × (Fin mAux → ℕ)) :
    MemLp (tensorHermite jb) 2 (multiStreamStdGaussian mAux) := by
  refine (memLp_two_iff_integrable_sq (measurable_tensorHermite jb).aestronglyMeasurable).mpr ?_
  have heq : (fun wx : ℝ × (Fin mAux → ℝ) => tensorHermite jb wx ^ 2) =
      fun wx => (normHermite jb.1 wx.1 ^ 2) *
        ∏ r : Fin mAux, (normHermite (jb.2 r) (wx.2 r) ^ 2) := by
    ext wx
    dsimp [tensorHermite]
    rw [mul_pow, Finset.prod_pow]
  rw [heq]
  unfold multiStreamStdGaussian
  exact (memLp_normHermite jb.1).integrable_sq.mul_prod
    (Integrable.fintype_prod fun r => (memLp_normHermite (jb.2 r)).integrable_sq)

/-- **Multi-Stream Tensor Hermite Mehler Covariance Identity** (for all `τ, σ ∈ [-1, 1]`,
including `±1`):
`∫ q, Ψ_{j₁, β₁}(q_left) * Ψ_{j₂, β₂}(q_right) ∂(multiStreamBivarGaussian mAux τ σ)`
equals `τ^{j₁} σ^{∑_r β₁(r)}` if `(j₁, β₁) = (j₂, β₂)` and `0` otherwise. -/
theorem integral_tensorHermite_multiStreamBivarGaussian {mAux : ℕ} {τ σ : ℝ}
    (hτ : |τ| ≤ 1) (hσ : |σ| ≤ 1) (jb₁ jb₂ : ℕ × (Fin mAux → ℕ)) :
    (∫ q,
        tensorHermite jb₁ (multiStreamLeftProj q) *
          tensorHermite jb₂ (multiStreamRightProj q)
        ∂(multiStreamBivarGaussian mAux τ σ)) =
      if jb₁ = jb₂ then τ ^ jb₁.1 * σ ^ (∑ r : Fin mAux, jb₁.2 r) else 0 := by
  have heq : (fun q : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ) =>
      tensorHermite jb₁ (multiStreamLeftProj q) *
        tensorHermite jb₂ (multiStreamRightProj q)) =
      fun q =>
        (normHermite jb₁.1 q.1.1 * normHermite jb₂.1 q.1.2) *
          ∏ r : Fin mAux, (normHermite (jb₁.2 r) (q.2 r).1 * normHermite (jb₂.2 r) (q.2 r).2) := by
    ext q
    dsimp [tensorHermite, multiStreamLeftProj, multiStreamRightProj]
    rw [Finset.prod_mul_distrib]
    ring
  rw [heq]
  unfold multiStreamBivarGaussian
  rw [integral_prod_mul (fun p : ℝ × ℝ => normHermite jb₁.1 p.1 * normHermite jb₂.1 p.2)
      (fun f : Fin mAux → ℝ × ℝ =>
        ∏ r : Fin mAux, (normHermite (jb₁.2 r) (f r).1 * normHermite (jb₂.2 r) (f r).2)),
    integral_normHermite_bivarStdGaussian hτ jb₁.1 jb₂.1,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun r (p : ℝ × ℝ) => normHermite (jb₁.2 r) p.1 * normHermite (jb₂.2 r) p.2)]
  simp_rw [integral_normHermite_bivarStdGaussian hσ]
  by_cases h1 : jb₁.1 = jb₂.1
  · rw [ite_eq_left h1]
    by_cases h2 : jb₁.2 = jb₂.2
    · have hjb : jb₁ = jb₂ := Prod.ext h1 h2
      rw [ite_eq_left hjb]
      congr 1
      have hprod : (∏ x : Fin mAux, if jb₁.2 x = jb₂.2 x then σ ^ jb₁.2 x else 0) =
          ∏ x : Fin mAux, σ ^ jb₁.2 x := by
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [h2, ite_eq_left rfl]
      rw [hprod, Finset.prod_pow_eq_pow_sum]
    · have hjb : jb₁ ≠ jb₂ := fun h => h2 (congrArg Prod.snd h)
      rw [ite_eq_right hjb]
      rcases Function.ne_iff.mp h2 with ⟨r₀, hr₀⟩
      have hzero : (∏ x : Fin mAux, if jb₁.2 x = jb₂.2 x then σ ^ jb₁.2 x else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [ite_eq_right hr₀])
      rw [hzero, mul_zero]
  · have hjb : jb₁ ≠ jb₂ := fun h => h1 (congrArg Prod.fst h)
    rw [ite_eq_right h1, ite_eq_right hjb, zero_mul]

lemma integral_tensorHermite_mul_tensorHermite {mAux : ℕ}
    (jb₁ jb₂ : ℕ × (Fin mAux → ℕ)) :
    (∫ wx, tensorHermite jb₁ wx * tensorHermite jb₂ wx ∂(multiStreamStdGaussian mAux)) =
      if jb₁ = jb₂ then 1 else 0 := by
  have heq : (fun wx : ℝ × (Fin mAux → ℝ) => tensorHermite jb₁ wx * tensorHermite jb₂ wx) =
      fun wx =>
        (normHermite jb₁.1 wx.1 * normHermite jb₂.1 wx.1) *
          ∏ r : Fin mAux, (normHermite (jb₁.2 r) (wx.2 r) * normHermite (jb₂.2 r) (wx.2 r)) := by
    ext wx
    dsimp [tensorHermite]
    rw [Finset.prod_mul_distrib]
    ring
  rw [heq]
  unfold multiStreamStdGaussian
  rw [integral_prod_mul (fun w : ℝ => normHermite jb₁.1 w * normHermite jb₂.1 w)
      (fun x : Fin mAux → ℝ =>
        ∏ r : Fin mAux, (normHermite (jb₁.2 r) (x r) * normHermite (jb₂.2 r) (x r))),
    integral_normHermite_mul_normHermite,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun r (w : ℝ) => normHermite (jb₁.2 r) w * normHermite (jb₂.2 r) w)]
  simp_rw [integral_normHermite_mul_normHermite]
  by_cases h1 : jb₁.1 = jb₂.1
  · rw [ite_eq_left h1, one_mul]
    by_cases h2 : jb₁.2 = jb₂.2
    · rw [ite_eq_left (Prod.ext h1 h2)]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [h2, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => h2 (congrArg Prod.snd h))]
      rcases Function.ne_iff.mp h2 with ⟨r₀, hr₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [ite_eq_right hr₀])
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (congrArg Prod.fst h)), zero_mul]

end

end TruthMines.RealGrothendieckConstant
