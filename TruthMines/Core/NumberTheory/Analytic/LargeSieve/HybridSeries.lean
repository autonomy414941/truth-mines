module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gallagher's hybrid estimate for absolutely summable Dirichlet series

The finite hybrid large sieve extends to arbitrary absolutely summable coefficients, with no
extra weighted square-summability assumption, by dominated convergence in every height integral.
The right side is allowed to be infinite; the term at index zero is absent on both sides.

* H.-E. Richert, *Lectures on Sieve Methods*, Chapter 5, Theorem 5.1, equation (5.21).
* P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

private theorem truncated_height_limit (a : ℕ → ℂ) (ha : Summable fun n => ‖a n‖)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Tendsto (fun N : ℕ => ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
      a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) atTop
    (𝓝 (∫ t in Icc (-T) T, ‖LSeries (fun n => a n * χ (n : ZMod q)) (t * Complex.I)‖ ^ 2)) := by
  let b := fun n : ℕ => a n * χ (n : ZMod q)
  let f := fun (n : ℕ) (t : ℝ) => LSeries.term b (t * Complex.I) n
  have hnorm (n : ℕ) (t : ℝ) : ‖f n t‖ ≤ ‖a n‖ := by
    rw [show f n t = LSeries.term b (t * Complex.I) n from rfl, LSeries.norm_term_eq]
    split_ifs
    · exact norm_nonneg _
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Real.rpow_zero, div_one, b, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hct (n : ℕ) : Continuous (f n) := by
    by_cases hn : n = 0
    · subst n
      simpa only [f, LSeries.term_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [f, LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnC]
      fun_prop (disch := simp)
  have hsum (N : ℕ) (t : ℝ) :
      (∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Iic N, f n t := by
    trans ∑ n ∈ Finset.Icc 1 N, f n t
    · apply Finset.sum_congr rfl
      intro n hn
      have hn' : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [show f n t = LSeries.term b (t * Complex.I) n from rfl,
        LSeries.term_of_ne_zero hn', neg_mul, Complex.cpow_neg, div_eq_mul_inv]
    · apply Finset.sum_subset (fun n hn => Finset.mem_Iic.mpr (Finset.mem_Icc.mp hn).2)
      intro n hn hnot
      have : n = 0 := by
        have := Finset.mem_Iic.mp hn
        by_contra hz
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, this⟩)
      simp [this, f]
  simp_rw [hsum]
  apply tendsto_integral_of_dominated_convergence (fun _ => (∑' n, ‖a n‖) ^ 2)
  · intro N
    exact ((continuous_finsetSum _ fun n _ => hct n).norm.pow 2).aestronglyMeasurable
  · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · intro N
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := norm_sum_le (Finset.Iic N) (fun n => f n t)
    have h2 := Finset.sum_le_sum (s := Finset.Iic N) (fun n _ => hnorm n t)
    exact pow_le_pow_left₀ (norm_nonneg _) ((h1.trans h2).trans
      (ha.sum_le_tsum (Finset.Iic N) (fun n _ => norm_nonneg _))) _
  · filter_upwards with t
    have hs : Summable (fun n => f n t) := ha.of_norm_bounded (fun n => hnorm n t)
    exact (hs.hasSum.comp tendsto_finset_Iic_atTop_atTop).norm.pow 2

/-- An arbitrary nonnegative coefficient-energy bound for the finite hybrid character
polynomials passes to the genuine absolutely summable L-series, retaining its conductor
weights and allowing infinite weighted square energy. -/
theorem hybrid_LSeries_of_polynomial_bound (Q : ℕ) (T : ℝ) (a : ℕ → ℂ)
    (ha : Summable fun n => ‖a n‖) (w B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ N : ℕ, (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * (n : ℂ)^(-(t:ℂ)*Complex.I)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, B n * ‖a n‖ ^ 2) :
    ENNReal.ofReal (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖LSeries (fun n => a n * χ (n : ZMod q)) (t * Complex.I)‖ ^ 2) ≤
      ENNReal.ofReal C * ∑' n : ℕ, if n = 0 then 0 else
        ENNReal.ofReal (B n * ‖a n‖ ^ 2) := by
  let P := fun (N q : ℕ) (χ : DirichletCharacter ℂ q) => ∫ t in Icc (-T) T,
    ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
  let L := fun N => ∑ q ∈ Finset.Icc 1 Q, w q *
    ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, P N q χ
  let E := fun n : ℕ => B n * ‖a n‖ ^ 2
  have hE (n : ℕ) : 0 ≤ E n := mul_nonneg (hB n) (sq_nonneg _)
  have lim : Tendsto L atTop (𝓝 (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∫ t in Icc (-T) T,
        ‖LSeries (fun n => a n * χ (n : ZMod q)) (t * Complex.I)‖ ^ 2)) := by
    exact tendsto_finsetSum _ (fun q _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ (fun χ _ => truncated_height_limit a ha q χ T)))
  apply le_of_tendsto (ENNReal.tendsto_ofReal lim)
  apply Filter.Eventually.of_forall
  intro N
  calc
    ENNReal.ofReal (L N) ≤ ENNReal.ofReal (C * ∑ n ∈ Finset.Icc 1 N, E n) :=
      ENNReal.ofReal_le_ofReal (hs N)
    _ = ENNReal.ofReal C * ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (E n) := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun n _ => hE n)]
    _ ≤ _ := by
      gcongr
      let b := fun n : ℕ => if n = 0 then 0 else ENNReal.ofReal (E n)
      calc
        _ = ∑ n ∈ Finset.Icc 1 N, b n := by
          apply Finset.sum_congr rfl
          intro n hn
          have h := (Finset.mem_Icc.mp hn).1
          simp [b, show n ≠ 0 by omega]
        _ ≤ _ := ENNReal.sum_le_tsum (Finset.Icc 1 N)

/-- Gallagher's hybrid large sieve for the genuine twists of an arbitrary absolutely convergent
Dirichlet series. The constant is absolute and the q/φ(q) and (n+Q²T) weights are both retained.
The extended nonnegative real right side has its usual meaning even for infinite weighted energy. -/
theorem hybrid_large_sieve_LSeries :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℂ,
      (Summable fun n => ‖a n‖) →
      ENNReal.ofReal (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-T) T, ‖LSeries (fun n => a n * χ (n : ZMod q)) (t * Complex.I)‖ ^ 2) ≤
        ENNReal.ofReal C * ∑' n : ℕ, if n = 0 then 0 else
          ENNReal.ofReal (((n : ℝ) + (Q : ℝ) ^ 2 * T) * ‖a n‖ ^ 2) := by
  obtain ⟨C, hC, hs⟩ := hybrid_multiplicative_large_sieve
  refine ⟨C, hC, ?_⟩
  intro Q hQ T hT a ha
  have hT0 : 0 ≤ T := by linarith
  exact hybrid_LSeries_of_polynomial_bound Q T a ha
    (fun q => q / q.totient) (fun n => (n:ℝ)+(Q:ℝ)^2*T)
    (fun _ => by positivity) C hC.le (fun N => hs N Q hQ T hT a)

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
