import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Piltz Divisor `L`-Series, Parametric Bochner–Abel Laurent Continuation, and the Lindelöf Reduction

For `k : ℕ`, let `d_k(n)` (`piltzDivisor k n`) denote the `k`-fold Piltz divisor function counting
ordered factorizations `n = m₁ ⋯ m_k` of a positive integer `n` into `k` positive integers
(with `d_0(n) = δ_{n,1}` and `d_k(0) = 0`). Piltz (1881) posed the general divisor problem of
bounding the remainder

`Δ_{k, P}(N) = ∑_{n=1}^N d_k(n) - N P(log N)`

for the degree-`(k - 1)` residue polynomial `P = P_{k - 1}`, conjecturing
`Δ_{k, P}(N) = O_{k, ε}(N^{(k - 1)/(2k) + ε})` for every `k ≥ 2` and `ε > 0`.

This module establishes in pure-kernel Lean 4:
1. **Exact Dirichlet convolution and `ζ(s)^k` identity (`piltzDivisor_LSeries_eq_riemannZeta_pow`)**:
   `d_{k+1} = d_k ⍟ 1` on `ℕ`, `d_1(n) = 1` and `d_2(n) = |divisors n|` for `n ≥ 1`,
   `d_k(n) ≤ n^k`, and `L(d_k, s) = ζ(s)^k` on `{s : ℂ | 1 < s.re}` for all `k : ℕ`.
2. **Exact Laplace–Mellin logarithmic-power pole integrals (`integral_Ioi_log_pow_mul_neg_cpow`)**:
   `∫_{t > 1} (log t)^j t^{-s} dt = j! / (s - 1)^{j + 1}` for all `j : ℕ` and `1 < s.re`.
3. **Parametric Bochner–Abel Laurent continuation (`riemannZeta_pow_eq_laurent_add_remainder`)**:
   any discrete remainder bound `|Δ_{k, P}(N)| ≤ C N^β` with `0 < β < 1` analytically continues
   `ζ(s)^k - s ∑_{j=0}^{deg P} P.coeff j · j! / (s - 1)^{j + 1}` to `{s : ℂ | β < s.re ∧ s ≠ 1}`
   with uniform integral bound `O(1 / (s.re - β))`.
4. **Unconditional leading-coefficient uniqueness (`piltz_leading_coeff_eq_inv_factorial`)**:
   any polynomial `P` of degree `≤ k - 1` (`k ≥ 1`) achieving `|Δ_{k, P}(N)| = O(N^β)` (`β < 1`)
   necessarily has leading coefficient `P.coeff (k - 1) = 1 / (k - 1)!`.
5. **Unconditional Hardy–Littlewood–Titchmarsh reduction (`piltz_conjecture_implies_lindelofHypothesis`)**:
   because Piltz's exponent `(k - 1)/(2k) = 1/2 - 1/(2k)` lies strictly below `1/2` by `1/(2k)`,
   evaluating the continued identity at `s = 1/2 + i t` (`|t| ≥ 1`) bounds `‖ζ(1/2 + i t)‖ ≤ B_k |t|^{1/k}`
   and proves unconditionally that `PiltzDivisorConjecture → LindelofHypothesis`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ## Section 1: The `k`-fold Piltz divisor function and `L(d_k, s) = ζ(s)^k` -/

/-- The `k`-fold Piltz divisor function `d_k(n)`: `d_0(n) = δ_{n,1}` and, for `n ≥ 1`,
`d_{k+1}(n) = ∑_{(a, b) ∈ n.divisorsAntidiagonal} d_k(a)` (with `d_k(0) = 0`). -/
def piltzDivisor : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n =>
      if n = 0 then 0
      else ∑ p ∈ n.divisorsAntidiagonal, piltzDivisor k p.1

@[simp]
theorem piltzDivisor_zero_left (n : ℕ) :
    piltzDivisor 0 n = if n = 1 then 1 else 0 := rfl

@[simp]
theorem piltzDivisor_zero_right (k : ℕ) :
    piltzDivisor k 0 = 0 := by
  cases k <;> simp [piltzDivisor]

theorem piltzDivisor_succ_of_ne_zero (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    piltzDivisor (k + 1) n = ∑ p ∈ n.divisorsAntidiagonal, piltzDivisor k p.1 := by
  simp [piltzDivisor, hn]

theorem piltzDivisor_succ_eq_antidiagonal_sum (k n : ℕ) :
    piltzDivisor (k + 1) n = ∑ p ∈ n.divisorsAntidiagonal, piltzDivisor k p.1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [piltzDivisor]
  · exact piltzDivisor_succ_of_ne_zero k hn

@[simp]
theorem piltzDivisor_one_right (k : ℕ) :
    piltzDivisor k 1 = 1 := by
  induction k with
  | zero => simp [piltzDivisor]
  | succ k ih =>
      rw [piltzDivisor_succ_eq_antidiagonal_sum, Nat.divisorsAntidiagonal_one]
      simp [ih]

/-- `d_1(n) = 1` for every `n ≥ 1`. -/
theorem piltzDivisor_one_left {n : ℕ} (hn : n ≠ 0) :
    piltzDivisor 1 n = 1 := by
  rw [piltzDivisor_succ_of_ne_zero 0 hn]
  have hmem : ((1, n) : ℕ × ℕ) ∈ n.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨one_mul n, hn⟩
  rw [Finset.sum_eq_single (1, n)]
  · simp [piltzDivisor]
  · intro p hp hpne
    simp only [piltzDivisor_zero_left]
    split_ifs with h1
    · exfalso
      have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [h1, one_mul] at hmul
      apply hpne
      ext
      · exact h1
      · exact hmul
    · rfl
  · intro hnot
    exact absurd hmem hnot

/-- Bijection `p ↦ p.1` identifies `|n.divisorsAntidiagonal| = |n.divisors|` for `n ≠ 0`. -/
theorem card_divisorsAntidiagonal_eq_card_divisors {n : ℕ} (hn : n ≠ 0) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [Nat.mem_divisors]
    exact ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩, hn⟩
  · intro p₁ hp₁ p₂ hp₂ hfst
    have hp1_pos : 0 < p₁.1 :=
      Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hp₁).1
    have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
      calc
        p₁.1 * p₁.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        _ = p₂.1 * p₂.2 := (Nat.mem_divisorsAntidiagonal.mp hp₂).1.symm
        _ = p₁.1 * p₂.2 := by rw [hfst]
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp1_pos hmul)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(d, n / d), ?_, rfl⟩
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Nat.mul_div_cancel' hd.1, hn⟩

/-- `d_2(n) = |divisors n|` is the classical Dirichlet divisor function `τ(n)` for `n ≥ 1`. -/
theorem piltzDivisor_two_left {n : ℕ} (hn : n ≠ 0) :
    piltzDivisor 2 n = n.divisors.card := by
  rw [piltzDivisor_succ_of_ne_zero 1 hn]
  have hcongr :
      ∑ p ∈ n.divisorsAntidiagonal, piltzDivisor 1 p.1 =
        ∑ _p ∈ n.divisorsAntidiagonal, 1 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1
    exact piltzDivisor_one_left hp1
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
    card_divisorsAntidiagonal_eq_card_divisors hn]

/-- Elementary polynomial bound `d_k(n) ≤ n^k` valid for all `k, n : ℕ`. -/
theorem piltzDivisor_le_pow (k n : ℕ) :
    piltzDivisor k n ≤ n ^ k := by
  induction k generalizing n with
  | zero =>
      simp only [piltzDivisor_zero_left, pow_zero]
      split_ifs <;> omega
  | succ k ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [piltzDivisor_succ_of_ne_zero k hn]
        have hterm : ∀ p ∈ n.divisorsAntidiagonal, piltzDivisor k p.1 ≤ n ^ k := by
          intro p hp
          have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hdvd : p.1 ∣ n := ⟨p.2, hmul.symm⟩
          have hle : p.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
          exact (ih p.1).trans (Nat.pow_le_pow_left hle k)
        calc
          ∑ p ∈ n.divisorsAntidiagonal, piltzDivisor k p.1
              ≤ ∑ _p ∈ n.divisorsAntidiagonal, n ^ k := Finset.sum_le_sum hterm
          _ = n.divisorsAntidiagonal.card * n ^ k := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = n.divisors.card * n ^ k := by
              rw [card_divisorsAntidiagonal_eq_card_divisors hn]
          _ ≤ n * n ^ k := by
              have hsub : n.divisors ⊆ Finset.Icc 1 n := by
                intro d hd
                rw [Nat.mem_divisors] at hd
                rw [Finset.mem_Icc]
                exact ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hn),
                  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd.1⟩
              have hcard : n.divisors.card ≤ n := by
                calc
                  n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
                  _ = n := by simp
              exact Nat.mul_le_mul_right (n ^ k) hcard
          _ = n ^ (k + 1) := by rw [pow_succ']

/-- `d_0` cast to `ℂ` coincides with the Dirichlet convolution identity `LSeries.delta`. -/
theorem piltzDivisor_zero_complex_eq_delta :
    (fun n : ℕ => (piltzDivisor 0 n : ℂ)) = LSeries.delta := by
  ext n
  simp [piltzDivisor, LSeries.delta]

/-- `d_{k+1}` cast to `ℂ` is the Dirichlet convolution of `d_k` with the constant sequence `1`. -/
theorem piltzDivisor_succ_complex_eq_convolution (k : ℕ) :
    (fun n : ℕ => (piltzDivisor (k + 1) n : ℂ)) =
      LSeries.convolution (fun n : ℕ => (piltzDivisor k n : ℂ)) 1 := by
  ext n
  rw [LSeries.convolution_def, piltzDivisor_succ_eq_antidiagonal_sum]
  simp

/-- The Dirichlet series of `d_k` converges absolutely on the half-plane `1 < s.re`. -/
theorem piltzDivisor_LSeriesSummable (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (piltzDivisor k n : ℂ)) s := by
  induction k with
  | zero =>
      rw [piltzDivisor_zero_complex_eq_delta]
      refine summable_of_ne_finset_zero (s := ({1} : Finset ℕ)) fun n hn => ?_
      rw [Finset.mem_singleton] at hn
      simp [LSeries.term_delta, hn]
  | succ k ih =>
      rw [piltzDivisor_succ_complex_eq_convolution]
      exact ih.convolution (LSeriesSummable_one_iff.mpr hs)

/-- Exact Dirichlet series identity `L(d_k, s) = ζ(s)^k` on `1 < s.re` for all `k : ℕ`. -/
theorem piltzDivisor_LSeries_eq_riemannZeta_pow (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (piltzDivisor k n : ℂ)) s = (riemannZeta s) ^ k := by
  induction k with
  | zero =>
      rw [piltzDivisor_zero_complex_eq_delta, pow_zero]
      exact congr_fun LSeries_delta s
  | succ k ih =>
      have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s :=
        LSeriesSummable_one_iff.mpr hs
      rw [piltzDivisor_succ_complex_eq_convolution,
        LSeries_convolution' (piltzDivisor_LSeriesSummable k hs) hsum1,
        ih, LSeries_one_eq_riemannZeta hs, pow_succ]

/-! ## Section 2: Exact Laplace–Mellin Logarithmic-Power Pole Integrals -/

/-- Uniform elementary power-envelope bound `(log t)^j ≤ (j / ε + 1)^j * t^ε` for all
`j : ℕ`, `ε > 0`, and `t ≥ 1`, derived directly from `log u ≤ u - 1`. -/
theorem log_pow_le_rpow_of_pos (j : ℕ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 1 ≤ t) :
    (Real.log t) ^ j ≤ ((j : ℝ) / ε + 1) ^ j * t ^ ε := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [pow_zero, one_mul]
    exact Real.one_le_rpow ht hε.le
  · have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    set δ : ℝ := ε / (j : ℝ)
    have hδ_pos : 0 < δ := div_pos hε hj_pos
    have hrpow_pos : 0 < t ^ δ := Real.rpow_pos_of_pos ht_pos δ
    have hlog_rpow : δ * Real.log t ≤ t ^ δ := by
      have h1 : Real.log (t ^ δ) ≤ t ^ δ - 1 := Real.log_le_sub_one_of_pos hrpow_pos
      rw [Real.log_rpow ht_pos] at h1
      linarith
    have hlog_le : Real.log t ≤ ((j : ℝ) / ε + 1) * t ^ δ := by
      have h2 : Real.log t ≤ ((j : ℝ) / ε) * t ^ δ := by
        have hdiv : Real.log t ≤ t ^ δ / δ := (le_div_iff₀' hδ_pos).mpr hlog_rpow
        calc
          Real.log t ≤ t ^ δ / δ := hdiv
          _ = ((j : ℝ) / ε) * t ^ δ := by
              dsimp [δ]
              field_simp [hε.ne', hj_pos.ne']
      have h3 : ((j : ℝ) / ε) * t ^ δ ≤ ((j : ℝ) / ε + 1) * t ^ δ := by
        nlinarith [hrpow_pos.le]
      exact h2.trans h3
    calc
      (Real.log t) ^ j ≤ (((j : ℝ) / ε + 1) * t ^ δ) ^ j :=
          pow_le_pow_left₀ hlog_nonneg hlog_le j
      _ = ((j : ℝ) / ε + 1) ^ j * (t ^ δ) ^ j := mul_pow _ _ _
      _ = ((j : ℝ) / ε + 1) ^ j * t ^ ε := by
          congr 1
          rw [← Real.rpow_natCast (t ^ δ) j, ← Real.rpow_mul ht_pos.le]
          dsimp [δ]
          congr 1
          exact div_mul_cancel₀ ε hj_pos.ne'

/-- Integrability of `(log t)^j * t^{-s}` on `(1, ∞)` for every `j : ℕ` and `1 < s.re`. -/
theorem integrableOn_Ioi_log_pow_mul_neg_cpow (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => ((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
  set ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set C : ℝ := ((j : ℝ) / ε + 1) ^ j
  have hexp : ε - s.re < -1 := by dsimp [ε]; linarith
  have hdom : IntegrableOn (fun t : ℝ => C * t ^ (ε - s.re)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C
  have hcont : ContinuousOn (fun t : ℝ => ((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    have hc1 : ContinuousAt (fun x : ℝ => ((Real.log x : ℂ)) ^ j) t :=
      ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0)).pow j)
    have hc2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s)) t :=
      Complex.continuousAt_ofReal_cpow_const t (-s) (Or.inr ht0)
    exact (hc1.mul hc2).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := ht.out.le
  have ht_pos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1),
    Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.neg_re]
  calc
    (Real.log t) ^ j * t ^ (-s.re)
        ≤ (C * t ^ ε) * t ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (log_pow_le_rpow_of_pos j hε ht1)
          (Real.rpow_nonneg ht_pos.le (-s.re))
    _ = C * (t ^ ε * t ^ (-s.re)) := by ring
    _ = C * t ^ (ε - s.re) := by
        rw [← Real.rpow_add ht_pos, sub_eq_add_neg]

/-- Exact Laplace–Mellin pole formula: for every `j : ℕ` and `s : ℂ` with `1 < s.re`,
`∫_{t > 1} (log t)^j t^{-s} dt = j! / (s - 1)^{j + 1}`. -/
theorem integral_Ioi_log_pow_mul_neg_cpow (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ t : ℝ in Ioi (1 : ℝ), ((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s)) =
      (j.factorial : ℂ) / (s - 1) ^ (j + 1) := by
  have hs_sub_ne : s - 1 ≠ 0 := by
    intro h
    have hre : (s - 1).re = 0 := by rw [h, zero_re]
    rw [sub_re, one_re] at hre
    linarith
  have hns_ne : (-s : ℂ) ≠ -1 := by
    intro h
    apply hs_sub_ne
    linear_combination -h
  induction j with
  | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
      have hre : (-s).re < -1 := by rw [neg_re]; linarith
      rw [integral_Ioi_cpow_of_lt hre zero_lt_one]
      simp only [ofReal_one, one_cpow]
      have hneg : (-s + 1 : ℂ) = -(s - 1) := by ring
      rw [hneg]
      field_simp [hs_sub_ne]
      ring
  | succ j ih =>
      set g : ℝ → ℂ := fun t =>
        ((Real.log t : ℂ)) ^ (j + 1) * ((t : ℂ) ^ (-s + 1) / (-s + 1))
      set g' : ℝ → ℂ := fun t =>
        ((Real.log t : ℂ)) ^ (j + 1) * (t : ℂ) ^ (-s) -
          (((j + 1 : ℕ) : ℂ) / (s - 1)) * (((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s))
      have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt g (g' t) t := by
        intro t ht
        have ht_pos : 0 < t := zero_lt_one.trans_le ht
        have ht0 : t ≠ 0 := ht_pos.ne'
        have hu := ((Real.hasDerivAt_log ht0).ofReal_comp).pow (j + 1)
        have hv : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s + 1) / (-s + 1))
            ((t : ℂ) ^ (-s)) t :=
          hasDerivAt_ofReal_cpow_const' ht0 hns_ne
        have huv := hu.mul hv
        refine huv.congr_deriv ?_
        dsimp [g']
        have htc0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        have hcpow : (t : ℂ) ^ (-s + 1) = (t : ℂ) ^ (-s) * (t : ℂ) := by
          rw [Complex.cpow_add _ _ htc0, Complex.cpow_one]
        have hinv : ((t⁻¹ : ℝ) : ℂ) = (t : ℂ)⁻¹ := Complex.ofReal_inv t
        have hden : (-s + 1 : ℂ) = -(s - 1) := by ring
        rw [hcpow, hinv, hden]
        push_cast
        field_simp [htc0, hs_sub_ne]
        ring
      have hint_j1 : IntegrableOn
          (fun t : ℝ => ((Real.log t : ℂ)) ^ (j + 1) * (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_log_pow_mul_neg_cpow (j + 1) hs
      have hint_j : IntegrableOn
          (fun t : ℝ => (((j + 1 : ℕ) : ℂ) / (s - 1)) *
            (((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s))) (Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_log_pow_mul_neg_cpow j hs).const_mul _
      have hint_g' : IntegrableOn g' (Ioi (1 : ℝ)) := hint_j1.sub hint_j
      have htend : Tendsto g atTop (𝓝 (0 : ℂ)) := by
        set ε : ℝ := (s.re - 1) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        set C : ℝ := (((j + 1 : ℕ) : ℝ) / ε + 1) ^ (j + 1) / ‖-s + 1‖
        refine squeeze_zero_norm' (a := fun t : ℝ => C * t ^ (-ε)) ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          have ht_pos : 0 < t := zero_lt_one.trans_le ht
          dsimp [g, C]
          rw [norm_mul, norm_div, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_nonneg ht),
            Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
          have hre_add : (-s + 1).re = 1 - s.re := by simp [add_re, neg_re, sub_eq_neg_add]
          rw [hre_add]
          have hlog := log_pow_le_rpow_of_pos (j + 1) hε ht
          have hmul :
              (Real.log t) ^ (j + 1) * (t ^ (1 - s.re) / ‖-s + 1‖) ≤
                ((((j + 1 : ℕ) : ℝ) / ε + 1) ^ (j + 1) * t ^ ε) *
                  (t ^ (1 - s.re) / ‖-s + 1‖) :=
            mul_le_mul_of_nonneg_right hlog
              (div_nonneg (Real.rpow_nonneg ht_pos.le _) (norm_nonneg _))
          refine hmul.trans_eq ?_
          have hexp : ε + (1 - s.re) = -ε := by dsimp [ε]; ring
          calc
            ((((j + 1 : ℕ) : ℝ) / ε + 1) ^ (j + 1) * t ^ ε) * (t ^ (1 - s.re) / ‖-s + 1‖)
                = ((((j + 1 : ℕ) : ℝ) / ε + 1) ^ (j + 1) / ‖-s + 1‖) *
                    (t ^ ε * t ^ (1 - s.re)) := by ring
            _ = ((((j + 1 : ℕ) : ℝ) / ε + 1) ^ (j + 1) / ‖-s + 1‖) * t ^ (-ε) := by
                rw [← Real.rpow_add ht_pos, hexp]
        · simpa using (tendsto_rpow_neg_atTop hε).const_mul C
      have hg1 : g 1 = 0 := by
        dsimp [g]
        simp [Real.log_one]
      have hibp : ∫ t in Ioi (1 : ℝ), g' t = 0 - g 1 :=
        integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g' htend
      rw [hg1, sub_zero] at hibp
      have hsub :
          (∫ t in Ioi (1 : ℝ), g' t) =
            (∫ t in Ioi (1 : ℝ), ((Real.log t : ℂ)) ^ (j + 1) * (t : ℂ) ^ (-s)) -
              (((j + 1 : ℕ) : ℂ) / (s - 1)) *
                (∫ t in Ioi (1 : ℝ), ((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s)) := by
        dsimp [g']
        rw [MeasureTheory.integral_sub hint_j1 hint_j, MeasureTheory.integral_const_mul]
      rw [hsub] at hibp
      have heq := sub_eq_zero.mp hibp
      rw [heq, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [hs_sub_ne]
      ring

/-! ## Section 3: Parametric Bochner–Abel Laurent Continuation of `ζ(s)^k` -/

/-- The discrete summatory Piltz divisor function `D_k(N) = ∑_{n=1}^N d_k(n)`. -/
def piltzSummatory (k N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (piltzDivisor k n : ℝ)

/-- Piltz's discrete remainder `Δ_{k, P}(N) = D_k(N) - N · P(log N)`. -/
noncomputable def piltzDiscreteRemainder (k : ℕ) (P : Polynomial ℝ) (N : ℕ) : ℝ :=
  piltzSummatory k N - (N : ℝ) * P.eval (Real.log (N : ℝ))

/-- Continuous-variable Piltz remainder `Δ^*_{k, P}(t) = D_k(⌊t⌋₊) - t · P(log t)` on `[1, ∞)`. -/
noncomputable def piltzContRemainder (k : ℕ) (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  piltzSummatory k ⌊t⌋₊ - t * P.eval (Real.log t)

/-- The formal Laurent principal part at `s = 1` attached to a candidate residue polynomial `P`:
`s · ∑_{j=0}^{deg P} P.coeff j · j! / (s - 1)^{j + 1}`. -/
noncomputable def piltzLaurentPrincipalPart (P : Polynomial ℝ) (s : ℂ) : ℂ :=
  s * ∑ j ∈ Finset.range (P.natDegree + 1),
    (P.coeff j : ℂ) * ((j.factorial : ℂ) / (s - 1) ^ (j + 1))

/-- The Bochner–Abel remainder integral `I_{k, P}(s) = ∫_{t > 1} Δ^*_{k, P}(t) t^{-(s + 1)} dt`. -/
noncomputable def piltzRemainderIntegral (k : ℕ) (P : Polynomial ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi (1 : ℝ), (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))

/-- Elementary mean-value bound `a^j - b^j ≤ j · a^{j - 1} · (a - b)` for `0 ≤ b ≤ a`. -/
theorem pow_sub_pow_le_mul_pow_pred :
    ∀ (j : ℕ) {a b : ℝ}, 0 ≤ b → b ≤ a → a ^ j - b ^ j ≤ (j : ℝ) * a ^ (j - 1) * (a - b)
  | 0, _, _, _, _ => by simp
  | 1, a, b, _, _ => by simp
  | j + 2, a, b, hb, hba => by
      have ha : 0 ≤ a := hb.trans hba
      have ih := pow_sub_pow_le_mul_pow_pred (j + 1) hb hba
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hdecomp :
          a ^ (j + 2) - b ^ (j + 2) =
            a ^ (j + 1) * (a - b) + b * (a ^ (j + 1) - b ^ (j + 1)) := by ring
      have hsub_nonneg : 0 ≤ a ^ (j + 1) - b ^ (j + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hb hba (j + 1))
      have h1 : b * (a ^ (j + 1) - b ^ (j + 1)) ≤ a * (((j + 1 : ℕ) : ℝ) * a ^ j * (a - b)) := by
        calc
          b * (a ^ (j + 1) - b ^ (j + 1))
              ≤ a * (a ^ (j + 1) - b ^ (j + 1)) :=
              mul_le_mul_of_nonneg_right hba hsub_nonneg
          _ ≤ a * (((j + 1 : ℕ) : ℝ) * a ^ j * (a - b)) :=
              mul_le_mul_of_nonneg_left ih ha
      rw [hdecomp]
      calc
        a ^ (j + 1) * (a - b) + b * (a ^ (j + 1) - b ^ (j + 1))
            ≤ a ^ (j + 1) * (a - b) + a * (((j + 1 : ℕ) : ℝ) * a ^ j * (a - b)) :=
            add_le_add_right h1 _
        _ = ((j + 2 : ℕ) : ℝ) * a ^ (j + 1) * (a - b) := by
            push_cast
            rw [pow_succ a j]
            ring

/-- Monomial floor-to-continuous variation bound: for every `j : ℕ`, `β > 0`, and `t ≥ 1`,
`|t (log t)^j - ⌊t⌋₊ (log ⌊t⌋₊)^j| ≤ B_{j, β} t^β` with an explicit positive constant `B_{j, β}`. -/
theorem abs_mul_log_pow_sub_floor_le (j : ℕ) {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 1 ≤ t) :
    |t * (Real.log t) ^ j - (⌊t⌋₊ : ℝ) * (Real.log (⌊t⌋₊ : ℝ)) ^ j| ≤
      (((j : ℝ) / β + 1) ^ j + (j : ℝ) * (((j - 1 : ℕ) : ℝ) / β + 1) ^ (j - 1)) * t ^ β := by
  set m : ℕ := ⌊t⌋₊
  have hm_ge : 1 ≤ m := Nat.le_floor (by simpa using ht : ((1 : ℕ) : ℝ) ≤ t)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm1
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hmt : (m : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
  have htm1 : t ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog_le : Real.log (m : ℝ) ≤ Real.log t := Real.log_le_log hm_pos hmt
  have hnonneg : 0 ≤ t * (Real.log t) ^ j - (m : ℝ) * (Real.log (m : ℝ)) ^ j := by
    have hp : (Real.log (m : ℝ)) ^ j ≤ (Real.log t) ^ j :=
      pow_le_pow_left₀ hlog_m_nonneg hlog_le j
    nlinarith [pow_nonneg (Real.log_nonneg ht) j]
  rw [abs_of_nonneg hnonneg]
  have hsplit :
      t * (Real.log t) ^ j - (m : ℝ) * (Real.log (m : ℝ)) ^ j =
        (t - (m : ℝ)) * (Real.log t) ^ j +
          (m : ℝ) * ((Real.log t) ^ j - (Real.log (m : ℝ)) ^ j) := by ring
  have hpart1 : (t - (m : ℝ)) * (Real.log t) ^ j ≤ ((j : ℝ) / β + 1) ^ j * t ^ β := by
    have htm_le : t - (m : ℝ) ≤ 1 := by linarith
    have h1 : (t - (m : ℝ)) * (Real.log t) ^ j ≤ 1 * (Real.log t) ^ j :=
      mul_le_mul_of_nonneg_right htm_le (pow_nonneg (Real.log_nonneg ht) j)
    rw [one_mul] at h1
    exact h1.trans (log_pow_le_rpow_of_pos j hβ ht)
  have hlog_diff : Real.log t - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    rw [← Real.log_div ht_pos.ne' hm_pos.ne']
    have hdiv_pos : 0 < t / (m : ℝ) := div_pos ht_pos hm_pos
    have h1 : Real.log (t / (m : ℝ)) ≤ t / (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have h2 : t / (m : ℝ) - 1 ≤ 1 / (m : ℝ) := by
      rw [div_sub_one hm_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    exact h1.trans h2
  have hpart2 :
      (m : ℝ) * ((Real.log t) ^ j - (Real.log (m : ℝ)) ^ j) ≤
        (j : ℝ) * (((j - 1 : ℕ) : ℝ) / β + 1) ^ (j - 1) * t ^ β := by
    have hmv := pow_sub_pow_le_mul_pow_pred j hlog_m_nonneg hlog_le
    have hcoef_nonneg : 0 ≤ (j : ℝ) * (Real.log t) ^ (j - 1) :=
      mul_nonneg (Nat.cast_nonneg j) (pow_nonneg (Real.log_nonneg ht) _)
    have hmv2 :
        (Real.log t) ^ j - (Real.log (m : ℝ)) ^ j ≤
          (j : ℝ) * (Real.log t) ^ (j - 1) * (1 / (m : ℝ)) :=
      hmv.trans (mul_le_mul_of_nonneg_left hlog_diff hcoef_nonneg)
    have hmul_m :
        (m : ℝ) * ((Real.log t) ^ j - (Real.log (m : ℝ)) ^ j) ≤
          (j : ℝ) * (Real.log t) ^ (j - 1) := by
      calc
        (m : ℝ) * ((Real.log t) ^ j - (Real.log (m : ℝ)) ^ j)
            ≤ (m : ℝ) * ((j : ℝ) * (Real.log t) ^ (j - 1) * (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hmv2 hm_pos.le
        _ = (j : ℝ) * (Real.log t) ^ (j - 1) := by
            field_simp [hm_pos.ne']
    calc
      (m : ℝ) * ((Real.log t) ^ j - (Real.log (m : ℝ)) ^ j)
          ≤ (j : ℝ) * (Real.log t) ^ (j - 1) := hmul_m
      _ ≤ (j : ℝ) * ((((j - 1 : ℕ) : ℝ) / β + 1) ^ (j - 1) * t ^ β) :=
          mul_le_mul_of_nonneg_left (log_pow_le_rpow_of_pos (j - 1) hβ ht) (Nat.cast_nonneg j)
      _ = (j : ℝ) * (((j - 1 : ℕ) : ℝ) / β + 1) ^ (j - 1) * t ^ β := by ring
  rw [hsplit]
  calc
    (t - (m : ℝ)) * (Real.log t) ^ j + (m : ℝ) * ((Real.log t) ^ j - (Real.log (m : ℝ)) ^ j)
        ≤ ((j : ℝ) / β + 1) ^ j * t ^ β +
            (j : ℝ) * (((j - 1 : ℕ) : ℝ) / β + 1) ^ (j - 1) * t ^ β :=
        add_le_add hpart1 hpart2
    _ = (((j : ℝ) / β + 1) ^ j + (j : ℝ) * (((j - 1 : ℕ) : ℝ) / β + 1) ^ (j - 1)) * t ^ β := by
        ring

/-- Discrete Piltz remainder bounds `|Δ_{k, P}(N)| ≤ C N^β` (`β > 0`) lift cleanly to
continuous-variable remainder bounds `|Δ^*_{k, P}(t)| ≤ M t^β` for all `t ≥ 1`. -/
theorem abs_piltzContRemainder_le_of_discrete_bound
    {k : ℕ} {P : Polynomial ℝ} {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hdisc : ∀ N : ℕ, 1 ≤ N → |piltzDiscreteRemainder k P N| ≤ C * (N : ℝ) ^ β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 1 ≤ t → |piltzContRemainder k P t| ≤ M * t ^ β := by
  let B : ℕ → ℝ := fun j =>
    |P.coeff j| * (((j : ℝ) / β + 1) ^ j + (j : ℝ) * (((j - 1 : ℕ) : ℝ) / β + 1) ^ (j - 1))
  refine ⟨C + ∑ j ∈ Finset.range (P.natDegree + 1), B j, ?_, ?_⟩
  · refine add_nonneg hC (Finset.sum_nonneg fun j _ => ?_)
    dsimp [B]
    positivity
  · intro t ht
    set m : ℕ := ⌊t⌋₊
    have hm_ge : 1 ≤ m := Nat.le_floor (by simpa using ht : ((1 : ℕ) : ℝ) ≤ t)
    have hmt : (m : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
    have hdecomp :
        piltzContRemainder k P t =
          piltzDiscreteRemainder k P m -
            (t * P.eval (Real.log t) - (m : ℝ) * P.eval (Real.log (m : ℝ))) := by
      dsimp [piltzContRemainder, piltzDiscreteRemainder, m]
      ring
    have h1 : |piltzDiscreteRemainder k P m| ≤ C * t ^ β := by
      calc
        |piltzDiscreteRemainder k P m| ≤ C * (m : ℝ) ^ β := hdisc m hm_ge
        _ ≤ C * t ^ β :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg m) hmt hβ.le) hC
    have hpoly :
        t * P.eval (Real.log t) - (m : ℝ) * P.eval (Real.log (m : ℝ)) =
          ∑ j ∈ Finset.range (P.natDegree + 1),
            P.coeff j * (t * (Real.log t) ^ j - (m : ℝ) * (Real.log (m : ℝ)) ^ j) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 :
        |t * P.eval (Real.log t) - (m : ℝ) * P.eval (Real.log (m : ℝ))| ≤
          (∑ j ∈ Finset.range (P.natDegree + 1), B j) * t ^ β := by
      rw [hpoly]
      calc
        |∑ j ∈ Finset.range (P.natDegree + 1),
            P.coeff j * (t * (Real.log t) ^ j - (m : ℝ) * (Real.log (m : ℝ)) ^ j)|
            ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
                |P.coeff j * (t * (Real.log t) ^ j - (m : ℝ) * (Real.log (m : ℝ)) ^ j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), B j * t ^ β := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            dsimp [B]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (abs_mul_log_pow_sub_floor_le j hβ ht) (abs_nonneg _)
        _ = (∑ j ∈ Finset.range (P.natDegree + 1), B j) * t ^ β := by
            rw [← Finset.sum_mul]
    rw [hdecomp]
    calc
      |piltzDiscreteRemainder k P m -
          (t * P.eval (Real.log t) - (m : ℝ) * P.eval (Real.log (m : ℝ)))|
          ≤ |piltzDiscreteRemainder k P m| +
              |t * P.eval (Real.log t) - (m : ℝ) * P.eval (Real.log (m : ℝ))| :=
          abs_sub _ _
      _ ≤ C * t ^ β + (∑ j ∈ Finset.range (P.natDegree + 1), B j) * t ^ β :=
          add_le_add h1 h2
      _ = (C + ∑ j ∈ Finset.range (P.natDegree + 1), B j) * t ^ β := by ring

/-- `piltzContRemainder k P` is `AEStronglyMeasurable` on `(1, ∞)`. -/
theorem aestronglyMeasurable_piltzContRemainder (k : ℕ) (P : Polynomial ℝ) :
    AEStronglyMeasurable (fun t : ℝ => (piltzContRemainder k P t : ℂ))
      (volume.restrict (Ioi (1 : ℝ))) := by
  have hm_floor : Measurable (fun t : ℝ => piltzSummatory k ⌊t⌋₊) :=
    (Measurable.of_discrete (f := piltzSummatory k)).comp Nat.measurable_floor
  have hcont_poly : ContinuousOn (fun t : ℝ => t * P.eval (Real.log t)) (Ioi (1 : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    exact (continuousAt_id.mul (P.continuous.continuousAt.comp (Real.continuousAt_log ht0))).continuousWithinAt
  have hreal : AEStronglyMeasurable (piltzContRemainder k P) (volume.restrict (Ioi (1 : ℝ))) :=
    hm_floor.aestronglyMeasurable.sub (hcont_poly.aestronglyMeasurable measurableSet_Ioi)
  exact Complex.continuous_ofReal.comp_aestronglyMeasurable hreal

/-- Under `|Δ^*_{k, P}(t)| ≤ M t^β` (`t ≥ 1`), the remainder integrand is integrable on `(1, ∞)`
for every `s : ℂ` with `β < s.re`, and `‖I_{k, P}(s)‖ ≤ M / (s.re - β)`. -/
theorem integrableOn_and_norm_piltzRemainderIntegral_le
    {k : ℕ} {P : Polynomial ℝ} {β M : ℝ}
    (hcont : ∀ t : ℝ, 1 ≤ t → |piltzContRemainder k P t| ≤ M * t ^ β)
    {s : ℂ} (hs : β < s.re) :
    IntegrableOn (fun t : ℝ => (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) ∧
      ‖piltzRemainderIntegral k P s‖ ≤ M / (s.re - β) := by
  have hexp : β - s.re - 1 < -1 := by linarith
  have hdom : IntegrableOn (fun t : ℝ => M * t ^ (β - s.re - 1)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul M
  have hcpow_cont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi (1 : ℝ))) :=
    (aestronglyMeasurable_piltzContRemainder k P).mul
      (hcpow_cont.aestronglyMeasurable measurableSet_Ioi)
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖(piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ M * t ^ (β - s.re - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := ht.out.le
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp [neg_re, add_re]; ring
    rw [hre]
    calc
      |piltzContRemainder k P t| * t ^ (-s.re - 1)
          ≤ (M * t ^ β) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hcont t ht1) (Real.rpow_nonneg ht_pos.le _)
      _ = M * (t ^ β * t ^ (-s.re - 1)) := by ring
      _ = M * t ^ (β - s.re - 1) := by
          rw [← Real.rpow_add ht_pos]
          ring_nf
  have hint : IntegrableOn
      (fun t : ℝ => (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    hdom.mono' hmeas hbound
  refine ⟨hint, ?_⟩
  dsimp [piltzRemainderIntegral]
  calc
    ‖∫ t : ℝ in Ioi (1 : ℝ), (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t : ℝ in Ioi (1 : ℝ), ‖(piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi (1 : ℝ), M * t ^ (β - s.re - 1) :=
        integral_mono_ae hint.norm hdom hbound
    _ = M * ∫ t : ℝ in Ioi (1 : ℝ), t ^ (β - s.re - 1) :=
        MeasureTheory.integral_const_mul M _
    _ = M / (s.re - β) := by
        rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
        have hden : β - s.re - 1 + 1 = -(s.re - β) := by ring
        have hne : s.re - β ≠ 0 := by linarith
        rw [hden]
        field_simp [hne]

/-- Under `|Δ^*_{k, P}(t)| ≤ M t^β` (`t ≥ 1`), the Bochner–Abel remainder integral
`piltzRemainderIntegral k P` is complex-differentiable at every `s₀` with `β < s₀.re`. -/
theorem differentiableAt_piltzRemainderIntegral
    {k : ℕ} {P : Polynomial ℝ} {β M : ℝ} (hM : 0 ≤ M)
    (hcont : ∀ t : ℝ, 1 ≤ t → |piltzContRemainder k P t| ≤ M * t ^ β)
    {s₀ : ℂ} (hs₀ : β < s₀.re) :
    DifferentiableAt ℂ (piltzRemainderIntegral k P) s₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    (piltzContRemainder k P t : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1))
  set σ : ℝ := (β + s₀.re) / 2
  set δ : ℝ := (s₀.re - β) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ_lt : σ < s₀.re := by dsimp [σ]; linarith
  let V : Set ℂ := {s : ℂ | σ < s.re}
  have hV_nhds : V ∈ 𝓝 s₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσ_lt
  have hF_meas_all : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := by
    intro s
    have hcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
        (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
    exact (aestronglyMeasurable_piltzContRemainder k P).mul
      (hcpow.aestronglyMeasurable measurableSet_Ioi)
  have hF_int : Integrable (F s₀) μ :=
    (integrableOn_and_norm_piltzRemainderIntegral_le hcont hs₀).1
  have hlog_meas : AEStronglyMeasurable (fun t : ℝ => Complex.log (t : ℂ) * (-1)) μ := by
    have hlog_cont : ContinuousOn (fun t : ℝ => ((Real.log t : ℂ) * (-1))) (Ioi (1 : ℝ)) := by
      intro t ht
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (zero_lt_one.trans ht).ne')).mul continuousAt_const).continuousWithinAt
    refine (hlog_cont.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Complex.ofReal_log (zero_le_one.trans ht.out.le)]
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have heq : F' s₀ = fun t => F s₀ t * (Complex.log (t : ℂ) * (-1)) := by
      ext t; dsimp [F', F]; ring
    rw [heq]
    exact (hF_meas_all s₀).mul hlog_meas
  let bound : ℝ → ℝ := fun t => M * ((1 : ℝ) / δ + 1) * t ^ (-1 - δ)
  have hexp_bound : -1 - δ < -1 := by linarith
  have hbound_int : Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt hexp_bound zero_lt_one).const_mul (M * ((1 : ℝ) / δ + 1))
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ V, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hsV
    have ht1 : 1 ≤ t := ht.out.le
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hσ_s : σ < s.re := hsV
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
      ← Complex.ofReal_log ht_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1)]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp [neg_re, add_re]; ring
    rw [hre]
    have h1 : |piltzContRemainder k P t| ≤ M * t ^ β := hcont t ht1
    have h2 : t ^ (-s.re - 1) ≤ t ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have h3 : Real.log t ≤ ((1 : ℝ) / δ + 1) * t ^ δ := by
      simpa using log_pow_le_rpow_of_pos 1 hδ ht1
    have hmul12 :
        |piltzContRemainder k P t| * (t ^ (-s.re - 1) * Real.log t) ≤
          (M * t ^ β) * (t ^ (-σ - 1) * (((1 : ℝ) / δ + 1) * t ^ δ)) := by
      refine mul_le_mul h1 ?_ (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.log_nonneg ht1))
        (mul_nonneg hM (Real.rpow_nonneg ht_pos.le _))
      exact mul_le_mul h2 h3 (Real.log_nonneg ht1) (Real.rpow_nonneg ht_pos.le _)
    rw [mul_assoc] at hmul12
    refine hmul12.trans_eq ?_
    have hexp_eq : β + (-σ - 1) + δ = -1 - δ := by
      dsimp [σ, δ]
      ring
    calc
      M * (t ^ β * (t ^ (-σ - 1) * (((1 : ℝ) / δ + 1) * t ^ δ)))
          = M * ((1 : ℝ) / δ + 1) * (t ^ β * t ^ (-σ - 1) * t ^ δ) := by ring
      _ = M * ((1 : ℝ) / δ + 1) * t ^ (-1 - δ) := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, hexp_eq]
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ V, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have htc0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hlin := ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hcp := (hlin.const_cpow (Or.inl htc0)).const_mul (piltzContRemainder k P t : ℂ)
    exact hcp
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hV_nhds (Eventually.of_forall hF_meas_all) hF_int hF'_meas h_bound hbound_int h_diff
  exact hmain.2.differentiableAt

/-- Polynomial Laplace–Mellin main-term integral on `1 < s.re`:
`∫_{t > 1} (t · P(log t)) t^{-(s + 1)} dt = ∑_{j=0}^{deg P} P.coeff j · j! / (s - 1)^{j + 1}`. -/
theorem integral_Ioi_mul_poly_log_mul_neg_succ_cpow (P : Polynomial ℝ) {s : ℂ} (hs : 1 < s.re) :
    (∫ t : ℝ in Ioi (1 : ℝ), ((t * P.eval (Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        (P.coeff j : ℂ) * ((j.factorial : ℂ) / (s - 1) ^ (j + 1)) := by
  have hcongr :
      EqOn
        (fun t : ℝ => ((t * P.eval (Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
        (fun t : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
          (P.coeff j : ℂ) * (((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s)))
        (Ioi (1 : ℝ)) := by
    intro t ht
    have htc0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hcpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      have h1 : (-(s + 1) : ℂ) = -s + (-1) := by ring
      rw [h1, Complex.cpow_add _ _ htc0, Complex.cpow_neg_one]
      field_simp [htc0]
    dsimp only
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      (t : ℂ) * ((P.coeff j : ℂ) * (Real.log t : ℂ) ^ j) * (t : ℂ) ^ (-(s + 1))
          = (P.coeff j : ℂ) * ((Real.log t : ℂ) ^ j * ((t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by ring
      _ = (P.coeff j : ℂ) * ((Real.log t : ℂ) ^ j * (t : ℂ) ^ (-s)) := by rw [hcpow]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_finsetSum _ fun j _ =>
      (integrableOn_Ioi_log_pow_mul_neg_cpow j hs).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul, integral_Ioi_log_pow_mul_neg_cpow j hs]

/-- Exact Laurent-plus-remainder representation of `ζ(s)^k` on the far right half-plane
`(k + 1 : ℝ) < s.re`. -/
theorem riemannZeta_pow_eq_laurent_add_remainder_of_large_re
    {k : ℕ} {P : Polynomial ℝ} {β M : ℝ} (hβ1 : β < 1)
    (hcont : ∀ t : ℝ, 1 ≤ t → |piltzContRemainder k P t| ≤ M * t ^ β)
    {s : ℂ} (hs : ((k + 1 : ℕ) : ℝ) < s.re) :
    (riemannZeta s) ^ k = piltzLaurentPrincipalPart P s + s * piltzRemainderIntegral k P s := by
  have hs1 : 1 < s.re := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact hk1.trans_lt hs
  have hsβ : β < s.re := hβ1.trans hs1
  rw [← piltzDivisor_LSeries_eq_riemannZeta_pow k hs1]
  have hO :
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (piltzDivisor k n : ℂ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ ((k + 1 : ℕ) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, piltzDivisor k n ≤ N ^ (k + 1) := by
      calc
        ∑ n ∈ Finset.Icc 1 N, piltzDivisor k n
            ≤ ∑ n ∈ Finset.Icc 1 N, n ^ k :=
            Finset.sum_le_sum fun n _ => piltzDivisor_le_pow k n
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, N ^ k :=
            Finset.sum_le_sum fun n hn => Nat.pow_le_pow_left (Finset.mem_Icc.mp hn).2 k
        _ = N * N ^ k := by simp
        _ = N ^ (k + 1) := by rw [pow_succ']
    have hcast :
        (∑ n ∈ Finset.Icc 1 N, (piltzDivisor k n : ℂ)) =
          (((∑ n ∈ Finset.Icc 1 N, piltzDivisor k n : ℕ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), one_mul,
      Real.rpow_natCast]
    exact_mod_cast hsum_le
  have hLS := LSeries_eq_mul_integral (fun n : ℕ => (piltzDivisor k n : ℂ))
    (Nat.cast_nonneg (k + 1)) hs (piltzDivisor_LSeriesSummable k hs1) hO
  rw [hLS]
  have hint_main : IntegrableOn
      (fun t : ℝ => ((t * P.eval (Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
    have hcongr :
        EqOn
          (fun t : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
            (P.coeff j : ℂ) * (((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s)))
          (fun t : ℝ => ((t * P.eval (Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (Ioi (1 : ℝ)) := by
      intro t ht
      have htc0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have hcpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
        have h1 : (-(s + 1) : ℂ) = -s + (-1) := by ring
        rw [h1, Complex.cpow_add _ _ htc0, Complex.cpow_neg_one]
        field_simp [htc0]
      dsimp only
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hcpow]; ring
    have hsum_int : IntegrableOn
        (fun t : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
          (P.coeff j : ℂ) * (((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s))) (Ioi (1 : ℝ)) :=
      integrable_finsetSum _ fun j _ =>
        (integrableOn_Ioi_log_pow_mul_neg_cpow j hs1).const_mul _
    exact hsum_int.congr_fun hcongr measurableSet_Ioi
  have hint_rem : IntegrableOn
      (fun t : ℝ => (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    (integrableOn_and_norm_piltzRemainderIntegral_le hcont hsβ).1
  have hsplit :
      (fun t : ℝ => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (piltzDivisor k n : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
        (fun t : ℝ =>
          ((t * P.eval (Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) +
            (piltzContRemainder k P t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    ext t
    have hsum_eq :
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (piltzDivisor k n : ℂ)) =
          ((piltzSummatory k ⌊t⌋₊ : ℝ) : ℂ) := by
      dsimp [piltzSummatory]; push_cast; rfl
    rw [hsum_eq]
    dsimp [piltzContRemainder]
    push_cast
    ring
  rw [hsplit, MeasureTheory.integral_add hint_main hint_rem,
    integral_Ioi_mul_poly_log_mul_neg_succ_cpow P hs1]
  dsimp [piltzLaurentPrincipalPart, piltzRemainderIntegral]
  ring

/-- `piltzLaurentPrincipalPart P` is complex-differentiable at every `s ≠ 1`. -/
theorem differentiableAt_piltzLaurentPrincipalPart (P : Polynomial ℝ) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (piltzLaurentPrincipalPart P) s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  unfold piltzLaurentPrincipalPart
  refine differentiableAt_id.mul ?_
  refine DifferentiableAt.fun_sum fun j _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact (differentiableAt_const _).div ((differentiableAt_id.sub (differentiableAt_const 1)).pow _)
    (pow_ne_zero _ hsub)

/-- **Parametric Bochner–Abel Laurent continuation of `ζ(s)^k`**:
Given any discrete Piltz remainder bound `|Δ_{k, P}(N)| ≤ C N^β` with `0 < β < 1`, there exists
`M ≥ 0` such that on the entire punctured half-plane `{s : ℂ | β < s.re ∧ s ≠ 1}`,
`ζ(s)^k = piltzLaurentPrincipalPart P s + s * piltzRemainderIntegral k P s`
with uniform remainder bound `‖piltzRemainderIntegral k P s‖ ≤ M / (s.re - β)`. -/
theorem riemannZeta_pow_eq_laurent_add_remainder
    {k : ℕ} {P : Polynomial ℝ} {β C : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hdisc : ∀ N : ℕ, 1 ≤ N → |piltzDiscreteRemainder k P N| ≤ C * (N : ℝ) ^ β) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ s : ℂ, β < s.re → s ≠ 1 →
        (riemannZeta s) ^ k = piltzLaurentPrincipalPart P s + s * piltzRemainderIntegral k P s ∧
          ‖piltzRemainderIntegral k P s‖ ≤ M / (s.re - β) := by
  obtain ⟨M, hM, hcont⟩ := abs_piltzContRemainder_le_of_discrete_bound hβ0 hC hdisc
  refine ⟨M, hM, ?_⟩
  let lhs : ℂ → ℂ := fun s => (riemannZeta s) ^ k
  let rhs : ℂ → ℂ := fun s => piltzLaurentPrincipalPart P s + s * piltzRemainderIntegral k P s
  have hdiff_lhs : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ lhs s := fun s hs =>
    (differentiableAt_riemannZeta hs).pow k
  have hdiff_rhs : ∀ s : ℂ, β < s.re → s ≠ 1 → DifferentiableAt ℂ rhs s := fun s hsβ hs1 =>
    (differentiableAt_piltzLaurentPrincipalPart P hs1).add
      (differentiableAt_id.mul (differentiableAt_piltzRemainderIntegral hM hcont hsβ))
  -- Upper quarter-plane U_+ = {s | β < s.re ∧ 0 < s.im}
  let Upos : Set ℂ := {s : ℂ | β < s.re ∧ 0 < s.im}
  have hUpos_open : IsOpen Upos :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUpos_conv : Convex ℝ Upos := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_smul, zero_add] at hab ⊢
      rw [hab, one_smul]
      exact hy
    · refine ⟨?_, ?_⟩
      · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        have h1 : a * β < a * x.re := mul_lt_mul_of_pos_left hx.1 ha'
        have h2 : b * β ≤ b * y.re := mul_le_mul_of_nonneg_left hy.1.le hb
        linarith [show a * β + b * β = β by nlinarith]
      · simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        have h1 : 0 < a * x.im := mul_pos ha' hx.2
        have h2 : 0 ≤ b * y.im := mul_nonneg hb hy.2.le
        linarith
  have hUpos_eq : EqOn lhs rhs Upos := by
    have hne1 : ∀ s ∈ Upos, s ≠ 1 := by
      intro s hs h1
      have : s.im = 0 := by rw [h1, one_im]
      linarith [hs.2]
    have hdiff_on_l : DifferentiableOn ℂ lhs Upos := fun s hs =>
      (hdiff_lhs s (hne1 s hs)).differentiableWithinAt
    have hdiff_on_r : DifferentiableOn ℂ rhs Upos := fun s hs =>
      (hdiff_rhs s hs.1 (hne1 s hs)).differentiableWithinAt
    have hana_l : AnalyticOnNhd ℂ lhs Upos := hdiff_on_l.analyticOnNhd hUpos_open
    have hana_r : AnalyticOnNhd ℂ rhs Upos := hdiff_on_r.analyticOnNhd hUpos_open
    let z₀ : ℂ := ((k + 2 : ℕ) : ℂ) + Complex.I
    have hz₀_mem : z₀ ∈ Upos := by
      refine ⟨?_, ?_⟩
      · simp only [z₀, add_re, natCast_re, I_re, add_zero]
        have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        linarith
      · simp [z₀]
    have hev : lhs =ᶠ[𝓝 z₀] rhs := by
      have hz₀_re : ((k + 1 : ℕ) : ℝ) < z₀.re := by
        simp only [z₀, add_re, natCast_re, I_re, add_zero]
        exact_mod_cast (by omega : k + 1 < k + 2)
      have hW : {s : ℂ | ((k + 1 : ℕ) : ℝ) < s.re} ∈ 𝓝 z₀ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_re
      filter_upwards [hW] with s hs
      exact riemannZeta_pow_eq_laurent_add_remainder_of_large_re hβ1 hcont hs
    exact hana_l.eqOn_of_preconnected_of_eventuallyEq hana_r hUpos_conv.isPreconnected hz₀_mem hev
  -- Lower quarter-plane U_- = {s | β < s.re ∧ s.im < 0}
  let Uneg : Set ℂ := {s : ℂ | β < s.re ∧ s.im < 0}
  have hUneg_open : IsOpen Uneg :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUneg_conv : Convex ℝ Uneg := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_smul, zero_add] at hab ⊢
      rw [hab, one_smul]
      exact hy
    · refine ⟨?_, ?_⟩
      · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        have h1 : a * β < a * x.re := mul_lt_mul_of_pos_left hx.1 ha'
        have h2 : b * β ≤ b * y.re := mul_le_mul_of_nonneg_left hy.1.le hb
        linarith [show a * β + b * β = β by nlinarith]
      · simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        have h1 : a * x.im < 0 := mul_neg_of_pos_of_neg ha' hx.2
        have h2 : b * y.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy.2.le
        linarith
  have hUneg_eq : EqOn lhs rhs Uneg := by
    have hne1 : ∀ s ∈ Uneg, s ≠ 1 := by
      intro s hs h1
      have : s.im = 0 := by rw [h1, one_im]
      linarith [hs.2]
    have hdiff_on_l : DifferentiableOn ℂ lhs Uneg := fun s hs =>
      (hdiff_lhs s (hne1 s hs)).differentiableWithinAt
    have hdiff_on_r : DifferentiableOn ℂ rhs Uneg := fun s hs =>
      (hdiff_rhs s hs.1 (hne1 s hs)).differentiableWithinAt
    have hana_l : AnalyticOnNhd ℂ lhs Uneg := hdiff_on_l.analyticOnNhd hUneg_open
    have hana_r : AnalyticOnNhd ℂ rhs Uneg := hdiff_on_r.analyticOnNhd hUneg_open
    let z₀ : ℂ := ((k + 2 : ℕ) : ℂ) - Complex.I
    have hz₀_mem : z₀ ∈ Uneg := by
      refine ⟨?_, ?_⟩
      · simp only [z₀, sub_re, natCast_re, I_re, sub_zero]
        have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        linarith
      · simp [z₀]
    have hev : lhs =ᶠ[𝓝 z₀] rhs := by
      have hz₀_re : ((k + 1 : ℕ) : ℝ) < z₀.re := by
        simp only [z₀, sub_re, natCast_re, I_re, sub_zero]
        exact_mod_cast (by omega : k + 1 < k + 2)
      have hW : {s : ℂ | ((k + 1 : ℕ) : ℝ) < s.re} ∈ 𝓝 z₀ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_re
      filter_upwards [hW] with s hs
      exact riemannZeta_pow_eq_laurent_add_remainder_of_large_re hβ1 hcont hs
    exact hana_l.eqOn_of_preconnected_of_eventuallyEq hana_r hUneg_conv.isPreconnected hz₀_mem hev
  -- Combine U_+, U_-, and real axis {s.im = 0, s ≠ 1} via vertical limit from U_+
  intro s hsβ hs1
  refine ⟨?_, (integrableOn_and_norm_piltzRemainderIntegral_le hcont hsβ).2⟩
  rcases lt_trichotomy s.im 0 with him_neg | him_zero | him_pos
  · exact hUneg_eq ⟨hsβ, him_neg⟩
  · let seq : ℕ → ℂ := fun m => s + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hseq_tend : Tendsto seq atTop (𝓝 s) := by
      have hinv : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hinv_c : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hinv
      have hc : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        simpa using hinv_c.mul_const Complex.I
      simpa [seq] using tendsto_const_nhds.add hc
    have hseq_eq : ∀ m : ℕ, lhs (seq m) = rhs (seq m) := by
      intro m
      apply hUpos_eq
      refine ⟨?_, ?_⟩
      · simp [seq, hsβ]
      · simp only [seq, add_im, him_zero, zero_add, mul_im, ofReal_re, I_im, mul_one,
          ofReal_im, I_re, mul_zero, add_zero]
        positivity
    have hl_tend : Tendsto (lhs ∘ seq) atTop (𝓝 (lhs s)) :=
      (hdiff_lhs s hs1).continuousAt.tendsto.comp hseq_tend
    have hr_tend : Tendsto (rhs ∘ seq) atTop (𝓝 (rhs s)) :=
      (hdiff_rhs s hsβ hs1).continuousAt.tendsto.comp hseq_tend
    have hl_congr : Tendsto (rhs ∘ seq) atTop (𝓝 (lhs s)) :=
      hl_tend.congr fun m => hseq_eq m
    exact tendsto_nhds_unique hl_congr hr_tend
  · exact hUpos_eq ⟨hsβ, him_pos⟩

/-! ## Section 4: Leading-Coefficient Uniqueness and the Hardy–Littlewood–Titchmarsh Lindelöf Reduction -/

/-- **Unconditional leading-coefficient uniqueness for the Piltz residue polynomial**:
For any `k ≥ 1`, `0 < β < 1`, and any polynomial `P : ℝ[X]` of degree `≤ k - 1` achieving
`|D_k(N) - N P(log N)| ≤ C N^β` for all `N ≥ 1`, the `(k - 1)`-st coefficient of `P` is uniquely
determined by the residue `1` of `ζ(s)` at `s = 1`:
`P.coeff (k - 1) = 1 / (k - 1)!`. -/
theorem piltz_leading_coeff_eq_inv_factorial
    {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℝ} (hdeg : P.natDegree ≤ k - 1)
    {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hdisc : ∀ N : ℕ, 1 ≤ N → |piltzDiscreteRemainder k P N| ≤ C * (N : ℝ) ^ β) :
    P.coeff (k - 1) = 1 / ((k - 1).factorial : ℝ) := by
  obtain ⟨M, hM, hmain⟩ := riemannZeta_pow_eq_laurent_add_remainder hβ0 hβ1 hC hdisc
  have hLaurent_range :
      ∀ s : ℂ, piltzLaurentPrincipalPart P s =
        s * ∑ j ∈ Finset.range k,
          (P.coeff j : ℂ) * ((j.factorial : ℂ) / (s - 1) ^ (j + 1)) := by
    intro s
    unfold piltzLaurentPrincipalPart
    congr 1
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hjnot
    rw [Finset.mem_range, not_lt] at hjnot
    have hgt : P.natDegree < j := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  let s : ℕ → ℂ := fun m => (1 : ℂ) + (δ m : ℂ)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m => by dsimp [δ]; positivity
  have hδ_le_one : ∀ m : ℕ, δ m ≤ 1 := by
    intro m
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hδ_tend : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδc_tend : Tendsto (fun m : ℕ => (δ m : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hδ_tend
  have hs_tend : Tendsto s atTop (𝓝 (1 : ℂ)) := by
    simpa [s] using tendsto_const_nhds.add hδc_tend
  have hs_ne1 : ∀ m : ℕ, s m ≠ 1 := by
    intro m h
    have hsub : s m - 1 = 0 := sub_eq_zero.mpr h
    have : (δ m : ℂ) = 0 := by simpa [s] using hsub
    exact (hδ_pos m).ne' (Complex.ofReal_eq_zero.mp this)
  have hs_nhdsWithin : Tendsto s atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hs_tend, Eventually.of_forall fun m => Set.mem_compl_singleton_iff.mpr (hs_ne1 m)⟩
  have hlhs_tend :
      Tendsto (fun m : ℕ => ((δ m : ℂ)) ^ k * (riemannZeta (s m)) ^ k) atTop (𝓝 (1 : ℂ)) := by
    have hres : Tendsto (fun m : ℕ => ((s m - 1) * riemannZeta (s m)) ^ k) atTop (𝓝 ((1 : ℂ) ^ k)) :=
      (riemannZeta_residue_one.comp hs_nhdsWithin).pow k
    rw [one_pow] at hres
    refine hres.congr fun m => ?_
    rw [mul_pow]
    have hsub : s m - 1 = (δ m : ℂ) := by simp [s]
    rw [hsub]
  have hrem_tend :
      Tendsto (fun m : ℕ => ((δ m : ℂ)) ^ k * (s m * piltzRemainderIntegral k P (s m)))
        atTop (𝓝 (0 : ℂ)) := by
    refine squeeze_zero_norm' (a := fun m : ℕ => (δ m) ^ k * (2 * (M / (1 - β)))) ?_ ?_
    · refine Eventually.of_forall fun m => ?_
      have hsβ : β < (s m).re := by
        simp only [s, add_re, one_re, ofReal_re]
        linarith [hδ_pos m]
      have hrem_le := (hmain (s m) hsβ (hs_ne1 m)).2
      have hre_ge : 1 - β ≤ (s m).re - β := by
        simp only [s, add_re, one_re, ofReal_re]
        linarith [hδ_pos m]
      have hdiv_le : M / ((s m).re - β) ≤ M / (1 - β) :=
        div_le_div_of_nonneg_left hM (by linarith) hre_ge
      have hsm_norm : ‖s m‖ ≤ 2 := by
        calc
          ‖s m‖ = ‖(1 : ℂ) + (δ m : ℂ)‖ := rfl
          _ ≤ ‖(1 : ℂ)‖ + ‖(δ m : ℂ)‖ := norm_add_le _ _
          _ = 1 + δ m := by
              rw [norm_one, Complex.norm_real, Real.norm_of_nonneg (hδ_pos m).le]
          _ ≤ 2 := by linarith [hδ_le_one m]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hδ_pos m).le]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hδ_pos m).le k)
      exact mul_le_mul hsm_norm (hrem_le.trans hdiv_le) (norm_nonneg _) (by positivity)
    · have hk0 : k ≠ 0 := by omega
      have hpow0 : (0 : ℝ) ^ k = 0 := zero_pow hk0
      simpa [hpow0] using (hδ_tend.pow k).mul_const (2 * (M / (1 - β)))
  have hlaurent_tend :
      Tendsto (fun m : ℕ => ((δ m : ℂ)) ^ k * piltzLaurentPrincipalPart P (s m))
        atTop (𝓝 ((P.coeff (k - 1) : ℂ) * ((k - 1).factorial : ℂ))) := by
    have hrewrite :
        ∀ m : ℕ, ((δ m : ℂ)) ^ k * piltzLaurentPrincipalPart P (s m) =
          s m * ((∑ j ∈ Finset.range (k - 1),
              (P.coeff j : ℂ) * (j.factorial : ℂ) * ((δ m : ℂ)) ^ (k - 1 - j)) +
            (P.coeff (k - 1) : ℂ) * ((k - 1).factorial : ℂ)) := by
      intro m
      rw [hLaurent_range (s m)]
      have hsub : s m - 1 = (δ m : ℂ) := by simp [s]
      rw [hsub]
      have hδc_ne : (δ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδ_pos m).ne'
      have hmul_sum :
          ((δ m : ℂ)) ^ k * (s m * ∑ j ∈ Finset.range k,
              (P.coeff j : ℂ) * ((j.factorial : ℂ) / ((δ m : ℂ)) ^ (j + 1))) =
            s m * ∑ j ∈ Finset.range k,
              ((δ m : ℂ)) ^ k * ((P.coeff j : ℂ) * ((j.factorial : ℂ) / ((δ m : ℂ)) ^ (j + 1))) := by
        rw [← mul_assoc, mul_comm (((δ m : ℂ)) ^ k) (s m), mul_assoc, Finset.mul_sum]
      rw [hmul_sum]
      congr 1
      have hterm :
          ∀ j ∈ Finset.range k,
            ((δ m : ℂ)) ^ k * ((P.coeff j : ℂ) * ((j.factorial : ℂ) / ((δ m : ℂ)) ^ (j + 1))) =
              (P.coeff j : ℂ) * (j.factorial : ℂ) * ((δ m : ℂ)) ^ (k - 1 - j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hexp : k = (j + 1) + (k - 1 - j) := by omega
        have hpow_split : ((δ m : ℂ)) ^ k = ((δ m : ℂ)) ^ (j + 1) * ((δ m : ℂ)) ^ (k - 1 - j) := by
          conv_lhs => rw [hexp]
          exact pow_add _ _ _
        have hpow_ne : ((δ m : ℂ)) ^ (j + 1) ≠ 0 := pow_ne_zero _ hδc_ne
        rw [hpow_split]
        field_simp [hpow_ne]
      rw [Finset.sum_congr rfl hterm]
      have hk_succ : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_succ, Finset.sum_range_succ]
      simp
    simp_rw [hrewrite]
    have hlow_tend :
        Tendsto (fun m : ℕ => ∑ j ∈ Finset.range (k - 1),
            (P.coeff j : ℂ) * (j.factorial : ℂ) * ((δ m : ℂ)) ^ (k - 1 - j))
          atTop (𝓝 (0 : ℂ)) := by
      have h0 : (0 : ℂ) = ∑ _j ∈ Finset.range (k - 1), (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp_ne : k - 1 - j ≠ 0 := by omega
      have hpow0 : (0 : ℂ) ^ (k - 1 - j) = 0 := zero_pow hexp_ne
      simpa [hpow0] using ((hδc_tend.pow (k - 1 - j)).const_mul
        ((P.coeff j : ℂ) * (j.factorial : ℂ)))
    have hsum_tend := hlow_tend.add
      (tendsto_const_nhds (x := (P.coeff (k - 1) : ℂ) * ((k - 1).factorial : ℂ)))
    have hprod_tend := hs_tend.mul hsum_tend
    simpa using hprod_tend
  have hrhs_tend :
      Tendsto (fun m : ℕ => ((δ m : ℂ)) ^ k * (piltzLaurentPrincipalPart P (s m) +
          s m * piltzRemainderIntegral k P (s m)))
        atTop (𝓝 ((P.coeff (k - 1) : ℂ) * ((k - 1).factorial : ℂ))) := by
    simpa [mul_add] using hlaurent_tend.add hrem_tend
  have heq_seq :
      ∀ m : ℕ, ((δ m : ℂ)) ^ k * (riemannZeta (s m)) ^ k =
        ((δ m : ℂ)) ^ k * (piltzLaurentPrincipalPart P (s m) +
          s m * piltzRemainderIntegral k P (s m)) := by
    intro m
    have hsβ : β < (s m).re := by
      simp only [s, add_re, one_re, ofReal_re]
      linarith [hδ_pos m]
    rw [(hmain (s m) hsβ (hs_ne1 m)).1]
  have hrhs_tend' :
      Tendsto (fun m : ℕ => ((δ m : ℂ)) ^ k * (riemannZeta (s m)) ^ k)
        atTop (𝓝 ((P.coeff (k - 1) : ℂ) * ((k - 1).factorial : ℂ))) :=
    hrhs_tend.congr fun m => (heq_seq m).symm
  have hlim_eq : (1 : ℂ) = (P.coeff (k - 1) : ℂ) * ((k - 1).factorial : ℂ) :=
    tendsto_nhds_unique hlhs_tend hrhs_tend'
  have hre_eq : (1 : ℝ) = P.coeff (k - 1) * ((k - 1).factorial : ℝ) := by
    have h := congr_arg Complex.re hlim_eq
    simpa using h
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (k - 1)).ne'
  exact eq_div_of_mul_eq hfac_ne hre_eq.symm

/-- **Sub-half Piltz remainder bound implies `1/k` convexity-breaking bound on the critical line**:
Whenever `0 < β < 1/2` and `|D_k(N) - N P(log N)| ≤ C N^β` (`k ≥ 1`), there exists `B ≥ 1`
such that for all `t : ℝ` with `1 ≤ |t|`,
`‖ζ(1/2 + i t)‖^k ≤ B |t|` and `‖ζ(1/2 + i t)‖ ≤ B^{1/k} |t|^{1/k}`. -/
theorem piltz_subhalf_implies_zeta_critical_power_bound
    {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℝ} {β C : ℝ}
    (hβ0 : 0 < β) (hβ_half : β < 1 / 2) (hC : 0 ≤ C)
    (hdisc : ∀ N : ℕ, 1 ≤ N → |piltzDiscreteRemainder k P N| ≤ C * (N : ℝ) ^ β) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ t : ℝ, 1 ≤ |t| →
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ k ≤ B * |t| ∧
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            B ^ (1 / (k : ℝ)) * |t| ^ (1 / (k : ℝ)) := by
  have hβ1 : β < 1 := by linarith
  obtain ⟨M, hM, hmain⟩ := riemannZeta_pow_eq_laurent_add_remainder hβ0 hβ1 hC hdisc
  let Lsum : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (j.factorial : ℝ)
  have hLsum_nonneg : 0 ≤ Lsum :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  let B : ℝ := 1 + 2 * Lsum + 2 * (M / (1 / 2 - β))
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have hden : 0 < 1 / 2 - β := by linarith
    have hdiv : 0 ≤ M / (1 / 2 - β) := div_nonneg hM hden.le
    linarith
  refine ⟨B, hB1, ?_⟩
  intro t ht
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by
    simp [s]
  have hsβ : β < s.re := by rw [hs_re]; exact hβ_half
  have hsub_im : (s - 1).im = t := by
    simp [s]
  have hsub_norm_ge : 1 ≤ ‖s - 1‖ := by
    have him : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
    rw [hsub_im] at him
    exact ht.trans him
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hsub_norm_ge
    linarith
  have hs_norm_le : ‖s‖ ≤ 2 * |t| := by
    calc
      ‖s‖ = ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := rfl
      _ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 2 + |t| := by
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [hhalf, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * |t| := by linarith
  obtain ⟨hid, hrem_le⟩ := hmain s hsβ hs1
  have hlaurent_le : ‖piltzLaurentPrincipalPart P s‖ ≤ (2 * Lsum) * |t| := by
    unfold piltzLaurentPrincipalPart
    rw [norm_mul]
    have hsum_le :
        ‖∑ j ∈ Finset.range (P.natDegree + 1),
            (P.coeff j : ℂ) * ((j.factorial : ℂ) / (s - 1) ^ (j + 1))‖ ≤ Lsum := by
      calc
        ‖∑ j ∈ Finset.range (P.natDegree + 1),
            (P.coeff j : ℂ) * ((j.factorial : ℂ) / (s - 1) ^ (j + 1))‖
            ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
                ‖(P.coeff j : ℂ) * ((j.factorial : ℂ) / (s - 1) ^ (j + 1))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (j.factorial : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_natCast]
            have hpow1 : 1 ≤ ‖s - 1‖ ^ (j + 1) := one_le_pow₀ hsub_norm_ge
            have hdiv : (j.factorial : ℝ) / ‖s - 1‖ ^ (j + 1) ≤ (j.factorial : ℝ) :=
              div_le_self (Nat.cast_nonneg _) hpow1
            exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
        _ = Lsum := rfl
    calc
      ‖s‖ * ‖∑ j ∈ Finset.range (P.natDegree + 1),
          (P.coeff j : ℂ) * ((j.factorial : ℂ) / (s - 1) ^ (j + 1))‖
          ≤ (2 * |t|) * Lsum :=
          mul_le_mul hs_norm_le hsum_le (norm_nonneg _) (by positivity)
      _ = (2 * Lsum) * |t| := by ring
  have hrem_mul_le : ‖s * piltzRemainderIntegral k P s‖ ≤ (2 * (M / (1 / 2 - β))) * |t| := by
    rw [norm_mul]
    rw [hs_re] at hrem_le
    have hden : 0 < 1 / 2 - β := by linarith
    calc
      ‖s‖ * ‖piltzRemainderIntegral k P s‖
          ≤ (2 * |t|) * (M / (1 / 2 - β)) :=
          mul_le_mul hs_norm_le hrem_le (norm_nonneg _) (by positivity)
      _ = (2 * (M / (1 / 2 - β))) * |t| := by ring
  have hpow_le : ‖riemannZeta s‖ ^ k ≤ B * |t| := by
    rw [← norm_pow, hid]
    calc
      ‖piltzLaurentPrincipalPart P s + s * piltzRemainderIntegral k P s‖
          ≤ ‖piltzLaurentPrincipalPart P s‖ + ‖s * piltzRemainderIntegral k P s‖ :=
          norm_add_le _ _
      _ ≤ (2 * Lsum) * |t| + (2 * (M / (1 / 2 - β))) * |t| :=
          add_le_add hlaurent_le hrem_mul_le
      _ ≤ B * |t| := by
          dsimp [B]
          nlinarith [ht]
  refine ⟨hpow_le, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_nonneg : 0 ≤ 1 / (k : ℝ) := by positivity
  have hrpow_le := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) k) hpow_le hinv_nonneg
  have hlhs_rpow : (‖riemannZeta s‖ ^ k) ^ (1 / (k : ℝ)) = ‖riemannZeta s‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hk_pos.ne',
      Real.rpow_one]
  have hrhs_rpow : (B * |t|) ^ (1 / (k : ℝ)) = B ^ (1 / (k : ℝ)) * |t| ^ (1 / (k : ℝ)) :=
    Real.mul_rpow (by linarith) (by linarith)
  rw [hlhs_rpow, hrhs_rpow] at hrpow_le
  exact hrpow_le

/-- **Piltz's General Divisor Conjecture (1881)**:
For every `k ≥ 2`, there exists a polynomial `P` of degree `≤ k - 1` such that for every `ε > 0`,
`|∑_{n=1}^N d_k(n) - N P(log N)| = O_{k, ε}(N^{(k - 1)/(2k) + ε})`. -/
def PiltzDivisorConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ P : Polynomial ℝ, P.natDegree ≤ k - 1 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ N : ℕ, 1 ≤ N →
            |piltzDiscreteRemainder k P N| ≤
              C * (N : ℝ) ^ ((((k : ℝ) - 1) / (2 * (k : ℝ))) + ε)

/-- **The Lindelöf Hypothesis (1908)** for the Riemann zeta function on the critical line:
`‖ζ(1/2 + i t)‖ = O_ε(|t|^ε)` as `|t| → ∞` for every `ε > 0`. -/
def LindelofHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 1 ≤ |t| →
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε

/-- **Unconditional Hardy–Littlewood–Titchmarsh Reduction**:
Piltz's general divisor conjecture unconditionally implies the Lindelöf Hypothesis. -/
theorem piltz_conjecture_implies_lindelofHypothesis :
    PiltzDivisorConjecture → LindelofHypothesis := by
  intro hpiltz ε hε
  let k : ℕ := max 2 (⌈1 / ε⌉₊ + 1)
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_le_ε : 1 / (k : ℝ) ≤ ε := by
    have hceil_lt : 1 / ε < (k : ℝ) := by
      calc
        1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
        _ < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 (⌈1 / ε⌉₊ + 1)
    rw [div_le_iff₀ hk_pos]
    have hmul : (1 / ε) * ε < (k : ℝ) * ε := mul_lt_mul_of_pos_right hceil_lt hε
    rw [one_div_mul_cancel hε.ne'] at hmul
    linarith
  obtain ⟨P, _, hP⟩ := hpiltz k hk2
  let ε₀ : ℝ := 1 / (4 * (k : ℝ))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨C, hC, hdisc⟩ := hP ε₀ hε₀
  set β : ℝ := (((k : ℝ) - 1) / (2 * (k : ℝ))) + ε₀
  have hβ0 : 0 < β := by
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hfirst : 0 ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hβ_half : β < 1 / 2 := by
    dsimp [β, ε₀]
    have hrewrite :
        ((k : ℝ) - 1) / (2 * (k : ℝ)) + 1 / (4 * (k : ℝ)) =
          1 / 2 - 1 / (4 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    rw [hrewrite]
    have hpos : 0 < 1 / (4 * (k : ℝ)) := by positivity
    linarith
  obtain ⟨B, hB1, hcrit⟩ :=
    piltz_subhalf_implies_zeta_critical_power_bound hk1 hβ0 hβ_half hC hdisc
  refine ⟨B ^ (1 / (k : ℝ)), Real.rpow_nonneg (by linarith) _, ?_⟩
  intro t ht
  have hbound := (hcrit t ht).2
  have ht_rpow : |t| ^ (1 / (k : ℝ)) ≤ |t| ^ ε :=
    Real.rpow_le_rpow_of_exponent_le ht hinv_le_ε
  exact hbound.trans (mul_le_mul_of_nonneg_left ht_rpow (Real.rpow_nonneg (by linarith) _))

end TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers
