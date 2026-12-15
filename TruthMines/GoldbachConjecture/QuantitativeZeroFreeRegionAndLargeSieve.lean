/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TruthMines.GoldbachConjecture.DirichletLFunctionAndUnconditionalAP

/-!
# Quantitative Polynomial-Log Zero-Free Region for Dirichlet $L$-Functions and Character / Intermediate-Arc Dispersion

This module advances Phase 10 of the binary strong Goldbach campaign (`GoldbachStatement`) along
three unconditional analytic axes:

1. **Critical-Strip Derivative Bounds & Segment Mean-Value Inequalities for `DirichletCharacter.LFunction χ` (`Section 1`)**:
   - `deriv_LFunction_eq_sum_Icc_add_tail`: exact truncated Dirichlet-polynomial + Mellin-tail
     derivative identity on the entire open right half-plane $\operatorname{Re}(s) > 0$ for any
     nontrivial character $\chi \ne 1$ and cutoff $U \ge 1$.
   - `norm_deriv_LFunction_le_log_sq_of_nontriv`: proves the explicit critical-strip derivative bound
     $$\|L'(s, \chi)\| \le 75 \bigl(1 + \log(q(\lceil\|s\|\rceil + 4))\bigr)^2$$
     whenever $\chi \ne 1$, $\operatorname{Re}(s) \ge 1/2$, and
     $\operatorname{Re}(s) \ge 1 - \bigl(1 + \log(q(\lceil\|s\|\rceil + 4))\bigr)^{-1}$.
   - `norm_LFunction_sub_le_of_horizontal_strip`: horizontal segment Mean-Value Theorem bound along
     $[\sigma, \sigma'] + i y$ inside the de la Vallée Poussin boundary strip.
2. **Explicit Uniform Pole & Critical-Line Bounds and Quantitative Polynomial-Log Zero-Free Region (`Section 2`)**:
   - `norm_LFunctionTrivChar_one_add_le` & `norm_riemannZeta_one_add_le`: proves
     $\|L(1 + x, \chi_0)\| \le 1 + 1/x$ and $\|\zeta(1 + x)\| \le 1 + 1/x$ uniformly across **all**
     moduli $q \ge 1$ and all $x > 0$ via `ZetaAsymptotics.zeta_limit_aux1`.
   - `norm_riemannZeta_product_ge_one_of_quadratic` & `norm_riemannZeta_le_of_one_lt_re_im_ne_zero`:
     ramification-free $3$–$4$–$1$ trigonometric inequality with outer $\zeta$ factors for quadratic
     characters $\chi^2 = 1$, plus explicit Euler–Maclaurin logarithmic growth bound for $\zeta(s)$
     away from $s = 1$ on $\operatorname{Re}(s) > 1$.
   - `LFunction_ne_zero_of_polylog_strip_nonquadratic` &
     `LFunction_ne_zero_of_polylog_strip_quadratic_away_real`: **100% unconditional, fully explicit
     polynomial-log zero-free region inside the critical strip $\operatorname{Re}(s) < 1$** proving
     $L(s, \chi) \ne 0$ whenever
     $$\operatorname{Re}(s) \ge 1 - \frac{10^{-12}}{\bigl(1 + \log(q(\lceil|\operatorname{Im}(s)|\rceil + 8))\bigr)^9}$$
     for all non-quadratic characters $\chi^2 \ne 1$ at **all** heights $\operatorname{Im}(s) \in \mathbb{R}$,
     and for all nontrivial quadratic characters $\chi^2 = 1$ away from the real Siegel–Landau
     segment $|\operatorname{Im}(s)| \ge \bigl(1 + \log(q(\lceil|\operatorname{Im}(s)|\rceil + 8))\bigr)^{-1}$.
3. **Multiplicative Character $L^2$ Plancherel Dispersion, Fixed-Cutoff Minor-Arc $\Omega_{Q_*}(X^3)$ Obstruction & Narrowed `(10, 35)` AP Target (`Section 3`)**:
   - `sum_dirichletCharacter_norm_twist_sq_eq` & `oddPrimeCountAP_sub_coprimeAvg_eq_nontriv_charSum`:
     exact character-orthogonality $L^2$ Plancherel dispersion identity modulo $q$ and exact
     nontrivial-character error decomposition of `oddPrimeCountAP t q b`.
   - `div_prime_not_mem_fareyMajorArcs`, `expSum_div_eq_expSum_one`,
     `tendsto_expSum_prime_one_div_self`, & `fixedCutoff_minorArc_fourthMoment_obstruction`:
     unconditional proof that for **any** fixed major-arc cutoff $Q_*$ and any odd prime $p > Q_*$,
     the rational frequency $r = (2K) / p$ (whenever $p \mid 2K$ and $p(Q_*(H + Q_*) + 1) \le 2K$,
     including both $2K = 2pX$ for all $X$ and the factorial grid $2K = 2(Q_*!)X$ when $p \mid X$)
     lies in the half-spectrum minor arcs `range K \ fareyMajorArcs (2 * K) Q_* H` while satisfying
     $S_{2K, X, \Lambda_{\mathrm{odd}}}((2K)/p) / X \to -1/(p - 1)$, contributing
     $\ge \frac{1}{2(p - 1)^4} X^4 = \Omega_{Q_*}(X^4)$ (`\Omega_{Q_*}(X^3)` after dividing by $X$)
     to the minor-arc fourth moment and certifying why $Q_*(X) \to \infty$ is mandatory for $o(X)$.
   - `LittleOPolylogOddAPBound`, `PolylogOddAPBound`,
     `tendsto_goldbachFailuresUpTo_div_self_zero_of_littleOPolylogOddAP_10_35`, &
     `tendsto_goldbachFailuresUpTo_div_self_zero_of_polylogOddAP_10_36`: narrows the analytic AP
     target required for `(goldbachFailuresUpTo X).card / X → 0` from full `SiegelWalfiszOddAP`
     (quantifying over all $A \in \mathbb{N}$) to the single concrete regime
     $1 \le q \le (1 + \log X)^{10}$ with uniform error $o(X / (1 + \log X)^{35})$.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Filter MeasureTheory Real
open scoped BigOperators ArithmeticFunction Topology

/-! ### Section 1: Critical-Strip Derivative Bounds & Horizontal Mean-Value Theorem for `LFunction χ` -/

/-- Truncated tail character step function supported on `(U, ∞)`. -/
def tailCharStepSum {q : ℕ} (χ : DirichletCharacter ℂ q) (U : ℕ) : ℝ → ℂ :=
  (Set.Ioi (U : ℝ)).indicator (fun t => ∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q))

theorem norm_tailCharStepSum_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U : ℕ) (t : ℝ) :
    ‖tailCharStepSum χ U t‖ ≤ (q : ℝ) := by
  unfold tailCharStepSum Set.indicator
  split_ifs
  · exact (norm_sum_Icc_dirichletCharacter_le hχ (Nat.floor t)).trans (min_le_right _ _)
  · simp

private lemma tailCharStepSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (U : ℕ) :
    Measurable (tailCharStepSum χ U) := by
  unfold tailCharStepSum
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact (measurable_of_countable (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q))).comp
    (Monotone.measurable (fun _ _ h => Nat.floor_mono h))

private lemma tailCharStepSum_locallyIntegrableOn {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U : ℕ) :
    LocallyIntegrableOn (tailCharStepSum χ U) (Set.Ioi 0) volume := by
  refine MeasureTheory.LocallyIntegrable.locallyIntegrableOn ?_ (Set.Ioi 0)
  refine (MeasureTheory.locallyIntegrable_const (q : ℝ)).mono
    (tailCharStepSum_measurable χ U).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Nat.cast_nonneg q)]
  exact norm_tailCharStepSum_le hχ U t

private lemma tailCharStepSum_isBigO_top {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U : ℕ) :
    tailCharStepSum χ U =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
  refine Asymptotics.isBigO_of_le' (c := (q : ℝ)) atTop fun x => ?_
  simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact norm_tailCharStepSum_le hχ U x

private lemma tailCharStepSum_isBigO_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {U : ℕ} (hU : 1 ≤ U) (b : ℝ) :
    tailCharStepSum χ U =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (-b) := by
  refine (Asymptotics.isBigO_zero (fun x : ℝ => x ^ (-b)) (𝓝[>] (0 : ℝ))).congr' ?_
    EventuallyEq.rfl
  have hUR1 : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hU)
  have hltU : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < (U : ℝ) :=
    (eventually_lt_nhds hUR1).filter_mono nhdsWithin_le_nhds
  filter_upwards [hltU] with x hx
  unfold tailCharStepSum
  exact (Set.indicator_of_notMem (fun h => not_lt_of_ge (Set.mem_Ioi.mp h).le hx) _).symm

private lemma mellin_tailCharStepSum_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (U : ℕ) (z : ℂ) :
    mellin (tailCharStepSum χ U) (-z) =
      ∫ t in Set.Ioi (U : ℝ),
        (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(z + 1)) := by
  unfold mellin tailCharStepSum
  have hind :
      (fun t : ℝ => (t : ℂ) ^ (-z - 1) •
          (Set.Ioi (U : ℝ)).indicator (fun u => ∑ k ∈ Icc 1 (Nat.floor u), χ (k : ZMod q)) t) =
        (Set.Ioi (U : ℝ)).indicator
          (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(z + 1))) := by
    ext t
    by_cases ht : t ∈ Set.Ioi (U : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2; ring
    · simp [Set.indicator_of_notMem ht]
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right (Nat.cast_nonneg U)]

private lemma mellin_log_smul_tailCharStepSum_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (U : ℕ) (z : ℂ) :
    mellin (fun t => Real.log t • tailCharStepSum χ U t) (-z) =
      ∫ t in Set.Ioi (U : ℝ),
        (Real.log t : ℂ) * (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(z + 1)) := by
  unfold mellin tailCharStepSum
  have hind :
      (fun t : ℝ => (t : ℂ) ^ (-z - 1) •
          (Real.log t •
            (Set.Ioi (U : ℝ)).indicator (fun u => ∑ k ∈ Icc 1 (Nat.floor u), χ (k : ZMod q)) t)) =
        (Set.Ioi (U : ℝ)).indicator
          (fun t : ℝ => (Real.log t : ℂ) *
            (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(z + 1))) := by
    ext t
    by_cases ht : t ∈ Set.Ioi (U : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        Complex.real_smul, smul_eq_mul]
      have hexp : -z - 1 = -(z + 1) := by ring
      rw [hexp]; ring
    · simp [Set.indicator_of_notMem ht]
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right (Nat.cast_nonneg U)]

/-- **Exact Truncated Dirichlet-Polynomial + Tail-Integral Formula for `deriv (LFunction χ)`** on `0 < s.re`:
for every nontrivial `χ ≠ 1`, `0 < s.re`, and `1 ≤ U`,
`deriv (LFunction χ) s =
  -(∑_{n=1}^U χ(n) (log n) n^{-s}) + (∑_{n=1}^U χ(n)) (log U) U^{-s} +
  ∫_{t > U} (∑_{k=1}^{⌊t⌋} χ(k)) t^{-(s + 1)} dt -
  s * ∫_{t > U} (log t) (∑_{k=1}^{⌊t⌋} χ(k)) t^{-(s + 1)} dt`. -/
theorem deriv_LFunction_eq_sum_Icc_add_tail {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    {U : ℕ} (hU : 1 ≤ U) :
    deriv (DirichletCharacter.LFunction χ) s =
      (-(∑ n ∈ Icc 1 U, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
          (∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (Real.log (U : ℝ) : ℂ) * (U : ℂ) ^ (-s)) +
        ((∫ t in Set.Ioi (U : ℝ),
            (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))) -
          s * ∫ t in Set.Ioi (U : ℝ),
            (Real.log t : ℂ) * (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) *
              (t : ℂ) ^ (-(s + 1))) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      (fun z : ℂ =>
        (∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-z) -
            (∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (U : ℂ) ^ (-z)) +
          z * mellin (tailCharStepSum χ U) (-z)) := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [LFunction_eq_sum_Icc_add_tail hχ hz hU, mellin_tailCharStepSum_eq]
  have hd_term : ∀ n : ℕ, 1 ≤ n →
      HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z))
        (-((Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) s := by
    intro n hn1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_n : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    have hd := ((hasDerivAt_id s).neg).const_cpow (c := (n : ℂ)) (Or.inl hn_ne)
    exact hd.congr_deriv (by dsimp; rw [hlog_n]; ring)
  have hd_sum :
      HasDerivAt (fun z : ℂ => ∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-z))
        (-(∑ n ∈ Icc 1 U, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) s := by
    have h1 : HasDerivAt (fun z : ℂ => ∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-z))
        (∑ n ∈ Icc 1 U, χ (n : ZMod q) * (-((Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)))) s :=
      HasDerivAt.fun_sum fun n hn => (hd_term n (mem_Icc.mp hn).1).const_mul (χ (n : ZMod q))
    exact h1.congr_deriv (by rw [← sum_neg_distrib]; refine sum_congr rfl fun n _ => by ring)
  have hd_U :
      HasDerivAt (fun z : ℂ => (∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (U : ℂ) ^ (-z))
        (-((∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (Real.log (U : ℝ) : ℂ) * (U : ℂ) ^ (-s))) s := by
    have h1 := (hd_term U hU).const_mul (∑ n ∈ Icc 1 U, χ (n : ZMod q))
    exact h1.congr_deriv (by ring)
  have hs_top : (-s).re < (0 : ℝ) := by simp [hs]
  have hs_bot : -(s.re + 1) < (-s).re := by simp
  obtain ⟨_, hderiv_m⟩ :=
    mellin_hasDerivAt_of_isBigO_rpow
      (tailCharStepSum_locallyIntegrableOn hχ U)
      (tailCharStepSum_isBigO_top hχ U) hs_top
      (tailCharStepSum_isBigO_zero χ hU (-(s.re + 1))) hs_bot
  have hcomp := HasDerivAt.comp s hderiv_m (hasDerivAt_id s).neg
  have hd_tail :
      HasDerivAt (fun z : ℂ => z * mellin (tailCharStepSum χ U) (-z))
        (mellin (tailCharStepSum χ U) (-s) -
          s * mellin (fun t => Real.log t • tailCharStepSum χ U t) (-s)) s :=
    ((hasDerivAt_id s).mul hcomp).congr_deriv (by dsimp; ring)
  have hd_total := (hd_sum.sub hd_U).add hd_tail
  rw [(hev.hasDerivAt_iff.mpr hd_total).deriv, sub_neg_eq_add,
    mellin_tailCharStepSum_eq, mellin_log_smul_tailCharStepSum_eq]

/-- **Explicit Critical-Strip Quadratic-Log Derivative Bound for Nontrivial Dirichlet $L$-Functions**:
for any nontrivial `χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `[NeZero q]`) and any `s : ℂ` inside the
de la Vallée Poussin boundary region
`1 / 2 ≤ s.re` and `1 - 1 / (1 + log (q * (⌈‖s‖⌉₊ + 4))) ≤ s.re`,
`‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ 75 * (1 + Real.log (q * (⌈‖s‖⌉₊ + 4))) ^ 2`. -/
theorem norm_deriv_LFunction_le_log_sq_of_nontriv {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs_half : (1 / 2 : ℝ) ≤ s.re)
    (hs_strip :
      let U : ℕ := q * (Nat.ceil ‖s‖ + 4)
      1 - 1 / (1 + Real.log (U : ℝ)) ≤ s.re) :
    let U : ℕ := q * (Nat.ceil ‖s‖ + 4)
    ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ 75 * (1 + Real.log (U : ℝ)) ^ 2 := by
  intro U
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hU_ge4 : 4 ≤ U := by
    dsimp [U]
    calc
      4 = 1 * 4 := by ring
      _ ≤ q * (Nat.ceil ‖s‖ + 4) := Nat.mul_le_mul hq_pos (by omega)
  have hU1 : 1 ≤ U := by omega
  have hUR_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hUR1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU1
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg hUR1
  have hLU_ge1 : 1 ≤ 1 + Real.log (U : ℝ) := by linarith
  have hLU_pos : 0 < 1 + Real.log (U : ℝ) := by linarith
  have hs_pos : 0 < s.re := lt_of_lt_of_le (by norm_num) hs_half
  change 1 - 1 / (1 + Real.log (U : ℝ)) ≤ s.re at hs_strip
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hrpow_le_three_div : ∀ y : ℝ, 1 ≤ y → y ≤ (U : ℝ) → y ^ (-s.re) ≤ 3 / y := by
    intro y hy1 hyU
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have h1_sub : y ^ (1 - s.re) ≤ 3 := by
      by_cases hle1 : s.re ≤ 1
      · have hexp_le : (1 - s.re) * Real.log y ≤ 1 := by
          have h1s_le : 1 - s.re ≤ 1 / (1 + Real.log (U : ℝ)) := by linarith
          have hlogy_le : Real.log y ≤ 1 + Real.log (U : ℝ) := by
            linarith [Real.log_le_log hy_pos hyU]
          calc
            (1 - s.re) * Real.log y
                ≤ (1 / (1 + Real.log (U : ℝ))) * (1 + Real.log (U : ℝ)) :=
                  mul_le_mul h1s_le hlogy_le (Real.log_nonneg hy1) (by positivity)
            _ = 1 := one_div_mul_cancel hLU_pos.ne'
        rw [Real.rpow_def_of_pos hy_pos, mul_comm]
        exact (Real.exp_le_exp.mpr hexp_le).trans hexp1_le3
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)).trans (by norm_num)
    have hdecomp : y ^ (-s.re) = y ^ (1 - s.re) / y := by
      rw [show 1 - s.re = -s.re + 1 by ring, Real.rpow_add hy_pos, Real.rpow_one,
        mul_div_cancel_right₀ _ hy_pos.ne']
    rw [hdecomp]
    exact div_le_div_of_nonneg_right h1_sub hy_pos.le
  rw [deriv_LFunction_eq_sum_Icc_add_tail hχ hs_pos hU1]
  -- Piece 1: `‖-(∑_{n=1}^U χ(n) (log n) n^{-s})‖ ≤ 3 * (1 + log U)^2`.
  have hp1 :
      ‖-(∑ n ∈ Icc 1 U, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))‖ ≤
        3 * (1 + Real.log (U : ℝ)) ^ 2 := by
    rw [norm_neg]
    calc
      ‖∑ n ∈ Icc 1 U, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ Icc 1 U, ‖χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 U, (3 * (1 + Real.log (U : ℝ))) * (n : ℝ)⁻¹ := by
            refine sum_le_sum fun n hn => ?_
            rcases mem_Icc.mp hn with ⟨hn1, hnU⟩
            have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
            have hnR1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
            have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR1
            have hlogn_le : Real.log (n : ℝ) ≤ 1 + Real.log (U : ℝ) := by
              linarith [Real.log_le_log hnR_pos (Nat.cast_le.mpr hnU)]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogn_nn,
              ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR_pos, Complex.neg_re]
            have h1 : ‖χ (n : ZMod q)‖ * Real.log (n : ℝ) ≤ 1 * (1 + Real.log (U : ℝ)) :=
              mul_le_mul (χ.norm_le_one _) hlogn_le hlogn_nn zero_le_one
            have h2 := hrpow_le_three_div (n : ℝ) hnR1 (Nat.cast_le.mpr hnU)
            have hm := mul_le_mul h1 h2 (Real.rpow_nonneg hnR_pos.le _) (by positivity)
            exact hm.trans_eq (by ring)
      _ = (3 * (1 + Real.log (U : ℝ))) * ∑ n ∈ Icc 1 U, (n : ℝ)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ (3 * (1 + Real.log (U : ℝ))) * (1 + Real.log (U : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log U hU1) (by positivity)
      _ = 3 * (1 + Real.log (U : ℝ)) ^ 2 := by ring
  -- Piece 2: `‖(∑_{n=1}^U χ(n)) (log U) U^{-s}‖ ≤ 3 * (1 + log U)`.
  have hq_le_U : (q : ℝ) ≤ (U : ℝ) := by
    have : q * 1 ≤ q * (Nat.ceil ‖s‖ + 4) := Nat.mul_le_mul_left q (by omega)
    exact_mod_cast (by simpa [U] using this)
  have hp2 :
      ‖(∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (Real.log (U : ℝ) : ℂ) * (U : ℂ) ^ (-s)‖ ≤
        3 * (1 + Real.log (U : ℝ)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogU_nn,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hUR_pos, Complex.neg_re]
    have hsum_q : ‖∑ n ∈ Icc 1 U, χ (n : ZMod q)‖ ≤ (q : ℝ) :=
      (norm_sum_Icc_dirichletCharacter_le hχ U).trans (min_le_right _ _)
    have hU_rpow := hrpow_le_three_div (U : ℝ) hUR1 le_rfl
    have hm1 : ‖∑ n ∈ Icc 1 U, χ (n : ZMod q)‖ * Real.log (U : ℝ) ≤
        (U : ℝ) * (1 + Real.log (U : ℝ)) :=
      mul_le_mul (hsum_q.trans hq_le_U) (by linarith) hlogU_nn hUR_pos.le
    have hm2 := mul_le_mul hm1 hU_rpow (Real.rpow_nonneg hUR_pos.le _) (by positivity)
    calc
      ‖∑ n ∈ Icc 1 U, χ (n : ZMod q)‖ * Real.log (U : ℝ) * (U : ℝ) ^ (-s.re)
          ≤ ((U : ℝ) * (1 + Real.log (U : ℝ))) * (3 / (U : ℝ)) := hm2
      _ = 3 * (1 + Real.log (U : ℝ)) := by field_simp [hUR_pos.ne']
  -- Piece 3: `‖∫_{t > U} (∑_{k=1}^{⌊t⌋} χ(k)) t^{-(s + 1)} dt‖ ≤ 6`.
  have hp3 :
      ‖∫ t in Set.Ioi (U : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤ 6 := by
    have hint_dom : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-s.re - 1)) (Set.Ioi (U : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hUR_pos).const_mul (q : ℝ)
    have hint_norm :
        ‖∫ t in Set.Ioi (U : ℝ),
            (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤
          ∫ t in Set.Ioi (U : ℝ), (q : ℝ) * t ^ (-s.re - 1) := by
      refine MeasureTheory.norm_integral_le_of_norm_le hint_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans hUR_pos ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-(s + 1)).re = -s.re - 1 := by simp [Complex.add_re]; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right
        ((norm_sum_Icc_dirichletCharacter_le hχ (Nat.floor t)).trans (min_le_right _ _))
        (Real.rpow_nonneg ht_pos.le _)
    have hint_eval :
        ∫ t in Set.Ioi (U : ℝ), (q : ℝ) * t ^ (-s.re - 1) =
          (q : ℝ) * ((U : ℝ) ^ (-s.re) / s.re) := by
      rw [MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hUR_pos]
      have hexp : -s.re - 1 + 1 = -s.re := by ring
      rw [hexp]; field_simp [hs_pos.ne']
    have hU_rpow := hrpow_le_three_div (U : ℝ) hUR1 le_rfl
    have hdiv_sre : (U : ℝ) ^ (-s.re) / s.re ≤ 6 / (U : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      have h1 : (U : ℝ) ^ (-s.re) ≤ (6 / (U : ℝ)) * (1 / 2) := hU_rpow.trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_left hs_half (by positivity))
    calc
      ‖∫ t in Set.Ioi (U : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖
          ≤ (q : ℝ) * ((U : ℝ) ^ (-s.re) / s.re) := hint_norm.trans_eq hint_eval
      _ ≤ (q : ℝ) * (6 / (U : ℝ)) := mul_le_mul_of_nonneg_left hdiv_sre (Nat.cast_nonneg q)
      _ ≤ (U : ℝ) * (6 / (U : ℝ)) := mul_le_mul_of_nonneg_right hq_le_U (by positivity)
      _ = 6 := mul_div_cancel₀ 6 hUR_pos.ne'
  -- Piece 4: `‖s * ∫_{t > U} (log t) (∑_{k=1}^{⌊t⌋} χ(k)) t^{-(s + 1)} dt‖ ≤ 60 * (1 + log U)`.
  -- On `t > U ≥ 1`, `log t = log U + 4 * log ((t / U)^(1/4)) ≤ (4 + log U) * U^(-1/4) * t^(1/4)`.
  have hp4 :
      ‖s * ∫ t in Set.Ioi (U : ℝ),
          (Real.log t : ℂ) * (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) *
            (t : ℂ) ^ (-(s + 1))‖ ≤
        60 * (1 + Real.log (U : ℝ)) := by
    rw [norm_mul]
    set C_U : ℝ := (q : ℝ) * (4 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(1 / 4 : ℝ))
    have hCU_nn : 0 ≤ C_U := by dsimp [C_U]; positivity
    have hint_dom : IntegrableOn (fun t : ℝ => C_U * t ^ (-s.re - (3 / 4 : ℝ))) (Set.Ioi (U : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - (3 / 4 : ℝ) < -1) hUR_pos).const_mul C_U
    have hint_norm :
        ‖∫ t in Set.Ioi (U : ℝ),
            (Real.log t : ℂ) * (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) *
              (t : ℂ) ^ (-(s + 1))‖ ≤
          ∫ t in Set.Ioi (U : ℝ), C_U * t ^ (-s.re - (3 / 4 : ℝ)) := by
      refine MeasureTheory.norm_integral_le_of_norm_le hint_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_gt1 : 1 < t := lt_of_le_of_lt hUR1 ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt1
      have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_gt1.le
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogt_nn,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-(s + 1)).re = -s.re - 1 := by simp [Complex.add_re]; ring
      rw [hre]
      -- Bound `Real.log t ≤ (4 + Real.log U) * (U : ℝ) ^ (-1/4) * t ^ (1/4)`.
      have hdiv_ge1 : 1 ≤ t / (U : ℝ) := (one_le_div hUR_pos).mpr ht.le
      have hdiv_pos : 0 < t / (U : ℝ) := lt_of_lt_of_le zero_lt_one hdiv_ge1
      have hr4_ge1 : 1 ≤ (t / (U : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow hdiv_ge1 (by norm_num)
      have hr4_pos : 0 < (t / (U : ℝ)) ^ (1 / 4 : ℝ) := lt_of_lt_of_le zero_lt_one hr4_ge1
      have hlog_div : Real.log (t / (U : ℝ)) ≤ 4 * (t / (U : ℝ)) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hr4_pos
        have h2 : Real.log ((t / (U : ℝ)) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log (t / (U : ℝ)) :=
          Real.log_rpow hdiv_pos (1 / 4 : ℝ)
        linarith
      have hlogt_eq : Real.log t = Real.log (U : ℝ) + Real.log (t / (U : ℝ)) := by
        rw [Real.log_div ht_pos.ne' hUR_pos.ne']; ring
      have hlogU_mul : Real.log (U : ℝ) ≤ Real.log (U : ℝ) * (t / (U : ℝ)) ^ (1 / 4 : ℝ) :=
        le_mul_of_one_le_right hlogU_nn hr4_ge1
      have hlogt_le :
          Real.log t ≤ (4 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(1 / 4 : ℝ)) * t ^ (1 / 4 : ℝ) := by
        have hsplit_pow : (t / (U : ℝ)) ^ (1 / 4 : ℝ) =
            t ^ (1 / 4 : ℝ) * (U : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (inv_nonneg.mpr hUR_pos.le),
            Real.inv_rpow hUR_pos.le, Real.rpow_neg hUR_pos.le]
        have hsum : Real.log t ≤ (4 + Real.log (U : ℝ)) * (t / (U : ℝ)) ^ (1 / 4 : ℝ) := by
          linarith
        exact hsum.trans_eq (by rw [hsplit_pow]; ring)
      have hsum_q : ‖∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)‖ ≤ (q : ℝ) :=
        (norm_sum_Icc_dirichletCharacter_le hχ (Nat.floor t)).trans (min_le_right _ _)
      have hm1 : Real.log t * ‖∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)‖ ≤
          ((4 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(1 / 4 : ℝ)) * t ^ (1 / 4 : ℝ)) * (q : ℝ) :=
        mul_le_mul hlogt_le hsum_q (norm_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg ht_pos.le (-s.re - 1))
      have hrpow_comb : t ^ (1 / 4 : ℝ) * t ^ (-s.re - 1) = t ^ (-s.re - (3 / 4 : ℝ)) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      refine hm2.trans_eq ?_
      dsimp [C_U]
      calc
        (4 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(1 / 4 : ℝ)) * t ^ (1 / 4 : ℝ) * (q : ℝ) *
            t ^ (-s.re - 1)
            = (q : ℝ) * (4 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(1 / 4 : ℝ)) *
                (t ^ (1 / 4 : ℝ) * t ^ (-s.re - 1)) := by ring
        _ = (q : ℝ) * (4 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(1 / 4 : ℝ)) *
              t ^ (-s.re - (3 / 4 : ℝ)) := by rw [hrpow_comb]
    have hs14_pos : 0 < s.re - (1 / 4 : ℝ) := by linarith
    have hint_eval :
        ∫ t in Set.Ioi (U : ℝ), C_U * t ^ (-s.re - (3 / 4 : ℝ)) =
          C_U * ((U : ℝ) ^ (-s.re + (1 / 4 : ℝ)) / (s.re - (1 / 4 : ℝ))) := by
      rw [MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith : -s.re - (3 / 4 : ℝ) < -1) hUR_pos]
      have hexp : -s.re - (3 / 4 : ℝ) + 1 = -(s.re - (1 / 4 : ℝ)) := by ring
      have hexp2 : -s.re + (1 / 4 : ℝ) = -(s.re - (1 / 4 : ℝ)) := by ring
      rw [hexp, hexp2, div_neg, mul_neg]
      ring
    have hCU_eval :
        C_U * ((U : ℝ) ^ (-s.re + (1 / 4 : ℝ)) / (s.re - (1 / 4 : ℝ))) ≤
          48 * (q : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ) := by
      have hcancel_U : (U : ℝ) ^ (-(1 / 4 : ℝ)) * (U : ℝ) ^ (-s.re + (1 / 4 : ℝ)) =
          (U : ℝ) ^ (-s.re) := by
        rw [← Real.rpow_add hUR_pos]; congr 1; ring
      have hdiv_14 : (U : ℝ) ^ (-s.re) / (s.re - (1 / 4 : ℝ)) ≤ 12 / (U : ℝ) := by
        have hU_rpow := hrpow_le_three_div (U : ℝ) hUR1 le_rfl
        rw [div_le_iff₀ hs14_pos]
        have h1 : (U : ℝ) ^ (-s.re) ≤ (12 / (U : ℝ)) * (1 / 4) := hU_rpow.trans_eq (by ring)
        have h2 : (12 / (U : ℝ)) * (1 / 4) ≤ (12 / (U : ℝ)) * (s.re - (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact h1.trans h2
      have h4_le : 4 + Real.log (U : ℝ) ≤ 4 * (1 + Real.log (U : ℝ)) := by linarith
      have hrew :
          C_U * ((U : ℝ) ^ (-s.re + (1 / 4 : ℝ)) / (s.re - (1 / 4 : ℝ))) =
            (q : ℝ) * (4 + Real.log (U : ℝ)) *
              ((U : ℝ) ^ (-s.re) / (s.re - (1 / 4 : ℝ))) := by
        dsimp [C_U]
        calc
          (q : ℝ) * (4 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(1 / 4 : ℝ)) *
              ((U : ℝ) ^ (-s.re + (1 / 4 : ℝ)) / (s.re - (1 / 4 : ℝ)))
              = (q : ℝ) * (4 + Real.log (U : ℝ)) *
                  (((U : ℝ) ^ (-(1 / 4 : ℝ)) * (U : ℝ) ^ (-s.re + (1 / 4 : ℝ))) /
                    (s.re - (1 / 4 : ℝ))) := by ring
          _ = (q : ℝ) * (4 + Real.log (U : ℝ)) *
                ((U : ℝ) ^ (-s.re) / (s.re - (1 / 4 : ℝ))) := by rw [hcancel_U]
      rw [hrew]
      have hm := mul_le_mul
        (mul_le_mul_of_nonneg_left h4_le (Nat.cast_nonneg q))
        hdiv_14 (by positivity) (by positivity)
      exact hm.trans_eq (by ring)
    have hs_norm_q : ‖s‖ * (q : ℝ) ≤ (U : ℝ) := by
      have hs_ceil : ‖s‖ ≤ ((Nat.ceil ‖s‖ + 4 : ℕ) : ℝ) := by
        have h1 : ‖s‖ ≤ (Nat.ceil ‖s‖ : ℝ) := Nat.le_ceil ‖s‖
        push_cast; linarith
      calc
        ‖s‖ * (q : ℝ) ≤ ((Nat.ceil ‖s‖ + 4 : ℕ) : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right hs_ceil (Nat.cast_nonneg q)
        _ = (U : ℝ) := by dsimp [U]; push_cast; ring
    calc
      ‖s‖ * ‖∫ t in Set.Ioi (U : ℝ),
          (Real.log t : ℂ) * (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) *
            (t : ℂ) ^ (-(s + 1))‖
          ≤ ‖s‖ * (48 * (q : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (hint_norm.trans ((le_of_eq hint_eval).trans hCU_eval))
              (norm_nonneg s)
      _ = 48 * (1 + Real.log (U : ℝ)) * ((‖s‖ * (q : ℝ)) / (U : ℝ)) := by ring
      _ ≤ 48 * (1 + Real.log (U : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hUR_pos).mpr hs_norm_q) (by positivity)
      _ ≤ 60 * (1 + Real.log (U : ℝ)) := by linarith
  have hLU_le_sq : 1 + Real.log (U : ℝ) ≤ (1 + Real.log (U : ℝ)) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (1 + Real.log (U : ℝ)) ^ 2 := by nlinarith
  have htri1 := norm_add_le
    (-(∑ n ∈ Icc 1 U, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
      (∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (Real.log (U : ℝ) : ℂ) * (U : ℂ) ^ (-s))
    ((∫ t in Set.Ioi (U : ℝ),
        (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))) -
      s * ∫ t in Set.Ioi (U : ℝ),
        (Real.log t : ℂ) * (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
  have htri2 := norm_add_le
    (-(∑ n ∈ Icc 1 U, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)))
    ((∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (Real.log (U : ℝ) : ℂ) * (U : ℂ) ^ (-s))
  have htri3 := norm_sub_le
    (∫ t in Set.Ioi (U : ℝ),
      (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
    (s * ∫ t in Set.Ioi (U : ℝ),
      (Real.log t : ℂ) * (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
  linarith

/-- **Horizontal Segment Mean-Value Theorem Bound for `DirichletCharacter.LFunction χ`**:
for any nontrivial `χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `[NeZero q]`), height `y : ℝ`, and
real abscissae `1 / 2 ≤ σ ≤ σ' ≤ 2` satisfying
`1 - 1 / (1 + log (q * (⌈|y|⌉₊ + 8))) ≤ σ`,
`‖LFunction χ (σ' + I * y) - LFunction χ (σ + I * y)‖ ≤
  75 * (σ' - σ) * (1 + Real.log ((q * (Nat.ceil |y| + 8) : ℕ) : ℝ)) ^ 2`. -/
theorem norm_LFunction_sub_le_of_horizontal_strip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ σ' : ℝ} (y : ℝ)
    (hσ_half : (1 / 2 : ℝ) ≤ σ) (hσσ' : σ ≤ σ') (hσ'_le2 : σ' ≤ 2)
    (hσ_strip :
      1 - 1 / (1 + Real.log ((q * (Nat.ceil |y| + 8) : ℕ) : ℝ)) ≤ σ) :
    ‖DirichletCharacter.LFunction χ ((σ' : ℂ) + Complex.I * (y : ℂ)) -
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤
      75 * (σ' - σ) *
        (1 + Real.log ((q * (Nat.ceil |y| + 8) : ℕ) : ℝ)) ^ 2 := by
  set z₁ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  set z₂ : ℂ := (σ' : ℂ) + Complex.I * (y : ℂ)
  set U_y : ℕ := q * (Nat.ceil |y| + 8)
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hUy1 : (1 : ℝ) ≤ (U_y : ℝ) := by
    have : 1 ≤ U_y := Nat.mul_pos hq_pos (by omega)
    exact_mod_cast this
  have hbound : ∀ z ∈ segment ℝ z₁ z₂,
      ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 75 * (1 + Real.log (U_y : ℝ)) ^ 2 := by
    intro z hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hz_re : ((1 - θ) • z₁ + θ • z₂).re = (1 - θ) * σ + θ * σ' := by
      simp [z₁, z₂, Complex.real_smul, Complex.add_re, Complex.mul_re]
    have hz_re_ge : σ ≤ ((1 - θ) • z₁ + θ • z₂).re := by
      rw [hz_re]; nlinarith
    have hz_re_le2 : ((1 - θ) • z₁ + θ • z₂).re ≤ 2 := by
      rw [hz_re]; nlinarith
    have hz_re_pos : 0 ≤ ((1 - θ) • z₁ + θ • z₂).re := by linarith
    have hz_im : ((1 - θ) • z₁ + θ • z₂).im = y := by
      simp [z₁, z₂, Complex.real_smul, Complex.add_im, Complex.mul_im]
      ring
    set w : ℂ := (1 - θ) • z₁ + θ • z₂
    have hw_norm : ‖w‖ ≤ |y| + 2 := by
      have hw_eq : w = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
        rw [mul_comm Complex.I, Complex.re_add_im]
      calc
        ‖w‖ = ‖(w.re : ℂ) + Complex.I * (w.im : ℂ)‖ := congrArg norm hw_eq
        _ ≤ ‖(w.re : ℂ)‖ + ‖Complex.I * (w.im : ℂ)‖ := norm_add_le _ _
        _ = |w.re| + |w.im| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 + |y| := by rw [abs_of_nonneg hz_re_pos, hz_im]; linarith
        _ = |y| + 2 := add_comm _ _
    have hceil_le : Nat.ceil ‖w‖ + 4 ≤ Nat.ceil |y| + 8 := by
      have h1 : ‖w‖ ≤ ((Nat.ceil |y| + 2 : ℕ) : ℝ) := by
        have hy_c : |y| ≤ (Nat.ceil |y| : ℝ) := Nat.le_ceil |y|
        push_cast; linarith
      have h2 : Nat.ceil ‖w‖ ≤ Nat.ceil |y| + 2 := Nat.ceil_le.mpr h1
      omega
    set U_w : ℕ := q * (Nat.ceil ‖w‖ + 4)
    have hUw_pos : (0 : ℝ) < (U_w : ℝ) := by
      have : 0 < U_w := Nat.mul_pos hq_pos (by omega)
      exact_mod_cast this
    have hUw1 : (1 : ℝ) ≤ (U_w : ℝ) := by
      have : 1 ≤ U_w := Nat.mul_pos hq_pos (by omega)
      exact_mod_cast this
    have hUw_le_Uy : (U_w : ℝ) ≤ (U_y : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left q hceil_le)
    have hlog_le : 1 + Real.log (U_w : ℝ) ≤ 1 + Real.log (U_y : ℝ) := by
      linarith [Real.log_le_log hUw_pos hUw_le_Uy]
    have hLUw_pos : 0 < 1 + Real.log (U_w : ℝ) := by linarith [Real.log_nonneg hUw1]
    have hstrip_w : 1 - 1 / (1 + Real.log (U_w : ℝ)) ≤ w.re := by
      have hinv : 1 / (1 + Real.log (U_y : ℝ)) ≤ 1 / (1 + Real.log (U_w : ℝ)) :=
        one_div_le_one_div_of_le hLUw_pos hlog_le
      change 1 - 1 / (1 + Real.log (U_y : ℝ)) ≤ σ at hσ_strip
      linarith
    have hderiv_w := norm_deriv_LFunction_le_log_sq_of_nontriv hχ
      (hσ_half.trans hz_re_ge) hstrip_w
    change ‖deriv (DirichletCharacter.LFunction χ) w‖ ≤ 75 * (1 + Real.log (U_w : ℝ)) ^ 2 at hderiv_w
    exact hderiv_w.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLUw_pos.le hlog_le 2) (by norm_num))
  have hmvt := (convex_segment z₁ z₂).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => DirichletCharacter.differentiable_LFunction hχ z)
    hbound (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
  have hdist : ‖z₂ - z₁‖ = σ' - σ := by
    have hsub : z₂ - z₁ = ((σ' - σ : ℝ) : ℂ) := by
      dsimp [z₁, z₂]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hσσ')]
  rw [hdist] at hmvt
  linarith

/-! ### Section 2: Uniform Pole & Critical-Line Bounds and Quantitative Polynomial-Log Zero-Free Region -/

/-- **Uniform Explicit Pole Bound for `DirichletCharacter.LFunctionTrivChar q (1 + x)`**:
for **every** modulus `q ≥ 1` (`[NeZero q]`) and **every** `x : ℝ` with `0 < x`,
`‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ≤ 1 + 1 / x`
with constant `1`, completely independent of `q`. -/
theorem norm_LFunctionTrivChar_one_add_le (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖ ≤ 1 + 1 / x := by
  have hs : 1 < (1 + (x : ℂ)).re := by simp [hx]
  have hsR : 1 < 1 + x := by linarith
  rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries 1 hs]
  unfold LSeries
  have hsum_term : Summable (fun n : ℕ =>
      LSeries.term (fun k : ℕ => (1 : DirichletCharacter ℂ q) (k : ZMod q)) (1 + (x : ℂ)) n) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ q) hs
  rw [hsum_term.tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add]
  have hsum_real : Summable (fun n : ℕ => 1 / ((n + 1 : ℝ) ^ (1 + x))) := by
    have h1 : Summable (fun k : ℕ => 1 / ((k : ℝ) ^ (1 + x))) :=
      Real.summable_one_div_nat_rpow.mpr hsR
    exact_mod_cast (summable_nat_add_iff 1).mpr h1
  have hpt : ∀ n : ℕ,
      ‖LSeries.term (fun k : ℕ => (1 : DirichletCharacter ℂ q) (k : ZMod q))
          (1 + (x : ℂ)) (n + 1)‖ ≤
        1 / ((n + 1 : ℝ) ^ (1 + x)) := by
    intro n
    simp only [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [← Complex.ofReal_natCast ((n + 1 : ℕ)),
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (1 + (x : ℂ)).re = 1 + x := by simp
    rw [hre]
    have hnum : ‖(1 : DirichletCharacter ℂ q) (((n + 1 : ℕ) : ZMod q))‖ ≤ 1 :=
      (1 : DirichletCharacter ℂ q).norm_le_one _
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hcast]
    exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hpos.le _)
  have htsum_le :
      ‖∑' n : ℕ, LSeries.term (fun k : ℕ => (1 : DirichletCharacter ℂ q) (k : ZMod q))
          (1 + (x : ℂ)) (n + 1)‖ ≤
        ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (1 + x)) :=
    (norm_tsum_le_tsum_norm (hsum_term.norm.comp_injective Nat.succ_injective)).trans
      (Summable.tsum_le_tsum hpt
        (hsum_term.norm.comp_injective Nat.succ_injective) hsum_real)
  have hzeta_aux := ZetaAsymptotics.zeta_limit_aux1 hsR
  have hterm_nn : 0 ≤ ZetaAsymptotics.termTSum (1 + x) :=
    tsum_nonneg fun n => ZetaAsymptotics.term_nonneg (n + 1) (1 + x)
  have hsub : (1 + x) - 1 = x := by ring
  rw [hsub] at hzeta_aux
  have hprod_nn : 0 ≤ (1 + x) * ZetaAsymptotics.termTSum (1 + x) :=
    mul_nonneg (by linarith) hterm_nn
  linarith

/-- **Uniform Explicit Pole Bound for `riemannZeta (1 + x)`** (`x > 0`):
`‖riemannZeta (1 + x)‖ ≤ 1 + 1 / x`. -/
theorem norm_riemannZeta_one_add_le {x : ℝ} (hx : 0 < x) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 1 + 1 / x := by
  have heq : riemannZeta (1 + (x : ℂ)) = DirichletCharacter.LFunctionTrivChar 1 (1 + (x : ℂ)) := by
    rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  rw [heq]
  exact norm_LFunctionTrivChar_one_add_le 1 hx

/-- Nonnegative Euler-factor logarithm combination `3 * (-log(1 - a)).re + 4 * (-log(1 - a * z)).re +
(-log(1 - a * z^2)).re ≥ 0` for `0 ≤ a < 1` and `‖z‖ = 1` (the `3 + 4 cos θ + cos(2θ) ≥ 0` kernel). -/
private lemma re_neg_log_three_four_one_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-Complex.log (1 - (a : ℂ))).re +
        4 * (-Complex.log (1 - (a : ℂ) * z)).re +
        (-Complex.log (1 - (a : ℂ) * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp [abs_of_nonneg ha₀, ha₁]
  have hac₁ : ‖(a : ℂ) * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖(a : ℂ) * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← Complex.ofReal_pow, Complex.div_natCast_re, Complex.ofReal_re, mul_pow,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, Complex.mul_re, ← sq, ← sq, ← Complex.sq_norm_sub_sq_re,
      norm_pow, hz]
    convert (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    rw [one_pow]
    ring

/-- Ramification-prime positivity `3 * (-log(1 - a)).re + (-log(1 - a * w)).re ≥ 0` (`0 ≤ a < 1`,
`‖w‖ = 1`) used at primes `p ∣ q` when replacing `LFunctionTrivChar q` by `riemannZeta`. -/
private lemma re_neg_log_three_zero_one_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {w : ℂ} (hw : ‖w‖ = 1) :
    0 ≤ 3 * (-Complex.log (1 - (a : ℂ))).re +
        (-Complex.log (1 - (a : ℂ) * w)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp [abs_of_nonneg ha₀, ha₁]
  have hac₂ : ‖(a : ℂ) * w‖ < 1 := by rwa [norm_mul, hw, mul_one]
  rw [← ((Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    (Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← Complex.ofReal_pow, Complex.div_natCast_re, Complex.ofReal_re, mul_pow,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    have hre_ge : -1 ≤ (w ^ n).re := by
      have habs : |(w ^ n).re| ≤ ‖w ^ n‖ := Complex.abs_re_le_norm (w ^ n)
      rw [norm_pow, hw, one_pow] at habs
      exact (abs_le.mp habs).1
    have han_nn : 0 ≤ a ^ n := pow_nonneg ha₀ n
    nlinarith

private lemma summable_neg_log_one_sub_prime_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => -Complex.log (1 - (p : ℂ) ^ (-s)) := by
  have hbound : ∀ p : Nat.Primes, ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
    intro p
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  refine (Nat.Primes.summable_rpow.mpr (by linarith)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hbound |>.of_norm.clog_one_sub.neg

/-- **Ramification-Free `3`–`4`–`1` Inequality for Quadratic Dirichlet Characters**:
for **every** quadratic Dirichlet character `χ : DirichletCharacter ℂ q` (`[NeZero q]`, `χ ^ 2 = 1`),
**every** `x : ℝ` with `0 < x`, and **every** `y : ℝ`,
`1 ≤ ‖riemannZeta (1 + x) ^ 3 * DirichletCharacter.LFunction χ (1 + x + I * y) ^ 4 *
  riemannZeta (1 + x + 2 * I * y)‖`
with `riemannZeta` (modulus `1`, zero $2^{\omega(q)}$ ramification loss!) in both outer slots. -/
theorem norm_riemannZeta_product_ge_one_of_quadratic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_sq : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x : ℂ)) ^ 3 *
        DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (y : ℂ)) ^ 4 *
        riemannZeta (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ := by
  have h₀ : 1 < (1 + (x : ℂ)).re := by simp [hx]
  have h₁ : 1 < (1 + (x : ℂ) + Complex.I * (y : ℂ)).re := by simp [hx]
  have h₂ : 1 < (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)).re := by simp [hx]
  rw [DirichletCharacter.LFunction_eq_LSeries χ h₁,
    ← riemannZeta_eulerProduct_exp_log h₀,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ h₁,
    ← riemannZeta_eulerProduct_exp_log h₂]
  have H₀ := summable_neg_log_one_sub_prime_cpow h₀
  have H₁ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ h₁
  have H₂ := summable_neg_log_one_sub_prime_cpow h₂
  have hsum₀ := (Complex.hasSum_re H₀.hasSum).summable.mul_left 3
  have hsum₁ := (Complex.hasSum_re H₁.hasSum).summable.mul_left 4
  have hsum₂ := (Complex.hasSum_re H₂.hasSum).summable
  simp only [← Complex.exp_nat_mul, Nat.cast_ofNat, ← Complex.exp_add, Complex.norm_exp,
    Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Real.one_le_exp_iff]
  rw [Complex.re_tsum H₀, Complex.re_tsum H₁, Complex.re_tsum H₂,
    ← tsum_mul_left, ← tsum_mul_left,
    ← hsum₀.tsum_add hsum₁, ← (hsum₀.add hsum₁).tsum_add hsum₂]
  refine tsum_nonneg fun p : Nat.Primes => ?_
  have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have hp_ne0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  let a : ℝ := ((p : ℕ) : ℝ) ^ (-(1 + x))
  have ha₀ : 0 ≤ a := Real.rpow_nonneg hp_pos.le _
  have ha₁ : a < 1 := by
    dsimp [a]
    rw [Real.rpow_neg hp_pos.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hp2) (by linarith))
  have haC : ((p : ℕ) : ℂ) ^ (-(1 + (x : ℂ))) = (a : ℂ) := by
    dsimp [a]
    rw [Complex.ofReal_cpow hp_pos.le, Complex.ofReal_natCast]
    congr 1; push_cast; ring
  by_cases hu : IsUnit (((p : ℕ) : ZMod q))
  · let z : ℂ := χ ((p : ℕ) : ZMod q) * ((p : ℕ) : ℂ) ^ (-(Complex.I * (y : ℂ)))
    have hz : ‖z‖ = 1 := by
      dsimp [z]
      rw [norm_mul, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      simp
    have hχp_sq : (χ ((p : ℕ) : ZMod q)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, hχ_sq, MulChar.one_apply hu]
    have h1_eq :
        χ ((p : ℕ) : ZMod q) * ((p : ℕ) : ℂ) ^ (-(1 + (x : ℂ) + Complex.I * (y : ℂ))) =
          (a : ℂ) * z := by
      dsimp [z]; rw [← haC]
      have hexp : -(1 + (x : ℂ) + Complex.I * (y : ℂ)) =
          -(1 + (x : ℂ)) + -(Complex.I * (y : ℂ)) := by ring
      rw [hexp, Complex.cpow_add _ _ hp_ne0]; ring
    have h2_eq :
        ((p : ℕ) : ℂ) ^ (-(1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))) = (a : ℂ) * z ^ 2 := by
      dsimp [z]
      rw [mul_pow, hχp_sq, one_mul, ← haC, ← Complex.cpow_nat_mul]
      have hexp : -(1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)) =
          -(1 + (x : ℂ)) + (2 : ℕ) * -(Complex.I * (y : ℂ)) := by push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hp_ne0]
    rw [haC, h1_eq, h2_eq]
    exact re_neg_log_three_four_one_nonneg ha₀ ha₁ hz
  · rw [MulChar.map_nonunit χ hu, zero_mul, sub_zero, Complex.log_one, neg_zero, Complex.zero_re,
      mul_zero, add_zero]
    let w : ℂ := ((p : ℕ) : ℂ) ^ (-(2 * Complex.I * (y : ℂ)))
    have hw : ‖w‖ = 1 := by
      dsimp [w]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      simp
    have hw_eq :
        ((p : ℕ) : ℂ) ^ (-(1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))) = (a : ℂ) * w := by
      dsimp [w]; rw [← haC]
      have hexp : -(1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)) =
          -(1 + (x : ℂ)) + -(2 * Complex.I * (y : ℂ)) := by ring
      rw [hexp, Complex.cpow_add _ _ hp_ne0]
    rw [haC, hw_eq]
    exact re_neg_log_three_zero_one_nonneg ha₀ ha₁ hw

private lemma norm_cpow_unit_step_sub_antideriv_le {s : ℂ} (hs : 1 < s.re)
    {U : ℕ} (hU1 : 1 ≤ U) (k : ℕ) :
    ‖((U + 1 + k : ℕ) : ℂ) ^ (-s) -
        ((((U + (k + 1) : ℕ) : ℂ) ^ (1 - s) / (1 - s)) -
          (((U + k : ℕ) : ℂ) ^ (1 - s) / (1 - s)))‖ ≤
      ‖s‖ / ((U + k : ℕ) : ℝ) ^ 2 := by
  set a : ℝ := ((U + k : ℕ) : ℝ)
  set b : ℝ := ((U + 1 + k : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by dsimp [a]; exact_mod_cast (by omega : 1 ≤ U + k)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hab : b = a + 1 := by dsimp [a, b]; push_cast; ring
  have ha_le_b : a ≤ b := by linarith
  have hint_F :
      ∫ t in a..b, (t : ℂ) ^ (-s) =
        (((U + (k + 1) : ℕ) : ℂ) ^ (1 - s) / (1 - s)) -
          (((U + k : ℕ) : ℂ) ^ (1 - s) / (1 - s)) := by
    have hr_ne : (-s : ℂ) ≠ -1 := by
      intro h
      have hc := congrArg Complex.re h
      simp at hc; linarith
    have h0_not : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le ha_le_b]; intro h0; linarith [h0.1]
    rw [integral_cpow (Or.inr ⟨hr_ne, h0_not⟩)]
    have hexp : -s + 1 = 1 - s := by ring
    rw [hexp]
    have hcast1 : ((U + (k + 1) : ℕ) : ℂ) = (b : ℂ) := by dsimp [b]; push_cast; ring
    have hcast0 : ((U + k : ℕ) : ℂ) = (a : ℂ) := (Complex.ofReal_natCast (U + k)).symm
    rw [hcast1, hcast0, sub_div]
  have hint_const : ∫ _t in a..b, ((b : ℂ) ^ (-s)) = (b : ℂ) ^ (-s) := by
    rw [intervalIntegral.integral_const, hab, add_sub_cancel_left, one_smul]
  have hb_cast : ((U + 1 + k : ℕ) : ℂ) = (b : ℂ) := (Complex.ofReal_natCast (U + 1 + k)).symm
  rw [hb_cast, ← hint_const, ← hint_F]
  have hcts_t : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le ha_le_b]
    refine continuousOn_of_forall_continuousAt fun t ht => ?_
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    exact Complex.continuousAt_ofReal_cpow_const t (-s) (Or.inr ht_pos.ne')
  rw [← intervalIntegral.integral_sub intervalIntegrable_const
    (hcts_t.intervalIntegrable)]
  have hpt_mvt : ∀ t ∈ Set.Ioc a b,
      ‖(b : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖ ≤ ‖s‖ / a ^ 2 := by
    intro t ht
    have hseg_deriv : ∀ z ∈ segment ℝ (t : ℂ) (b : ℂ),
        ‖deriv (fun w : ℂ => w ^ (-s)) z‖ ≤ ‖s‖ / a ^ 2 := by
      intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only
      set u : ℝ := (1 - θ) * t + θ * b
      have hu_ge_a : a ≤ u := by dsimp [u]; nlinarith [ht.1]
      have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu_ge_a
      have hz_u : (1 - θ) • (t : ℂ) + θ • (b : ℂ) = (u : ℂ) := by
        dsimp [u]; push_cast; ring
      rw [hz_u]
      have hslit : (u : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hu_pos]))
      have hd : HasDerivAt (fun w : ℂ => w ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) :=
        ((hasDerivAt_id (u : ℂ)).cpow_const hslit).congr_deriv (by simp only [id]; ring)
      rw [hd.deriv, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [hre]
      have hrpow_le : u ^ (-(s.re + 1)) ≤ a ^ (-2 : ℝ) := by
        have h1 : u ^ (-(s.re + 1)) ≤ u ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (ha1.trans hu_ge_a) (by linarith)
        have h2 : u ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hu_pos.le, Real.rpow_neg ha_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos 2)
            (Real.rpow_le_rpow ha_pos.le hu_ge_a (by norm_num))
        exact h1.trans h2
      have ha2_eq : a ^ (-2 : ℝ) = 1 / a ^ 2 := by
        rw [Real.rpow_neg ha_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
      calc
        ‖s‖ * u ^ (-(s.re + 1))
            ≤ ‖s‖ * (1 / a ^ 2) :=
              mul_le_mul_of_nonneg_left (hrpow_le.trans_eq ha2_eq) (norm_nonneg s)
        _ = ‖s‖ / a ^ 2 := by ring
    have hdiff_seg : ∀ z ∈ segment ℝ (t : ℂ) (b : ℂ),
        DifferentiableAt ℂ (fun w : ℂ => w ^ (-s)) z := by
      intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only
      have hu_pos : 0 < (1 - θ) * t + θ * b := by nlinarith [ht.1]
      have hz_u : (1 - θ) • (t : ℂ) + θ • (b : ℂ) = (((1 - θ) * t + θ * b : ℝ) : ℂ) := by
        rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hz_u]
      exact differentiableAt_id.cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hu_pos])))
    have hm := (convex_segment (t : ℂ) (b : ℂ)).norm_image_sub_le_of_norm_deriv_le
      hdiff_seg hseg_deriv (left_mem_segment ℝ (t : ℂ) (b : ℂ))
      (right_mem_segment ℝ (t : ℂ) (b : ℂ))
    have hbt : ‖(b : ℂ) - (t : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1, ht.2]
    calc
      ‖(b : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖
          ≤ (‖s‖ / a ^ 2) * ‖(b : ℂ) - (t : ℂ)‖ := hm
      _ ≤ (‖s‖ / a ^ 2) * 1 := mul_le_mul_of_nonneg_left hbt (by positivity)
      _ = ‖s‖ / a ^ 2 := mul_one _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖s‖ / a ^ 2) fun t ht => by
      rw [Set.uIoc_of_le ha_le_b] at ht
      exact hpt_mvt t ht
  have hba : |b - a| = 1 := by rw [hab]; norm_num
  rw [hba, mul_one] at hint_le
  exact hint_le

private lemma sum_range_one_div_add_sq_le {U : ℕ} (hU1 : 1 ≤ U) (M : ℕ) :
    ∑ k ∈ range M, 1 / ((U + k : ℕ) : ℝ) ^ 2 ≤ 2 / (U : ℝ) := by
  have hUR_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUR1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU1
  cases M with
  | zero => simp; positivity
  | succ m =>
    have htele : ∀ n : ℕ,
        ∑ k ∈ range (n + 1), 1 / ((U + k : ℕ) : ℝ) ^ 2 ≤
          1 / (U : ℝ) ^ 2 + (1 / (U : ℝ) - 1 / ((U + n : ℕ) : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ j ihj =>
        rw [Finset.sum_range_succ]
        have ha : (0 : ℝ) < ((U + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U + j)
        have hb : ((U + (j + 1) : ℕ) : ℝ) = ((U + j : ℕ) : ℝ) + 1 := by push_cast; ring
        have hstep :
            1 / ((U + (j + 1) : ℕ) : ℝ) ^ 2 ≤
              1 / ((U + j : ℕ) : ℝ) - 1 / ((U + (j + 1) : ℕ) : ℝ) := by
          rw [hb, div_sub_div _ _ ha.ne' (by linarith)]
          have hnum : (1 : ℝ) * (((U + j : ℕ) : ℝ) + 1) - ((U + j : ℕ) : ℝ) * 1 = 1 := by ring
          rw [hnum]
          refine one_div_le_one_div_of_le (mul_pos ha (by linarith)) ?_
          nlinarith
        linarith
    have h1 := htele m
    have hU_sq : 1 / (U : ℝ) ^ 2 ≤ 1 / (U : ℝ) :=
      one_div_le_one_div_of_le hUR_pos (by nlinarith)
    have hpos_m : (0 : ℝ) ≤ 1 / ((U + m : ℕ) : ℝ) := by positivity
    linarith [show 1 / (U : ℝ) + 1 / (U : ℝ) = 2 / (U : ℝ) by ring]

/-- **Explicit Logarithmic + Away-From-Pole Bound for `riemannZeta s` on `1 < s.re`**:
for **every** `s : ℂ` with `1 < s.re` and `s.im ≠ 0`, setting `U : ℕ := Nat.ceil ‖s‖ + 4`,
`‖riemannZeta s‖ ≤ 4 + Real.log (U : ℝ) + 2 / |s.im|`. -/
theorem norm_riemannZeta_le_of_one_lt_re_im_ne_zero {s : ℂ}
    (hs : 1 < s.re) (him : s.im ≠ 0) :
    let U : ℕ := Nat.ceil ‖s‖ + 4
    ‖riemannZeta s‖ ≤ 4 + Real.log (U : ℝ) + 2 / |s.im| := by
  intro U
  have hU_ge4 : 4 ≤ U := by dsimp [U]; omega
  have hU1 : 1 ≤ U := by omega
  have hUR_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hs_norm_U : ‖s‖ ≤ (U : ℝ) := by
    have h1 : ‖s‖ ≤ (Nat.ceil ‖s‖ : ℝ) := Nat.le_ceil ‖s‖
    dsimp [U]; push_cast; linarith
  have h1_sub_norm : |s.im| ≤ ‖1 - s‖ := by
    have him_eq : |(1 - s).im| = |s.im| := by simp
    rw [← him_eq]
    exact Complex.abs_im_le_norm (1 - s)
  have him_pos : 0 < |s.im| := abs_pos.mpr him
  have hsum : Summable (LSeries.term (1 : ℕ → ℂ) s) := LSeriesSummable_one_iff.mpr hs
  rw [← LSeries_one_eq_riemannZeta hs]
  unfold LSeries
  have hseq_tendsto :
      Tendsto (fun M : ℕ => ‖∑ n ∈ range ((U + 1) + M), LSeries.term (1 : ℕ → ℂ) s n‖)
        atTop (𝓝 ‖∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s n‖) := by
    have ht1 :
        Tendsto (fun M : ℕ => ‖∑ n ∈ range (M + (U + 1)), LSeries.term (1 : ℕ → ℂ) s n‖)
          atTop (𝓝 ‖∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s n‖) :=
      ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat (U + 1))).norm
    exact ht1.congr fun M => by rw [Nat.add_comm]
  refine le_of_tendsto' hseq_tendsto fun M => ?_
  have hsplit_range :
      ∑ n ∈ range (U + 1 + M), LSeries.term (1 : ℕ → ℂ) s n =
        (∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)) +
          ∑ k ∈ range M, ((U + 1 + k : ℕ) : ℂ) ^ (-s) := by
    rw [Finset.sum_range_add]
    congr 1
    · have hIcc : range (U + 1) = insert 0 (Icc 1 U) := by
        ext n; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hIcc, sum_insert (by simp), LSeries.term_zero, zero_add]
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, Complex.cpow_neg, one_div]
    · refine sum_congr rfl fun k _ => ?_
      have hk0 : U + 1 + k ≠ 0 := by omega
      rw [LSeries.term_of_ne_zero hk0, Pi.one_apply, Complex.cpow_neg, one_div]
  rw [hsplit_range]
  have hhead : ‖∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)‖ ≤ 1 + Real.log (U : ℝ) := by
    calc
      ‖∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ Icc 1 U, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 U, (n : ℝ)⁻¹ := by
            refine sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
            have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR_pos,
              Complex.neg_re, ← Real.rpow_neg_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)
      _ ≤ 1 + Real.log (U : ℝ) := TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log U hU1
  let F : ℕ → ℂ := fun k => ((U + k : ℕ) : ℂ) ^ (1 - s) / (1 - s)
  have htail_decomp :
      ∑ k ∈ range M, ((U + 1 + k : ℕ) : ℂ) ^ (-s) =
        (F M - F 0) + ∑ k ∈ range M, (((U + 1 + k : ℕ) : ℂ) ^ (-s) - (F (k + 1) - F k)) := by
    rw [sum_sub_distrib, Finset.sum_range_sub F M]
    abel
  have hFM_le : ‖F M - F 0‖ ≤ 2 / |s.im| := by
    have hF_norm : ∀ k : ℕ, ‖F k‖ ≤ 1 / |s.im| := by
      intro k
      dsimp [F]
      have hUk_pos : (0 : ℝ) < ((U + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U + k)
      have hUk1 : (1 : ℝ) ≤ ((U + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ U + k)
      rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hUk_pos]
      have hre : (1 - s).re = 1 - s.re := by simp
      rw [hre]
      have hnum : ((U + k : ℕ) : ℝ) ^ (1 - s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hUk1 (by linarith)
      calc
        ((U + k : ℕ) : ℝ) ^ (1 - s.re) / ‖1 - s‖
            ≤ 1 / ‖1 - s‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ 1 / |s.im| := one_div_le_one_div_of_le him_pos h1_sub_norm
    calc
      ‖F M - F 0‖ ≤ ‖F M‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 1 / |s.im| + 1 / |s.im| := add_le_add (hF_norm M) (hF_norm 0)
      _ = 2 / |s.im| := by ring
  have herr_sum :
      ‖∑ k ∈ range M, (((U + 1 + k : ℕ) : ℂ) ^ (-s) - (F (k + 1) - F k))‖ ≤ 2 := by
    calc
      ‖∑ k ∈ range M, (((U + 1 + k : ℕ) : ℂ) ^ (-s) - (F (k + 1) - F k))‖
          ≤ ∑ k ∈ range M, ‖((U + 1 + k : ℕ) : ℂ) ^ (-s) - (F (k + 1) - F k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range M, ‖s‖ / ((U + k : ℕ) : ℝ) ^ 2 :=
            sum_le_sum fun k _ => norm_cpow_unit_step_sub_antideriv_le hs hU1 k
      _ = ‖s‖ * ∑ k ∈ range M, 1 / ((U + k : ℕ) : ℝ) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
      _ ≤ ‖s‖ * (2 / (U : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_range_one_div_add_sq_le hU1 M) (norm_nonneg s)
      _ = 2 * (‖s‖ / (U : ℝ)) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hUR_pos).mpr hs_norm_U) (by norm_num)
      _ = 2 := mul_one 2
  rw [htail_decomp]
  have htri1 := norm_add_le
    (∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s))
    ((F M - F 0) + ∑ k ∈ range M, (((U + 1 + k : ℕ) : ℂ) ^ (-s) - (F (k + 1) - F k)))
  have htri2 := norm_add_le
    (F M - F 0)
    (∑ k ∈ range M, (((U + 1 + k : ℕ) : ℂ) ^ (-s) - (F (k + 1) - F k)))
  linarith

/-- **Unconditional Explicit Polynomial-Log Zero-Free Region for Non-Quadratic Dirichlet Characters**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** non-quadratic Dirichlet character
`χ : DirichletCharacter ℂ q` (`χ ^ 2 ≠ 1`), and **every** `s : ℂ` (at **all** heights `s.im ∈ ℝ`,
including `s.im = 0`), if
`1 - (1 / 10^12) / (1 + log (q * (⌈|s.im|⌉₊ + 8)))^9 ≤ s.re`,
then `DirichletCharacter.LFunction χ s ≠ 0`. -/
theorem LFunction_ne_zero_of_polylog_strip_nonquadratic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 ≠ 1) {s : ℂ}
    (hs_strip :
      1 - (1 / (10 ^ 12 : ℝ)) /
          (1 + Real.log ((q * (Nat.ceil |s.im| + 8) : ℕ) : ℝ)) ^ 9 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hχ : χ ≠ 1 := by
    rintro rfl; simp at hχ2
  by_cases hs_ge1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs_ge1
  push Not at hs_ge1
  intro hzero
  set σ : ℝ := s.re
  set y : ℝ := s.im
  set U_y : ℕ := q * (Nat.ceil |y| + 8)
  set ℒ : ℝ := 1 + Real.log (U_y : ℝ)
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hUy_ge8 : 8 ≤ U_y := by
    dsimp [U_y]
    calc
      8 = 1 * 8 := by ring
      _ ≤ q * (Nat.ceil |y| + 8) := Nat.mul_le_mul hq_pos (by omega)
  have hUyR_pos : (0 : ℝ) < (U_y : ℝ) := by exact_mod_cast (by omega : 0 < U_y)
  have hUyR_ge8 : (8 : ℝ) ≤ (U_y : ℝ) := by exact_mod_cast hUy_ge8
  have hlogUy_ge1 : 1 ≤ Real.log (U_y : ℝ) := by
    have he : Real.exp 1 ≤ (U_y : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hℒ_ge2 : 2 ≤ ℒ := by dsimp [ℒ]; linarith
  have hℒ_pos : 0 < ℒ := by linarith
  have hℒ9_ge1 : 1 ≤ ℒ ^ 9 := one_le_pow₀ (by linarith)
  set δ : ℝ := 1 - σ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le_strip : δ ≤ (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9 := by
    change 1 - (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9 ≤ σ at hs_strip
    dsimp [δ]; linarith
  have hδ_tiny : δ ≤ 1 / (10 ^ 12 : ℝ) :=
    hδ_le_strip.trans (div_le_self (by norm_num) hℒ9_ge1)
  set x : ℝ := 4 * δ
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le1 : x ≤ 1 := by dsimp [x]; linarith
  have hσ_half : (1 / 2 : ℝ) ≤ σ := by dsimp [δ] at hδ_tiny; linarith
  have hσσ' : σ ≤ 1 + x := by linarith
  have hσ'_le2 : 1 + x ≤ 2 := by linarith
  have hσ_dVP : 1 - 1 / ℒ ≤ σ := by
    have h1 : (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9 ≤ 1 / ℒ := by
      rw [div_le_div_iff₀ (pow_pos hℒ_pos 9) hℒ_pos]
      have hℒ_le9 : ℒ ^ 1 ≤ ℒ ^ 9 := pow_le_pow_right₀ (by linarith) (by decide)
      rw [pow_one] at hℒ_le9
      nlinarith
    dsimp [δ] at hδ_le_strip; linarith
  -- Rewrite `s = σ + I * y` and apply horizontal MVT on `[σ, 1 + x]`.
  have hs_decomp : (σ : ℂ) + Complex.I * (y : ℂ) = s := by
    dsimp [σ, y]; rw [mul_comm Complex.I, Complex.re_add_im]
  have hmvt := norm_LFunction_sub_le_of_horizontal_strip hχ y hσ_half hσσ' hσ'_le2 hσ_dVP
  rw [hs_decomp, hzero, sub_zero] at hmvt
  have hmid_le :
      ‖DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ≤
        375 * δ * ℒ ^ 2 := by
    have hcast : ((1 + x : ℝ) : ℂ) + Complex.I * (y : ℂ) =
        1 + (x : ℂ) + Complex.I * (y : ℂ) := by push_cast; ring
    rw [hcast] at hmvt
    have hlen : 1 + x - σ = 5 * δ := by dsimp [x, δ]; ring
    rw [hlen] at hmvt
    exact hmvt.trans_eq (by ring)
  -- Bound the first factor `‖LFunctionTrivChar q (1 + x)‖ ≤ 2 / x`.
  have hfirst_le : ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖ ≤ 2 / x := by
    have h1 := norm_LFunctionTrivChar_one_add_le q hx_pos
    have h2 : 1 ≤ 1 / x := (one_le_div hx_pos).mpr hx_le1
    linarith [show 1 / x + 1 / x = 2 / x by ring]
  -- Bound the third factor `‖LFunction (χ^2) (1 + x + 2 * I * y)‖ ≤ 30 * ℒ`.
  set z₃ : ℂ := 1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)
  have hz3_re : z₃.re = 1 + x := by dsimp [z₃]; simp
  have hz3_half : (1 / 2 : ℝ) ≤ z₃.re := by rw [hz3_re]; linarith
  set U₃ : ℕ := q * (Nat.ceil ‖z₃‖ + 4)
  have hU3_pos : (0 : ℝ) < (U₃ : ℝ) := by
    have : 0 < U₃ := Nat.mul_pos hq_pos (by omega)
    exact_mod_cast this
  have hU3_1 : (1 : ℝ) ≤ (U₃ : ℝ) := by
    have : 1 ≤ U₃ := Nat.mul_pos hq_pos (by omega)
    exact_mod_cast this
  have hz3_strip : 1 - 1 / (1 + Real.log (U₃ : ℝ)) ≤ z₃.re := by
    have hpos : 0 ≤ 1 / (1 + Real.log (U₃ : ℝ)) := by
      have := Real.log_nonneg hU3_1; positivity
    rw [hz3_re]; linarith
  have hthird_raw := norm_LFunction_le_log_of_nontriv hχ2 hz3_half hz3_strip
  change ‖DirichletCharacter.LFunction (χ ^ 2) z₃‖ ≤ 15 * (1 + Real.log (U₃ : ℝ)) at hthird_raw
  have hU3_le_Uy_sq : (U₃ : ℝ) ≤ (U_y : ℝ) ^ 2 := by
    have hz3_norm : ‖z₃‖ ≤ 2 + 2 * |y| := by
      dsimp [z₃]
      have h1 := norm_add_le (1 + (x : ℂ)) (2 * Complex.I * (y : ℂ))
      have h2 := norm_add_le (1 : ℂ) (x : ℂ)
      have hx_n : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      have hy_n : ‖2 * Complex.I * (y : ℂ)‖ = 2 * |y| := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [norm_one, hx_n] at h2
      rw [hy_n] at h1
      linarith
    have hceil3 : Nat.ceil ‖z₃‖ + 4 ≤ 2 * (Nat.ceil |y| + 8) := by
      have h1 : ‖z₃‖ ≤ ((2 * Nat.ceil |y| + 2 : ℕ) : ℝ) := by
        have hc : |y| ≤ (Nat.ceil |y| : ℝ) := Nat.le_ceil |y|
        push_cast; linarith
      have h2 : Nat.ceil ‖z₃‖ ≤ 2 * Nat.ceil |y| + 2 := Nat.ceil_le.mpr h1
      omega
    have hU3_2Uy : (U₃ : ℝ) ≤ 2 * (U_y : ℝ) := by
      have hnat : U₃ ≤ 2 * U_y := by
        dsimp [U₃, U_y]
        calc
          q * (Nat.ceil ‖z₃‖ + 4) ≤ q * (2 * (Nat.ceil |y| + 8)) :=
            Nat.mul_le_mul_left q hceil3
          _ = 2 * (q * (Nat.ceil |y| + 8)) := by ring
      exact_mod_cast hnat
    nlinarith
  have hlogU3 : 1 + Real.log (U₃ : ℝ) ≤ 2 * ℒ := by
    have hl := Real.log_le_log hU3_pos hU3_le_Uy_sq
    rw [Real.log_pow] at hl
    norm_num at hl
    dsimp [ℒ]; linarith
  have hthird_le : ‖DirichletCharacter.LFunction (χ ^ 2) z₃‖ ≤ 30 * ℒ :=
    hthird_raw.trans ((mul_le_mul_of_nonneg_left hlogU3 (by norm_num)).trans_eq (by ring))
  -- Combine via `DirichletCharacter.norm_LFunction_product_ge_one`.
  have hprod_ge1 := DirichletCharacter.norm_LFunction_product_ge_one χ hx_pos y
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at hprod_ge1
  have h1_pow3 : ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖ ^ 3 ≤ (2 / x) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hfirst_le 3
  have h2_pow4 :
      ‖DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 ≤
        (375 * δ * ℒ ^ 2) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hmid_le 4
  have hm12 := mul_le_mul h1_pow3 h2_pow4 (by positivity) (by positivity)
  have hm123 := mul_le_mul hm12 hthird_le (norm_nonneg _) (by positivity)
  have h1_le_prod : (1 : ℝ) ≤ ((2 / x) ^ 3 * (375 * δ * ℒ ^ 2) ^ 4) * (30 * ℒ) :=
    hprod_ge1.trans hm123
  have hsimp_prod :
      ((2 / x) ^ 3 * (375 * δ * ℒ ^ 2) ^ 4) * (30 * ℒ) =
        ((8 * 30 * (375 : ℝ) ^ 4) / 64) * (δ * ℒ ^ 9) := by
    dsimp [x]
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    field_simp [hδ_ne]
    ring
  rw [hsimp_prod] at h1_le_prod
  have hδℒ9 : δ * ℒ ^ 9 ≤ 1 / (10 ^ 12 : ℝ) :=
    (le_div_iff₀ (pow_pos hℒ_pos 9)).mp hδ_le_strip
  have hconst_lt : ((8 * 30 * (375 : ℝ) ^ 4) / 64) * (1 / (10 ^ 12 : ℝ)) < 1 := by norm_num
  have hcomb := mul_le_mul_of_nonneg_left hδℒ9
    (by norm_num : (0 : ℝ) ≤ (8 * 30 * (375 : ℝ) ^ 4) / 64)
  linarith

/-- **Unconditional Explicit Polynomial-Log Zero-Free Region for Quadratic Dirichlet Characters Away from the Real Axis**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** nontrivial quadratic Dirichlet character
`χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `χ ^ 2 = 1`), and **every** `s : ℂ` outside the real
Siegel–Landau interval `|s.im| ≥ 1 / (1 + log (q * (⌈|s.im|⌉₊ + 8)))`, if
`1 - (1 / 10^12) / (1 + log (q * (⌈|s.im|⌉₊ + 8)))^9 ≤ s.re`,
then `DirichletCharacter.LFunction χ s ≠ 0`. -/
theorem LFunction_ne_zero_of_polylog_strip_quadratic_away_real {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ_sq : χ ^ 2 = 1) {s : ℂ}
    (him_away :
      1 / (1 + Real.log ((q * (Nat.ceil |s.im| + 8) : ℕ) : ℝ)) ≤ |s.im|)
    (hs_strip :
      1 - (1 / (10 ^ 12 : ℝ)) /
          (1 + Real.log ((q * (Nat.ceil |s.im| + 8) : ℕ) : ℝ)) ^ 9 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hs_ge1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs_ge1
  push Not at hs_ge1
  intro hzero
  set σ : ℝ := s.re
  set y : ℝ := s.im
  set U_y : ℕ := q * (Nat.ceil |y| + 8)
  set ℒ : ℝ := 1 + Real.log (U_y : ℝ)
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hUy_ge8 : 8 ≤ U_y := by
    dsimp [U_y]
    calc
      8 = 1 * 8 := by ring
      _ ≤ q * (Nat.ceil |y| + 8) := Nat.mul_le_mul hq_pos (by omega)
  have hUyR_pos : (0 : ℝ) < (U_y : ℝ) := by exact_mod_cast (by omega : 0 < U_y)
  have hUyR_ge8 : (8 : ℝ) ≤ (U_y : ℝ) := by exact_mod_cast hUy_ge8
  have hlogUy_ge1 : 1 ≤ Real.log (U_y : ℝ) := by
    have he : Real.exp 1 ≤ (U_y : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hℒ_ge2 : 2 ≤ ℒ := by dsimp [ℒ]; linarith
  have hℒ_pos : 0 < ℒ := by linarith
  have hℒ9_ge1 : 1 ≤ ℒ ^ 9 := one_le_pow₀ (by linarith)
  have hy_pos : 0 < |y| := lt_of_lt_of_le (by dsimp [ℒ] at hℒ_pos; positivity) him_away
  set δ : ℝ := 1 - σ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le_strip : δ ≤ (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9 := by
    change 1 - (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9 ≤ σ at hs_strip
    dsimp [δ]; linarith
  have hδ_tiny : δ ≤ 1 / (10 ^ 12 : ℝ) :=
    hδ_le_strip.trans (div_le_self (by norm_num) hℒ9_ge1)
  set x : ℝ := 4 * δ
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le1 : x ≤ 1 := by dsimp [x]; linarith
  have hσ_half : (1 / 2 : ℝ) ≤ σ := by dsimp [δ] at hδ_tiny; linarith
  have hσσ' : σ ≤ 1 + x := by linarith
  have hσ'_le2 : 1 + x ≤ 2 := by linarith
  have hσ_dVP : 1 - 1 / ℒ ≤ σ := by
    have h1 : (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9 ≤ 1 / ℒ := by
      rw [div_le_div_iff₀ (pow_pos hℒ_pos 9) hℒ_pos]
      have hℒ_le9 : ℒ ^ 1 ≤ ℒ ^ 9 := pow_le_pow_right₀ (by linarith) (by decide)
      rw [pow_one] at hℒ_le9
      nlinarith
    dsimp [δ] at hδ_le_strip; linarith
  have hs_decomp : (σ : ℂ) + Complex.I * (y : ℂ) = s := by
    dsimp [σ, y]; rw [mul_comm Complex.I, Complex.re_add_im]
  have hmvt := norm_LFunction_sub_le_of_horizontal_strip hχ y hσ_half hσσ' hσ'_le2 hσ_dVP
  rw [hs_decomp, hzero, sub_zero] at hmvt
  have hmid_le :
      ‖DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ≤
        375 * δ * ℒ ^ 2 := by
    have hcast : ((1 + x : ℝ) : ℂ) + Complex.I * (y : ℂ) =
        1 + (x : ℂ) + Complex.I * (y : ℂ) := by push_cast; ring
    rw [hcast] at hmvt
    have hlen : 1 + x - σ = 5 * δ := by dsimp [x, δ]; ring
    rw [hlen] at hmvt
    exact hmvt.trans_eq (by ring)
  have hfirst_le : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 2 / x := by
    have h1 := norm_riemannZeta_one_add_le hx_pos
    have h2 : 1 ≤ 1 / x := (one_le_div hx_pos).mpr hx_le1
    linarith [show 1 / x + 1 / x = 2 / x by ring]
  -- Bound `‖riemannZeta (1 + x + 2 * I * y)‖ ≤ 30 * ℒ`.
  set z₃ : ℂ := 1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)
  have hz3_re : 1 < z₃.re := by dsimp [z₃]; simp [hx_pos]
  have hz3_im_eq : z₃.im = 2 * y := by dsimp [z₃]; simp
  have hz3_im_ne : z₃.im ≠ 0 := by
    rw [hz3_im_eq]
    exact mul_ne_zero two_ne_zero (abs_pos.mp hy_pos)
  have hthird_raw := norm_riemannZeta_le_of_one_lt_re_im_ne_zero hz3_re hz3_im_ne
  set W₃ : ℕ := Nat.ceil ‖z₃‖ + 4
  change ‖riemannZeta z₃‖ ≤ 4 + Real.log (W₃ : ℝ) + 2 / |z₃.im| at hthird_raw
  have hW3_pos : (0 : ℝ) < (W₃ : ℝ) := by dsimp [W₃]; positivity
  have hW3_le_Uy_sq : (W₃ : ℝ) ≤ (U_y : ℝ) ^ 2 := by
    have hz3_norm : ‖z₃‖ ≤ 2 + 2 * |y| := by
      dsimp [z₃]
      have h1 := norm_add_le (1 + (x : ℂ)) (2 * Complex.I * (y : ℂ))
      have h2 := norm_add_le (1 : ℂ) (x : ℂ)
      have hx_n : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      have hy_n : ‖2 * Complex.I * (y : ℂ)‖ = 2 * |y| := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [norm_one, hx_n] at h2
      rw [hy_n] at h1
      linarith
    have hceil3 : W₃ ≤ 2 * (Nat.ceil |y| + 8) := by
      dsimp [W₃]
      have h1 : ‖z₃‖ ≤ ((2 * Nat.ceil |y| + 2 : ℕ) : ℝ) := by
        have hc : |y| ≤ (Nat.ceil |y| : ℝ) := Nat.le_ceil |y|
        push_cast; linarith
      have h2 : Nat.ceil ‖z₃‖ ≤ 2 * Nat.ceil |y| + 2 := Nat.ceil_le.mpr h1
      omega
    have hW3_2Uy : (W₃ : ℝ) ≤ 2 * (U_y : ℝ) := by
      have hnat : W₃ ≤ 2 * U_y := by
        dsimp [U_y]
        calc
          W₃ ≤ 1 * (2 * (Nat.ceil |y| + 8)) := by simpa using hceil3
          _ ≤ q * (2 * (Nat.ceil |y| + 8)) := Nat.mul_le_mul_right _ hq_pos
          _ = 2 * (q * (Nat.ceil |y| + 8)) := by ring
      exact_mod_cast hnat
    nlinarith
  have hlogW3 : Real.log (W₃ : ℝ) ≤ 2 * Real.log (U_y : ℝ) := by
    have hl := Real.log_le_log hW3_pos hW3_le_Uy_sq
    rw [Real.log_pow] at hl; norm_num at hl; exact hl
  have him_div : 2 / |z₃.im| ≤ ℒ := by
    rw [hz3_im_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 / (2 * |y|) = 1 / |y| := by field_simp [hy_pos.ne']
    rw [h1]
    exact (div_le_iff₀ hy_pos).mpr ((div_le_iff₀ hℒ_pos).mp him_away |>.trans_eq (mul_comm _ _))
  have hthird_le : ‖riemannZeta z₃‖ ≤ 30 * ℒ := by
    dsimp [ℒ] at hℒ_ge2 him_div ⊢
    linarith
  -- Combine via `norm_riemannZeta_product_ge_one_of_quadratic`.
  have hprod_ge1 := norm_riemannZeta_product_ge_one_of_quadratic hχ_sq hx_pos y
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at hprod_ge1
  have h1_pow3 : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 ≤ (2 / x) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hfirst_le 3
  have h2_pow4 :
      ‖DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 ≤
        (375 * δ * ℒ ^ 2) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hmid_le 4
  have hm12 := mul_le_mul h1_pow3 h2_pow4 (by positivity) (by positivity)
  have hm123 := mul_le_mul hm12 hthird_le (norm_nonneg _) (by positivity)
  have h1_le_prod : (1 : ℝ) ≤ ((2 / x) ^ 3 * (375 * δ * ℒ ^ 2) ^ 4) * (30 * ℒ) :=
    hprod_ge1.trans hm123
  have hsimp_prod :
      ((2 / x) ^ 3 * (375 * δ * ℒ ^ 2) ^ 4) * (30 * ℒ) =
        ((8 * 30 * (375 : ℝ) ^ 4) / 64) * (δ * ℒ ^ 9) := by
    dsimp [x]
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    field_simp [hδ_ne]
    ring
  rw [hsimp_prod] at h1_le_prod
  have hδℒ9 : δ * ℒ ^ 9 ≤ 1 / (10 ^ 12 : ℝ) :=
    (le_div_iff₀ (pow_pos hℒ_pos 9)).mp hδ_le_strip
  have hconst_lt : ((8 * 30 * (375 : ℝ) ^ 4) / 64) * (1 / (10 ^ 12 : ℝ)) < 1 := by norm_num
  have hcomb := mul_le_mul_of_nonneg_left hδℒ9
    (by norm_num : (0 : ℝ) ≤ (8 * 30 * (375 : ℝ) ^ 4) / 64)
  linarith

/-- **Unified Unconditional Polynomial-Log Zero-Free Region for Nontrivial Dirichlet $L$-Functions**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** nontrivial `χ : DirichletCharacter ℂ q`
(`χ ≠ 1`), and **every** `s : ℂ` satisfying
`χ ^ 2 ≠ 1 ∨ 1 / (1 + log (q * (⌈|s.im|⌉₊ + 8))) ≤ |s.im|`,
if `1 - (1 / 10^12) / (1 + log (q * (⌈|s.im|⌉₊ + 8)))^9 ≤ s.re`,
then `DirichletCharacter.LFunction χ s ≠ 0`. -/
theorem LFunction_ne_zero_of_polylog_strip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hquad_or_im :
      χ ^ 2 ≠ 1 ∨
        1 / (1 + Real.log ((q * (Nat.ceil |s.im| + 8) : ℕ) : ℝ)) ≤ |s.im|)
    (hs_strip :
      1 - (1 / (10 ^ 12 : ℝ)) /
          (1 + Real.log ((q * (Nat.ceil |s.im| + 8) : ℕ) : ℝ)) ^ 9 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hχ2 : χ ^ 2 = 1
  · exact LFunction_ne_zero_of_polylog_strip_quadratic_away_real hχ hχ2
      (hquad_or_im.resolve_left (not_not.mpr hχ2)) hs_strip
  · exact LFunction_ne_zero_of_polylog_strip_nonquadratic hχ2 hs_strip

/-! ### Section 3: Character $L^2$ Plancherel Dispersion, Fixed-Cutoff Minor-Arc $\Omega_{Q_*}(X^3)$ Obstruction & Narrowed `(10, 35)` AP Target -/

private lemma conj_dirichletCharacter_of_isUnit {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) :
    starRingEnd ℂ (χ a) = χ (a⁻¹) := by
  have hnorm1 : ‖χ a‖ = 1 := by
    rw [← ha.unit_spec]
    exact DirichletCharacter.unit_norm_eq_one χ ha.unit
  have hne : χ a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
  have h1 : starRingEnd ℂ (χ a) * χ a = 1 := by
    rw [Complex.conj_mul', hnorm1]; norm_num
  have h2 : χ (a⁻¹) * χ a = 1 := by
    rw [← map_mul, mul_comm, ZMod.mul_inv_of_unit a ha, map_one]
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma sum_Icc_mul_dirichletCharacter_eq_sum_coprime {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, c n * χ (n : ZMod q) =
      ∑ b ∈ (range q).filter q.Coprime,
        (∑ n ∈ (Icc 1 N).filter (fun n => n % q = b), c n) * χ (b : ZMod q) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  -- Partition `Icc 1 N` into coprime vs non-coprime elements.
  have hcop_only :
      ∑ n ∈ Icc 1 N, c n * χ (n : ZMod q) =
        ∑ n ∈ (Icc 1 N).filter q.Coprime, c n * χ (n : ZMod q) := by
    symm
    refine sum_subset (filter_subset _ _) fun n _ hnot => ?_
    have hncop : ¬ n.Coprime q := fun h => hnot (mem_filter.mpr ⟨‹_›, h.symm⟩)
    have hnu : ¬ IsUnit (n : ZMod q) := mt (ZMod.isUnit_iff_coprime n q).mp hncop
    rw [MulChar.map_nonunit χ hnu, mul_zero]
  rw [hcop_only]
  -- Group `(Icc 1 N).filter q.Coprime` by `b = n % q ∈ (range q).filter q.Coprime`.
  have hmaps : ∀ n ∈ (Icc 1 N).filter q.Coprime, n % q ∈ (range q).filter q.Coprime := by
    intro n hn
    have hcop : q.Coprime n := (mem_filter.mp hn).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hq_pos), ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun b hb => ?_
  have hb_cop : q.Coprime b := (mem_filter.mp hb).2
  have hfilt_eq :
      ((Icc 1 N).filter q.Coprime).filter (fun n => n % q = b) =
        (Icc 1 N).filter (fun n => n % q = b) := by
    ext n
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    have hmod_eq : n % q = b := h.2
    have hcop_mod : q.Coprime (n % q) := hmod_eq.symm ▸ hb_cop
    rwa [Nat.Coprime, Nat.gcd_rec, ← Nat.gcd_comm]
  rw [hfilt_eq, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hmod : n % q = b := (mem_filter.mp hn).2
  have hcast : (n : ZMod q) = (b : ZMod q) := by
    rw [← hmod, ZMod.natCast_mod n q]
  rw [hcast]

/-- **Exact Multiplicative Character $L^2$ Plancherel Identity Modulo `q`**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), sequence `c : ℕ → ℂ`, and length `N : ℕ`,
`∑_{χ mod q} ‖∑_{n=1}^N c(n) χ(n)‖^2 =
  φ(q) * ∑_{b < q, gcd(b, q) = 1} ‖∑_{1 ≤ n ≤ N, n % q = b} c(n)‖^2`. -/
theorem sum_dirichletCharacter_norm_twist_sq_eq (q : ℕ) [NeZero q] (c : ℕ → ℂ) (N : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Icc 1 N, c n * χ (n : ZMod q)‖ ^ 2 =
      (q.totient : ℝ) *
        ∑ b ∈ (range q).filter q.Coprime,
          ‖∑ n ∈ (Icc 1 N).filter (fun n => n % q = b), c n‖ ^ 2 := by
  let R := (range q).filter q.Coprime
  let S : ℕ → ℂ := fun b => ∑ n ∈ (Icc 1 N).filter (fun n => n % q = b), c n
  have hrew : ∀ χ : DirichletCharacter ℂ q,
      ∑ n ∈ Icc 1 N, c n * χ (n : ZMod q) = ∑ b ∈ R, S b * χ (b : ZMod q) :=
    fun χ => sum_Icc_mul_dirichletCharacter_eq_sum_coprime χ c N
  simp_rw [hrew]
  apply Complex.ofReal_inj.mp
  push_cast
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = starRingEnd ℂ z * z :=
    fun z => (Complex.conj_mul' z).symm
  simp_rw [hnorm_sq]
  have hexpand : ∀ χ : DirichletCharacter ℂ q,
      starRingEnd ℂ (∑ b ∈ R, S b * χ (b : ZMod q)) * (∑ b ∈ R, S b * χ (b : ZMod q)) =
        ∑ b₁ ∈ R, ∑ b₂ ∈ R,
          (starRingEnd ℂ (S b₁) * S b₂) * (χ ((b₁ : ZMod q)⁻¹) * χ (b₂ : ZMod q)) := by
    intro χ
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun b₁ hb₁ => ?_
    have hu₁ : IsUnit (b₁ : ZMod q) :=
      (ZMod.isUnit_iff_coprime b₁ q).mpr (mem_filter.mp hb₁).2.symm
    rw [map_mul, conj_dirichletCharacter_of_isUnit χ hu₁, mul_sum]
    refine sum_congr rfl fun b₂ _ => by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap :
      (∑ b₁ ∈ R, ∑ χ : DirichletCharacter ℂ q, ∑ b₂ ∈ R,
          (starRingEnd ℂ (S b₁) * S b₂) * (χ ((b₁ : ZMod q)⁻¹) * χ (b₂ : ZMod q))) =
        ∑ b₁ ∈ R, ∑ b₂ ∈ R,
          (starRingEnd ℂ (S b₁) * S b₂) *
            (∑ χ : DirichletCharacter ℂ q, χ ((b₁ : ZMod q)⁻¹) * χ (b₂ : ZMod q)) := by
    refine sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b₂ _ => (mul_sum _ _ _).symm
  rw [hswap]
  have hinner : ∀ b₁ ∈ R,
      ∑ b₂ ∈ R,
        (starRingEnd ℂ (S b₁) * S b₂) *
          (∑ χ : DirichletCharacter ℂ q, χ ((b₁ : ZMod q)⁻¹) * χ (b₂ : ZMod q)) =
        (q.totient : ℂ) * (starRingEnd ℂ (S b₁) * S b₁) := by
    intro b₁ hb₁
    rcases mem_filter.mp hb₁ with ⟨hb₁_lt, hb₁_cop⟩
    rw [mem_range] at hb₁_lt
    have hu₁ : IsUnit (b₁ : ZMod q) := (ZMod.isUnit_iff_coprime b₁ q).mpr hb₁_cop.symm
    have hpt : ∀ b₂ ∈ R,
        (starRingEnd ℂ (S b₁) * S b₂) *
            (∑ χ : DirichletCharacter ℂ q, χ ((b₁ : ZMod q)⁻¹) * χ (b₂ : ZMod q)) =
          if b₂ = b₁ then (q.totient : ℂ) * (starRingEnd ℂ (S b₁) * S b₁) else 0 := by
      intro b₂ hb₂
      have hb₂_lt : b₂ < q := mem_range.mp (mem_filter.mp hb₂).1
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu₁ (b₂ : ZMod q)]
      have heq_iff : ((b₁ : ZMod q) = (b₂ : ZMod q)) ↔ b₂ = b₁ := by
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hb₁_lt, ZMod.val_natCast_of_lt hb₂_lt, eq_comm] at hv
        · rintro rfl; rfl
      by_cases hb : b₂ = b₁
      · subst hb; simp; ring
      · simp [mt heq_iff.mp hb, hb]
    rw [sum_congr rfl hpt, Finset.sum_ite_eq' R b₁]
    simp [hb₁]
  rw [sum_congr rfl hinner, ← mul_sum]

open scoped Classical in
/-- **Exact Character-Sum Error Decomposition of `oddPrimeCountAP t q b`**:
for every `q ≥ 1` (`[NeZero q]`), `b < q` (`q.Coprime b`), and `t : ℕ`,
`oddPrimeCountAP t q b - (1 / φ(q)) * ∑_{1 ≤ n ≤ t, q.Coprime n} oddVonMangoldt n`
equals the real part of `(1 / φ(q)) * ∑_{χ ≠ 1} χ(b⁻¹) * ∑_{n=1}^t oddVonMangoldt n * χ(n)`. -/
theorem oddPrimeCountAP_sub_coprimeAvg_eq_nontriv_charSum {q b : ℕ} [NeZero q]
    (hb_lt : b < q) (hb_cop : q.Coprime b) (t : ℕ) :
    oddPrimeCountAP t q b -
        (1 / (q.totient : ℝ)) * ∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n =
      ((1 / (q.totient : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          χ ((b : ZMod q)⁻¹) *
            (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q))).re := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
  have hu_b : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb_cop.symm
  -- Evaluate the full sum over ALL `χ : DirichletCharacter ℂ q`.
  have hfull :
      (1 / (q.totient : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            χ ((b : ZMod q)⁻¹) *
              (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q)) =
        (oddPrimeCountAP t q b : ℂ) := by
    have hswap :
        ∑ χ : DirichletCharacter ℂ q,
            χ ((b : ZMod q)⁻¹) *
              (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q)) =
          ∑ n ∈ Icc 1 t,
            (oddVonMangoldt n : ℂ) *
              (∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * χ (n : ZMod q)) := by
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun n _ => ?_
      refine sum_congr rfl fun χ _ => by ring
    rw [hswap]
    have hpt : ∀ n ∈ Icc 1 t,
        (oddVonMangoldt n : ℂ) *
            (∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * χ (n : ZMod q)) =
          if n % q = b then (q.totient : ℂ) * (oddVonMangoldt n : ℂ) else 0 := by
      intro n _
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu_b (n : ZMod q)]
      have heq_iff : ((b : ZMod q) = (n : ZMod q)) ↔ n % q = b := by
        rw [← ZMod.natCast_mod n q]
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hb_lt,
            ZMod.val_natCast_of_lt (Nat.mod_lt n hq_pos), eq_comm] at hv
        · intro h; rw [h]
      by_cases hmod : n % q = b
      · simp [heq_iff.mpr hmod, hmod]; ring
      · simp [mt heq_iff.mp hmod, hmod]
    rw [sum_congr rfl hpt, ← sum_filter, ← mul_sum]
    unfold oddPrimeCountAP
    rw [Complex.ofReal_sum]
    field_simp [htot_ne]
  -- Evaluate the `χ = 1` term.
  have htriv :
      (1 : DirichletCharacter ℂ q) ((b : ZMod q)⁻¹) *
          (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) =
        ((∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n : ℝ) : ℂ) := by
    have h1_binv : (1 : DirichletCharacter ℂ q) ((b : ZMod q)⁻¹) = 1 := by
      have hprod :
          (1 : DirichletCharacter ℂ q) ((b : ZMod q)⁻¹) *
            (1 : DirichletCharacter ℂ q) (b : ZMod q) = 1 := by
        rw [← map_mul, mul_comm, ZMod.mul_inv_of_unit _ hu_b, map_one]
      rwa [MulChar.one_apply hu_b, mul_one] at hprod
    rw [h1_binv, one_mul, Complex.ofReal_sum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hcop : q.Coprime n
    · have hu_n : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop.symm
      simp [hcop, MulChar.one_apply hu_n]
    · have hnu_n : ¬ IsUnit (n : ZMod q) :=
        fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu).symm
      simp [hcop, MulChar.map_nonunit _ hnu_n]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => χ ((b : ZMod q)⁻¹) *
      (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q)))
    (mem_univ 1)
  have herase :
      (1 / (q.totient : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ ((b : ZMod q)⁻¹) *
              (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q)) =
        (oddPrimeCountAP t q b : ℂ) -
          (1 / (q.totient : ℂ)) *
            ((∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n : ℝ) : ℂ) := by
    have hmul := congrArg (fun z : ℂ => (1 / (q.totient : ℂ)) * z) hsplit
    rw [mul_add, htriv, hfull] at hmul
    linear_combination hmul
  rw [herase]
  have hre_cast :
      ((oddPrimeCountAP t q b : ℂ) -
        (1 / (q.totient : ℂ)) *
          ((∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n : ℝ) : ℂ)).re =
        oddPrimeCountAP t q b -
          (1 / (q.totient : ℝ)) * ∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n := by
    have hc :
        (oddPrimeCountAP t q b : ℂ) -
            (1 / (q.totient : ℂ)) *
              ((∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n : ℝ) : ℂ) =
          (((oddPrimeCountAP t q b -
            (1 / (q.totient : ℝ)) * ∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  exact hre_cast.symm

/-! #### 3B. Unconditional Fixed-Cutoff Minor-Arc $\Omega_{Q_*}(X^3)$ Prime-Denominator Obstruction -/

/-- For any prime `p > Q_*` (`Nat.Prime p`) and any ambient grid `M` divisible by `p` (`p ∣ M`)
large enough that `p * (Q_* * (H + Q_*) + 1) ≤ M`, the rational frequency `M / p` lies strictly
outside `fareyMajorArcs M Q_* H` (and inside `range (M / 2)` whenever `3 ≤ p`). -/
theorem div_prime_not_mem_fareyMajorArcs {M Q_star H p : ℕ}
    (hp : Nat.Prime p) (hQp : Q_star < p) (hdvd : p ∣ M)
    (hsep : p * (Q_star * (H + Q_star) + 1) ≤ M) :
    M / p ∉ fareyMajorArcs M Q_star H := by
  have hp_pos : 0 < p := hp.pos
  set D : ℕ := M / p
  have hpD : p * D = M := Nat.mul_div_cancel' hdvd
  have hD_ge : Q_star * (H + Q_star) + 1 ≤ D :=
    Nat.le_of_mul_le_mul_left (by rwa [hpD]) hp_pos
  have hD_pos : 0 < D := lt_of_lt_of_le (Nat.succ_pos _) hD_ge
  have hM_pos : 0 < M := by rw [← hpD]; exact Nat.mul_pos hp_pos hD_pos
  intro hmem
  unfold fareyMajorArcs at hmem
  rcases mem_image.mp hmem with ⟨⟨q, a, h⟩, ht, hfreq⟩
  rcases mem_fareyMajorArcTriples.mp ht with ⟨hq_I, ha_mem, hh_mem⟩
  dsimp only at hq_I ha_mem hh_mem hfreq
  rcases mem_Icc.mp hq_I with ⟨hq1, hq_le⟩
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have ha_lt : a < q := mem_range.mp (mem_filter.mp ha_mem).1
  rcases mem_Icc.mp hh_mem with ⟨hh_lo, hh_hi⟩
  -- Unfold `majorArcFreq M (q, a, h) = D` as a congruence modulo `M` in `ℤ`.
  unfold majorArcFreq at hfreq
  dsimp only at hfreq
  have hcast := cast_modNat hM_pos (((a * (M / q) : ℕ) : ℤ) + h)
  rw [hfreq] at hcast
  set z : ℤ := ((a * (M / q) : ℕ) : ℤ) + h
  set k : ℤ := z / (M : ℤ)
  have hz_eq : (D : ℤ) + (M : ℤ) * k = z := by
    have hdiv := Int.emod_add_mul_ediv z (M : ℤ)
    rwa [← hcast] at hdiv
  -- Use `q * (M / q) + M % q = M = p * D` to isolate `((a - q * k) * p - q) * D`.
  set r_mod : ℕ := M % q
  have hrmod_lt : r_mod < q := Nat.mod_lt M hq_pos
  have hq_div_mod : (q : ℤ) * ((M / q : ℕ) : ℤ) = (p : ℤ) * (D : ℤ) - (r_mod : ℤ) := by
    have hnat : q * (M / q) + r_mod = p * D := (Nat.div_add_mod M q).trans hpD.symm
    have hint : ((q * (M / q) + r_mod : ℕ) : ℤ) = ((p * D : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    simp only [Nat.cast_add, Nat.cast_mul] at hint
    linarith
  set m : ℤ := ((a : ℤ) - (q : ℤ) * k) * (p : ℤ) - (q : ℤ)
  have hmD : m * (D : ℤ) = (a : ℤ) * (r_mod : ℤ) - (q : ℤ) * h := by
    have hq_mul : (q : ℤ) * ((D : ℤ) + ((p : ℤ) * (D : ℤ)) * k) = (q : ℤ) * z := by
      have hMZ : (M : ℤ) = (p : ℤ) * (D : ℤ) := by exact_mod_cast hpD.symm
      rw [← hMZ, hz_eq]
    have hqz : (q : ℤ) * z =
        (a : ℤ) * ((p : ℤ) * (D : ℤ) - (r_mod : ℤ)) + (q : ℤ) * h := by
      dsimp only [z]
      rw [Nat.cast_mul]
      linear_combination (a : ℤ) * hq_div_mod
    have hcomb :
        (q : ℤ) * ((D : ℤ) + ((p : ℤ) * (D : ℤ)) * k) =
          (a : ℤ) * ((p : ℤ) * (D : ℤ) - (r_mod : ℤ)) + (q : ℤ) * h :=
      hq_mul.trans hqz
    dsimp [m]
    linear_combination -hcomb
  -- `m ≠ 0` because `m = 0` would imply `p ∣ q ≤ Q_* < p`.
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hdvdZ : (p : ℤ) ∣ (q : ℤ) := ⟨(a : ℤ) - (q : ℤ) * k, by dsimp [m] at hm0; linarith⟩
    have hdvdN : p ∣ q := Int.natCast_dvd_natCast.mp hdvdZ
    have hp_le_q : p ≤ q := Nat.le_of_dvd hq_pos hdvdN
    omega
  have hm_abs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
  have hD_le_lhs : (D : ℤ) ≤ |m * (D : ℤ)| := by
    rw [abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℤ) < (D : ℤ))]
    nlinarith
  -- Bound the RHS `|a * r_mod - q * h| < Q_* * (H + Q_*) < D`.
  have har_lt_nat : a * r_mod < q * q := by
    have h1 : a * r_mod < (a + 1) * (r_mod + 1) := by nlinarith
    have h2 : (a + 1) * (r_mod + 1) ≤ q * q :=
      Nat.mul_le_mul (Nat.succ_le_of_lt ha_lt) (Nat.succ_le_of_lt hrmod_lt)
    exact lt_of_lt_of_le h1 h2
  have har_le_Z : (a : ℤ) * (r_mod : ℤ) ≤ (q : ℤ) * (q : ℤ) - 1 := by
    have hZ : ((a * r_mod : ℕ) : ℤ) < ((q * q : ℕ) : ℤ) := by exact_mod_cast har_lt_nat
    push_cast at hZ
    omega
  have hqh_abs : |(q : ℤ) * h| ≤ (q : ℤ) * (H : ℤ) := by
    rw [abs_mul, abs_of_pos (by exact_mod_cast hq_pos : (0 : ℤ) < (q : ℤ))]
    have habs_h : |h| ≤ (H : ℤ) := abs_le.mpr ⟨hh_lo, hh_hi⟩
    exact mul_le_mul_of_nonneg_left habs_h (Nat.cast_nonneg q)
  have hrhs_le : |(a : ℤ) * (r_mod : ℤ) - (q : ℤ) * h| ≤
      (q : ℤ) * (q : ℤ) - 1 + (q : ℤ) * (H : ℤ) := by
    have htri : |(a : ℤ) * (r_mod : ℤ) - (q : ℤ) * h| ≤
        |(a : ℤ) * (r_mod : ℤ)| + |(q : ℤ) * h| := abs_sub _ _
    have har_nn : (0 : ℤ) ≤ (a : ℤ) * (r_mod : ℤ) :=
      mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg r_mod)
    rw [abs_of_nonneg har_nn] at htri
    linarith
  have hqqH_le : (q : ℤ) * (q : ℤ) + (q : ℤ) * (H : ℤ) ≤
      (Q_star : ℤ) * ((H : ℤ) + (Q_star : ℤ)) := by
    have hqZ : (q : ℤ) ≤ (Q_star : ℤ) := by exact_mod_cast hq_le
    have h1 : (q : ℤ) * (q : ℤ) ≤ (Q_star : ℤ) * (Q_star : ℤ) :=
      mul_le_mul hqZ hqZ (Nat.cast_nonneg q) (Nat.cast_nonneg Q_star)
    have h2 : (q : ℤ) * (H : ℤ) ≤ (Q_star : ℤ) * (H : ℤ) :=
      mul_le_mul_of_nonneg_right hqZ (Nat.cast_nonneg H)
    linarith
  have hD_ge_Z : (Q_star : ℤ) * ((H : ℤ) + (Q_star : ℤ)) + 1 ≤ (D : ℤ) := by
    exact_mod_cast hD_ge
  rw [hmD] at hD_le_lhs
  linarith

/-- Whenever `p ∣ M` and `0 < M`, the exponential sum at frequency `r = M / p` coincides
identically with the prime-denominator exponential sum `expSum p X w 1`. -/
theorem expSum_div_eq_expSum_one {M p : ℕ} (hM : 0 < M) (hdvd : p ∣ M)
    (X : ℕ) (w : ℕ → ℝ) :
    expSum M X w (M / p) = expSum p X w 1 := by
  set D : ℕ := M / p
  have hpD : p * D = M := Nat.mul_div_cancel' hdvd
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 => by simp [hp0] at hpD; omega
  have hD_pos : 0 < D := Nat.pos_of_ne_zero fun hD0 => by simp [hD0] at hpD; omega
  unfold expSum
  refine sum_congr rfl fun a _ => ?_
  congr 1
  unfold eChar
  congr 1
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hMR : (M : ℝ) = (p : ℝ) * (D : ℝ) := by exact_mod_cast hpD.symm
  have hr : 2 * Real.pi * (((D : ℤ) * (a : ℤ) : ℤ) : ℝ) / (M : ℝ) =
      2 * Real.pi * (((1 : ℤ) * (a : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
    rw [hMR]; push_cast; field_simp [hpR, hDR]
  exact congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hr

private lemma tendsto_log_pred_div_self_zero :
    Tendsto (fun X : ℕ => Real.log ((X - 1 : ℕ) : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
  have hinv_sqrt : Tendsto (fun X : ℕ => (2 : ℝ) / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      let B : ℕ := Nat.ceil ((max 0 b) ^ 2) + 1
      refine ⟨B, fun X hX => ?_⟩
      have h1 : (max 0 b) ^ 2 ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hX))
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (le_max_left 0 b)] at h2
      exact (le_max_right 0 b).trans h2
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hsqrt_top.inv_tendsto_atTop
  refine squeeze_zero_norm' ?_ hinv_sqrt
  filter_upwards [eventually_ge_atTop 2] with X hX2
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1_ge1 : (1 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ X - 1)
  have hX1_le_X : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
  have hlog_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) := Real.log_nonneg hX1_ge1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn hX_pos.le)]
  have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
  have hlog_le : Real.log ((X - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    have h1 : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one hX1_ge1) hX1_le_X
    have h2 : Real.log (X : ℝ) = 2 * Real.log (Real.sqrt (X : ℝ)) := by
      have hp : Real.log ((Real.sqrt (X : ℝ)) ^ 2) = 2 * Real.log (Real.sqrt (X : ℝ)) := by
        rw [Real.log_pow]; norm_num
      rwa [Real.sq_sqrt hX_pos.le] at hp
    have h3 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  calc
    Real.log ((X - 1 : ℕ) : ℝ) / (X : ℝ)
        ≤ (2 * Real.sqrt (X : ℝ)) / (X : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hX_pos.le
    _ = 2 / Real.sqrt (X : ℝ) := by
          nth_rw 2 [← Real.mul_self_sqrt hX_pos.le]
          field_simp [hsqrt_pos.ne']

/-- **Unconditional Prime-Denominator Exponential-Sum Limit (`S_{p, X, Λ_odd}(1) / X → -1 / (p - 1)`)**:
for **every** odd prime `p` (`Nat.Prime p`, `3 ≤ p`), our proved unconditional PNT in arithmetic
progressions (`tendsto_oddPrimeCountAP_div_self`) implies
`expSum p X oddVonMangoldt 1 / (X : ℂ) → (-1 : ℂ) / ((p - 1 : ℕ) : ℂ)` as `X → +∞`. -/
theorem tendsto_expSum_prime_one_div_self {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Tendsto (fun X : ℕ => expSum p X oddVonMangoldt 1 / (X : ℂ))
      atTop (𝓝 ((-1 : ℂ) / ((p - 1 : ℕ) : ℂ))) := by
  have hp_pos : 0 < p := hp.pos
  have hp1_pos : 0 < p - 1 := by omega
  -- Decompose `expSum p X oddVonMangoldt 1` by residue class `b = a % p ∈ range p`.
  have hdecomp : ∀ X : ℕ, 2 ≤ X →
      expSum p X oddVonMangoldt 1 =
        (∑ a ∈ (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a), (oddVonMangoldt a : ℂ)) +
          ∑ b ∈ Icc 1 (p - 1), (oddPrimeCountAP (X - 1) p b : ℂ) * eChar p (b : ℤ) := by
    intro X _
    unfold expSum
    have hmaps : ∀ a ∈ Icc 1 (X - 1), a % p ∈ range p :=
      fun a _ => mem_range.mpr (Nat.mod_lt a hp_pos)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hrange_split : range p = insert 0 (Icc 1 (p - 1)) := by
      ext b; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange_split, sum_insert (by simp [mem_Icc])]
    congr 1
    · -- `b = 0` fiber: `a % p = 0 ↔ ¬ p.Coprime a`, and `eChar p (1 * a) = 1`.
      have hfilt0 :
          (Icc 1 (X - 1)).filter (fun a => a % p = 0) =
            (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a) := by
        ext a
        simp only [mem_filter]
        refine ⟨fun ⟨ha, h0⟩ => ⟨ha, ?_⟩, fun ⟨ha, hnc⟩ => ⟨ha, ?_⟩⟩
        · rw [hp.coprime_iff_not_dvd, not_not]
          exact Nat.dvd_of_mod_eq_zero h0
        · rw [hp.coprime_iff_not_dvd, not_not] at hnc
          exact Nat.mod_eq_zero_of_dvd hnc
      rw [hfilt0]
      refine sum_congr rfl fun a ha => ?_
      have hnc : ¬ p.Coprime a := (mem_filter.mp ha).2
      rw [hp.coprime_iff_not_dvd, not_not] at hnc
      rcases hnc with ⟨m, rfl⟩
      have he : eChar p (((1 : ℕ) : ℤ) * ((p * m : ℕ) : ℤ)) = 1 := by
        have harg : ((1 : ℕ) : ℤ) * ((p * m : ℕ) : ℤ) = 0 + (m : ℤ) * (p : ℤ) := by
          push_cast; ring
        rw [harg, eChar_add_int_mul p hp_pos, eChar_zero]
      rw [he, mul_one]
    · -- `1 ≤ b ≤ p - 1` fibers: `eChar p (1 * a) = eChar p b` and sum of weights is `oddPrimeCountAP`.
      refine sum_congr rfl fun b _ => ?_
      have hpt : ∀ a ∈ (Icc 1 (X - 1)).filter (fun a => a % p = b),
          (oddVonMangoldt a : ℂ) * eChar p (((1 : ℕ) : ℤ) * (a : ℤ)) =
            (oddVonMangoldt a : ℂ) * eChar p (b : ℤ) := by
        intro a ha
        have hmod : a % p = b := (mem_filter.mp ha).2
        have hdiv : ((1 : ℕ) : ℤ) * (a : ℤ) = (b : ℤ) + ((a / p : ℕ) : ℤ) * (p : ℤ) := by
          have hnat : b + p * (a / p) = a := by rw [← hmod]; exact Nat.mod_add_div a p
          have hint : ((b + p * (a / p) : ℕ) : ℤ) = (a : ℤ) := congrArg Nat.cast hnat
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hint ⊢
          linarith
        rw [hdiv, eChar_add_int_mul p hp_pos]
      rw [sum_congr rfl hpt, ← sum_mul]
      unfold oddPrimeCountAP
      rw [Complex.ofReal_sum]
  -- 1. The non-coprime `b = 0` term divided by `X` tends to `0`.
  have hram_zero :
      Tendsto (fun X : ℕ =>
        (∑ a ∈ (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a), (oddVonMangoldt a : ℂ)) /
          (X : ℂ)) atTop (𝓝 0) := by
    have hlog_c :
        Tendsto (fun X : ℕ =>
          (((p.primeFactors.erase 2).card : ℝ) *
            (Real.log ((X - 1 : ℕ) : ℝ) / (X : ℝ)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_log_pred_div_self_zero
    refine squeeze_zero_norm' ?_ hlog_c
    filter_upwards [eventually_ge_atTop 2] with X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_div, Complex.norm_natCast]
    have hnum_le :
        ‖∑ a ∈ (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a), (oddVonMangoldt a : ℂ)‖ ≤
          ((p.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) := by
      calc
        ‖∑ a ∈ (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a), (oddVonMangoldt a : ℂ)‖
            ≤ ∑ a ∈ (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a),
                ‖(oddVonMangoldt a : ℂ)‖ := norm_sum_le _ _
        _ = ∑ a ∈ (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a), oddVonMangoldt a := by
              refine sum_congr rfl fun a _ => ?_
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
              unfold oddVonMangoldt coprimeVonMangoldt
              split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        _ ≤ ((p.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) :=
              oddNonCoprimeSum_le_oddPrimeFactors_mul_log hp.ne_zero X
    calc
      ‖∑ a ∈ (Icc 1 (X - 1)).filter (fun a => ¬ p.Coprime a), (oddVonMangoldt a : ℂ)‖ / (X : ℝ)
          ≤ (((p.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hnum_le hX_pos.le
      _ = ((p.primeFactors.erase 2).card : ℝ) * (Real.log ((X - 1 : ℕ) : ℝ) / (X : ℝ)) :=
            mul_div_assoc _ _ _
  -- 2. Each coprime fiber `b ∈ Icc 1 (p - 1)` satisfies `oddPrimeCountAP (X - 1) p b / X → 1 / (p - 1)`.
  have hratio_one : Tendsto (fun t : ℕ => (t : ℝ) / ((t + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℕ => (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have htop : Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact htop.inv_tendsto_atTop.congr fun t => (one_div _).symm
    have hsub : Tendsto (fun t : ℕ => (1 : ℝ) - 1 / ((t + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr fun t => ?_
    have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    rw [sub_div' hpos.ne']
    push_cast; ring_nf
  have hfiber_lim : ∀ b ∈ Icc 1 (p - 1),
      Tendsto (fun X : ℕ => ((oddPrimeCountAP (X - 1) p b : ℂ) * eChar p (b : ℤ)) / (X : ℂ))
        atTop (𝓝 ((1 / ((p - 1 : ℕ) : ℂ)) * eChar p (b : ℤ))) := by
    intro b hb
    rcases mem_Icc.mp hb with ⟨hb1, hbp1⟩
    have hb_lt : b < p := by omega
    have hcop : p.Coprime b := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb1 hb_lt)
    have hshift_real :
        Tendsto (fun t : ℕ => oddPrimeCountAP t p b / ((t + 1 : ℕ) : ℝ))
          atTop (𝓝 (1 / ((p - 1 : ℕ) : ℝ))) := by
      have hm := (tendsto_oddPrimeCountAP_div_self hp.one_le hb_lt hcop).mul hratio_one
      rw [mul_one, Nat.totient_prime hp] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht1
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ht1_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [ht_ne, ht1_ne]
    -- Transport from `t` (`X = t + 1`) to `X` (`t = X - 1`).
    have hreal_X :
        Tendsto (fun X : ℕ => oddPrimeCountAP (X - 1) p b / (X : ℝ))
          atTop (𝓝 (1 / ((p - 1 : ℕ) : ℝ))) := by
      rw [Metric.tendsto_atTop] at hshift_real ⊢
      intro ε hε
      rcases hshift_real ε hε with ⟨T₀, hT₀⟩
      refine ⟨T₀ + 1, fun X hX => ?_⟩
      have hsub : T₀ ≤ X - 1 := by omega
      have hX_eq : (X - 1) + 1 = X := by omega
      simpa [hX_eq] using hT₀ (X - 1) hsub
    have hcomplex_X :
        Tendsto (fun X : ℕ => (((oddPrimeCountAP (X - 1) p b / (X : ℝ) : ℝ)) : ℂ) * eChar p (b : ℤ))
          atTop (𝓝 ((((1 / ((p - 1 : ℕ) : ℝ) : ℝ)) : ℂ) * eChar p (b : ℤ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_X).mul tendsto_const_nhds
    have hlim_cast : ((((1 / ((p - 1 : ℕ) : ℝ) : ℝ)) : ℂ) * eChar p (b : ℤ)) =
        (1 / ((p - 1 : ℕ) : ℂ)) * eChar p (b : ℤ) := by push_cast; rfl
    rw [hlim_cast] at hcomplex_X
    refine hcomplex_X.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X _
    push_cast; ring
  -- 3. Sum over `b ∈ Icc 1 (p - 1)` using `∑_{b=1}^{p-1} eChar p b = -1`.
  have heChar_sum : ∑ b ∈ Icc 1 (p - 1), eChar p (b : ℤ) = -1 := by
    have hfull : ∑ b ∈ range p, eChar p ((b : ℤ) * (1 : ℤ)) = 0 := by
      have habs : |(1 : ℤ)| < (p : ℤ) := by
        rw [abs_of_pos one_pos]; exact_mod_cast (by omega : 1 < p)
      rw [sum_range_eChar hp_pos habs]
      simp
    have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
      ext b; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp [mem_Icc])] at hfull
    simp only [CharP.cast_eq_zero, eChar_zero, mul_one] at hfull
    linear_combination hfull
  have hsum_fibers :
      Tendsto (fun X : ℕ =>
        (∑ b ∈ Icc 1 (p - 1), (oddPrimeCountAP (X - 1) p b : ℂ) * eChar p (b : ℤ)) / (X : ℂ))
        atTop (𝓝 ((-1 : ℂ) / ((p - 1 : ℕ) : ℂ))) := by
    have h1 := tendsto_finsetSum (Icc 1 (p - 1)) fun b hb => hfiber_lim b hb
    have hlim_eq :
        ∑ b ∈ Icc 1 (p - 1), (1 / ((p - 1 : ℕ) : ℂ)) * eChar p (b : ℤ) =
          (-1 : ℂ) / ((p - 1 : ℕ) : ℂ) := by
      rw [← mul_sum, heChar_sum]; ring
    rw [hlim_eq] at h1
    exact h1.congr fun X => (Finset.sum_div _ _ _).symm
  have htotal := hram_zero.add hsum_fibers
  rw [zero_add] at htotal
  refine htotal.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX2
  rw [hdecomp X hX2, add_div]

/-- **Unconditional Fixed-Cutoff Unnormalized Minor-Arc $\Omega_p(X^4)$ Fourth-Moment Obstruction**:
for **every** fixed major-arc denominator cutoff `Q_* : ℕ`, **every** odd prime `p > Q_*`
(`Nat.Prime p`, `3 ≤ p`), and **every** half-width `H : ℕ`, there exists `X₀ : ℕ` such that for
all `X ≥ X₀` and **every** even grid `2 * K` divisible by `p` (`p ∣ 2 * K`) with
`p * (Q_* * (H + Q_*) + 1) ≤ 2 * K` (in particular, `2 * K = 2 * p * X` for all `X ≥ X₀`, and
the factorial grid `2 * K = 2 * (Q_*!) * X` along the subsequence `p ∣ X`), the single frequency
`r = (2 * K) / p` lies in the folded half-spectrum minor arcs
`range K \ fareyMajorArcs (2 * K) Q_* H` and forces the unnormalized fourth-moment lower bound
`((1 / ((p - 1 : ℕ) : ℝ)) ^ 4 / 2) * (X : ℝ) ^ 4 ≤
  ∑ r ∈ range K \ fareyMajorArcs (2 * K) Q_* H, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4`
(hence `Ω_p(X^4 / K)` after `1 / K` normalization, i.e., `Ω_{p, Q_*}(X^3)` on the factorial grid
`K = (Q_*!) * X` along `p ∣ X`, obstructing the fourth-moment dispersion sufficient condition for
`o(X)` at fixed `Q_*` on that subsequence). -/
theorem fixedCutoff_minorArc_fourthMoment_obstruction (Q_star H : ℕ) {p : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hQp : Q_star < p) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K : ℕ,
      p ∣ 2 * K → p * (Q_star * (H + Q_star) + 1) ≤ 2 * K →
        (2 * K) / p ∈ range K \ fareyMajorArcs (2 * K) Q_star H ∧
          ((1 / ((p - 1 : ℕ) : ℝ)) ^ 4 / 2) * (X : ℝ) ^ 4 ≤
            ∑ r ∈ range K \ fareyMajorArcs (2 * K) Q_star H,
              ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  set c : ℝ := 1 / ((p - 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := div_pos one_pos hp1_pos
  -- Choose `ε = (1 - 7/8) * c = c / 8` so `(7/8)^4 = 2401 / 4096 ≥ 1 / 2`.
  have hlim := Metric.tendsto_atTop.mp (tendsto_expSum_prime_one_div_self hp hp3)
    (c / 8) (by positivity)
  rcases hlim with ⟨X₁, hX₁⟩
  refine ⟨max 1 X₁, fun X hX K hdvd hsep => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_X₁ : X₁ ≤ X := le_trans (le_max_right _ _) hX
  have h2K_pos : 0 < 2 * K :=
    lt_of_lt_of_le (Nat.mul_pos hp.pos (Nat.succ_pos _)) hsep
  have hK_pos : 0 < K := by omega
  have hr_lt_K : (2 * K) / p < K := by
    have hpD : p * ((2 * K) / p) = 2 * K := Nat.mul_div_cancel' hdvd
    by_contra hge
    push Not at hge
    have h3K : 3 * K ≤ p * ((2 * K) / p) :=
      calc
        3 * K ≤ p * K := Nat.mul_le_mul_right K hp3
        _ ≤ p * ((2 * K) / p) := Nat.mul_le_mul_left p hge
    omega
  have hr_not_maj : (2 * K) / p ∉ fareyMajorArcs (2 * K) Q_star H :=
    div_prime_not_mem_fareyMajorArcs hp hQp hdvd hsep
  have hr_mem : (2 * K) / p ∈ range K \ fareyMajorArcs (2 * K) Q_star H :=
    mem_sdiff.mpr ⟨mem_range.mpr hr_lt_K, hr_not_maj⟩
  refine ⟨hr_mem, ?_⟩
  -- Lower bound `‖expSum p X oddVonMangoldt 1‖ ≥ (7 / 8) * c * X`.
  have hdist := hX₁ X hX_X₁
  rw [dist_eq_norm] at hdist
  have htarget_norm : ‖((-1 : ℂ) / ((p - 1 : ℕ) : ℂ))‖ = c := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_natCast]
  have hquot_ge : (7 / 8 : ℝ) * c ≤ ‖expSum p X oddVonMangoldt 1 / (X : ℂ)‖ := by
    have htri : ‖((-1 : ℂ) / ((p - 1 : ℕ) : ℂ))‖ -
        ‖expSum p X oddVonMangoldt 1 / (X : ℂ) - ((-1 : ℂ) / ((p - 1 : ℕ) : ℂ))‖ ≤
        ‖expSum p X oddVonMangoldt 1 / (X : ℂ)‖ := by
      have h := norm_sub_norm_le ((-1 : ℂ) / ((p - 1 : ℕ) : ℂ))
        (expSum p X oddVonMangoldt 1 / (X : ℂ))
      rw [norm_sub_rev] at h
      linarith
    rw [htarget_norm] at htri
    linarith
  have hXR_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ hXR_pos] at hquot_ge
  have hpow4 : ((7 / 8 : ℝ) * c * (X : ℝ)) ^ 4 ≤ ‖expSum p X oddVonMangoldt 1‖ ^ 4 :=
    pow_le_pow_left₀ (by positivity) hquot_ge 4
  have h78 : (c ^ 4 / 2) * (X : ℝ) ^ 4 ≤ ((7 / 8 : ℝ) * c * (X : ℝ)) ^ 4 := by
    have hnum : (1 / 2 : ℝ) ≤ (7 / 8 : ℝ) ^ 4 := by norm_num
    have hcx_nn : 0 ≤ c ^ 4 * (X : ℝ) ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hnum hcx_nn,
      show ((7 / 8 : ℝ) * c * (X : ℝ)) ^ 4 = (7 / 8 : ℝ) ^ 4 * (c ^ 4 * (X : ℝ) ^ 4) by ring]
  have hsingle :
      ‖expSum (2 * K) X oddVonMangoldt ((2 * K) / p)‖ ^ 4 ≤
        ∑ r ∈ range K \ fareyMajorArcs (2 * K) Q_star H,
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 :=
    Finset.single_le_sum
      (f := fun r => ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4)
      (fun r _ => by positivity) hr_mem
  rw [expSum_div_eq_expSum_one h2K_pos hdvd] at hsingle
  exact (h78.trans hpow4).trans hsingle

/-! #### 3C. Narrowed Polylogarithmic AP Regime (`(10, 35)` / `(10, 36)`) for $o(X)$ Goldbach Exceptions -/

/-- **Narrowed Little-$o$ Polylogarithmic Odd-AP Hypothesis `LittleOPolylogOddAPBound B A`**:
across moduli `1 ≤ q ≤ (1 + log X)^B`, reduced residues `0 ≤ b < q` (`q.Coprime b`), and
`1 ≤ t ≤ X - 1`, the uniform AP error is `o(X / (1 + log X)^A)`: for every `c > 0`, eventually
`|oddPrimeCountAP t q b - t / φ(q)| ≤ c * X / (1 + log X)^A`. -/
def LittleOPolylogOddAPBound (B A : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      ∀ b ∈ (range q).filter q.Coprime, ∀ t ∈ Icc 1 (X - 1),
        |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤
          c * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A

/-- **Narrowed Big-$O$ Polylogarithmic Odd-AP Hypothesis `PolylogOddAPBound B A`**:
there exists `C > 0` such that across all `X ≥ 2`, `1 ≤ q ≤ (1 + log X)^B`, coprime `b < q`, and
`1 ≤ t ≤ X - 1`, `|oddPrimeCountAP t q b - t / φ(q)| ≤ C * X / (1 + log X)^A`. -/
def PolylogOddAPBound (B A : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      ∀ b ∈ (range q).filter q.Coprime, ∀ t ∈ Icc 1 (X - 1),
        |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤
          C * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A

/-- Any big-$O$ bound `PolylogOddAPBound B (A + 1)` immediately implies the little-$o$ bound
`LittleOPolylogOddAPBound B A`. -/
theorem littleOPolylogOddAPBound_of_polylogOddAPBound_succ {B A : ℕ}
    (h : PolylogOddAPBound B (A + 1)) : LittleOPolylogOddAPBound B A := by
  rcases h with ⟨C, hC_pos, hbd⟩
  intro c hc_pos
  let K_log : ℕ := Nat.ceil (2 * (C / c)) + 2
  refine ⟨max 2 (2 ^ K_log), fun X hX q hq1 hqB b hb t ht => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pow : 2 ^ K_log ≤ X := le_trans (le_max_right _ _) hX
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hℒ_ge : C / c ≤ ℒ := by
    have hpowR : (2 : ℝ) ^ K_log ≤ (X : ℝ) := by exact_mod_cast hX_pow
    have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) K_log) hpowR
    rw [Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hK_ge : 2 * (C / c) ≤ (K_log : ℝ) := by
      have h1 : 2 * (C / c) ≤ (Nat.ceil (2 * (C / c)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * (C / c)) : ℝ) ≤ (K_log : ℝ) := by
        dsimp [K_log]; push_cast; linarith
      exact h1.trans h2
    have hm := mul_le_mul hK_ge hlog2 (by norm_num) (Nat.cast_nonneg K_log)
    dsimp [ℒ]; linarith
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le (div_pos hC_pos hc_pos) hℒ_ge
  have hC_le_cℒ : C ≤ c * ℒ := by
    have h1 := (div_le_iff₀ hc_pos).mp hℒ_ge
    linarith
  calc
    |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)|
        ≤ C * (X : ℝ) / ℒ ^ (A + 1) := hbd X hX2 q hq1 hqB b hb t ht
    _ ≤ (c * ℒ) * (X : ℝ) / ℒ ^ (A + 1) := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hℒ_pos.le (A + 1))
          exact mul_le_mul_of_nonneg_right hC_le_cℒ (Nat.cast_nonneg X)
    _ = c * (X : ℝ) / ℒ ^ A := by
          rw [pow_succ']
          have hℒ_ne : ℒ ≠ 0 := hℒ_pos.ne'
          field_simp [hℒ_ne]

/-- Full `SiegelWalfiszOddAP` implies `PolylogOddAPBound B A` whenever `B ≤ A`. -/
theorem polylogOddAPBound_of_siegelWalfisz {B A : ℕ} (hBA : B ≤ A)
    (hSW : SiegelWalfiszOddAP) : PolylogOddAPBound B A := by
  rcases hSW A with ⟨C, hC_pos, hbd⟩
  refine ⟨C, hC_pos, fun X hX2 q hq1 hqB b hb t ht => ?_⟩
  have hℒ_ge1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    linarith [Real.log_nonneg hX1]
  have hqA : (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ A :=
    hqB.trans (pow_le_pow_right₀ hℒ_ge1 hBA)
  exact hbd X hX2 q hq1 hqA b hb t ht

private lemma coeff_mul_pow_le_pow_10_35 {C w : ℝ} (hw1 : 1 ≤ w) (hwC : C ≤ w)
    {k N : ℕ} (hkN : k + 1 ≤ N) :
    C * w ^ k ≤ w ^ N := by
  have hw_nn : 0 ≤ w := le_trans zero_le_one hw1
  calc
    C * w ^ k ≤ w * w ^ k := mul_le_mul_of_nonneg_right hwC (pow_nonneg hw_nn k)
    _ = w ^ (k + 1) := by rw [pow_succ']
    _ ≤ w ^ N := pow_le_pow_right₀ hw1 hkN

private lemma pow_mul_div_pow_le_div_10_35 {L A : ℝ} (hL1 : 1 ≤ L) (hA : 0 ≤ A)
    {m n : ℕ} (hmn : m + 1 ≤ n) :
    L ^ m * (A / L ^ n) ≤ A / L := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLn_pos : 0 < L ^ n := pow_pos hL_pos n
  rw [show L ^ m * (A / L ^ n) = (A * L ^ m) / L ^ n by ring,
    div_le_div_iff₀ hLn_pos hL_pos]
  calc
    (A * L ^ m) * L = A * L ^ (m + 1) := by rw [mul_assoc, ← pow_succ]
    _ ≤ A * L ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hmn) hA

private lemma narrowed_10_35_dyadic_budget_le
    {X Q_star : ℕ} {ℒ w c513 : ℝ}
    (hX1 : 1 ≤ X) (hw_ge1 : 1 ≤ w) (hX_w512 : (X : ℝ) = w ^ 512)
    (hℒ_ge1 : 1 ≤ ℒ) (hℒ_le_w : ℒ ≤ c513 * w)
    (hQs_le_ℒ10 : (Q_star : ℝ) ≤ ℒ ^ 10)
    (hW2 : 384 * c513 ^ 2 ≤ w)
    (hW3 : 1824 * c513 ^ 32 ≤ w)
    (hW4 : 144000 * c513 ^ 72 ≤ w) :
    let E_unif : ℝ := (1 / 2000 : ℝ) * (X : ℝ) / ℒ ^ 35
    8 * Real.sqrt (X : ℝ) * ℒ ^ 2 +
      (1500 * ((Q_star : ℝ) ^ 7) * (ℒ + E_unif) ^ 2 / (X : ℝ) +
        38 * ((Q_star : ℝ) ^ 3) * ℒ * (ℒ + E_unif)) ≤
    (X : ℝ) / 8 := by
  intro E_unif
  have hXR_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hXR_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hXR_ge1
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le zero_lt_one hℒ_ge1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hsqrtX_eq : Real.sqrt (X : ℝ) = w ^ 256 := by
    have hsq : (w ^ 256) ^ 2 = (X : ℝ) := by rw [hX_w512, ← pow_mul]
    rw [← hsq, Real.sqrt_sq (pow_nonneg hw_pos.le 256)]
  -- 1. `8 * √X * ℒ^2 ≤ X / 48`.
  have hp1 : 8 * Real.sqrt (X : ℝ) * ℒ ^ 2 ≤ (X : ℝ) / 48 := by
    have hℒ2 : ℒ ^ 2 ≤ c513 ^ 2 * w ^ 2 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 2
      rwa [mul_pow] at hp
    have hpow512 := coeff_mul_pow_le_pow_10_35 hw_ge1 hW2 (k := 258) (N := 512) (by decide)
    have hrew : 48 * (8 * w ^ 256 * (c513 ^ 2 * w ^ 2)) = (384 * c513 ^ 2) * w ^ 258 := by
      have hw_add : w ^ 256 * w ^ 2 = w ^ 258 := (pow_add w 256 2).symm
      calc
        48 * (8 * w ^ 256 * (c513 ^ 2 * w ^ 2))
            = (384 * c513 ^ 2) * (w ^ 256 * w ^ 2) := by ring
        _ = (384 * c513 ^ 2) * w ^ 258 := by rw [hw_add]
    rw [hsqrtX_eq, hX_w512]
    have hm := mul_le_mul_of_nonneg_left hℒ2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (pow_nonneg hw_pos.le 256))
    linarith only [hm, hrew, hpow512]
  -- 2. `38 * Q_*^3 * ℒ^2 ≤ X / 48`.
  have hQ3 : (Q_star : ℝ) ^ 3 ≤ ℒ ^ 30 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q_star) hQs_le_ℒ10 3
    rwa [← pow_mul] at hp
  have hp2 : 38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2 ≤ (X : ℝ) / 48 := by
    have h1 : 38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2 ≤ 38 * ℒ ^ 32 :=
      calc
        38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2
            ≤ 38 * ℒ ^ 30 * ℒ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQ3 (by norm_num : (0 : ℝ) ≤ 38)) (sq_nonneg ℒ)
        _ = 38 * (ℒ ^ 30 * ℒ ^ 2) := mul_assoc _ _ _
        _ = 38 * ℒ ^ 32 := by rw [← pow_add]
    have h2 : ℒ ^ 32 ≤ c513 ^ 32 * w ^ 32 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 32
      rwa [mul_pow] at hp
    have hpow512 := coeff_mul_pow_le_pow_10_35 hw_ge1 hW3 (k := 32) (N := 512) (by decide)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 38)
    rw [hX_w512]
    have hrew : 48 * (38 * (c513 ^ 32 * w ^ 32)) = (1824 * c513 ^ 32) * w ^ 32 := by ring
    linarith only [h1, h2', hrew, hpow512]
  -- 3. `3000 * Q_*^7 * ℒ^2 / X ≤ X / 48`.
  have hQ7 : (Q_star : ℝ) ^ 7 ≤ ℒ ^ 70 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q_star) hQs_le_ℒ10 7
    rwa [← pow_mul] at hp
  have hp3 : 3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 / (X : ℝ) ≤ (X : ℝ) / 48 := by
    have hdiv_le : 3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 / (X : ℝ) ≤
        3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 :=
      div_le_self (by positivity) hXR_ge1
    have h1 : 3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 ≤ 3000 * ℒ ^ 72 :=
      calc
        3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2
            ≤ 3000 * ℒ ^ 70 * ℒ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQ7 (by norm_num : (0 : ℝ) ≤ 3000)) (sq_nonneg ℒ)
        _ = 3000 * (ℒ ^ 70 * ℒ ^ 2) := mul_assoc _ _ _
        _ = 3000 * ℒ ^ 72 := by rw [← pow_add]
    have h2 : ℒ ^ 72 ≤ c513 ^ 72 * w ^ 72 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 72
      rwa [mul_pow] at hp
    have hpow512 := coeff_mul_pow_le_pow_10_35 hw_ge1 hW4 (k := 72) (N := 512) (by decide)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3000)
    have h3 : 3000 * ℒ ^ 72 ≤ (X : ℝ) / 48 := by
      rw [hX_w512]
      have hrew : 48 * (3000 * (c513 ^ 72 * w ^ 72)) = (144000 * c513 ^ 72) * w ^ 72 := by ring
      linarith only [h2', hrew, hpow512]
    exact hdiv_le.trans (h1.trans h3)
  -- 4. `38 * Q_*^3 * ℒ * E_unif ≤ (38 / 2000) * X ≤ X / 48`.
  have hp4 : 38 * ((Q_star : ℝ) ^ 3) * ℒ * E_unif ≤ (X : ℝ) / 48 := by
    have hQ3L : (Q_star : ℝ) ^ 3 * ℒ ≤ ℒ ^ 35 :=
      calc
        (Q_star : ℝ) ^ 3 * ℒ ≤ ℒ ^ 30 * ℒ := mul_le_mul_of_nonneg_right hQ3 hℒ_pos.le
        _ = ℒ ^ 31 := by rw [← pow_succ]
        _ ≤ ℒ ^ 35 := pow_le_pow_right₀ hℒ_ge1 (by decide)
    have hℒ35_ne : ℒ ^ 35 ≠ 0 := (pow_pos hℒ_pos 35).ne'
    calc
      38 * ((Q_star : ℝ) ^ 3) * ℒ * E_unif
          = 38 * ((Q_star : ℝ) ^ 3 * ℒ) * ((1 / 2000 : ℝ) * (X : ℝ) / ℒ ^ 35) := by
            dsimp [E_unif]; ring
      _ ≤ 38 * ℒ ^ 35 * ((1 / 2000 : ℝ) * (X : ℝ) / ℒ ^ 35) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ3L (by norm_num)) (by positivity)
      _ = (38 / 2000 : ℝ) * (X : ℝ) := by field_simp [hℒ35_ne]
      _ ≤ (X : ℝ) / 48 := by linarith
  -- 5. `3000 * Q_*^7 * E_unif^2 / X ≤ (3000 / 4000000) * X ≤ X / 48`.
  have hp5 : 3000 * ((Q_star : ℝ) ^ 7) * E_unif ^ 2 / (X : ℝ) ≤ (X : ℝ) / 48 := by
    have hE2 : E_unif ^ 2 = (1 / 4000000 : ℝ) * (X : ℝ) ^ 2 / ℒ ^ 70 := by
      dsimp [E_unif]
      rw [div_pow, ← pow_mul]
      ring
    have hℒ70_ne : ℒ ^ 70 ≠ 0 := (pow_pos hℒ_pos 70).ne'
    calc
      3000 * ((Q_star : ℝ) ^ 7) * E_unif ^ 2 / (X : ℝ)
          ≤ 3000 * ℒ ^ 70 * E_unif ^ 2 / (X : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQ7 (by norm_num)) (sq_nonneg E_unif))
              hXR_pos.le
      _ = (3000 / 4000000 : ℝ) * (X : ℝ) := by
            rw [hE2]
            field_simp [hℒ70_ne, hXR_pos.ne']
      _ ≤ (X : ℝ) / 48 := by linarith
  -- Combine via `(ℒ + E_unif)^2 ≤ 2 * ℒ^2 + 2 * E_unif^2`.
  have hsq_split : (ℒ + E_unif) ^ 2 ≤ 2 * ℒ ^ 2 + 2 * E_unif ^ 2 := by
    nlinarith [sq_nonneg (ℒ - E_unif)]
  have h1500_split :
      1500 * ((Q_star : ℝ) ^ 7) * (ℒ + E_unif) ^ 2 / (X : ℝ) ≤
        3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 / (X : ℝ) +
          3000 * ((Q_star : ℝ) ^ 7) * E_unif ^ 2 / (X : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hsq_split
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1500) (pow_nonneg (Nat.cast_nonneg Q_star) 7))
    have hd := div_le_div_of_nonneg_right hm hXR_pos.le
    linarith [show 1500 * ((Q_star : ℝ) ^ 7) * (2 * ℒ ^ 2 + 2 * E_unif ^ 2) / (X : ℝ) =
      3000 * ((Q_star : ℝ) ^ 7) * ℒ ^ 2 / (X : ℝ) +
        3000 * ((Q_star : ℝ) ^ 7) * E_unif ^ 2 / (X : ℝ) by ring]
  have h38_split :
      38 * ((Q_star : ℝ) ^ 3) * ℒ * (ℒ + E_unif) =
        38 * ((Q_star : ℝ) ^ 3) * ℒ ^ 2 + 38 * ((Q_star : ℝ) ^ 3) * ℒ * E_unif := by ring
  linarith only [hp1, hp2, hp3, hp4, hp5, h1500_split, h38_split, hXR_pos]

/-- **Natural-Density-Zero Binary Goldbach Exceptional-Set Theorem under the Narrowed `(10, 35)`
AP Target**: uniform error `E = o(X / (1 + log X)^{35})` across moduli
`1 ≤ q ≤ (1 + log X)^{10}` (`LittleOPolylogOddAPBound 10 35`) already suffices to prove
`(goldbachFailuresUpTo X).card / X → 0` as `X → +∞`, without needing `SiegelWalfiszOddAP`
across all exponents `A ∈ ℕ`. -/
theorem tendsto_goldbachFailuresUpTo_div_self_zero_of_littleOPolylogOddAP_10_35
    (hAP : LittleOPolylogOddAPBound 10 35) :
    Tendsto
      (fun X : ℕ => ((goldbachFailuresUpTo X).card : ℝ) / (X : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_goldbachFailuresUpTo_div_self_zero_of_dyadic ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X_AP, hX_AP⟩ := hAP (1 / 2000) (by norm_num)
  obtain ⟨c513, hc513_eq⟩ : ∃ c : ℝ, c = 513 := ⟨513, rfl⟩
  have hc513_pos : 0 < c513 := by rw [hc513_eq]; norm_num
  obtain ⟨L_need, hL_ge4, hLeps_need⟩ :
      ∃ L : ℝ, 4 ≤ L ∧ 30000000 / ε ≤ L :=
    ⟨max 4 (30000000 / ε), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨W_need, _, hW1_need, hW2_need, hW3_need, hW4_need, hWeps_need⟩ :
      ∃ W : ℝ, 4 ≤ W ∧ 5 * c513 ^ 30 ≤ W ∧ 384 * c513 ^ 2 ≤ W ∧
        1824 * c513 ^ 32 ≤ W ∧ 144000 * c513 ^ 72 ≤ W ∧ 13000000 * c513 ^ 9 / ε ≤ W :=
    ⟨max 4 (max (5 * c513 ^ 30) (max (384 * c513 ^ 2)
      (max (1824 * c513 ^ 32) (max (144000 * c513 ^ 72) (13000000 * c513 ^ 9 / ε))))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))⟩
  obtain ⟨K_log_thresh, hK_eq⟩ : ∃ K : ℕ, K = Nat.ceil (2 * L_need) + 2 := ⟨_, rfl⟩
  obtain ⟨X_thresh, hXt_AP, hXt_2048, hXt_pow2, hXt_W512⟩ :
      ∃ Xt : ℕ, X_AP ≤ Xt ∧ 2048 ≤ Xt ∧ 2 ^ K_log_thresh ≤ Xt ∧
        Nat.ceil (W_need ^ 512) + 1 ≤ Xt :=
    ⟨max X_AP (max 2048 (max (2 ^ K_log_thresh) (Nat.ceil (W_need ^ 512) + 1))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  refine ⟨X_thresh, fun X hX_ge => ?_⟩
  have hX_ge_AP : X_AP ≤ X := hXt_AP.trans hX_ge
  have hX2048 : 2048 ≤ X := hXt_2048.trans hX_ge
  have hX1 : 1 ≤ X := le_trans (by decide : 1 ≤ 2048) hX2048
  have hX_pow2 : 2 ^ K_log_thresh ≤ X := hXt_pow2.trans hX_ge
  have hX_W512 : Nat.ceil (W_need ^ 512) + 1 ≤ X := hXt_W512.trans hX_ge
  have hXR_pos : (0 : ℝ) < (X : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2048) hX2048)
  obtain ⟨ℒ, hℒ_eq⟩ : ∃ L : ℝ, L = 1 + Real.log (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y₀ : ℝ, y₀ = eighthRootReal (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z₀ : ℝ, z₀ = eighthRootReal y := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w₀ : ℝ, w₀ = eighthRootReal z := ⟨_, rfl⟩
  have hy_nn : 0 ≤ y := hy_def ▸ eighthRootReal_nonneg (X : ℝ)
  have hz_nn : 0 ≤ z := hz_def ▸ eighthRootReal_nonneg y
  have hw_ge1 : 1 ≤ w := by
    rw [hw_def, hz_def, hy_def]
    exact one_le_eighthRootReal (one_le_eighthRootReal
      (one_le_eighthRootReal (Nat.one_le_cast.mpr hX1)))
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hz_eq : w ^ 8 = z := by rw [hw_def]; exact eighthRootReal_pow_eight hz_nn
  have hy_eq : z ^ 8 = y := by rw [hz_def]; exact eighthRootReal_pow_eight hy_nn
  have hX_eq_y8 : y ^ 8 = (X : ℝ) :=
    by rw [hy_def]; exact eighthRootReal_pow_eight (Nat.cast_nonneg X)
  have hy_w64 : y = w ^ 64 := by rw [← hy_eq, ← hz_eq, ← pow_mul]
  have hX_w512 : (X : ℝ) = w ^ 512 := by rw [← hX_eq_y8, hy_w64, ← pow_mul]
  have hw_ge_W : W_need ≤ w := by
    have hW512 : W_need ^ 512 ≤ w ^ 512 := by
      rw [← hX_w512]
      have h1 : W_need ^ 512 ≤ (Nat.ceil (W_need ^ 512) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (W_need ^ 512) : ℝ) ≤ (X : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.le_succ _) hX_W512)
      exact h1.trans h2
    by_contra hlt
    push Not at hlt
    have hpow_lt : w ^ 512 < W_need ^ 512 :=
      pow_lt_pow_left₀ hlt hw_pos.le (by decide : 512 ≠ 0)
    linarith only [hW512, hpow_lt]
  have hℒ_ge_L : L_need ≤ ℒ := by
    have hpowR : (2 : ℝ) ^ K_log_thresh ≤ (X : ℝ) := by exact_mod_cast hX_pow2
    have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) K_log_thresh) hpowR
    rw [Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hK_ge : 2 * L_need ≤ (K_log_thresh : ℝ) := by
      have h1 : 2 * L_need ≤ (Nat.ceil (2 * L_need) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * L_need) : ℝ) ≤ (K_log_thresh : ℝ) := by
        rw [hK_eq]; push_cast; linarith only []
      exact h1.trans h2
    have hm := mul_le_mul hK_ge hlog2 (by norm_num) (Nat.cast_nonneg K_log_thresh)
    rw [hℒ_eq]
    linarith only [hl, hm]
  have hℒ_ge4 : 4 ≤ ℒ := hL_ge4.trans hℒ_ge_L
  have hℒ_ge1 : 1 ≤ ℒ := by linarith only [hℒ_ge4]
  have hℒ_pos : 0 < ℒ := by linarith only [hℒ_ge4]
  have hℒ_le_w : ℒ ≤ c513 * w := by
    have hlogw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
    have hlogX : Real.log (X : ℝ) = 512 * Real.log w := by
      rw [hX_w512, Real.log_pow]; norm_num
    rw [hc513_eq, hℒ_eq]
    linarith only [hlogw, hlogX, hw_ge1]
  obtain ⟨Q_star, hQs_def⟩ : ∃ Q : ℕ, Q = Nat.floor (ℒ ^ 10) := ⟨_, rfl⟩
  have hℒ10_ge4 : (4 : ℝ) ≤ ℒ ^ 10 := by
    have h2 : ℒ ^ 1 ≤ ℒ ^ 10 := pow_le_pow_right₀ hℒ_ge1 (by decide)
    rw [pow_one] at h2
    linarith only [hℒ_ge4, h2]
  have hQs_ge2 : 2 ≤ Q_star := by
    rw [hQs_def]
    refine Nat.le_floor ?_
    have h24 : ((2 : ℕ) : ℝ) ≤ 4 := by norm_num
    exact h24.trans hℒ10_ge4
  have hQs_le_ℒ10 : (Q_star : ℝ) ≤ ℒ ^ 10 := by
    rw [hQs_def]; exact Nat.floor_le (pow_nonneg hℒ_pos.le 10)
  have hℒ10_half_le_Qs : (1 / 2 : ℝ) * ℒ ^ 10 ≤ (Q_star : ℝ) := by
    have hlt : ℒ ^ 10 - 1 < (Q_star : ℝ) := by
      rw [hQs_def]; exact Nat.sub_one_lt_floor (ℒ ^ 10)
    linarith only [hlt, hℒ10_ge4]
  have hQs_cube : 5 * Q_star ^ 3 ≤ X := by
    have hR : ((5 * Q_star ^ 3 : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      have h1 : (Q_star : ℝ) ^ 3 ≤ ℒ ^ 30 := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q_star) hQs_le_ℒ10 3
        rwa [← pow_mul] at hp
      have h2 : ℒ ^ 30 ≤ c513 ^ 30 * w ^ 30 := by
        have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 30
        rwa [mul_pow] at hp
      have hW1 : 5 * c513 ^ 30 ≤ w := hW1_need.trans hw_ge_W
      have h3 : (5 * c513 ^ 30) * w ^ 30 ≤ w ^ 512 :=
        coeff_mul_pow_le_pow_10_35 hw_ge1 hW1 (by decide)
      rw [hX_w512]
      calc
        5 * (Q_star : ℝ) ^ 3 ≤ 5 * ℒ ^ 30 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 5 * (c513 ^ 30 * w ^ 30) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (5 * c513 ^ 30) * w ^ 30 := (mul_assoc _ _ _).symm
        _ ≤ w ^ 512 := h3
    exact Nat.cast_le.mp hR
  let E_unif : ℝ := (1 / 2000 : ℝ) * (X : ℝ) / ℒ ^ 35
  have hE_nn : 0 ≤ E_unif :=
    div_nonneg (mul_nonneg (by norm_num) hXR_pos.le) (pow_nonneg hℒ_pos.le 35)
  have hSW_Qs : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_unif := by
    intro q hq b hb t ht
    rcases mem_Icc.mp hq with ⟨hq1, hq_Qs⟩
    have hq_le10 : (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 10 := by
      rw [← hℒ_eq]
      exact (Nat.cast_le.mpr hq_Qs).trans hQs_le_ℒ10
    simpa only [E_unif, ← hℒ_eq] using hX_AP X hX_ge_AP q hq1 hq_le10 b hb t ht
  have hbudget :
      8 * Real.sqrt (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 +
        (1500 * ((Q_star : ℝ) ^ 7) * ((1 + Real.log (X : ℝ)) + E_unif) ^ 2 / (X : ℝ) +
          38 * ((Q_star : ℝ) ^ 3) * (1 + Real.log (X : ℝ)) * ((1 + Real.log (X : ℝ)) + E_unif)) ≤
      (X : ℝ) / 8 := by
    rw [← hℒ_eq]
    exact narrowed_10_35_dyadic_budget_le hX1 hw_ge1 hX_w512 hℒ_ge1 hℒ_le_w hQs_le_ℒ10
      (hW2_need.trans hw_ge_W) (hW3_need.trans hw_ge_W) (hW4_need.trans hw_ge_W)
  have hdyad_raw := card_dyadicGoldbachFailures_le_of_fareyAP hX2048 hQs_ge2 hQs_cube
    hE_nn hSW_Qs hbudget
  have hdyad : ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) ≤
      6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    simpa only [← hℒ_eq, ← hy_def] using hdyad_raw
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hQs_ge2)
  have hterm_Qs : 6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ)) < ε / 2 := by
    have h1 : 1 / (Q_star : ℝ) ≤ 2 / ℒ ^ 10 := by
      rw [div_le_div_iff₀ hQsR_pos (pow_pos hℒ_pos 10)]
      linarith only [hℒ10_half_le_Qs]
    have hm := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6200000) (pow_nonneg hℒ_pos.le 9))
    have hsimp : (6200000 * ℒ ^ 9) * (2 / ℒ ^ 10) ≤ 12400000 / ℒ := by
      rw [show (6200000 * ℒ ^ 9) * (2 / ℒ ^ 10) = ℒ ^ 9 * (12400000 / ℒ ^ 10) by ring]
      exact pow_mul_div_pow_le_div_10_35 hℒ_ge1 (by norm_num) (m := 9) (n := 10) (by decide)
    have hL_eps : 30000000 / ε ≤ ℒ := hLeps_need.trans hℒ_ge_L
    have h2 : 12400000 / ℒ < ε / 2 := by
      rw [div_lt_div_iff₀ hℒ_pos (by norm_num)]
      have hm_eps := (div_le_iff₀ hε).mp hL_eps
      linarith only [hm_eps]
    linarith only [hm, hsimp, h2]
  have hterm_y : 6200000 * ℒ ^ 9 * (1 / y ^ 2) < ε / 2 := by
    have hℒ9 : ℒ ^ 9 ≤ c513 ^ 9 * w ^ 9 := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_w 9
      rwa [mul_pow] at hp
    have hy2_w128 : y ^ 2 = w ^ 128 := by rw [hy_w64, ← pow_mul]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hℒ9 (by norm_num : (0 : ℝ) ≤ 6200000))
      (div_nonneg zero_le_one (sq_nonneg y))
    have h1 : (6200000 * (c513 ^ 9 * w ^ 9)) * (1 / y ^ 2) ≤ (6200000 * c513 ^ 9) / w := by
      rw [hy2_w128,
        show (6200000 * (c513 ^ 9 * w ^ 9)) * (1 / w ^ 128) =
          w ^ 9 * ((6200000 * c513 ^ 9) / w ^ 128) by ring]
      exact pow_mul_div_pow_le_div_10_35 hw_ge1
        (mul_nonneg (by norm_num) (pow_nonneg hc513_pos.le 9)) (m := 9) (n := 128) (by decide)
    have hW_eps : 13000000 * c513 ^ 9 / ε ≤ w := hWeps_need.trans hw_ge_W
    have h2 : (6200000 * c513 ^ 9) / w < ε / 2 := by
      rw [div_lt_div_iff₀ hw_pos (by norm_num)]
      have hm_eps := (div_le_iff₀ hε).mp hW_eps
      have hc9_pos : 0 < c513 ^ 9 := pow_pos hc513_pos 9
      linarith only [hm_eps, hc9_pos]
    linarith only [hm, h1, h2]
  have hnn : 0 ≤ ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hXR_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith only [hdyad, hterm_Qs, hterm_y]

/-- Big-$O$ corollary at `(10, 36)`: `PolylogOddAPBound 10 36` suffices for
`(goldbachFailuresUpTo X).card / X → 0`. -/
theorem tendsto_goldbachFailuresUpTo_div_self_zero_of_polylogOddAP_10_36
    (hAP : PolylogOddAPBound 10 36) :
    Tendsto
      (fun X : ℕ => ((goldbachFailuresUpTo X).card : ℝ) / (X : ℝ))
      atTop (𝓝 0) :=
  tendsto_goldbachFailuresUpTo_div_self_zero_of_littleOPolylogOddAP_10_35
    (littleOPolylogOddAPBound_of_polylogOddAPBound_succ hAP)

end TruthMines.GoldbachConjecture
