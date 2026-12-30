/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.BasicFunction
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# Geometric Trace Dirichlet Series, Shell-Divisor Zeta Collapse, and Twist-Free Character Sums

This module develops the arithmetic and Dirichlet-series identities underlying the
$\mathrm{GL}_2$ symmetric-power Beyond Endoscopy trace formula:
1. `LSeries` bridge, divisor/shell-multiplicity growth bounds, analyticity of
   `identitySeries k κ` on $\{\operatorname{Re}(s_B) > 1/2\}$ for all $k \ge 1$, and
   continuation of `unipotentSeries k` to $\{\operatorname{Re}(s_B) > 1/2\}$ (analytic for odd
   $k$, simple pole at $s_B = 1$ for even $k$).
2. Finite $(k + 1)$-fold `LSeries` convolution collapse of the shell-divisor divisor-power sum
   to $\prod_{j = 0}^k \zeta(s_B - (k - 2j) w)$ on $\{1 < \operatorname{Re}(s_B) - k |\operatorname{Re}(w)|\}$.
3. Twist-free binary CRT factorization and zero-Hensel diagonal telescoping for the zero-mode
   quadratic character sum `klZero l f n`, proving the finite global identity
   $\sum_{f^2 l \mid M} f \, \mathrm{Kl}_{l, f}(0, n) = 4 M \cdot \#\{g \ge 1 : g^2 \mid M \land (M / g^2) \mid n\}$
   and the `LSeries` identity
   $(\sum_{f, l \ge 1} \mathrm{Kl}_{l, f}(0, n) f^{-4 w - 1} l^{-2 w - 1}) \zeta(2 w + 1) =
   4 \zeta(4 w) \sum_{e \mid n} e^{-2 w}$ on $\{\operatorname{Re}(w) > 3/2\}$.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower
open TruthMines.Core.NumberTheory.Analytic (differentiable_zetaMulSubOne riemannZeta_eq_zetaMulSubOne_div
  zetaMulSubOne zetaMulSubOne_one)

open Filter MeasureTheory
open scoped BigOperators Topology NumberTheorySymbols LSeries.notation Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical

noncomputable section

/-! ## 1. `LSeries` Bridge, Shell-Divisor Factorization, `identitySeries`, and `unipotentSeries` -/

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma factorization_prod_primeFactors_sub {d : ℕ}
    (r : ↥d.primeFactors → ℕ) (p : ↥d.primeFactors) :
    (∏ q : ↥d.primeFactors, q.1 ^ (r q)).factorization p.1 = r p := by
  have hnz : ∀ q ∈ (Finset.univ : Finset ↥d.primeFactors), q.1 ^ (r q) ≠ 0 :=
    fun q _ => pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero
  change (∏ q ∈ (Finset.univ : Finset ↥d.primeFactors), q.1 ^ (r q)).factorization p.1 = r p
  rw [Nat.factorization_prod hnz]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · rw [(Nat.prime_of_mem_primeFactors p.2).factorization_pow, Finsupp.single_eq_same]
  · intro q _ hqp
    rw [(Nat.prime_of_mem_primeFactors q.2).factorization_pow,
      Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hqp.symm)]
  · intro hpnot
    exact False.elim (hpnot (Finset.mem_univ p))

private lemma primeFactors_prod_primeFactors_sub_subset {d : ℕ}
    (r : ↥d.primeFactors → ℕ) :
    (∏ q : ↥d.primeFactors, q.1 ^ (r q)).primeFactors ⊆ d.primeFactors := by
  let u : ℕ := ∏ q : ↥d.primeFactors, q.1 ^ (r q)
  have hu0 : u ≠ 0 :=
    Nat.pos_iff_ne_zero.mp
      (Finset.prod_pos (fun q _ => pow_pos (Nat.prime_of_mem_primeFactors q.2).pos _))
  intro q hq
  by_contra hqnot
  have hnz : ∀ p ∈ (Finset.univ : Finset ↥d.primeFactors), p.1 ^ (r p) ≠ 0 :=
    fun p _ => pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero
  have hfq : u.factorization q = 0 := by
    change (∏ p ∈ (Finset.univ : Finset ↥d.primeFactors), p.1 ^ (r p)).factorization q = 0
    rw [Nat.factorization_prod hnz]
    simp only [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [(Nat.prime_of_mem_primeFactors p.2).factorization_pow,
      Finsupp.single_eq_of_ne (by
        intro hEq
        have hp2 := p.2
        rw [← hEq] at hp2
        exact hqnot hp2)]
  have hq1 : 1 ≤ u.factorization q :=
    ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hu0).mp
      (Nat.dvd_of_mem_primeFactors hq)
  omega

/-- Each shifted index `m + 1` of `LSeries.term f s` agrees with `f (m + 1) * (m + 1) ^ (-s)`. -/
lemma lseries_term_succ (f : ℕ → ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term f s (m + 1) = f (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s)) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), div_eq_mul_inv, Complex.cpow_neg]

/-- `LSeriesSummable f s` is equivalent to summability over `m : ℕ` at index `m + 1`. -/
lemma lseriesSummable_iff_summable_succ (f : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable f s ↔
      Summable (fun m : ℕ => f (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
  unfold LSeriesSummable
  rw [← _root_.summable_nat_add_iff 1]
  exact summable_congr (fun m => lseries_term_succ f s m)

/-- Unconditional equality between `LSeries f s` and the `m + 1`-indexed `tsum`. -/
lemma lseries_eq_tsum_succ (f : ℕ → ℂ) (s : ℂ) :
    LSeries f s = ∑' m : ℕ, f (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s)) := by
  unfold LSeries
  by_cases hs : Summable (LSeries.term f s)
  · rw [hs.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    exact tsum_congr (fun m => lseries_term_succ f s m)
  · have hs' : ¬ Summable (fun m : ℕ => f (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
      intro h
      exact hs ((lseriesSummable_iff_summable_succ f s).mpr h)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

lemma ellipticDominantSeries_eq_lseries (k κ : ℕ) (s_B : ℂ) :
    ellipticDominantSeries k κ s_B = LSeries (ellipticDominantDirichletCoeff k κ) s_B :=
  (lseries_eq_tsum_succ (ellipticDominantDirichletCoeff k κ) s_B).symm

lemma hyperbolicSeries_eq_lseries (k κ : ℕ) (s_B : ℂ) :
    hyperbolicSeries k κ s_B = LSeries (hyperbolicDirichletCoeff k κ) s_B :=
  (lseries_eq_tsum_succ (hyperbolicDirichletCoeff k κ) s_B).symm

lemma unipotentSeries_eq_lseries (k : ℕ) (s_B : ℂ) :
    unipotentSeries k s_B = LSeries (unipotentDirichletCoeff k) s_B :=
  (lseries_eq_tsum_succ (unipotentDirichletCoeff k) s_B).symm

lemma identitySeries_eq_lseries (k κ : ℕ) (s_B : ℂ) :
    identitySeries k κ s_B = LSeries (identityDirichletCoeff k κ) s_B :=
  (lseries_eq_tsum_succ (identityDirichletCoeff k κ) s_B).symm

/-- Holomorphy of `LSeries f` on `{s | σ₀ < s.re}` once `LSeriesSummable f (σ : ℂ)` holds for
every real `σ > σ₀`. -/
lemma analyticOnNhd_lseries_of_forall_gt (f : ℕ → ℂ) (σ₀ : ℝ)
    (h : ∀ σ : ℝ, σ₀ < σ → LSeriesSummable f (σ : ℂ)) :
    AnalyticOnNhd ℂ (LSeries f) {s : ℂ | σ₀ < s.re} := by
  have habs : LSeries.abscissaOfAbsConv f ≤ (σ₀ : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable h
  intro s hs
  exact LSeries_analyticOnNhd f s (lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs))

/-- Summability of `LSeries f` at any `s` with `σ₀ < s.re` once `LSeriesSummable f (σ : ℂ)` holds
for every real `σ > σ₀`. -/
lemma lseriesSummable_of_forall_gt (f : ℕ → ℂ) (σ₀ : ℝ)
    (h : ∀ σ : ℝ, σ₀ < σ → LSeriesSummable f (σ : ℂ)) {s : ℂ} (hs : σ₀ < s.re) :
    LSeriesSummable f s := by
  have habs : LSeries.abscissaOfAbsConv f ≤ (σ₀ : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable h
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs))

/-- Subpolynomial divisor-count bound `(d.divisors.card : ℝ) ^ M ≤ C * d ^ ε` for every `M : ℕ`
and `ε > 0`. -/
lemma exists_divisors_card_pow_le_rpow (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ((d.divisors.card : ℝ) ^ M) ≤ C * ((d : ℝ) ^ ε) := by
  let η : ℝ := ε / ((M : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := η * Real.log 2
  have hc : 0 < c := mul_pos hη hlog2
  let P : ℕ := Nat.ceil (Real.exp (Real.log 2 / η)) + 2
  let K : ℝ := 1 + 1 / c
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [div_pos zero_lt_one hc]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨(K ^ P) ^ M, pow_pos (pow_pos hKpos P) M, fun d hd => ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hP2 : (2 : ℝ) ≤ (P : ℝ) ^ η := by
    have hexp_le : Real.exp (Real.log 2 / η) ≤ (P : ℝ) := by
      have hceil : Real.exp (Real.log 2 / η) ≤ (Nat.ceil (Real.exp (Real.log 2 / η)) : ℝ) :=
        Nat.le_ceil _
      dsimp [P]
      push_cast
      linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ = Real.exp ((Real.log 2 / η) * η) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hη)]
      _ = (Real.exp (Real.log 2 / η)) ^ η := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      _ ≤ (P : ℝ) ^ η :=
          Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hexp_le (le_of_lt hη)
  have hlocal : ∀ p ∈ d.primeFactors,
      ((d.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < P then K else 1) * (((p ^ (d.factorization p) : ℕ) : ℝ) ^ η) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    let m : ℕ := d.factorization p
    by_cases hpP : p < P
    · rw [ite_eq_left hpP]
      have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) hp2
      have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by
        exact_mod_cast pow_pos hp_prime.pos m
      have hrpow_ge : 1 + (m : ℝ) * c ≤ ((p ^ m : ℕ) : ℝ) ^ η := by
        rw [Real.rpow_def_of_pos hpm_pos]
        have hlog_pm : Real.log ((p ^ m : ℕ) : ℝ) * η = (m : ℝ) * (η * Real.log (p : ℝ)) := by
          push_cast
          rw [Real.log_pow]
          ring
        rw [hlog_pm]
        calc 1 + (m : ℝ) * c = (m : ℝ) * (η * Real.log 2) + 1 := by dsimp [c]; ring
          _ ≤ (m : ℝ) * (η * Real.log (p : ℝ)) + 1 := by gcongr
          _ ≤ Real.exp ((m : ℝ) * (η * Real.log (p : ℝ))) :=
              Real.add_one_le_exp _
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ K * (1 + (m : ℝ) * c) := by
        have hmul : K * (1 + (m : ℝ) * c) = ((m + 1 : ℕ) : ℝ) + (m : ℝ) * c + 1 / c := by
          dsimp [K]
          push_cast
          field_simp [ne_of_gt hc]
          ring
        rw [hmul]
        have hmc : 0 ≤ (m : ℝ) * c := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hc)
        have h1c : 0 ≤ 1 / c := le_of_lt (div_pos zero_lt_one hc)
        linarith
      exact le_trans hm_le (mul_le_mul_of_nonneg_left hrpow_ge (le_of_lt hKpos))
    · rw [ite_eq_right hpP, one_mul]
      have hPp : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hpP)
      have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        have hnat : m + 1 ≤ 2 ^ m :=
          Nat.succ_le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
        exact_mod_cast hnat
      calc ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := hm2
        _ ≤ ((P : ℝ) ^ η) ^ m := pow_le_pow_left₀ (by norm_num) hP2 m
        _ ≤ ((p : ℝ) ^ η) ^ m :=
            pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg P) η)
              (Real.rpow_le_rpow (Nat.cast_nonneg P) hPp (le_of_lt hη)) m
        _ = ((p ^ m : ℕ) : ℝ) ^ η := by
            push_cast
            rw [← Real.rpow_natCast ((p : ℝ) ^ η) m, ← Real.rpow_mul (Nat.cast_nonneg p),
              ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm η]
  have hcard : (d.divisors.card : ℝ) ≤ K ^ P * ((d : ℝ) ^ η) := by
    rw [Nat.card_divisors hd0, Nat.cast_prod]
    calc (∏ p ∈ d.primeFactors, ((d.factorization p + 1 : ℕ) : ℝ))
        ≤ ∏ p ∈ d.primeFactors,
            ((if p < P then K else 1) * (((p ^ (d.factorization p) : ℕ) : ℝ) ^ η)) := by
          gcongr with p hp
          exact hlocal p hp
      _ = (∏ p ∈ d.primeFactors, (if p < P then K else 1)) *
            (∏ p ∈ d.primeFactors, (((p ^ (d.factorization p) : ℕ) : ℝ) ^ η)) :=
          Finset.prod_mul_distrib
      _ ≤ K ^ P * ((d : ℝ) ^ η) := by
          have hprod_K : (∏ p ∈ d.primeFactors, (if p < P then K else 1)) ≤ K ^ P := by
            rw [← Finset.prod_filter, Finset.prod_const]
            have hsub : d.primeFactors.filter (fun p => p < P) ⊆ Finset.range P := by
              intro p hp
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            have hcard_le : (d.primeFactors.filter (fun p => p < P)).card ≤ P := by
              simpa using Finset.card_le_card hsub
            exact pow_le_pow_right₀ hK1 hcard_le
          have hprod_d :
              (∏ p ∈ d.primeFactors, (((p ^ (d.factorization p) : ℕ) : ℝ) ^ η)) =
                (d : ℝ) ^ η := by
            rw [Real.finsetProd_rpow d.primeFactors
              (fun p => ((p ^ (d.factorization p) : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) η,
              ← Nat.cast_prod, prod_primeFactors_pow_factorization hd0]
          rw [hprod_d]
          exact mul_le_mul_of_nonneg_right hprod_K (Real.rpow_nonneg (Nat.cast_nonneg d) η)
  calc ((d.divisors.card : ℝ) ^ M)
      ≤ (K ^ P * ((d : ℝ) ^ η)) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard M
    _ = (K ^ P) ^ M * ((d : ℝ) ^ η) ^ M := mul_pow _ _ M
    _ = (K ^ P) ^ M * ((d : ℝ) ^ (η * (M : ℝ))) := by
        rw [← Real.rpow_natCast ((d : ℝ) ^ η) M, ← Real.rpow_mul (Nat.cast_nonneg d)]
    _ ≤ (K ^ P) ^ M * ((d : ℝ) ^ ε) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (pow_pos (pow_pos hKpos P) M))
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) ?_
        dsimp [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith

/-- A positive integer `d` is powerful (`2`-full) if every prime dividing `d` divides `d` to
multiplicity at least `2`. -/
def IsPowerfulNat (d : ℕ) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p

private def powerfulRootA (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors,
    p ^ ((d.factorization p - if Odd (d.factorization p) then 3 else 0) / 2)

private def powerfulRootB (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, if Odd (d.factorization p) then p else 1

private lemma powerfulRoot_posA {d : ℕ} : 0 < powerfulRootA d :=
  Finset.prod_pos (fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

private lemma powerfulRoot_posB {d : ℕ} : 0 < powerfulRootB d := by
  unfold powerfulRootB
  refine Finset.prod_pos (fun _ hp => ?_)
  split_ifs
  · exact (Nat.prime_of_mem_primeFactors hp).pos
  · exact Nat.zero_lt_one

private lemma powerfulRoot_sq_mul_cube {d : ℕ} (hd : IsPowerfulNat d) :
    (powerfulRootA d) ^ 2 * (powerfulRootB d) ^ 3 = d := by
  unfold powerfulRootA powerfulRootB
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_rhs => rw [← prod_primeFactors_pow_factorization hd.1]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hm2 : 2 ≤ d.factorization p := hd.2 p hp
  by_cases hodd : Odd (d.factorization p)
  · rw [ite_eq_left hodd, ite_eq_left hodd, ← pow_mul, ← pow_add]
    congr 1
    rcases hodd with ⟨t, ht⟩
    omega
  · rw [ite_eq_right hodd, ite_eq_right hodd, one_pow, mul_one, ← pow_mul, Nat.sub_zero]
    congr 1
    rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩
    omega

/-- Summability of `d ^ (-σ)` over powerful integers `d` on `{1 / 2 < σ}`. -/
lemma summable_powerful_rpow {σ : ℝ} (hσ : (1 : ℝ) / 2 < σ) :
    Summable (fun d : ℕ => if IsPowerfulNat d then (d : ℝ) ^ (-σ) else 0) := by
  let g : ℕ × ℕ → ℝ := fun q =>
    (((q.1 + 1 : ℕ) : ℝ) ^ (-(2 * σ))) * (((q.2 + 1 : ℕ) : ℝ) ^ (-(3 * σ)))
  have hg1 : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ (-(2 * σ))) :=
    (_root_.summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (-(2 * σ)))).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  have hg2 : Summable (fun b : ℕ => ((b + 1 : ℕ) : ℝ) ^ (-(3 * σ))) :=
    (_root_.summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (-(3 * σ)))).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  have hg : Summable g :=
    hg1.mul_of_nonneg hg2
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let φ : {d : ℕ // IsPowerfulNat d} → ℕ × ℕ :=
    fun d => (powerfulRootA d.1 - 1, powerfulRootB d.1 - 1)
  have hφ_inj : Function.Injective φ := by
    intro d₁ d₂ hEq
    have hA1 : powerfulRootA d₁.1 - 1 + 1 = powerfulRootA d₁.1 :=
      Nat.sub_add_cancel powerfulRoot_posA
    have hB1 : powerfulRootB d₁.1 - 1 + 1 = powerfulRootB d₁.1 :=
      Nat.sub_add_cancel powerfulRoot_posB
    have hA2 : powerfulRootA d₂.1 - 1 + 1 = powerfulRootA d₂.1 :=
      Nat.sub_add_cancel powerfulRoot_posA
    have hB2 : powerfulRootB d₂.1 - 1 + 1 = powerfulRootB d₂.1 :=
      Nat.sub_add_cancel powerfulRoot_posB
    have hAeq : powerfulRootA d₁.1 = powerfulRootA d₂.1 := by
      have := congrArg Prod.fst hEq; dsimp [φ] at this; omega
    have hBeq : powerfulRootB d₁.1 = powerfulRootB d₂.1 := by
      have := congrArg Prod.snd hEq; dsimp [φ] at this; omega
    apply Subtype.ext
    rw [← powerfulRoot_sq_mul_cube d₁.2, ← powerfulRoot_sq_mul_cube d₂.2, hAeq, hBeq]
  have hsub : Summable (fun d : {d : ℕ // IsPowerfulNat d} => (d.1 : ℝ) ^ (-σ)) := by
    refine (hg.comp_injective hφ_inj).congr (fun d => ?_)
    dsimp [g, φ, Function.comp]
    rw [Nat.sub_add_cancel powerfulRoot_posA, Nat.sub_add_cancel powerfulRoot_posB]
    have hd_eq : (d.1 : ℝ) = ((powerfulRootA d.1 : ℝ) ^ 2) * ((powerfulRootB d.1 : ℝ) ^ 3) := by
      exact_mod_cast (powerfulRoot_sq_mul_cube d.2).symm
    rw [hd_eq,
      Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) 2) (pow_nonneg (Nat.cast_nonneg _) 3),
      ← Real.rpow_natCast (powerfulRootA d.1 : ℝ) 2,
      ← Real.rpow_natCast (powerfulRootB d.1 : ℝ) 3,
      ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  have hind : Summable (Set.indicator {d : ℕ | IsPowerfulNat d} (fun d : ℕ => (d : ℝ) ^ (-σ))) :=
    summable_subtype_iff_indicator.mp hsub
  refine hind.congr (fun d => ?_)
  by_cases hd : IsPowerfulNat d <;> simp [Set.indicator, hd]

/-- Characterization of `symShellDivisors k d` when `d ≠ 0`. -/
lemma mem_symShellDivisors_iff {k d u : ℕ} (hd : d ≠ 0) :
    u ∈ symShellDivisors k d ↔ 0 < u ∧ u ^ 2 ∣ d ^ k := by
  unfold symShellDivisors
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨fun h => h.2, fun ⟨hu_pos, hdvd⟩ => ⟨⟨?_, pow_ne_zero k hd⟩, hu_pos, hdvd⟩⟩
  exact dvd_trans ⟨u, by ring⟩ hdvd

/-- Explicit formula for `d ^ k / u ^ 2` across `d.primeFactors` for `u ∈ symShellDivisors k d`. -/
lemma div_sq_eq_prod_primeFactors {k d u : ℕ} (hd : d ≠ 0) (hu : u ∈ symShellDivisors k d) :
    d ^ k / u ^ 2 =
      ∏ p ∈ d.primeFactors, p ^ (k * d.factorization p - 2 * u.factorization p) := by
  obtain ⟨hu_pos, hdvd⟩ := (mem_symShellDivisors_iff hd).mp hu
  have hu0 : u ≠ 0 := Nat.pos_iff_ne_zero.mp hu_pos
  have hle : (u ^ 2).factorization ≤ (d ^ k).factorization :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hu0) (pow_ne_zero k hd)).mpr hdvd
  have hsub_pf : u.primeFactors ⊆ d.primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hup : 1 ≤ u.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hu0).mp (Nat.dvd_of_mem_primeFactors hp)
    have h2 : 2 * u.factorization p ≤ k * d.factorization p := by
      simpa [Nat.factorization_pow] using hle p
    have hdp : 1 ≤ d.factorization p := by
      by_contra h0
      have hdf0 : d.factorization p = 0 := by omega
      rw [hdf0, mul_zero] at h2
      omega
    exact Nat.mem_primeFactors.mpr ⟨hp_prime,
      (hp_prime.dvd_iff_one_le_factorization hd).mpr hdp, hd⟩
  have hu_prod : (∏ p ∈ d.primeFactors, p ^ (u.factorization p)) = u := by
    conv_rhs => rw [← prod_primeFactors_pow_factorization hu0]
    refine (Finset.prod_subset hsub_pf (fun p _ hpnot => ?_)).symm
    have hnd : ¬ (p ∣ u) ∨ ¬ p.Prime := by
      by_contra h; push Not at h
      exact hpnot (Nat.mem_primeFactors.mpr ⟨h.2, h.1, hu0⟩)
    rcases hnd with hnd | hnp
    · rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime u hnp, pow_zero]
  have hu_sq : u ^ 2 = ∏ p ∈ d.primeFactors, p ^ (2 * u.factorization p) := by
    conv_lhs => rw [← hu_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun p _ => by rw [← pow_mul, mul_comm])
  have hmul :
      (∏ p ∈ d.primeFactors, p ^ (k * d.factorization p - 2 * u.factorization p)) * u ^ 2 =
        d ^ k := by
    rw [hu_sq, ← Finset.prod_mul_distrib]
    conv_rhs => rw [← prod_primeFactors_pow_factorization hd, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    have h2 : 2 * u.factorization p ≤ k * d.factorization p := by
      simpa [Nat.factorization_pow] using hle p
    rw [← pow_add, ← pow_mul, mul_comm (d.factorization p) k,
      Nat.sub_add_cancel h2]
  exact Nat.div_eq_of_eq_mul_left (pow_pos hu_pos 2) hmul.symm

/-- Factorization of any prime-multiplicative shell sum over `symShellDivisors k d` (`d ≠ 0`). -/
lemma sum_symShellDivisors_prod (k d : ℕ) (hd : d ≠ 0) (G : ℕ → ℕ → ℕ → ℂ) :
    (∑ u ∈ symShellDivisors k d,
      globalBasicShellCoeff k d u *
        (∏ p ∈ d.primeFactors, G p (d.factorization p) (u.factorization p))) =
    ∏ p ∈ d.primeFactors,
      ∑ r ∈ Finset.range (k * d.factorization p / 2 + 1),
        (symShellCoeff k (d.factorization p) r : ℂ) * G p (d.factorization p) r := by
  let box : Finset (↥d.primeFactors → ℕ) :=
    Fintype.piFinset (fun p : ↥d.primeFactors => Finset.range (k * d.factorization p.1 / 2 + 1))
  have hrhs :
      (∏ p ∈ d.primeFactors,
        ∑ r ∈ Finset.range (k * d.factorization p / 2 + 1),
          (symShellCoeff k (d.factorization p) r : ℂ) * G p (d.factorization p) r) =
      ∑ r ∈ box,
        ∏ p : ↥d.primeFactors,
          ((symShellCoeff k (d.factorization p.1) (r p) : ℂ) *
            G p.1 (d.factorization p.1) (r p)) := by
    rw [← Finset.prod_attach d.primeFactors]
    exact Finset.prod_univ_sum
      (fun p : ↥d.primeFactors => Finset.range (k * d.factorization p.1 / 2 + 1))
      (fun p r => (symShellCoeff k (d.factorization p.1) r : ℂ) * G p.1 (d.factorization p.1) r)
  rw [hrhs]
  symm
  refine Finset.sum_nbij (fun r => ∏ p : ↥d.primeFactors, p.1 ^ (r p)) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' : ∀ p : ↥d.primeFactors, r p < k * d.factorization p.1 / 2 + 1 := by
      simpa [box, Fintype.mem_piFinset] using hr
    have hu_pos : 0 < ∏ p : ↥d.primeFactors, p.1 ^ (r p) :=
      Finset.prod_pos (fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)
    refine (mem_symShellDivisors_iff hd).mpr ⟨hu_pos, ?_⟩
    have hd_prod : d ^ k = ∏ p : ↥d.primeFactors, p.1 ^ (k * d.factorization p.1) := by
      conv_lhs =>
        rw [← prod_primeFactors_pow_factorization hd, ← Finset.prod_pow,
          ← Finset.prod_attach d.primeFactors]
      refine Finset.prod_congr rfl (fun p _ => by rw [← pow_mul, mul_comm])
    rw [hd_prod, ← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
    rw [← pow_mul]
    have hp := hr' p
    exact Nat.pow_dvd_pow p.1 (by omega)
  · intro r₁ _ r₂ _ hEq
    funext p
    have h1 := factorization_prod_primeFactors_sub r₁ p
    have h2 := factorization_prod_primeFactors_sub r₂ p
    have hEq' : (∏ q : ↥d.primeFactors, q.1 ^ (r₁ q)) = ∏ q : ↥d.primeFactors, q.1 ^ (r₂ q) := hEq
    rw [← h1, ← h2, hEq']
  · intro u hu
    obtain ⟨hu_pos, hdvd⟩ := (mem_symShellDivisors_iff hd).mp hu
    have hu0 : u ≠ 0 := Nat.pos_iff_ne_zero.mp hu_pos
    have hle : (u ^ 2).factorization ≤ (d ^ k).factorization :=
      (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hu0) (pow_ne_zero k hd)).mpr hdvd
    let r : ↥d.primeFactors → ℕ := fun p => u.factorization p.1
    have hr_mem : r ∈ box := by
      rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_range]
      have h2 : 2 * u.factorization p.1 ≤ k * d.factorization p.1 := by
        simpa [Nat.factorization_pow] using hle p.1
      dsimp [r]; omega
    refine ⟨r, Finset.mem_coe.mpr hr_mem, ?_⟩
    change (∏ p ∈ d.primeFactors.attach, p.1 ^ (u.factorization p.1)) = u
    rw [Finset.prod_attach d.primeFactors (fun p => p ^ (u.factorization p))]
    have hsub_pf : u.primeFactors ⊆ d.primeFactors := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hup : 1 ≤ u.factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hu0).mp (Nat.dvd_of_mem_primeFactors hp)
      have h2 : 2 * u.factorization p ≤ k * d.factorization p := by
        simpa [Nat.factorization_pow] using hle p
      have hdp : 1 ≤ d.factorization p := by
        by_contra h0
        have hdf0 : d.factorization p = 0 := by omega
        rw [hdf0, mul_zero] at h2; omega
      exact Nat.mem_primeFactors.mpr ⟨hp_prime,
        (hp_prime.dvd_iff_one_le_factorization hd).mpr hdp, hd⟩
    conv_rhs => rw [← prod_primeFactors_pow_factorization hu0]
    refine (Finset.prod_subset hsub_pf (fun p _ hpnot => ?_)).symm
    have hnd : ¬ (p ∣ u) ∨ ¬ p.Prime := by
      by_contra h; push Not at h
      exact hpnot (Nat.mem_primeFactors.mpr ⟨h.2, h.1, hu0⟩)
    rcases hnd with hnd | hnp
    · rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime u hnp, pow_zero]
  · intro r _
    let u : ℕ := ∏ p : ↥d.primeFactors, p.1 ^ (r p)
    have hu0 : u ≠ 0 :=
      Nat.pos_iff_ne_zero.mp
        (Finset.prod_pos (fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _))
    have hsub_du : (d * u).primeFactors ⊆ d.primeFactors := by
      rw [Nat.primeFactors_mul hd hu0]
      exact Finset.union_subset (Finset.Subset.refl _) (primeFactors_prod_primeFactors_sub_subset r)
    change (∏ p : ↥d.primeFactors,
        ((symShellCoeff k (d.factorization p.1) (r p) : ℂ) *
          G p.1 (d.factorization p.1) (r p))) =
      globalBasicShellCoeff k d u *
        (∏ p ∈ d.primeFactors, G p (d.factorization p) (u.factorization p))
    rw [globalBasicShellCoeff_eq_prod_on k d u hd hu0 d.primeFactors hsub_du,
      ← Finset.prod_mul_distrib, ← Finset.prod_attach d.primeFactors]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [factorization_prod_primeFactors_sub r p]

/-- Bound `∑_{u ∈ symShellDivisors k d} ‖C_k(d, u)‖ ≤ (#d.divisors) ^ (k + 2)` for `1 ≤ d`. -/
lemma sum_norm_globalBasicShellCoeff_le (k d : ℕ) (hd : 1 ≤ d) :
    (∑ u ∈ symShellDivisors k d, ‖globalBasicShellCoeff k d u‖) ≤
      ((d.divisors.card : ℝ) ^ (k + 2)) := by
  have hd0 : d ≠ 0 := by omega
  let box : Finset (↥d.primeFactors → ℕ) :=
    Fintype.piFinset (fun p : ↥d.primeFactors => Finset.range (k * d.factorization p.1 / 2 + 1))
  have hbij :
      (∑ u ∈ symShellDivisors k d, ‖globalBasicShellCoeff k d u‖) =
      ∑ r ∈ box,
        ∏ p : ↥d.primeFactors, ‖(symShellCoeff k (d.factorization p.1) (r p) : ℂ)‖ := by
    symm
    refine Finset.sum_nbij (fun r => ∏ p : ↥d.primeFactors, p.1 ^ (r p)) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' : ∀ p : ↥d.primeFactors, r p < k * d.factorization p.1 / 2 + 1 := by
        simpa [box, Fintype.mem_piFinset] using hr
      have hu_pos : 0 < ∏ p : ↥d.primeFactors, p.1 ^ (r p) :=
        Finset.prod_pos (fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)
      refine (mem_symShellDivisors_iff hd0).mpr ⟨hu_pos, ?_⟩
      have hd_prod : d ^ k = ∏ p : ↥d.primeFactors, p.1 ^ (k * d.factorization p.1) := by
        conv_lhs =>
          rw [← prod_primeFactors_pow_factorization hd0, ← Finset.prod_pow,
            ← Finset.prod_attach d.primeFactors]
        refine Finset.prod_congr rfl (fun p _ => by rw [← pow_mul, mul_comm])
      rw [hd_prod, ← Finset.prod_pow]
      refine Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
      rw [← pow_mul]
      have hp := hr' p
      exact Nat.pow_dvd_pow p.1 (by omega)
    · intro r₁ _ r₂ _ hEq
      funext p
      have h1 := factorization_prod_primeFactors_sub r₁ p
      have h2 := factorization_prod_primeFactors_sub r₂ p
      have hEq' : (∏ q : ↥d.primeFactors, q.1 ^ (r₁ q)) = ∏ q : ↥d.primeFactors, q.1 ^ (r₂ q) := hEq
      rw [← h1, ← h2, hEq']
    · intro u hu
      obtain ⟨hu_pos, hdvd⟩ := (mem_symShellDivisors_iff hd0).mp hu
      have hu0 : u ≠ 0 := Nat.pos_iff_ne_zero.mp hu_pos
      have hle : (u ^ 2).factorization ≤ (d ^ k).factorization :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hu0) (pow_ne_zero k hd0)).mpr hdvd
      let r : ↥d.primeFactors → ℕ := fun p => u.factorization p.1
      have hr_mem : r ∈ box := by
        rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_range]
        have h2 : 2 * u.factorization p.1 ≤ k * d.factorization p.1 := by
          simpa [Nat.factorization_pow] using hle p.1
        dsimp [r]; omega
      refine ⟨r, Finset.mem_coe.mpr hr_mem, ?_⟩
      change (∏ p ∈ d.primeFactors.attach, p.1 ^ (u.factorization p.1)) = u
      rw [Finset.prod_attach d.primeFactors (fun p => p ^ (u.factorization p))]
      have hsub_pf : u.primeFactors ⊆ d.primeFactors := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hup : 1 ≤ u.factorization p :=
          (hp_prime.dvd_iff_one_le_factorization hu0).mp (Nat.dvd_of_mem_primeFactors hp)
        have h2 : 2 * u.factorization p ≤ k * d.factorization p := by
          simpa [Nat.factorization_pow] using hle p
        have hdp : 1 ≤ d.factorization p := by
          by_contra h0
          have hdf0 : d.factorization p = 0 := by omega
          rw [hdf0, mul_zero] at h2; omega
        exact Nat.mem_primeFactors.mpr ⟨hp_prime,
          (hp_prime.dvd_iff_one_le_factorization hd0).mpr hdp, hd0⟩
      conv_rhs => rw [← prod_primeFactors_pow_factorization hu0]
      refine (Finset.prod_subset hsub_pf (fun p _ hpnot => ?_)).symm
      have hnd : ¬ (p ∣ u) ∨ ¬ p.Prime := by
        by_contra h; push Not at h
        exact hpnot (Nat.mem_primeFactors.mpr ⟨h.2, h.1, hu0⟩)
      rcases hnd with hnd | hnp
      · rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime u hnp, pow_zero]
    · intro r _
      let u : ℕ := ∏ p : ↥d.primeFactors, p.1 ^ (r p)
      have hu0 : u ≠ 0 :=
        Nat.pos_iff_ne_zero.mp
          (Finset.prod_pos (fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _))
      have hsub_du : (d * u).primeFactors ⊆ d.primeFactors := by
        rw [Nat.primeFactors_mul hd0 hu0]
        exact Finset.union_subset (Finset.Subset.refl _) (primeFactors_prod_primeFactors_sub_subset r)
      change (∏ p : ↥d.primeFactors, ‖(symShellCoeff k (d.factorization p.1) (r p) : ℂ)‖) =
        ‖globalBasicShellCoeff k d u‖
      rw [globalBasicShellCoeff_eq_prod_on k d u hd0 hu0 d.primeFactors hsub_du,
        norm_prod, ← Finset.prod_attach d.primeFactors]
      refine Finset.prod_congr rfl (fun p _ => by rw [factorization_prod_primeFactors_sub r p])
  have hprod_sum :
      (∑ r ∈ box,
        ∏ p : ↥d.primeFactors, ‖(symShellCoeff k (d.factorization p.1) (r p) : ℂ)‖) =
      ∏ p ∈ d.primeFactors,
        ∑ r ∈ Finset.range (k * d.factorization p / 2 + 1),
          ‖(symShellCoeff k (d.factorization p) r : ℂ)‖ := by
    symm
    rw [← Finset.prod_attach d.primeFactors]
    exact Finset.prod_univ_sum
      (fun p : ↥d.primeFactors => Finset.range (k * d.factorization p.1 / 2 + 1))
      (fun p r => ‖(symShellCoeff k (d.factorization p.1) r : ℂ)‖)
  have hrhs_prod :
      ((d.divisors.card : ℝ) ^ (k + 2)) =
        ∏ p ∈ d.primeFactors, (((d.factorization p + 1 : ℕ) : ℝ) ^ (k + 2)) := by
    rw [Nat.card_divisors hd0, Nat.cast_prod, Finset.prod_pow]
  rw [hbij, hprod_sum, hrhs_prod]
  gcongr with p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hm1 : 1 ≤ d.factorization p :=
    (hp_prime.dvd_iff_one_le_factorization hd0).mp (Nat.dvd_of_mem_primeFactors hp)
  have hsum_le :
      (∑ r ∈ Finset.range (k * d.factorization p / 2 + 1),
        ‖(symShellCoeff k (d.factorization p) r : ℂ)‖) ≤
      ((2 * (d.factorization p + 1) ^ (k + 1) : ℕ) : ℝ) := by
    have hint := sum_norm_symShellCoeff_le k (d.factorization p)
    have hcast :
        (∑ r ∈ Finset.range (k * d.factorization p / 2 + 1),
          ‖(symShellCoeff k (d.factorization p) r : ℂ)‖) =
        (((∑ r ∈ Finset.range (k * d.factorization p / 2 + 1),
          |symShellCoeff k (d.factorization p) r|) : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Complex.norm_intCast, Int.cast_abs]
    rw [hcast]
    exact_mod_cast hint
  refine le_trans hsum_le ?_
  have h2m : 2 * (d.factorization p + 1) ^ (k + 1) ≤ (d.factorization p + 1) ^ (k + 2) := by
    conv_rhs => rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_right ((d.factorization p + 1) ^ (k + 1)) (by omega)
  exact_mod_cast h2m

private lemma dvd_of_sq_dvd_sq {u t : ℕ} (hu : u ≠ 0) (h : u ^ 2 ∣ t ^ 2) : u ∣ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact dvd_zero u
  · rw [← Nat.factorization_le_iff_dvd hu ht]
    have h2 : (u ^ 2).factorization ≤ (t ^ 2).factorization :=
      (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hu) (pow_ne_zero 2 ht)).mpr h
    intro p
    have hp := h2 p
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hp
    omega

/-- For `1 ≤ d` and `u ∈ symShellDivisors k d`, `d ^ k / u ^ 2` is a square iff `d ^ k` is a square. -/
lemma isSquare_div_sq_iff {k d u : ℕ} (hd : 1 ≤ d) (hu : u ∈ symShellDivisors k d) :
    IsSquare (d ^ k / u ^ 2) ↔ IsSquare (d ^ k) := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨hu_pos, hdvd⟩ := (mem_symShellDivisors_iff hd0).mp hu
  have hu0 : u ≠ 0 := Nat.pos_iff_ne_zero.mp hu_pos
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s * u, ?_⟩
    have hmul : (d ^ k / u ^ 2) * u ^ 2 = d ^ k := Nat.div_mul_cancel hdvd
    rw [← hmul, hs]
    ring
  · rintro ⟨t, ht⟩
    have htsq : u ^ 2 ∣ t ^ 2 := by
      rw [sq t, ← ht]
      exact hdvd
    obtain ⟨s, rfl⟩ := dvd_of_sq_dvd_sq hu0 htsq
    refine ⟨s, ?_⟩
    have hmul : (d ^ k / u ^ 2) * u ^ 2 = (s * s) * u ^ 2 := by
      rw [Nat.div_mul_cancel hdvd, ht]
      ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hu_pos 2) hmul

lemma even_isSquare_pow {k d : ℕ} (hk : Even k) : IsSquare (d ^ k) := by
  rcases hk with ⟨h, rfl⟩
  exact ⟨d ^ h, by rw [← pow_add]⟩

lemma odd_isSquare_pow_iff {k d : ℕ} (hk : Odd k) (hd : 1 ≤ d) :
    IsSquare (d ^ k) ↔ IsSquare d := by
  have hd0 : d ≠ 0 := by omega
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ht
      exact pow_ne_zero k hd0 ht
    rcases hk with ⟨h, rfl⟩
    have hfac : ∀ p : ℕ, (2 * h + 1) * d.factorization p = 2 * t.factorization p := by
      intro p
      have hEq := congrArg (fun n : ℕ => n.factorization p) ht
      rw [← sq t] at hEq
      simpa [Nat.factorization_pow] using hEq
    refine ⟨∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2), ?_⟩
    conv_lhs => rw [← prod_primeFactors_pow_factorization hd0]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_add]
    congr 1
    have hp := hfac p
    have hmod : (d.factorization p) % 2 = 0 := by
      have h1 : ((2 * h + 1) * d.factorization p) % 2 = d.factorization p % 2 := by
        rw [add_mul, one_mul, mul_assoc, Nat.mul_add_mod_self_left]
      rw [← h1, hp, Nat.mul_mod_right]
    omega
  · rintro ⟨b, rfl⟩
    exact ⟨b ^ k, by rw [mul_pow]⟩

/-- Any `LSeries f` supported on squares with subpolynomial coefficient growth `O_ε(d ^ ε)` is
summable on `{s | 1 / 2 < s.re}`. -/
private lemma lseriesSummable_of_square_support (f : ℕ → ℂ)
    (hsq : ∀ d : ℕ, 1 ≤ d → ¬ IsSquare d → f d = 0)
    (hbnd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ‖f d‖ ≤ C * ((d : ℝ) ^ ε))
    {σ : ℝ} (hσ : (1 : ℝ) / 2 < σ) :
    LSeriesSummable f (σ : ℂ) := by
  let ε : ℝ := (σ - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hCpos, hC⟩ := hbnd ε hε
  let g : ℕ → ℝ := fun b => C * (((b + 1 : ℕ) : ℝ) ^ (2 * ε - 2 * σ))
  have hg : Summable g :=
    Summable.mul_left C
      ((_root_.summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (2 * ε - 2 * σ))).mpr
        (Real.summable_nat_rpow.mpr (by dsimp [ε]; linarith)))
  let S : Set ℕ := {d : ℕ | 1 ≤ d ∧ IsSquare d}
  let φ : S → ℕ := fun d => Nat.sqrt d.1 - 1
  have hφ_sq : ∀ d : S, (φ d + 1) * (φ d + 1) = d.1 := by
    intro d
    rcases d.2.2 with ⟨b, hb⟩
    have hb_pos : 1 ≤ b := by
      by_contra h0
      have : b = 0 := by omega
      have hd1 := d.2.1
      rw [this, mul_zero] at hb
      omega
    have hsqrt : Nat.sqrt d.1 = b := by rw [hb, Nat.sqrt_eq]
    dsimp [φ]
    rw [hsqrt, Nat.sub_add_cancel hb_pos, hb]
  have hφ_inj : Function.Injective φ := by
    intro d₁ d₂ hEq
    apply Subtype.ext
    rw [← hφ_sq d₁, ← hφ_sq d₂, hEq]
  have hsub : Summable (fun d : S => ‖LSeries.term f (σ : ℂ) d.1‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
      (hg.comp_injective hφ_inj)
    have hd0 : d.1 ≠ 0 := by have := d.2.1; omega
    rw [LSeries.term_of_ne_zero hd0, norm_div]
    have hcpow : ‖((d.1 : ℕ) : ℂ) ^ (σ : ℂ)‖ = (d.1 : ℝ) ^ σ :=
      Complex.norm_natCast_cpow_of_pos (by have := d.2.1; omega) (σ : ℂ)
    rw [hcpow]
    have hfd := hC d.1 d.2.1
    have hd_eq : (d.1 : ℝ) = ((φ d + 1 : ℕ) : ℝ) ^ 2 := by
      have := hφ_sq d
      rw [← sq] at this
      exact_mod_cast this.symm
    calc ‖f d.1‖ / ((d.1 : ℝ) ^ σ)
        ≤ (C * ((d.1 : ℝ) ^ ε)) * ((d.1 : ℝ) ^ (-σ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg d.1)]
          exact mul_le_mul_of_nonneg_right hfd (Real.rpow_nonneg (Nat.cast_nonneg d.1) _)
      _ = C * ((d.1 : ℝ) ^ (ε - σ)) := by
          rw [mul_assoc, ← Real.rpow_add (by have := d.2.1; positivity), sub_eq_add_neg]
      _ = g (φ d) := by
          dsimp [g, Function.comp]
          rw [hd_eq, ← Real.rpow_natCast (((φ d + 1 : ℕ) : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          ring_nf
  have hind : Summable (fun d : ℕ => ‖LSeries.term f (σ : ℂ) d‖) := by
    have hsub' : Summable (S.indicator (fun d : ℕ => ‖LSeries.term f (σ : ℂ) d‖)) :=
      summable_subtype_iff_indicator.mp hsub
    refine hsub'.congr (fun d => ?_)
    by_cases hd : d ∈ S
    · simp [Set.indicator_of_mem hd]
    · rw [Set.indicator_of_notMem hd]
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · have hnsq : ¬ IsSquare d := fun h => hd ⟨by omega, h⟩
        rw [LSeries.term_of_ne_zero hd0, hsq d (by omega) hnsq, zero_div, norm_zero]
  exact Summable.of_norm hind

private def unitaryPart (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => d.factorization p = 1), p

private def powerfulPart (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 ≤ d.factorization p), p ^ (d.factorization p)

private lemma unitaryPart_pos (d : ℕ) : 0 < unitaryPart d :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)

private lemma unitaryPart_mul_powerfulPart {d : ℕ} (hd : 1 ≤ d) :
    unitaryPart d * powerfulPart d = d := by
  have hd0 : d ≠ 0 := by omega
  unfold unitaryPart powerfulPart
  have h1 :
      (∏ p ∈ d.primeFactors.filter (fun p => d.factorization p = 1), p) =
      ∏ p ∈ d.primeFactors.filter (fun p => d.factorization p = 1), p ^ (d.factorization p) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  rw [h1]
  have hdisj : Disjoint
      (d.primeFactors.filter (fun p => d.factorization p = 1))
      (d.primeFactors.filter (fun p => 2 ≤ d.factorization p)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1' h2'
    omega
  rw [← Finset.prod_union hdisj]
  have hunion :
      d.primeFactors.filter (fun p => d.factorization p = 1) ∪
        d.primeFactors.filter (fun p => 2 ≤ d.factorization p) =
      d.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hp => ?_⟩
    have hm1 : 1 ≤ d.factorization p :=
      ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hd0).mp
        (Nat.dvd_of_mem_primeFactors hp)
    by_cases heq : d.factorization p = 1
    · exact Or.inl ⟨hp, heq⟩
    · exact Or.inr ⟨hp, by omega⟩
  rw [hunion]
  exact prod_primeFactors_pow_factorization hd0

private lemma isPowerfulNat_powerfulPart (d : ℕ) : IsPowerfulNat (powerfulPart d) := by
  let S := d.primeFactors.filter (fun p => 2 ≤ d.factorization p)
  have hnz : ∀ p ∈ S, p ^ (d.factorization p) ≠ 0 :=
    fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hp0 : powerfulPart d ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Finset.prod_pos (fun p hp => Nat.pos_of_ne_zero (hnz p hp)))
  refine ⟨hp0, fun q hq => ?_⟩
  have hfac_eq : (powerfulPart d).factorization q =
      ∑ p ∈ S, if p = q then d.factorization p else 0 := by
    unfold powerfulPart
    rw [Nat.factorization_prod hnz]
    simp only [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pow]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hpq), hpq]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq1 : 1 ≤ (powerfulPart d).factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hp0).mp (Nat.dvd_of_mem_primeFactors hq)
  by_cases hqS : q ∈ S
  · rw [hfac_eq, Finset.sum_ite_eq' S q (fun p => d.factorization p), ite_eq_left hqS]
    exact (Finset.mem_filter.mp hqS).2
  · rw [hfac_eq, Finset.sum_ite_eq' S q (fun p => d.factorization p), ite_eq_right hqS] at hq1
    omega

/-- Summability and analyticity of `identitySeries k κ` on `{s | 1 / 2 < s.re}` for all `k ≥ 1`. -/
theorem analyticOnNhd_identitySeries (k κ : ℕ) (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (identitySeries k κ) {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
      ∀ s_B : ℂ, (1 : ℝ) / 2 < s_B.re →
        Summable (fun m : ℕ =>
          identityDirichletCoeff k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) := by
  have hsum_real : ∀ σ : ℝ, (1 : ℝ) / 2 < σ →
      LSeriesSummable (identityDirichletCoeff k κ) (σ : ℂ) := by
    intro σ hσ
    rcases Nat.even_or_odd k with heven | hodd
    · rcases heven with ⟨h, rfl⟩
      have hh1 : 1 ≤ h := by omega
      let ε : ℝ := (σ - 1 / 2) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨C, hCpos, hC⟩ := exists_divisors_card_pow_le_rpow (2 * h + 2) hε
      let K : ℝ := (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * C
      have hKpos : 0 < K := mul_pos (by positivity) hCpos
      have hcoeff_le : ∀ d : ℕ, 1 ≤ d →
          ‖identityDirichletCoeff (h + h) κ d‖ ≤
            K * ((unitaryPart d : ℝ) ^ (ε - 1)) * ((powerfulPart d : ℝ) ^ ε) := by
        intro d hd
        have hd0 : d ≠ 0 := by omega
        rw [show h + h = 2 * h by omega]
        unfold identityDirichletCoeff
        refine le_trans (norm_sum_le _ _) ?_
        have hterm : ∀ u ∈ symShellDivisors (2 * h) d,
            ‖globalBasicShellCoeff (2 * h) d u * identityOrbitalTerm κ (d ^ (2 * h) / u ^ 2)‖ ≤
              (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) *
                ‖globalBasicShellCoeff (2 * h) d u‖ *
                ((unitaryPart d : ℝ)⁻¹) := by
          intro u hu
          by_cases hcz : globalBasicShellCoeff (2 * h) d u = 0
          · simp [hcz]
          · obtain ⟨hu_pos, hdvd⟩ := (mem_symShellDivisors_iff hd0).mp hu
            have hu0 : u ≠ 0 := Nat.pos_iff_ne_zero.mp hu_pos
            have hcop_unit : Nat.Coprime (unitaryPart d) u := by
              unfold unitaryPart
              refine Nat.coprime_prod_left_iff.mpr (fun p hp => ?_)
              obtain ⟨hp_pf, hfp1⟩ := Finset.mem_filter.mp hp
              have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
              refine hp_prime.coprime_iff_not_dvd.mpr (fun hp_dvd_u => ?_)
              have hup1 : 1 ≤ u.factorization p :=
                (hp_prime.dvd_iff_one_le_factorization hu0).mp hp_dvd_u
              have hprod := globalBasicShellCoeff_eq_prod_on (2 * h) d u hd0 hu0
                (d * u).primeFactors (Finset.Subset.refl _)
              have hp_mem_du : p ∈ (d * u).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_mul_of_dvd_left
                  (Nat.dvd_of_mem_primeFactors hp_pf) u, mul_ne_zero hd0 hu0⟩
              have hzero_factor :
                  (symShellCoeff (2 * h) (d.factorization p) (u.factorization p) : ℂ) = 0 := by
                rw [hfp1, symShellCoeff_one_degree]
                have hne0 : u.factorization p ≠ 0 := by omega
                simp [hne0]
              exact hcz (hprod.trans (Finset.prod_eq_zero hp_mem_du hzero_factor))
            have hu_dvd_dh : u ∣ d ^ h := by
              refine dvd_of_sq_dvd_sq hu0 ?_
              rw [← pow_mul, mul_comm h 2]
              exact hdvd
            have hu_dvd_pow : u ∣ (powerfulPart d) ^ h := by
              rw [← unitaryPart_mul_powerfulPart hd, mul_pow] at hu_dvd_dh
              have hcop_pow : Nat.Coprime u ((unitaryPart d) ^ h) :=
                (hcop_unit.pow_left h).symm
              exact hcop_pow.dvd_of_dvd_mul_left hu_dvd_dh
            have hpow_pos : 0 < (powerfulPart d) ^ h :=
              pow_pos (Nat.pos_of_ne_zero (isPowerfulNat_powerfulPart d).1) h
            have hu_le_pow : u ≤ (powerfulPart d) ^ h :=
              Nat.le_of_dvd hpow_pos hu_dvd_pow
            have hsqrt_eq :
                Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)) * (u : ℝ) =
                  ((d ^ h : ℕ) : ℝ) := by
              have hnat : (d ^ (2 * h) / u ^ 2) * u ^ 2 = (d ^ h) ^ 2 := by
                rw [Nat.div_mul_cancel hdvd, ← pow_mul, mul_comm 2 h]
              have hreal : (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)) * (u : ℝ) ^ 2 =
                  (((d ^ h : ℕ) : ℝ)) ^ 2 := by
                exact_mod_cast hnat
              have hsq_lhs :
                  (Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)) * (u : ℝ)) ^ 2 =
                    (((d ^ h : ℕ) : ℝ)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hreal]
              have hnonneg_lhs :
                  0 ≤ Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)) * (u : ℝ) :=
                mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg u)
              nlinarith [Nat.cast_nonneg (α := ℝ) (d ^ h)]
            have hdh_pos : (0 : ℝ) < ((d ^ h : ℕ) : ℝ) := by
              exact_mod_cast pow_pos (by omega : 0 < d) h
            have hsqrt_pos : 0 < Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)) := by
              by_contra hle0
              have heq0 : Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)) = 0 :=
                le_antisymm (not_lt.mp hle0) (Real.sqrt_nonneg _)
              rw [heq0, zero_mul] at hsqrt_eq
              linarith
            have hinv_sqrt :
                (Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)))⁻¹ ≤
                  ((unitaryPart d : ℝ))⁻¹ := by
              have hratio : (u : ℝ) / ((d ^ h : ℕ) : ℝ) ≤ ((unitaryPart d : ℝ))⁻¹ := by
                have hdh_split : ((d ^ h : ℕ) : ℝ) =
                    (((unitaryPart d) ^ h : ℕ) : ℝ) * (((powerfulPart d) ^ h : ℕ) : ℝ) := by
                  have hnat_split : d ^ h = (unitaryPart d) ^ h * (powerfulPart d) ^ h := by
                    rw [← mul_pow, unitaryPart_mul_powerfulPart hd]
                  exact_mod_cast hnat_split
                have hu_real : (u : ℝ) ≤ (((powerfulPart d) ^ h : ℕ) : ℝ) := by
                  exact_mod_cast hu_le_pow
                have hunit_le : (unitaryPart d : ℝ) ≤ (((unitaryPart d) ^ h : ℕ) : ℝ) := by
                  have hnat_u : unitaryPart d ≤ (unitaryPart d) ^ h :=
                    Nat.le_self_pow (by omega) (unitaryPart d)
                  exact_mod_cast hnat_u
                have hunit_pos : (0 : ℝ) < (unitaryPart d : ℝ) := by
                  exact_mod_cast unitaryPart_pos d
                have hunit_pow_pos : (0 : ℝ) < (((unitaryPart d) ^ h : ℕ) : ℝ) :=
                  lt_of_lt_of_le hunit_pos hunit_le
                have hpow_real_pos : (0 : ℝ) < (((powerfulPart d) ^ h : ℕ) : ℝ) := by
                  exact_mod_cast hpow_pos
                rw [hdh_split, div_le_iff₀ (mul_pos hunit_pow_pos hpow_real_pos)]
                calc (u : ℝ) ≤ 1 * (((powerfulPart d) ^ h : ℕ) : ℝ) := by linarith
                  _ = (unitaryPart d : ℝ)⁻¹ * (unitaryPart d : ℝ) *
                        (((powerfulPart d) ^ h : ℕ) : ℝ) := by
                      rw [inv_mul_cancel₀ (ne_of_gt hunit_pos)]
                  _ ≤ (unitaryPart d : ℝ)⁻¹ * (((unitaryPart d) ^ h : ℕ) : ℝ) *
                        (((powerfulPart d) ^ h : ℕ) : ℝ) := by gcongr
                  _ = (unitaryPart d : ℝ)⁻¹ *
                        ((((unitaryPart d) ^ h : ℕ) : ℝ) *
                          (((powerfulPart d) ^ h : ℕ) : ℝ)) := by ring
              have heq_inv :
                  (Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)))⁻¹ =
                    (u : ℝ) / ((d ^ h : ℕ) : ℝ) := by
                rw [inv_eq_iff_eq_inv]
                field_simp [ne_of_gt hsqrt_pos, ne_of_gt hdh_pos]
                linarith [hsqrt_eq]
              rw [heq_inv]
              exact hratio
            have hid_norm :
                ‖identityOrbitalTerm κ (d ^ (2 * h) / u ^ 2)‖ ≤
                  (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * ((unitaryPart d : ℝ))⁻¹ := by
              unfold identityOrbitalTerm
              have hsq : IsSquare (d ^ (2 * h) / u ^ 2) :=
                (isSquare_div_sq_iff hd hu).mpr (even_isSquare_pow ⟨h, by ring⟩)
              rw [ite_eq_left hsq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              calc ((2 * κ - 1 : ℕ) : ℝ) /
                      (12 * Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)))
                  = (((2 * κ - 1 : ℕ) : ℝ) / 12) *
                      (Real.sqrt (((d ^ (2 * h) / u ^ 2 : ℕ) : ℝ)))⁻¹ := by ring
                _ ≤ (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * ((unitaryPart d : ℝ))⁻¹ :=
                    mul_le_mul (by linarith) hinv_sqrt
                      (inv_nonneg.mpr (le_of_lt hsqrt_pos)) (by positivity)
            rw [norm_mul]
            calc ‖globalBasicShellCoeff (2 * h) d u‖ *
                    ‖identityOrbitalTerm κ (d ^ (2 * h) / u ^ 2)‖
                ≤ ‖globalBasicShellCoeff (2 * h) d u‖ *
                    ((((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * ((unitaryPart d : ℝ))⁻¹) :=
                  mul_le_mul_of_nonneg_left hid_norm (norm_nonneg _)
              _ = (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) *
                    ‖globalBasicShellCoeff (2 * h) d u‖ * ((unitaryPart d : ℝ))⁻¹ := by ring
        calc (∑ u ∈ symShellDivisors (2 * h) d,
                ‖globalBasicShellCoeff (2 * h) d u *
                  identityOrbitalTerm κ (d ^ (2 * h) / u ^ 2)‖)
            ≤ ∑ u ∈ symShellDivisors (2 * h) d,
                ((((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) *
                  ‖globalBasicShellCoeff (2 * h) d u‖ * ((unitaryPart d : ℝ))⁻¹) :=
              Finset.sum_le_sum hterm
          _ = (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) *
                (∑ u ∈ symShellDivisors (2 * h) d, ‖globalBasicShellCoeff (2 * h) d u‖) *
                ((unitaryPart d : ℝ))⁻¹ := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) *
                (C * ((d : ℝ) ^ ε)) * ((unitaryPart d : ℝ))⁻¹ := by
              have hshell := le_trans (sum_norm_globalBasicShellCoeff_le (2 * h) d hd) (hC d hd)
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hshell (by positivity))
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = K * ((unitaryPart d : ℝ) ^ (ε - 1)) * ((powerfulPart d : ℝ) ^ ε) := by
              have hd_split : (d : ℝ) = (unitaryPart d : ℝ) * (powerfulPart d : ℝ) := by
                exact_mod_cast (unitaryPart_mul_powerfulPart hd).symm
              have hu_pos' : (0 : ℝ) < (unitaryPart d : ℝ) := by
                exact_mod_cast unitaryPart_pos d
              rw [hd_split,
                Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
                ← Real.rpow_neg_one (unitaryPart d : ℝ)]
              dsimp [K]
              have hrpow_u :
                  ((unitaryPart d : ℝ) ^ ε) * ((unitaryPart d : ℝ) ^ (-1 : ℝ)) =
                    (unitaryPart d : ℝ) ^ (ε - 1) := by
                rw [← Real.rpow_add hu_pos', sub_eq_add_neg]
              calc (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) *
                      (C * (((unitaryPart d : ℝ) ^ ε) * ((powerfulPart d : ℝ) ^ ε))) *
                      ((unitaryPart d : ℝ) ^ (-1 : ℝ))
                  = (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * C *
                      (((unitaryPart d : ℝ) ^ ε) * ((unitaryPart d : ℝ) ^ (-1 : ℝ))) *
                      ((powerfulPart d : ℝ) ^ ε) := by ring
                _ = (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * C *
                      ((unitaryPart d : ℝ) ^ (ε - 1)) * ((powerfulPart d : ℝ) ^ ε) := by
                  rw [hrpow_u]
      let g1 : ℕ → ℝ := fun a => K * (((a + 1 : ℕ) : ℝ) ^ (ε - 1 - σ))
      let g2 : ℕ → ℝ := fun b =>
        if IsPowerfulNat b then (b : ℝ) ^ (ε - σ) else 0
      have hg1 : Summable g1 :=
        Summable.mul_left K
          ((_root_.summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (ε - 1 - σ))).mpr
            (Real.summable_nat_rpow.mpr (by dsimp [ε]; linarith)))
      have hg2 : Summable g2 := by
        have hpow_exp : (1 : ℝ) / 2 < σ - ε := by dsimp [ε]; linarith
        simpa [g2, neg_sub] using summable_powerful_rpow hpow_exp
      have hg_prod : Summable (fun q : ℕ × ℕ => g1 q.1 * g2 q.2) :=
        hg1.mul_of_nonneg hg2
          (fun _ => mul_nonneg (le_of_lt hKpos) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (fun b => by
            dsimp [g2]
            split_ifs
            · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
            · exact le_refl 0)
      let ψ : ℕ → ℕ × ℕ := fun m => (unitaryPart (m + 1) - 1, powerfulPart (m + 1))
      have hψ_inj : Function.Injective ψ := by
        intro m₁ m₂ hEq
        have hu1 : unitaryPart (m₁ + 1) - 1 + 1 = unitaryPart (m₁ + 1) :=
          Nat.sub_add_cancel (unitaryPart_pos (m₁ + 1))
        have hu2 : unitaryPart (m₂ + 1) - 1 + 1 = unitaryPart (m₂ + 1) :=
          Nat.sub_add_cancel (unitaryPart_pos (m₂ + 1))
        have heq_u : unitaryPart (m₁ + 1) = unitaryPart (m₂ + 1) := by
          have := congrArg Prod.fst hEq; dsimp [ψ] at this; omega
        have heq_p : powerfulPart (m₁ + 1) = powerfulPart (m₂ + 1) :=
          congrArg Prod.snd hEq
        have hmul1 : unitaryPart (m₁ + 1) * powerfulPart (m₁ + 1) = m₁ + 1 :=
          unitaryPart_mul_powerfulPart (Nat.succ_le_succ (Nat.zero_le m₁))
        have hmul2 : unitaryPart (m₂ + 1) * powerfulPart (m₂ + 1) = m₂ + 1 :=
          unitaryPart_mul_powerfulPart (Nat.succ_le_succ (Nat.zero_le m₂))
        have hsucc : m₁ + 1 = m₂ + 1 := by
          rw [← hmul1, ← hmul2, heq_u, heq_p]
        exact Nat.succ.inj hsucc
      rw [lseriesSummable_iff_summable_succ]
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (hg_prod.comp_injective hψ_inj)
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [norm_mul]
      have hcpow : ‖(((m + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ = ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [← Complex.ofReal_neg]
        exact Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m) ((-σ : ℝ) : ℂ)
      rw [hcpow]
      have hsplit : ((m + 1 : ℕ) : ℝ) =
          (unitaryPart (m + 1) : ℝ) * (powerfulPart (m + 1) : ℝ) := by
        exact_mod_cast (unitaryPart_mul_powerfulPart hm1).symm
      have hu_pos' : (0 : ℝ) < (unitaryPart (m + 1) : ℝ) := by
        exact_mod_cast unitaryPart_pos (m + 1)
      have hp_pos' : (0 : ℝ) < (powerfulPart (m + 1) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (isPowerfulNat_powerfulPart (m + 1)).1
      calc ‖identityDirichletCoeff (h + h) κ (m + 1)‖ * (((m + 1 : ℕ) : ℝ) ^ (-σ))
          ≤ (K * ((unitaryPart (m + 1) : ℝ) ^ (ε - 1)) *
              ((powerfulPart (m + 1) : ℝ) ^ ε)) * (((m + 1 : ℕ) : ℝ) ^ (-σ)) :=
            mul_le_mul_of_nonneg_right (hcoeff_le (m + 1) hm1)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (K * ((unitaryPart (m + 1) : ℝ) ^ (ε - 1 - σ))) *
              ((powerfulPart (m + 1) : ℝ) ^ (ε - σ)) := by
            rw [hsplit, Real.mul_rpow (le_of_lt hu_pos') (le_of_lt hp_pos')]
            have h1 : ((unitaryPart (m + 1) : ℝ) ^ (ε - 1)) *
                ((unitaryPart (m + 1) : ℝ) ^ (-σ)) =
                (unitaryPart (m + 1) : ℝ) ^ (ε - 1 - σ) := by
              rw [← Real.rpow_add hu_pos', sub_eq_add_neg (ε - 1) σ]
            have h2 : ((powerfulPart (m + 1) : ℝ) ^ ε) *
                ((powerfulPart (m + 1) : ℝ) ^ (-σ)) =
                (powerfulPart (m + 1) : ℝ) ^ (ε - σ) := by
              rw [← Real.rpow_add hp_pos', sub_eq_add_neg]
            calc K * ((unitaryPart (m + 1) : ℝ) ^ (ε - 1)) *
                    ((powerfulPart (m + 1) : ℝ) ^ ε) *
                    (((unitaryPart (m + 1) : ℝ) ^ (-σ)) *
                      ((powerfulPart (m + 1) : ℝ) ^ (-σ)))
                = K * (((unitaryPart (m + 1) : ℝ) ^ (ε - 1)) *
                    ((unitaryPart (m + 1) : ℝ) ^ (-σ))) *
                    (((powerfulPart (m + 1) : ℝ) ^ ε) *
                      ((powerfulPart (m + 1) : ℝ) ^ (-σ))) := by ring
              _ = (K * ((unitaryPart (m + 1) : ℝ) ^ (ε - 1 - σ))) *
                    ((powerfulPart (m + 1) : ℝ) ^ (ε - σ)) := by rw [h1, h2]
        _ = g1 (ψ m).1 * g2 (ψ m).2 := by
            dsimp [g1, g2, ψ]
            rw [Nat.sub_add_cancel (unitaryPart_pos (m + 1)),
              ite_eq_left (isPowerfulNat_powerfulPart (m + 1))]
    · refine lseriesSummable_of_square_support (identityDirichletCoeff k κ) ?_ ?_ hσ
      · intro d hd hnsq
        unfold identityDirichletCoeff
        refine Finset.sum_eq_zero (fun u hu => ?_)
        have hnsq' : ¬ IsSquare (d ^ k / u ^ 2) := fun h =>
          hnsq ((odd_isSquare_pow_iff hodd hd).mp ((isSquare_div_sq_iff hd hu).mp h))
        unfold identityOrbitalTerm
        rw [ite_eq_right hnsq', mul_zero]
      · intro ε hε
        obtain ⟨C, hCpos, hC⟩ := exists_divisors_card_pow_le_rpow (k + 2) hε
        refine ⟨(((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * C, mul_pos (by positivity) hCpos, fun d hd => ?_⟩
        unfold identityDirichletCoeff
        refine le_trans (norm_sum_le _ _) ?_
        have hterm : ∀ u ∈ symShellDivisors k d,
            ‖globalBasicShellCoeff k d u * identityOrbitalTerm κ (d ^ k / u ^ 2)‖ ≤
              (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * ‖globalBasicShellCoeff k d u‖ := by
          intro u hu
          rw [norm_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          unfold identityOrbitalTerm
          split_ifs with hsq
          · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hd0 : d ≠ 0 := by omega
            obtain ⟨_, hdvd⟩ := (mem_symShellDivisors_iff hd0).mp hu
            have hq_pos : 1 ≤ d ^ k / u ^ 2 := by
              have hdk_pos : 0 < d ^ k := pow_pos (by omega) k
              refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun heq0 => ?_))
              have hmul := Nat.div_mul_cancel hdvd
              rw [heq0, zero_mul] at hmul
              exact ne_of_gt hdk_pos hmul.symm
            have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (((d ^ k / u ^ 2 : ℕ) : ℝ)) := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt (by exact_mod_cast hq_pos)
            have hdiv : ((2 * κ - 1 : ℕ) : ℝ) / (12 * Real.sqrt (((d ^ k / u ^ 2 : ℕ) : ℝ))) ≤
                ((2 * κ - 1 : ℕ) : ℝ) / 12 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith)
            linarith
          · rw [norm_zero]; positivity
        calc (∑ u ∈ symShellDivisors k d,
                ‖globalBasicShellCoeff k d u * identityOrbitalTerm κ (d ^ k / u ^ 2)‖)
            ≤ ∑ u ∈ symShellDivisors k d,
                ((((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * ‖globalBasicShellCoeff k d u‖) :=
              Finset.sum_le_sum hterm
          _ = (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) *
                ∑ u ∈ symShellDivisors k d, ‖globalBasicShellCoeff k d u‖ := by
              rw [← Finset.mul_sum]
          _ ≤ (((2 * κ - 1 : ℕ) : ℝ) / 12 + 1) * C * ((d : ℝ) ^ ε) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_trans (sum_norm_globalBasicShellCoeff_le k d hd) (hC d hd))
                (by positivity)
  have heq : identitySeries k κ = LSeries (identityDirichletCoeff k κ) := by
    funext s; exact identitySeries_eq_lseries k κ s
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact analyticOnNhd_lseries_of_forall_gt _ _ hsum_real
  · intro s_B hs
    exact (lseriesSummable_iff_summable_succ _ _).mp
      (lseriesSummable_of_forall_gt _ _ hsum_real hs)

private lemma qBinomCoeff_middle_mono (h m : ℕ) (hm : 1 ≤ m) :
    qBinomCoeff (2 * h) (m - 1) (h * (m - 1)) ≤ qBinomCoeff (2 * h) m (h * m) := by
  unfold qBinomCoeff
  let j₀ : Fin (2 * h + 1) := ⟨h, by omega⟩
  let φ : (Fin (2 * h + 1) → ℕ) → (Fin (2 * h + 1) → ℕ) :=
    fun w j => w j + if j = j₀ then 1 else 0
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter, mem_symPowerWeightSet_iff] at hw
    rw [Finset.mem_coe, Finset.mem_filter, mem_symPowerWeightSet_iff]
    refine ⟨?_, ?_⟩
    · dsimp [φ]
      rw [Finset.sum_add_distrib, hw.1, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ j₀)]
      omega
    · unfold symPowerExp1 at hw ⊢
      dsimp [φ]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hw.2]
      have hsingle : (∑ x : Fin (2 * h + 1), x.val * (if x = j₀ then 1 else 0)) = h := by
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left rfl, mul_one]
        · intro b _ hbj; rw [ite_eq_right hbj, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
      rw [hsingle, ← mul_add_one, Nat.sub_add_cancel hm]
  · intro w₁ _ w₂ _ hEq
    funext j
    have := congrFun hEq j
    dsimp [φ] at this
    omega

private def unipPowerfulNatFactor (h d : ℕ) : ℕ :=
  if d = 0 then 0
  else ∏ p ∈ d.primeFactors,
    (qBinomCoeff (2 * h) (d.factorization p) (h * d.factorization p) -
      qBinomCoeff (2 * h) (d.factorization p - 1) (h * (d.factorization p - 1)))

private def unipPowerfulFactor (h d : ℕ) : ℂ :=
  (unipPowerfulNatFactor h d : ℂ)

private lemma unipPowerfulNatFactor_eq_zero_of_not_powerful (h : ℕ) {d : ℕ}
    (hnp : ¬ IsPowerfulNat d) :
    unipPowerfulNatFactor h d = 0 := by
  unfold unipPowerfulNatFactor
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [ite_eq_right hd0]
    have hex : ∃ p ∈ d.primeFactors, d.factorization p = 1 := by
      by_contra hall
      push Not at hall
      refine hnp ⟨hd0, fun p hp => ?_⟩
      have hm1 : 1 ≤ d.factorization p :=
        ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hd0).mp
          (Nat.dvd_of_mem_primeFactors hp)
      have hne1 := hall p hp
      omega
    obtain ⟨p, hp, hfp1⟩ := hex
    refine Finset.prod_eq_zero hp ?_
    rw [hfp1, Nat.sub_self, mul_one, mul_zero,
      qBinomCoeff_one_degree (2 * h) h (by omega),
      qBinomCoeff_zero_degree (2 * h) 0, ite_eq_left rfl, Nat.sub_self]

private lemma convolution_one_unipPowerfulFactor (h d : ℕ) (hd : 1 ≤ d) :
    ((1 : ℕ → ℂ) ⍟ unipPowerfulFactor h) d =
      ∑ u ∈ symShellDivisors (2 * h) d, globalBasicShellCoeff (2 * h) d u := by
  have hd0 : d ≠ 0 := by omega
  have hshell :
      (∑ u ∈ symShellDivisors (2 * h) d, globalBasicShellCoeff (2 * h) d u) =
      ∏ p ∈ d.primeFactors,
        (qBinomCoeff (2 * h) (d.factorization p) (h * d.factorization p) : ℂ) := by
    have h1 := sum_symShellDivisors_prod (2 * h) d hd0 (fun _ _ _ => 1)
    simp only [Finset.prod_const_one, mul_one] at h1
    rw [h1]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    have hrng : 2 * h * d.factorization p / 2 = h * d.factorization p := by
      rw [mul_assoc, Nat.mul_div_right _ (by norm_num)]
    rw [hrng]
    have hsum := sum_symShellCoeff_range (2 * h) (d.factorization p)
      (h * d.factorization p) (by ring_nf; exact le_rfl)
    exact_mod_cast hsum
  rw [hshell, LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul]
  have hanti :
      (∑ q ∈ d.divisorsAntidiagonal, unipPowerfulFactor h q.2) =
      ∑ b ∈ d.divisors, unipPowerfulFactor h b := by
    refine Finset.sum_nbij Prod.snd ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      exact Nat.mem_divisors.mpr
        ⟨⟨q.1, (Nat.mem_divisorsAntidiagonal.mp hq).1.symm.trans (mul_comm _ _)⟩, hd0⟩
    · intro q₁ hq₁ q₂ hq₂ hEq
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hq₁).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hq₂).1
      have hb0 : q₂.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hq₂).2
      rw [hEq] at h1
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb0) (h1.trans h2.symm)) hEq
    · intro b hb
      obtain ⟨⟨a, hab⟩, _⟩ := Nat.mem_divisors.mp hb
      refine ⟨(a, b), Nat.mem_divisorsAntidiagonal.mpr ⟨by linarith [mul_comm b a], hd0⟩, rfl⟩
  rw [hanti]
  let box : Finset (↥d.primeFactors → ℕ) :=
    Fintype.piFinset (fun p : ↥d.primeFactors => Finset.range (d.factorization p.1 + 1))
  let localTerm : ℕ → ℂ := fun e =>
    if e = 0 then 1
    else
      ((qBinomCoeff (2 * h) e (h * e) -
        qBinomCoeff (2 * h) (e - 1) (h * (e - 1)) : ℕ) : ℂ)
  have hdiv_bij :
      (∑ b ∈ d.divisors, unipPowerfulFactor h b) =
      ∑ e ∈ box, ∏ p : ↥d.primeFactors, localTerm (e p) := by
    symm
    refine Finset.sum_nbij (fun e => ∏ p : ↥d.primeFactors, p.1 ^ (e p)) ?_ ?_ ?_ ?_
    · intro e he
      have he' : ∀ p : ↥d.primeFactors, e p < d.factorization p.1 + 1 := by
        simpa [box, Fintype.mem_piFinset] using he
      refine Nat.mem_divisors.mpr ⟨?_, hd0⟩
      conv_rhs =>
        rw [← prod_primeFactors_pow_factorization hd0, ← Finset.prod_attach d.primeFactors]
      refine Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
      exact Nat.pow_dvd_pow p.1 (Nat.le_of_lt_succ (he' p))
    · intro e₁ _ e₂ _ hEq
      funext p
      have h1 := factorization_prod_primeFactors_sub e₁ p
      have h2 := factorization_prod_primeFactors_sub e₂ p
      have hEq' : (∏ q : ↥d.primeFactors, q.1 ^ (e₁ q)) = ∏ q : ↥d.primeFactors, q.1 ^ (e₂ q) := hEq
      rw [← h1, ← h2, hEq']
    · intro b hb
      obtain ⟨hbd, _⟩ := Nat.mem_divisors.mp hb
      have hb0 : b ≠ 0 := fun h0 => hd0 (zero_dvd_iff.mp (h0 ▸ hbd))
      have hle : b.factorization ≤ d.factorization :=
        (Nat.factorization_le_iff_dvd hb0 hd0).mpr hbd
      let e : ↥d.primeFactors → ℕ := fun p => b.factorization p.1
      have he_mem : e ∈ box := by
        rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (hle p.1)
      refine ⟨e, Finset.mem_coe.mpr he_mem, ?_⟩
      change (∏ p ∈ d.primeFactors.attach, p.1 ^ (b.factorization p.1)) = b
      rw [Finset.prod_attach d.primeFactors (fun p => p ^ (b.factorization p))]
      have hsub_pf : b.primeFactors ⊆ d.primeFactors := Nat.primeFactors_mono hbd hd0
      conv_rhs => rw [← prod_primeFactors_pow_factorization hb0]
      refine (Finset.prod_subset hsub_pf (fun p _ hpnot => ?_)).symm
      have hnd : ¬ (p ∣ b) ∨ ¬ p.Prime := by
        by_contra h; push Not at h
        exact hpnot (Nat.mem_primeFactors.mpr ⟨h.2, h.1, hb0⟩)
      rcases hnd with hnd | hnp
      · rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime b hnp, pow_zero]
    · intro e _
      let b : ℕ := ∏ p : ↥d.primeFactors, p.1 ^ (e p)
      have hb0 : b ≠ 0 :=
        Nat.pos_iff_ne_zero.mp
          (Finset.prod_pos (fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _))
      have hsub_pf : b.primeFactors ⊆ d.primeFactors := primeFactors_prod_primeFactors_sub_subset e
      change (∏ p : ↥d.primeFactors, localTerm (e p)) = unipPowerfulFactor h b
      unfold unipPowerfulFactor unipPowerfulNatFactor
      rw [ite_eq_right hb0, Nat.cast_prod]
      have h1 :
          (∏ p ∈ b.primeFactors,
            ((qBinomCoeff (2 * h) (b.factorization p) (h * b.factorization p) -
              qBinomCoeff (2 * h) (b.factorization p - 1) (h * (b.factorization p - 1)) : ℕ) : ℂ)) =
          ∏ p ∈ b.primeFactors, localTerm (b.factorization p) := by
        refine Finset.prod_congr rfl (fun p hpb => ?_)
        have hfb_pos : b.factorization p ≠ 0 := by
          have hge1 := ((Nat.prime_of_mem_primeFactors hpb).dvd_iff_one_le_factorization hb0).mp
            (Nat.dvd_of_mem_primeFactors hpb)
          omega
        dsimp [localTerm]
        rw [ite_eq_right hfb_pos]
      have h2 :
          (∏ p ∈ b.primeFactors, localTerm (b.factorization p)) =
          ∏ p ∈ d.primeFactors, localTerm (b.factorization p) := by
        refine Finset.prod_subset hsub_pf (fun p hp hpnot => ?_)
        have hnd : ¬ (p ∣ b) := fun hdvd =>
          hpnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hb0⟩)
        have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
        dsimp [localTerm]
        rw [hfb0, ite_eq_left rfl]
      rw [h1, h2, ← Finset.prod_attach d.primeFactors]
      refine Finset.prod_congr rfl (fun p _ => by rw [factorization_prod_primeFactors_sub e p])
  have hprod_sum :
      (∑ e ∈ box, ∏ p : ↥d.primeFactors, localTerm (e p)) =
      ∏ p ∈ d.primeFactors, ∑ r ∈ Finset.range (d.factorization p + 1), localTerm r := by
    symm
    rw [← Finset.prod_attach d.primeFactors]
    exact Finset.prod_univ_sum
      (fun p : ↥d.primeFactors => Finset.range (d.factorization p.1 + 1))
      (fun _ r => localTerm r)
  rw [hdiv_bij, hprod_sum]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  have htele : ∀ m : ℕ,
      (∑ r ∈ Finset.range (m + 1), localTerm r) =
        (qBinomCoeff (2 * h) m (h * m) : ℂ) := by
    intro m
    induction m with
    | zero =>
        simp [localTerm, qBinomCoeff_zero_degree]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [localTerm]
        have hmono : qBinomCoeff (2 * h) m (h * m) ≤
            qBinomCoeff (2 * h) (m + 1) (h * (m + 1)) := by
          simpa using qBinomCoeff_middle_mono h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        rw [Nat.cast_sub hmono]
        ring
  exact htele (d.factorization p)

/-- Complete meromorphic/analytic continuation package for `unipotentSeries k` on
`{s | 1 / 2 < s.re}` for all `k ≥ 1`. -/
theorem exists_unipotentContinuation (k : ℕ) (hk : 1 ≤ k) :
    ∃ F_unip : ℂ → ℂ,
      MeromorphicOn F_unip {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
      (Odd k → AnalyticOnNhd ℂ F_unip {s : ℂ | (1 : ℝ) / 2 < s.re}) ∧
      (Even k →
        meromorphicOrderAt F_unip 1 = (-1 : ℤ) ∧
        ∃ R_u : ℝ, R_u < 0 ∧
          Tendsto (fun s_B : ℂ => (s_B - 1) * F_unip s_B)
            (nhdsWithin 1 ({1}ᶜ)) (nhds (R_u : ℂ))) ∧
      ∀ s_B : ℂ, 1 < s_B.re →
        Summable (fun m : ℕ =>
          unipotentDirichletCoeff k (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        F_unip s_B = unipotentSeries k s_B := by
  rcases Nat.even_or_odd k with heven | hodd
  · rcases heven with ⟨h, rfl⟩
    have hodd_false : ¬ Odd (h + h) := Nat.not_odd_iff_even.mpr ⟨h, rfl⟩
    have hsum_pow : ∀ σ : ℝ, (1 : ℝ) / 2 < σ →
        LSeriesSummable (unipPowerfulFactor h) (σ : ℂ) := by
      intro σ hσ
      let ε : ℝ := (σ - 1 / 2) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨C, hCpos, hC⟩ := exists_divisors_card_pow_le_rpow (2 * h + 1) hε
      have hbnd : ∀ d : ℕ, 1 ≤ d →
          ‖unipPowerfulFactor h d‖ ≤
            if IsPowerfulNat d then C * ((d : ℝ) ^ ε) else 0 := by
        intro d hd
        by_cases hp : IsPowerfulNat d
        · rw [ite_eq_left hp]
          unfold unipPowerfulFactor unipPowerfulNatFactor
          have hd0 : d ≠ 0 := by omega
          rw [ite_eq_right hd0, Complex.norm_natCast]
          have hprod_le :
              (∏ p ∈ d.primeFactors,
                (qBinomCoeff (2 * h) (d.factorization p) (h * d.factorization p) -
                  qBinomCoeff (2 * h) (d.factorization p - 1) (h * (d.factorization p - 1)))) ≤
              (d.divisors.card) ^ (2 * h + 1) := by
            rw [Nat.card_divisors hd0, ← Finset.prod_pow]
            gcongr with p _
            refine le_trans (Nat.sub_le _ _) ?_
            refine le_trans ?_ (card_symPowerWeightSet_le (2 * h) (d.factorization p))
            unfold qBinomCoeff
            exact Finset.card_filter_le _ _
          refine le_trans ?_ (hC d hd)
          exact_mod_cast hprod_le
        · rw [ite_eq_right hp]
          unfold unipPowerfulFactor
          rw [unipPowerfulNatFactor_eq_zero_of_not_powerful h hp, Nat.cast_zero, norm_zero]
      have hg : Summable (fun d : ℕ =>
          if IsPowerfulNat d then C * ((d : ℝ) ^ (ε - σ)) else 0) := by
        have hpow : (1 : ℝ) / 2 < σ - ε := by dsimp [ε]; linarith
        have hs0 := Summable.mul_left C (summable_powerful_rpow hpow)
        refine hs0.congr (fun d => ?_)
        split_ifs
        · rw [neg_sub]
        · ring
      unfold LSeriesSummable
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hg
      rcases eq_or_ne d 0 with rfl | hd0
      · have hnp0 : ¬ IsPowerfulNat 0 := fun h0 => h0.1 rfl
        rw [ite_eq_right hnp0, LSeries.term_zero, norm_zero]
      · rw [LSeries.term_of_ne_zero hd0, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd0)]
        have hd1 : 1 ≤ d := by omega
        by_cases hp : IsPowerfulNat d
        · have hb := hbnd d hd1
          rw [ite_eq_left hp] at hb ⊢
          rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg d)]
          calc ‖unipPowerfulFactor h d‖ * ((d : ℝ) ^ (-σ))
              ≤ (C * ((d : ℝ) ^ ε)) * ((d : ℝ) ^ (-σ)) :=
                mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg d) _)
            _ = C * ((d : ℝ) ^ (ε - σ)) := by
                rw [mul_assoc, ← Real.rpow_add (by positivity), sub_eq_add_neg]
        · have hb := hbnd d hd1
          rw [ite_eq_right hp] at hb ⊢
          have h0 : ‖unipPowerfulFactor h d‖ = 0 := le_antisymm hb (norm_nonneg _)
          rw [h0, zero_div]
    let G : ℂ → ℂ := LSeries (unipPowerfulFactor h)
    have hG_ana : AnalyticOnNhd ℂ G {s : ℂ | (1 : ℝ) / 2 < s.re} :=
      analyticOnNhd_lseries_of_forall_gt _ _ hsum_pow
    have hG1_ne : G 1 ≠ 0 := by
      have hsum1 : Summable (LSeries.term (unipPowerfulFactor h) 1) :=
        lseriesSummable_of_forall_gt _ _ hsum_pow (by norm_num : (1 : ℝ) / 2 < (1 : ℂ).re)
      have hre_sum : Summable (fun d : ℕ => (LSeries.term (unipPowerfulFactor h) 1 d).re) :=
        Complex.reCLM.summable hsum1
      have hre_eq : (G 1).re = ∑' d : ℕ, (LSeries.term (unipPowerfulFactor h) 1 d).re :=
        Complex.reCLM.map_tsum hsum1
      have hterm_nonneg : ∀ d : ℕ, 0 ≤ (LSeries.term (unipPowerfulFactor h) 1 d).re := by
        intro d
        rcases eq_or_ne d 0 with rfl | hd0
        · simp
        · rw [LSeries.term_of_ne_zero hd0, Complex.cpow_one]
          unfold unipPowerfulFactor
          have : ((unipPowerfulNatFactor h d : ℂ) / (d : ℂ)) =
              (((unipPowerfulNatFactor h d : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [this, Complex.ofReal_re]
          positivity
      have h1_val : (LSeries.term (unipPowerfulFactor h) 1 1).re = 1 := by
        rw [LSeries.term_of_ne_zero one_ne_zero]
        unfold unipPowerfulFactor unipPowerfulNatFactor
        simp
      have hge1 : 1 ≤ (G 1).re := by
        rw [hre_eq, ← h1_val]
        exact hre_sum.le_tsum 1 (fun d _ => hterm_nonneg d)
      intro hzero
      rw [hzero, Complex.zero_re] at hge1
      linarith
    let num : ℂ → ℂ := fun s_B => -(1 / 2 : ℂ) * zetaMulSubOne s_B * G s_B
    let F_unip : ℂ → ℂ := fun s_B => num s_B / (s_B - 1)
    have hnum_ana : AnalyticOnNhd ℂ num {s : ℂ | (1 : ℝ) / 2 < s.re} := by
      have hzeta_ana : AnalyticOnNhd ℂ zetaMulSubOne {s : ℂ | (1 : ℝ) / 2 < s.re} :=
        (differentiable_zetaMulSubOne.differentiableOn).analyticOnNhd
          (isOpen_lt continuous_const Complex.continuous_re)
      exact (analyticOnNhd_const.mul hzeta_ana).mul hG_ana
    have hden_ana : AnalyticOnNhd ℂ (fun s_B : ℂ => s_B - 1) {s : ℂ | (1 : ℝ) / 2 < s.re} :=
      analyticOnNhd_id.sub analyticOnNhd_const
    have hF_mero : MeromorphicOn F_unip {s : ℂ | (1 : ℝ) / 2 < s.re} :=
      hnum_ana.meromorphicOn.div hden_ana.meromorphicOn
    refine ⟨F_unip, hF_mero, fun ho => False.elim (hodd_false ho), fun _ => ?_, ?_⟩
    · have h1_mem : (1 : ℂ) ∈ {s : ℂ | (1 : ℝ) / 2 < s.re} := by simp; norm_num
      have hnum_at1 : AnalyticAt ℂ num 1 := hnum_ana 1 h1_mem
      have hnum1_ne : num 1 ≠ 0 := by
        dsimp [num]
        rw [zetaMulSubOne_one, mul_one]
        exact mul_ne_zero (by norm_num) hG1_ne
      refine ⟨?_, ?_⟩
      · rw [meromorphicOrderAt_eq_int_iff (hF_mero 1 h1_mem)]
        refine ⟨num, hnum_at1, hnum1_ne, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z _
        simpa [F_unip] using div_eq_inv_mul (num z) (z - 1)
      · have hsum1 : Summable (LSeries.term (unipPowerfulFactor h) 1) :=
          lseriesSummable_of_forall_gt _ _ hsum_pow (by norm_num : (1 : ℝ) / 2 < (1 : ℂ).re)
        have hre_sum : Summable (fun d : ℕ => (LSeries.term (unipPowerfulFactor h) 1 d).re) :=
          Complex.reCLM.summable hsum1
        have hre_eq : (G 1).re = ∑' d : ℕ, (LSeries.term (unipPowerfulFactor h) 1 d).re :=
          Complex.reCLM.map_tsum hsum1
        have him_eq : (G 1).im = ∑' d : ℕ, (LSeries.term (unipPowerfulFactor h) 1 d).im :=
          Complex.imCLM.map_tsum hsum1
        have hterm_nonneg : ∀ d : ℕ, 0 ≤ (LSeries.term (unipPowerfulFactor h) 1 d).re := by
          intro d
          rcases eq_or_ne d 0 with rfl | hd0
          · simp
          · rw [LSeries.term_of_ne_zero hd0, Complex.cpow_one]
            unfold unipPowerfulFactor
            have : ((unipPowerfulNatFactor h d : ℂ) / (d : ℂ)) =
                (((unipPowerfulNatFactor h d : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
              push_cast; rfl
            rw [this, Complex.ofReal_re]
            positivity
        have hterm_im : ∀ d : ℕ, (LSeries.term (unipPowerfulFactor h) 1 d).im = 0 := by
          intro d
          rcases eq_or_ne d 0 with rfl | hd0
          · simp
          · rw [LSeries.term_of_ne_zero hd0, Complex.cpow_one]
            unfold unipPowerfulFactor
            have : ((unipPowerfulNatFactor h d : ℂ) / (d : ℂ)) =
                (((unipPowerfulNatFactor h d : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
              push_cast; rfl
            rw [this, Complex.ofReal_im]
        have h1_val : (LSeries.term (unipPowerfulFactor h) 1 1).re = 1 := by
          rw [LSeries.term_of_ne_zero one_ne_zero]
          unfold unipPowerfulFactor unipPowerfulNatFactor
          simp
        have hG1_re_ge : 1 ≤ (G 1).re := by
          rw [hre_eq, ← h1_val]
          exact hre_sum.le_tsum 1 (fun d _ => hterm_nonneg d)
        have hG1_im : (G 1).im = 0 := by
          rw [him_eq]; simp [hterm_im]
        have hG1_real : G 1 = ((G 1).re : ℂ) := by
          apply Complex.ext <;> simp [hG1_im]
        refine ⟨-(1 / 2 : ℝ) * (G 1).re, by linarith, ?_⟩
        have hnum1_eq : num 1 = ((-(1 / 2 : ℝ) * (G 1).re : ℝ) : ℂ) := by
          dsimp [num]
          rw [zetaMulSubOne_one, mul_one, hG1_real]
          apply Complex.ext <;> simp
        rw [← hnum1_eq]
        refine (hnum_at1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s_B hs_B
        have hsub_ne : s_B - 1 ≠ 0 := sub_ne_zero.mpr hs_B
        dsimp [F_unip]
        exact (mul_div_cancel₀ (num s_B) hsub_ne).symm
    · intro s_B hs
      have hs_ne1 : s_B ≠ 1 := by
        intro hEq; rw [hEq, Complex.one_re] at hs; linarith
      have h1_sum : LSeriesSummable (1 : ℕ → ℂ) s_B :=
        LSeriesSummable_one_iff.mpr hs
      have hG_sum : LSeriesSummable (unipPowerfulFactor h) s_B :=
        lseriesSummable_of_forall_gt _ _ hsum_pow (by linarith)
      have hconv_sum : LSeriesSummable ((1 : ℕ → ℂ) ⍟ unipPowerfulFactor h) s_B :=
        h1_sum.convolution hG_sum
      let scaledConv : ℕ → ℂ := (-(1 / 2 : ℂ)) • ((1 : ℕ → ℂ) ⍟ unipPowerfulFactor h)
      have hcoeff_eq : ∀ d : ℕ, d ≠ 0 →
          unipotentDirichletCoeff (h + h) d = scaledConv d := by
        intro d hd0
        dsimp [scaledConv]
        rw [show h + h = 2 * h by omega,
          convolution_one_unipPowerfulFactor h d (by omega)]
        unfold unipotentDirichletCoeff
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hsq : IsSquare (d ^ (2 * h) / u ^ 2) :=
          (isSquare_div_sq_iff (by omega) hu).mpr (even_isSquare_pow ⟨h, by ring⟩)
        unfold unipotentOrbitalTerm
        rw [ite_eq_left hsq, mul_comm]
      have hterm_eq : LSeries.term (unipotentDirichletCoeff (h + h)) s_B =
          LSeries.term scaledConv s_B := by
        funext d
        rcases eq_or_ne d 0 with rfl | hd0
        · simp
        · rw [LSeries.term_of_ne_zero hd0, LSeries.term_of_ne_zero hd0, hcoeff_eq d hd0]
      have hunip_sum : LSeriesSummable (unipotentDirichletCoeff (h + h)) s_B := by
        unfold LSeriesSummable
        rw [hterm_eq]
        exact LSeriesSummable.smul (-(1 / 2 : ℂ)) hconv_sum
      refine ⟨(lseriesSummable_iff_summable_succ _ _).mp hunip_sum, ?_⟩
      rw [unipotentSeries_eq_lseries]
      have hlseries_eq :
          LSeries (unipotentDirichletCoeff (h + h)) s_B =
            (-(1 / 2 : ℂ)) * LSeries ((1 : ℕ → ℂ) ⍟ unipPowerfulFactor h) s_B := by
        rw [← LSeries_smul]
        unfold LSeries
        rw [hterm_eq]
      rw [hlseries_eq, LSeries_convolution' h1_sum hG_sum, LSeries_one_eq_riemannZeta hs]
      dsimp [F_unip, num, G]
      rw [riemannZeta_eq_zetaMulSubOne_div hs_ne1]
      ring
  · have heven_false : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
    have hsum_real : ∀ σ : ℝ, (1 : ℝ) / 2 < σ →
        LSeriesSummable (unipotentDirichletCoeff k) (σ : ℂ) := by
      intro σ hσ
      refine lseriesSummable_of_square_support (unipotentDirichletCoeff k) ?_ ?_ hσ
      · intro d hd hnsq
        unfold unipotentDirichletCoeff
        refine Finset.sum_eq_zero (fun u hu => ?_)
        have hnsq' : ¬ IsSquare (d ^ k / u ^ 2) := fun h =>
          hnsq ((odd_isSquare_pow_iff hodd hd).mp ((isSquare_div_sq_iff hd hu).mp h))
        unfold unipotentOrbitalTerm
        rw [ite_eq_right hnsq', mul_zero]
      · intro ε hε
        obtain ⟨C, hCpos, hC⟩ := exists_divisors_card_pow_le_rpow (k + 2) hε
        refine ⟨C, hCpos, fun d hd => ?_⟩
        unfold unipotentDirichletCoeff
        refine le_trans (norm_sum_le _ _) ?_
        have hterm : ∀ u ∈ symShellDivisors k d,
            ‖globalBasicShellCoeff k d u * unipotentOrbitalTerm (d ^ k / u ^ 2)‖ ≤
              ‖globalBasicShellCoeff k d u‖ := by
          intro u _
          rw [norm_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          unfold unipotentOrbitalTerm
          split_ifs <;> norm_num
        exact le_trans (Finset.sum_le_sum hterm)
          (le_trans (sum_norm_globalBasicShellCoeff_le k d hd) (hC d hd))
    have hana : AnalyticOnNhd ℂ (unipotentSeries k) {s : ℂ | (1 : ℝ) / 2 < s.re} := by
      have heq : unipotentSeries k = LSeries (unipotentDirichletCoeff k) := by
        funext s; exact unipotentSeries_eq_lseries k s
      rw [heq]
      exact analyticOnNhd_lseries_of_forall_gt _ _ hsum_real
    refine ⟨unipotentSeries k, hana.meromorphicOn, fun _ => hana,
      fun he => False.elim (heven_false he), fun s_B hs => ?_⟩
    refine ⟨(lseriesSummable_iff_summable_succ _ _).mp
      (lseriesSummable_of_forall_gt _ _ hsum_real (by linarith)), rfl⟩

/-! ## 2. All-$k$ Shell-Divisor Zeta-Product Collapse -/

/-- Shell-divisor weighted divisor-power sum
$\sum_{u \in \mathrm{symShellDivisors}\ k\ d} C_k(d, u) \sum_{e \mid (d^k / u^2)} (d^k / u^2)^w e^{-2w}$. -/
def symShellDivisorPowerCoeff (k : ℕ) (w : ℂ) (d : ℕ) : ℂ :=
  if d = 0 then 0
  else
    ∑ u ∈ symShellDivisors k d,
      globalBasicShellCoeff k d u *
        ∑ e ∈ (d ^ k / u ^ 2).divisors,
          (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))

private lemma natCast_prod_cpow {ι : Type*} (S : Finset ι) (f : ι → ℕ) (z : ℂ) :
    (((∏ i ∈ S, f i : ℕ) : ℂ) ^ z) = ∏ i ∈ S, (((f i : ℕ) : ℂ) ^ z) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, ih]

private lemma natCast_pow_cpow (p m : ℕ) (z : ℂ) :
    (((p ^ m : ℕ) : ℂ) ^ z) = ((p : ℂ) ^ z) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]

private lemma cpow_pow_nat {x : ℂ} (hx : x ≠ 0) (z : ℂ) (m : ℕ) :
    (x ^ z) ^ m = x ^ ((m : ℂ) * z) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ih, ← Complex.cpow_add _ _ hx]
      congr 1
      push_cast
      ring

private def powerArith (c : ℂ) (d : ℕ) : ℂ :=
  if d = 0 then 0 else (d : ℂ) ^ c

private lemma lseries_powerArith {s_B c : ℂ} (h : 1 < s_B.re - c.re) :
    LSeriesSummable (powerArith c) s_B ∧
      LSeries (powerArith c) s_B = riemannZeta (s_B - c) := by
  have hre : 1 < (s_B - c).re := by simpa [Complex.sub_re] using h
  have hterm : LSeries.term (powerArith c) s_B = LSeries.term 1 (s_B - c) := by
    funext d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [LSeries.term_of_ne_zero hd0, LSeries.term_of_ne_zero hd0]
      dsimp [powerArith]
      rw [ite_eq_right hd0]
      have hdc_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have hpow_ne : (d : ℂ) ^ c ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hdc_ne]
        exact Complex.exp_ne_zero _
      have hsplit : (d : ℂ) ^ s_B = (d : ℂ) ^ (s_B - c) * (d : ℂ) ^ c := by
        rw [← Complex.cpow_add _ _ hdc_ne, sub_add_cancel]
      rw [hsplit, ← one_mul ((d : ℂ) ^ c)]
      conv_lhs =>
        arg 2
        rw [one_mul]
      exact mul_div_mul_right 1 ((d : ℂ) ^ (s_B - c)) hpow_ne
  refine ⟨?_, ?_⟩
  · unfold LSeriesSummable
    rw [hterm]
    exact LSeriesSummable_one_iff.mpr hre
  · rw [← LSeries_one_eq_riemannZeta hre]
    unfold LSeries
    rw [hterm]

private def tupleWeightSet (r m : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.range (m + 1))).filter
    (fun v => ∑ i : Fin r, v i = m)

private lemma mem_tupleWeightSet_iff (r m : ℕ) (v : Fin r → ℕ) :
    v ∈ tupleWeightSet r m ↔ ∑ i : Fin r, v i = m := by
  simp only [tupleWeightSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hle : v i ≤ ∑ j : Fin r, v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private def iteratedPowerConv : (r : ℕ) → (Fin r → ℂ) → ℕ → ℂ
  | 0, _ => fun d => if d = 1 then 1 else 0
  | r + 1, α =>
      iteratedPowerConv r (α ∘ Fin.castSucc) ⍟ powerArith (α (Fin.last r))

private lemma lseries_iteratedPowerConv (r : ℕ) (α : Fin r → ℂ) {s_B : ℂ}
    (h : ∀ i : Fin r, 1 < s_B.re - (α i).re) :
    LSeriesSummable (iteratedPowerConv r α) s_B ∧
      LSeries (iteratedPowerConv r α) s_B = ∏ i : Fin r, riemannZeta (s_B - α i) := by
  induction r with
  | zero =>
      have hhas : LSeriesHasSum (iteratedPowerConv 0 α) s_B 1 := by
        unfold LSeriesHasSum
        have h1 : LSeries.term (iteratedPowerConv 0 α) s_B 1 = 1 := by
          rw [LSeries.term_of_ne_zero one_ne_zero]
          simp [iteratedPowerConv]
        rw [← h1]
        refine hasSum_single 1 (fun d hd1 => ?_)
        rcases eq_or_ne d 0 with rfl | hd0
        · simp
        · rw [LSeries.term_of_ne_zero hd0]
          simp [iteratedPowerConv, hd1]
      exact ⟨hhas.LSeriesSummable, hhas.LSeries_eq.trans (by simp)⟩
  | succ r ih =>
      obtain ⟨hsum1, hl1⟩ := ih (α ∘ Fin.castSucc) (fun i => h (Fin.castSucc i))
      obtain ⟨hsum2, hl2⟩ := lseries_powerArith (h (Fin.last r))
      refine ⟨hsum1.convolution hsum2, ?_⟩
      change LSeries (iteratedPowerConv r (α ∘ Fin.castSucc) ⍟ powerArith (α (Fin.last r))) s_B = _
      rw [LSeries_convolution' hsum1 hsum2, hl1, hl2, Fin.prod_univ_castSucc]
      rfl

private lemma iteratedPowerConv_eq_prod_primeFactors (r : ℕ) (α : Fin r → ℂ) :
    ∀ {d : ℕ}, 1 ≤ d →
      iteratedPowerConv r α d =
        ∏ p ∈ d.primeFactors,
          ∑ v ∈ tupleWeightSet r (d.factorization p),
            ∏ i : Fin r, (((p : ℂ) ^ (α i)) ^ (v i)) := by
  induction r with
  | zero =>
      intro d hd
      by_cases hd1 : d = 1
      · subst hd1
        simp [iteratedPowerConv]
      · have hd_gt1 : 1 < d := by omega
        have hd0 : d ≠ 0 := by omega
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hd_gt1)
        have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hd0⟩
        have hfp_pos : 1 ≤ d.factorization p :=
          (hp_prime.dvd_iff_one_le_factorization hd0).mp hp_dvd
        have hempty : tupleWeightSet 0 (d.factorization p) = ∅ := by
          ext v
          simp only [mem_tupleWeightSet_iff, Finset.notMem_empty, iff_false]
          have : (∑ i : Fin 0, v i) = 0 := by simp
          omega
        change (if d = 1 then (1 : ℂ) else 0) = _
        rw [ite_eq_right hd1]
        symm
        refine Finset.prod_eq_zero hp_mem ?_
        rw [hempty, Finset.sum_empty]
  | succ r ih =>
      intro d hd
      have hd0 : d ≠ 0 := by omega
      let α' : Fin r → ℂ := α ∘ Fin.castSucc
      let c : ℂ := α (Fin.last r)
      change (iteratedPowerConv r α' ⍟ powerArith c) d = _
      rw [LSeries.convolution_def]
      dsimp only
      have hanti :
          (∑ q ∈ d.divisorsAntidiagonal, iteratedPowerConv r α' q.1 * powerArith c q.2) =
          ∑ b ∈ d.divisors, iteratedPowerConv r α' (d / b) * ((b : ℂ) ^ c) := by
        refine Finset.sum_nbij Prod.snd ?_ ?_ ?_ ?_
        · intro q hq
          exact Nat.mem_divisors.mpr
            ⟨⟨q.1, (Nat.mem_divisorsAntidiagonal.mp hq).1.symm.trans (mul_comm _ _)⟩, hd0⟩
        · intro q₁ hq₁ q₂ hq₂ hEq
          have h1 := (Nat.mem_divisorsAntidiagonal.mp hq₁).1
          have h2 := (Nat.mem_divisorsAntidiagonal.mp hq₂).1
          have hb0 : q₂.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hq₂).2
          rw [hEq] at h1
          exact Prod.ext
            (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb0) (h1.trans h2.symm)) hEq
        · intro b hb
          obtain ⟨hbd, _⟩ := Nat.mem_divisors.mp hb
          refine ⟨(d / b, b),
            Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hbd, hd0⟩, rfl⟩
        · intro q hq
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hq).1
          have hb0 : q.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hq).2
          have hdiv : d / q.2 = q.1 :=
            Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hb0) hmul.symm
          dsimp [powerArith]
          rw [hdiv, ite_eq_right hb0]
      rw [hanti]
      let box : Finset (↥d.primeFactors → ℕ) :=
        Fintype.piFinset (fun p : ↥d.primeFactors => Finset.range (d.factorization p.1 + 1))
      let localTerm : ℕ → ℕ → ℕ → ℂ := fun p m e =>
        (∑ v' ∈ tupleWeightSet r (m - e),
          ∏ i : Fin r, (((p : ℂ) ^ (α' i)) ^ (v' i))) * (((p : ℂ) ^ c) ^ e)
      have hdiv_bij :
          (∑ b ∈ d.divisors, iteratedPowerConv r α' (d / b) * ((b : ℂ) ^ c)) =
          ∑ e ∈ box, ∏ p : ↥d.primeFactors, localTerm p.1 (d.factorization p.1) (e p) := by
        symm
        refine Finset.sum_nbij (fun e => ∏ p : ↥d.primeFactors, p.1 ^ (e p)) ?_ ?_ ?_ ?_
        · intro e he
          have he' : ∀ p : ↥d.primeFactors, e p < d.factorization p.1 + 1 := by
            simpa [box, Fintype.mem_piFinset] using he
          refine Nat.mem_divisors.mpr ⟨?_, hd0⟩
          conv_rhs =>
            rw [← prod_primeFactors_pow_factorization hd0, ← Finset.prod_attach d.primeFactors]
          refine Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
          exact Nat.pow_dvd_pow p.1 (Nat.le_of_lt_succ (he' p))
        · intro e₁ _ e₂ _ hEq
          funext p
          have h1 := factorization_prod_primeFactors_sub e₁ p
          have h2 := factorization_prod_primeFactors_sub e₂ p
          have hEq' :
              (∏ q : ↥d.primeFactors, q.1 ^ (e₁ q)) =
                ∏ q : ↥d.primeFactors, q.1 ^ (e₂ q) := hEq
          rw [← h1, ← h2, hEq']
        · intro b hb
          obtain ⟨hbd, _⟩ := Nat.mem_divisors.mp hb
          have hb0 : b ≠ 0 := fun h0 => hd0 (zero_dvd_iff.mp (h0 ▸ hbd))
          have hle : b.factorization ≤ d.factorization :=
            (Nat.factorization_le_iff_dvd hb0 hd0).mpr hbd
          let e : ↥d.primeFactors → ℕ := fun p => b.factorization p.1
          have he_mem : e ∈ box := by
            rw [Fintype.mem_piFinset]
            intro p
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (hle p.1)
          refine ⟨e, Finset.mem_coe.mpr he_mem, ?_⟩
          change (∏ p ∈ d.primeFactors.attach, p.1 ^ (b.factorization p.1)) = b
          rw [Finset.prod_attach d.primeFactors (fun p => p ^ (b.factorization p))]
          have hsub_pf : b.primeFactors ⊆ d.primeFactors := Nat.primeFactors_mono hbd hd0
          conv_rhs => rw [← prod_primeFactors_pow_factorization hb0]
          refine (Finset.prod_subset hsub_pf (fun p _ hpnot => ?_)).symm
          have hnd : ¬ (p ∣ b) ∨ ¬ p.Prime := by
            by_contra h; push Not at h
            exact hpnot (Nat.mem_primeFactors.mpr ⟨h.2, h.1, hb0⟩)
          rcases hnd with hnd | hnp
          · rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
          · rw [Nat.factorization_eq_zero_of_not_prime b hnp, pow_zero]
        · intro e he
          have he' : ∀ p : ↥d.primeFactors, e p < d.factorization p.1 + 1 := by
            simpa [box, Fintype.mem_piFinset] using Finset.mem_coe.mp he
          let b : ℕ := ∏ p : ↥d.primeFactors, p.1 ^ (e p)
          let a : ℕ := ∏ p : ↥d.primeFactors, p.1 ^ (d.factorization p.1 - e p)
          have hb_pos : 0 < b :=
            Finset.prod_pos (fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)
          have ha_pos : 0 < a :=
            Finset.prod_pos (fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)
          have hab : a * b = d := by
            dsimp [a, b]
            rw [← Finset.prod_mul_distrib]
            conv_rhs =>
              rw [← prod_primeFactors_pow_factorization hd0, ← Finset.prod_attach d.primeFactors]
            refine Finset.prod_congr rfl (fun p _ => ?_)
            rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (he' p))]
          have hdiv_eq : d / b = a := Nat.div_eq_of_eq_mul_left hb_pos hab.symm
          have ha_sub : a.primeFactors ⊆ d.primeFactors :=
            primeFactors_prod_primeFactors_sub_subset (fun p => d.factorization p.1 - e p)
          have ha_ih : iteratedPowerConv r α' a =
              ∏ p : ↥d.primeFactors,
                ∑ v' ∈ tupleWeightSet r (d.factorization p.1 - e p),
                  ∏ i : Fin r, (((p.1 : ℂ) ^ (α' i)) ^ (v' i)) := by
            rw [ih α' (Nat.succ_le_of_lt ha_pos)]
            have hsup :
                (∏ p ∈ a.primeFactors,
                  ∑ v' ∈ tupleWeightSet r (a.factorization p),
                    ∏ i : Fin r, (((p : ℂ) ^ (α' i)) ^ (v' i))) =
                ∏ p ∈ d.primeFactors,
                  ∑ v' ∈ tupleWeightSet r (a.factorization p),
                    ∏ i : Fin r, (((p : ℂ) ^ (α' i)) ^ (v' i)) := by
              refine Finset.prod_subset ha_sub (fun p hp hpnot => ?_)
              have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha_pos
              have hnd : ¬ (p ∣ a) := fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, ha0⟩)
              have hfa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
              rw [hfa0]
              have hsingle : tupleWeightSet r 0 = {0} := by
                ext v'
                simp only [mem_tupleWeightSet_iff, Finset.mem_singleton]
                refine ⟨fun h0 => funext (fun i => ?_), fun h0 => by subst h0; simp⟩
                have hle : v' i ≤ ∑ j : Fin r, v' j :=
                  Finset.single_le_sum (f := v') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                rw [h0] at hle
                exact Nat.eq_zero_of_le_zero hle
              rw [hsingle, Finset.sum_singleton]
              simp
            rw [hsup, ← Finset.prod_attach d.primeFactors]
            refine Finset.prod_congr rfl (fun p _ => ?_)
            rw [factorization_prod_primeFactors_sub (fun q => d.factorization q.1 - e q) p]
          have hb_pow : ((b : ℂ) ^ c) = ∏ p : ↥d.primeFactors, (((p.1 : ℂ) ^ c) ^ (e p)) := by
            dsimp [b]
            change (((∏ p ∈ (Finset.univ : Finset ↥d.primeFactors), p.1 ^ (e p) : ℕ) : ℂ) ^ c) = _
            rw [natCast_prod_cpow]
            refine Finset.prod_congr rfl (fun p _ => natCast_pow_cpow p.1 (e p) c)
          change (∏ p : ↥d.primeFactors, localTerm p.1 (d.factorization p.1) (e p)) =
            iteratedPowerConv r α' (d / b) * ((b : ℂ) ^ c)
          rw [hdiv_eq, ha_ih, hb_pow, ← Finset.prod_mul_distrib]
      have hprod_sum :
          (∑ e ∈ box, ∏ p : ↥d.primeFactors, localTerm p.1 (d.factorization p.1) (e p)) =
          ∏ p ∈ d.primeFactors,
            ∑ e ∈ Finset.range (d.factorization p + 1),
              localTerm p (d.factorization p) e := by
        symm
        rw [← Finset.prod_attach d.primeFactors]
        exact Finset.prod_univ_sum
          (fun p : ↥d.primeFactors => Finset.range (d.factorization p.1 + 1))
          (fun p e => localTerm p.1 (d.factorization p.1) e)
      rw [hdiv_bij, hprod_sum]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      let m := d.factorization p
      dsimp [localTerm]
      simp_rw [Finset.sum_mul]
      rw [(Finset.sum_sigma (Finset.range (d.factorization p + 1))
        (fun e => tupleWeightSet r (d.factorization p - e))
        (fun x => (∏ i : Fin r, (((p : ℂ) ^ (α' i)) ^ (x.2 i))) * (((p : ℂ) ^ c) ^ x.1))).symm]
      refine Finset.sum_nbij
        (fun x : Σ e : ℕ, Fin r → ℕ => Fin.snoc x.2 x.1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range, mem_tupleWeightSet_iff] at hx ⊢
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have h1 := hx.1
        have h2 := hx.2
        omega
      · intro x₁ _ x₂ _ hEq
        have hlast : x₁.1 = x₂.1 := by
          have := congrFun hEq (Fin.last r)
          simpa [Fin.snoc_last] using this
        have hinit : x₁.2 = x₂.2 := by
          funext i
          have := congrFun hEq (Fin.castSucc i)
          simpa [Fin.snoc_castSucc] using this
        cases x₁; cases x₂
        dsimp at hlast hinit
        subst hlast hinit
        rfl
      · intro v hv
        rw [Finset.mem_coe, mem_tupleWeightSet_iff] at hv
        refine ⟨⟨v (Fin.last r), v ∘ Fin.castSucc⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, mem_tupleWeightSet_iff]
          rw [Fin.sum_univ_castSucc] at hv
          dsimp [Function.comp]
          refine ⟨by omega, by omega⟩
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
      · intro x _
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, α', c]

private lemma symShellDivisorPowerCoeff_eq_iterated (k : ℕ) (w : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    symShellDivisorPowerCoeff k w d =
      iteratedPowerConv (k + 1)
        (fun j : Fin (k + 1) => ((k : ℂ) - 2 * (j.val : ℂ)) * w) d := by
  have hd0 : d ≠ 0 := by omega
  let α : Fin (k + 1) → ℂ := fun j => ((k : ℂ) - 2 * (j.val : ℂ)) * w
  rw [iteratedPowerConv_eq_prod_primeFactors (k + 1) α hd]
  unfold symShellDivisorPowerCoeff
  rw [ite_eq_right hd0]
  let G : ℕ → ℕ → ℕ → ℂ := fun p m r =>
    ∑ a ∈ Finset.range (k * m - 2 * r + 1),
      (((p : ℂ) ^ w) ^ (k * m - 2 * r)) * (((p : ℂ) ^ (-2 * w)) ^ a)
  have hinner : ∀ u ∈ symShellDivisors k d,
      (∑ e ∈ (d ^ k / u ^ 2).divisors,
        (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))) =
      ∏ p ∈ d.primeFactors, G p (d.factorization p) (u.factorization p) := by
    intro u hu
    let n : ℕ := d ^ k / u ^ 2
    have hn_prod : n =
        ∏ p ∈ d.primeFactors, p ^ (k * d.factorization p - 2 * u.factorization p) :=
      div_sq_eq_prod_primeFactors hd0 hu
    have hn0 : n ≠ 0 := by
      rw [hn_prod]
      exact Nat.pos_iff_ne_zero.mp
        (Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))
    have hnw : ((n : ℂ) ^ w) =
        ∏ p : ↥d.primeFactors,
          (((p.1 : ℂ) ^ w) ^ (k * d.factorization p.1 - 2 * u.factorization p.1)) := by
      rw [hn_prod, ← Finset.prod_attach d.primeFactors]
      change (((∏ p ∈ (Finset.univ : Finset ↥d.primeFactors),
          p.1 ^ (k * d.factorization p.1 - 2 * u.factorization p.1) : ℕ) : ℂ) ^ w) = _
      rw [natCast_prod_cpow]
      refine Finset.prod_congr rfl (fun p _ => natCast_pow_cpow p.1 _ w)
    have hn_fac : ∀ p : ↥d.primeFactors,
        n.factorization p.1 = k * d.factorization p.1 - 2 * u.factorization p.1 := by
      intro p
      have hatt : n = ∏ q : ↥d.primeFactors,
          q.1 ^ (k * d.factorization q.1 - 2 * u.factorization q.1) := by
        rw [hn_prod, ← Finset.prod_attach d.primeFactors]
        rfl
      rw [hatt]
      exact factorization_prod_primeFactors_sub
        (fun q => k * d.factorization q.1 - 2 * u.factorization q.1) p
    have hn_sub : n.primeFactors ⊆ d.primeFactors := by
      have hatt : n = ∏ q : ↥d.primeFactors,
          q.1 ^ (k * d.factorization q.1 - 2 * u.factorization q.1) := by
        rw [hn_prod, ← Finset.prod_attach d.primeFactors]
        rfl
      rw [hatt]
      exact primeFactors_prod_primeFactors_sub_subset
        (fun q => k * d.factorization q.1 - 2 * u.factorization q.1)
    let box : Finset (↥d.primeFactors → ℕ) :=
      Fintype.piFinset (fun p : ↥d.primeFactors =>
        Finset.range (k * d.factorization p.1 - 2 * u.factorization p.1 + 1))
    have hbij :
        (∑ e ∈ n.divisors, ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))) =
        ∑ a ∈ box,
          ∏ p : ↥d.primeFactors,
            ((((p.1 : ℂ) ^ w) ^ (k * d.factorization p.1 - 2 * u.factorization p.1)) *
              (((p.1 : ℂ) ^ (-2 * w)) ^ (a p))) := by
      symm
      refine Finset.sum_nbij (fun a => ∏ p : ↥d.primeFactors, p.1 ^ (a p)) ?_ ?_ ?_ ?_
      · intro a ha
        have ha' : ∀ p : ↥d.primeFactors,
            a p < k * d.factorization p.1 - 2 * u.factorization p.1 + 1 := by
          simpa [box, Fintype.mem_piFinset] using ha
        refine Nat.mem_divisors.mpr ⟨?_, hn0⟩
        rw [hn_prod, ← Finset.prod_attach d.primeFactors]
        refine Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
        exact Nat.pow_dvd_pow p.1 (Nat.le_of_lt_succ (ha' p))
      · intro a₁ _ a₂ _ hEq
        funext p
        have h1 := factorization_prod_primeFactors_sub a₁ p
        have h2 := factorization_prod_primeFactors_sub a₂ p
        have hEq' :
            (∏ q : ↥d.primeFactors, q.1 ^ (a₁ q)) =
              ∏ q : ↥d.primeFactors, q.1 ^ (a₂ q) := hEq
        rw [← h1, ← h2, hEq']
      · intro e he
        obtain ⟨hen, _⟩ := Nat.mem_divisors.mp he
        have he0 : e ≠ 0 := fun h0 => hn0 (zero_dvd_iff.mp (h0 ▸ hen))
        have hle : e.factorization ≤ n.factorization :=
          (Nat.factorization_le_iff_dvd he0 hn0).mpr hen
        let a : ↥d.primeFactors → ℕ := fun p => e.factorization p.1
        have ha_mem : a ∈ box := by
          rw [Fintype.mem_piFinset]
          intro p
          rw [Finset.mem_range, ← hn_fac p]
          exact Nat.lt_succ_of_le (hle p.1)
        refine ⟨a, Finset.mem_coe.mpr ha_mem, ?_⟩
        change (∏ p ∈ d.primeFactors.attach, p.1 ^ (e.factorization p.1)) = e
        rw [Finset.prod_attach d.primeFactors (fun p => p ^ (e.factorization p))]
        have he_sub : e.primeFactors ⊆ d.primeFactors :=
          Finset.Subset.trans (Nat.primeFactors_mono hen hn0) hn_sub
        conv_rhs => rw [← prod_primeFactors_pow_factorization he0]
        refine (Finset.prod_subset he_sub (fun p _ hpnot => ?_)).symm
        have hnd : ¬ (p ∣ e) ∨ ¬ p.Prime := by
          by_contra h; push Not at h
          exact hpnot (Nat.mem_primeFactors.mpr ⟨h.2, h.1, he0⟩)
        rcases hnd with hnd | hnp
        · rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime e hnp, pow_zero]
      · intro a _
        let e : ℕ := ∏ p : ↥d.primeFactors, p.1 ^ (a p)
        have hew : ((e : ℂ) ^ (-2 * w)) =
            ∏ p : ↥d.primeFactors, (((p.1 : ℂ) ^ (-2 * w)) ^ (a p)) := by
          dsimp [e]
          change (((∏ p ∈ (Finset.univ : Finset ↥d.primeFactors), p.1 ^ (a p) : ℕ) : ℂ) ^ (-2 * w)) = _
          rw [natCast_prod_cpow]
          refine Finset.prod_congr rfl (fun p _ => natCast_pow_cpow p.1 (a p) (-2 * w))
        change (∏ p : ↥d.primeFactors,
            ((((p.1 : ℂ) ^ w) ^ (k * d.factorization p.1 - 2 * u.factorization p.1)) *
              (((p.1 : ℂ) ^ (-2 * w)) ^ (a p)))) =
          ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))
        rw [hnw, hew, ← Finset.prod_mul_distrib]
    rw [hbij]
    symm
    rw [← Finset.prod_attach d.primeFactors]
    exact Finset.prod_univ_sum
      (fun p : ↥d.primeFactors =>
        Finset.range (k * d.factorization p.1 - 2 * u.factorization p.1 + 1))
      (fun p a =>
        (((p.1 : ℂ) ^ w) ^ (k * d.factorization p.1 - 2 * u.factorization p.1)) *
          (((p.1 : ℂ) ^ (-2 * w)) ^ a))
  have hsum_eq :
      (∑ u ∈ symShellDivisors k d,
        globalBasicShellCoeff k d u *
          ∑ e ∈ (d ^ k / u ^ 2).divisors,
            (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))) =
      ∑ u ∈ symShellDivisors k d,
        globalBasicShellCoeff k d u *
          ∏ p ∈ d.primeFactors, G p (d.factorization p) (u.factorization p) :=
    Finset.sum_congr rfl (fun u hu => by rw [hinner u hu])
  rw [hsum_eq, sum_symShellDivisors_prod k d hd0 G]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  let m := d.factorization p
  have hwset : tupleWeightSet (k + 1) m = symPowerWeightSet k m := rfl
  rw [hwset]
  have hrhs_geom :
      (∑ v ∈ symPowerWeightSet k m,
        ∏ j : Fin (k + 1), (((p : ℂ) ^ (α j)) ^ (v j))) =
      (((p : ℂ) ^ w) ^ (k * m)) *
        ∑ v ∈ symPowerWeightSet k m, (((p : ℂ) ^ (-2 * w)) ^ (symPowerExp1 k v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv_sum : (∑ j : Fin (k + 1), v j) = m :=
      (mem_symPowerWeightSet_iff k m v).mp hv
    have hprod_exp :
        (∏ j : Fin (k + 1), (((p : ℂ) ^ (α j)) ^ (v j))) =
          (p : ℂ) ^ (∑ j : Fin (k + 1), (v j : ℂ) * α j) := by
      have h1 : ∀ j : Fin (k + 1), (((p : ℂ) ^ (α j)) ^ (v j)) =
          (p : ℂ) ^ ((v j : ℂ) * α j) :=
        fun j => cpow_pow_nat hp_ne0 (α j) (v j)
      simp_rw [h1]
      clear h1 hv hv_sum
      induction (Finset.univ : Finset (Fin (k + 1))) using Finset.cons_induction with
      | empty => simp
      | cons j s hjs ih =>
          rw [Finset.prod_cons, Finset.sum_cons, Complex.cpow_add _ _ hp_ne0, ih]
    rw [hprod_exp, cpow_pow_nat hp_ne0 w (k * m),
      cpow_pow_nat hp_ne0 (-2 * w) (symPowerExp1 k v), ← Complex.cpow_add _ _ hp_ne0]
    congr 1
    dsimp [α]
    unfold symPowerExp1
    have hv_sum_c : (∑ j : Fin (k + 1), (v j : ℂ)) = (m : ℂ) := by exact_mod_cast hv_sum
    push_cast
    calc (∑ x : Fin (k + 1), (v x : ℂ) * (((k : ℂ) - 2 * (x.val : ℂ)) * w))
        = (k : ℂ) * w * (∑ x : Fin (k + 1), (v x : ℂ)) +
            (∑ x : Fin (k + 1), (x.val : ℂ) * (v x : ℂ)) * (-2 * w) := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => by ring)
      _ = (k : ℂ) * (m : ℂ) * w +
            (∑ x : Fin (k + 1), (x.val : ℂ) * (v x : ℂ)) * (-2 * w) := by
          rw [hv_sum_c]; ring
  rw [hrhs_geom, ← sum_symShellCoeff_geom k m ((p : ℂ) ^ (-2 * w)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr2 : 2 * r ≤ k * m := by
    rw [Finset.mem_range] at hr
    omega
  dsimp [G]
  rw [← mul_assoc, mul_comm (((p : ℂ) ^ w) ^ (k * m)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [cpow_pow_nat hp_ne0 w (k * m - 2 * r),
    cpow_pow_nat hp_ne0 (-2 * w) a,
    cpow_pow_nat hp_ne0 w (k * m),
    cpow_pow_nat hp_ne0 (-2 * w) (r + a),
    ← Complex.cpow_add _ _ hp_ne0,
    ← Complex.cpow_add _ _ hp_ne0]
  congr 1
  rw [Nat.cast_sub hr2]
  push_cast
  ring

/-- **All-$k$ Shell-Divisor Dirichlet Collapse**: for any $k \in \mathbb{N}$ and $s_B, w \in \mathbb{C}$
with $1 < \operatorname{Re}(s_B) - k |\operatorname{Re}(w)|$, the shell-divisor divisor-power
`LSeries` converges absolutely and equals $\prod_{j = 0}^k \zeta(s_B - (k - 2j) w)$. -/
theorem lseries_symShellDivisorPowerCoeff (k : ℕ) (s_B w : ℂ)
    (hsw : 1 < s_B.re - (k : ℝ) * |w.re|) :
    LSeriesSummable (symShellDivisorPowerCoeff k w) s_B ∧
      LSeries (symShellDivisorPowerCoeff k w) s_B =
        ∏ j : Fin (k + 1), riemannZeta (s_B - ((k : ℂ) - 2 * (j.val : ℂ)) * w) := by
  let α : Fin (k + 1) → ℂ := fun j => ((k : ℂ) - 2 * (j.val : ℂ)) * w
  have hα : ∀ j : Fin (k + 1), 1 < s_B.re - (α j).re := by
    intro j
    have hj_le : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    have habs_coeff : |(k : ℝ) - 2 * (j.val : ℝ)| ≤ (k : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hre_α : (α j).re = ((k : ℝ) - 2 * (j.val : ℝ)) * w.re := by
      dsimp [α]
      have hcast : ((k : ℂ) - 2 * (j.val : ℂ)) = (((k : ℝ) - 2 * (j.val : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hle_abs : (α j).re ≤ (k : ℝ) * |w.re| := by
      rw [hre_α]
      calc ((k : ℝ) - 2 * (j.val : ℝ)) * w.re
          ≤ |((k : ℝ) - 2 * (j.val : ℝ)) * w.re| := le_abs_self _
        _ = |(k : ℝ) - 2 * (j.val : ℝ)| * |w.re| := abs_mul _ _
        _ ≤ (k : ℝ) * |w.re| := mul_le_mul_of_nonneg_right habs_coeff (abs_nonneg _)
    linarith
  obtain ⟨hsum, hl⟩ := lseries_iteratedPowerConv (k + 1) α hα
  have hterm : LSeries.term (symShellDivisorPowerCoeff k w) s_B =
      LSeries.term (iteratedPowerConv (k + 1) α) s_B := by
    funext d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [LSeries.term_of_ne_zero hd0, LSeries.term_of_ne_zero hd0,
        symShellDivisorPowerCoeff_eq_iterated k w (by omega)]
  refine ⟨?_, ?_⟩
  · unfold LSeriesSummable
    rw [hterm]
    exact hsum
  · unfold LSeries at hl ⊢
    rw [hterm, hl]

/-! ## 3. Twist-Free Binary CRT and Finite Convolution Identity for `klZero` -/

/-- Odd-modulus zero-frequency quadratic character sum $\mathrm{Kl}^{\mathrm{odd}}_{l, f}(0, n)$
modulo $l f^2$. -/
def klOdd (l f n : ℕ) : ℤ :=
  ∑ x ∈ (Finset.range (l * f ^ 2)).filter (fun x : ℕ =>
      ((f : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))),
    jacobiSym (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) l

/-- Trivial bound `|klZero l f n| ≤ 4 * l * f ^ 2` from the character range `{-1, 0, 1}`. -/
lemma abs_klZero_le (l f n : ℕ) :
    |klZero l f n| ≤ (4 * l * f ^ 2 : ℤ) := by
  have hkr2 : ∀ Δ : ℤ, |kroneckerTwo Δ| ≤ 1 := by
    intro Δ
    unfold kroneckerTwo
    split_ifs <;> norm_num
  have hjac : ∀ (Δ : ℤ) (m : ℕ), |jacobiSym Δ m| ≤ 1 := by
    intro Δ m
    rcases jacobiSym.trichotomy Δ m with h | h | h <;> rw [h] <;> norm_num
  have hkr : ∀ (Δ : ℤ) (m : ℕ), |kroneckerPos Δ m| ≤ 1 := by
    intro Δ m
    unfold kroneckerPos
    split_ifs
    · norm_num
    · rw [abs_mul, abs_pow]
      have h1 : |kroneckerTwo Δ| ^ m.factorization 2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (hkr2 Δ)
      nlinarith [hjac Δ (m / 2 ^ m.factorization 2), abs_nonneg (jacobiSym Δ (m / 2 ^ m.factorization 2))]
  unfold klZero
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc (∑ a ∈ (Finset.range (4 * l * f ^ 2)).filter (fun a : ℕ =>
          ((f : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) ∧
            ((((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 0 ∨
              (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 1)),
          |kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) l|)
      ≤ ∑ _a ∈ (Finset.range (4 * l * f ^ 2)).filter (fun a : ℕ =>
          ((f : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) ∧
            ((((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 0 ∨
              (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 1)), (1 : ℤ) :=
        Finset.sum_le_sum (fun a _ => hkr _ l)
    _ ≤ (Finset.range (4 * l * f ^ 2)).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_filter_le _ _
    _ = (4 * l * f ^ 2 : ℤ) := by
        rw [Finset.card_range]
        push_cast; ring

private lemma kroneckerTwo_mod_eight {Δ₁ Δ₂ : ℤ} (h : Δ₁ % 8 = Δ₂ % 8) :
    kroneckerTwo Δ₁ = kroneckerTwo Δ₂ := by
  have h2 : Δ₁ % 2 = Δ₂ % 2 := by omega
  unfold kroneckerTwo
  rw [h2, h]

private lemma odd_sq_mod_eight {f : ℕ} (hf : Odd f) : ((f : ℤ) ^ 2) % 8 = 1 := by
  rcases hf with ⟨k, rfl⟩
  have hcast : ((2 * k + 1 : ℕ) : ℤ) ^ 2 = 4 * (k : ℤ) * ((k : ℤ) + 1) + 1 := by
    push_cast; ring
  rw [hcast]
  rcases Int.even_or_odd (k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have h8 : 4 * (k : ℤ) * ((k : ℤ) + 1) + 1 = 8 * (2 * t ^ 2 + t) + 1 := by
      rw [ht]; ring
    rw [h8]; omega
  · have h8 : 4 * (k : ℤ) * ((k : ℤ) + 1) + 1 = 8 * ((2 * t + 1) * (t + 1)) + 1 := by
      rw [ht]; ring
    rw [h8]; omega

private lemma odd_sq_mod_four {f : ℕ} (hf : Odd f) : ((f : ℤ) ^ 2) % 4 = 1 := by
  have h8 := odd_sq_mod_eight hf
  omega

private lemma kroneckerPos_two_pow_mul_odd (Δ : ℤ) (v l₂ : ℕ) (hl₂ : Odd l₂) :
    kroneckerPos Δ (2 ^ v * l₂) = (kroneckerTwo Δ) ^ v * jacobiSym Δ l₂ := by
  have hl₂_ne : l₂ ≠ 0 := by rcases hl₂ with ⟨k, rfl⟩; omega
  have hprod_ne : 2 ^ v * l₂ ≠ 0 := mul_ne_zero (pow_ne_zero v (by norm_num)) hl₂_ne
  have hnd2 : ¬ (2 ∣ l₂) := by
    rcases hl₂ with ⟨k, rfl⟩
    omega
  have hfl₂ : l₂.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd2
  have hfac : (2 ^ v * l₂).factorization 2 = v := by
    rw [Nat.factorization_mul (pow_ne_zero v (by norm_num)) hl₂_ne,
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, hfl₂, add_zero]
  unfold kroneckerPos
  rw [ite_eq_right hprod_ne, hfac, Nat.mul_div_cancel_left l₂ (pow_pos (by norm_num) v)]

private lemma crt_mod_left {M₁ M₂ : ℕ} (hc : Nat.Coprime M₁ M₂)
    {x₁ x₂ : ℕ} (hx₁ : x₁ < M₁) :
    (Nat.chineseRemainder hc x₁ x₂).1 % M₁ = x₁ := by
  have hmod : (Nat.chineseRemainder hc x₁ x₂).1 ≡ x₁ [MOD M₁] :=
    (Nat.chineseRemainder hc x₁ x₂).2.1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx₁] at hmod
  exact hmod

private lemma crt_mod_right {M₁ M₂ : ℕ} (hc : Nat.Coprime M₁ M₂)
    {x₁ x₂ : ℕ} (hx₂ : x₂ < M₂) :
    (Nat.chineseRemainder hc x₁ x₂).1 % M₂ = x₂ := by
  have hmod : (Nat.chineseRemainder hc x₁ x₂).1 ≡ x₂ [MOD M₂] :=
    (Nat.chineseRemainder hc x₁ x₂).2.2
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx₂] at hmod
  exact hmod

private lemma int_sq_sub_dvd_iff_of_mod {M f : ℕ} {a x : ℕ} {n : ℕ}
    (hfM : f ^ 2 ∣ M) (hmod : a % M = x % M) :
    ((f : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) ↔
      ((f : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) := by
  have hmeq : a ≡ x [MOD M] := hmod
  have hfeq : a ≡ x [MOD f ^ 2] := hmeq.of_dvd hfM
  have hdiff : ((f : ℤ) ^ 2) ∣ ((a : ℤ) - (x : ℤ)) := by
    have := (Nat.modEq_iff_dvd).mp hfeq.symm
    exact_mod_cast this
  have hsq_diff : ((f : ℤ) ^ 2) ∣ (((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((x : ℤ) ^ 2 - 4 * (n : ℤ))) := by
    have hfactor : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((x : ℤ) ^ 2 - 4 * (n : ℤ)) =
        ((a : ℤ) - (x : ℤ)) * ((a : ℤ) + (x : ℤ)) := by ring
    rw [hfactor]
    exact dvd_mul_of_dvd_left hdiff _
  refine ⟨fun ha => ?_, fun hx => ?_⟩
  · have hsub := dvd_sub ha hsq_diff
    simpa using hsub
  · have hadd := dvd_add hsq_diff hx
    simpa using hadd

/-- Twist-free $2$-adic / odd binary CRT factorization of `klZero`. -/
lemma klZero_two_pow_mul_odd (v u l₂ f₂ n : ℕ) (hl₂ : Odd l₂) (hf₂ : Odd f₂) :
    klZero (2 ^ v * l₂) (2 ^ u * f₂) n =
      klZero (2 ^ v) (2 ^ u) n * klOdd l₂ f₂ n := by
  let M₁ : ℕ := 4 * 2 ^ v * (2 ^ u) ^ 2
  let M₂ : ℕ := l₂ * f₂ ^ 2
  have hM₁_ne : M₁ ≠ 0 := by
    dsimp [M₁]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero v (by norm_num)))
      (pow_ne_zero 2 (pow_ne_zero u (by norm_num)))
  have hM₂_odd : Odd M₂ := hl₂.mul (hf₂.pow)
  have hM₂_ne : M₂ ≠ 0 := by rcases hM₂_odd with ⟨k, hk⟩; omega
  have hcop2_M₂ : Nat.Coprime 2 M₂ :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hM₂_odd with ⟨k, hk⟩; omega)
  have hc : Nat.Coprime M₁ M₂ := by
    have hM₁_pow : M₁ = 2 ^ (v + 2 * u + 2) := by dsimp [M₁]; ring
    rw [hM₁_pow]
    exact hcop2_M₂.pow_left _
  have hM_prod : 4 * (2 ^ v * l₂) * (2 ^ u * f₂) ^ 2 = M₁ * M₂ := by
    dsimp [M₁, M₂]; ring
  let S₁ := (Finset.range M₁).filter (fun x₁ : ℕ =>
    (((2 ^ u : ℕ) : ℤ) ^ 2) ∣ ((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) ∧
      ((((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) % 4 = 0 ∨
        (((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) % 4 = 1))
  let S₂ := (Finset.range M₂).filter (fun x₂ : ℕ =>
    ((f₂ : ℤ) ^ 2) ∣ ((x₂ : ℤ) ^ 2 - 4 * (n : ℤ)))
  let S := (Finset.range (M₁ * M₂)).filter (fun a : ℕ =>
    (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) ∧
      ((((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2)) % 4 = 0 ∨
        (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2)) % 4 = 1))
  unfold klZero klOdd
  rw [hM_prod, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => (Nat.chineseRemainder hc p.1 p.2).1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range] at hp1 hp2
    have ha_lt : (Nat.chineseRemainder hc p.1 p.2).1 < M₁ * M₂ :=
      Nat.chineseRemainder_lt_mul hc p.1 p.2 hM₁_ne hM₂_ne
    let a : ℕ := (Nat.chineseRemainder hc p.1 p.2).1
    have hmod1 : a % M₁ = p.1 := crt_mod_left hc hp1.1
    have hmod2 : a % M₂ = p.2 := crt_mod_right hc hp2.1
    have hdvd1 : (((2 ^ u : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₁) ⟨4 * 2 ^ v, by dsimp [M₁]; ring⟩
        (by rw [hmod1, Nat.mod_eq_of_lt hp1.1])).mpr hp1.2.1
    have hdvd2 : ((f₂ : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₂) ⟨l₂, by dsimp [M₂]; ring⟩
        (by rw [hmod2, Nat.mod_eq_of_lt hp2.1])).mpr hp2.2
    have hcop_f : IsCoprime (((2 ^ u : ℕ) : ℤ) ^ 2) ((f₂ : ℤ) ^ 2) := by
      have hnat_cop : Nat.Coprime ((2 ^ u) ^ 2) (f₂ ^ 2) := by
        have h2f : Nat.Coprime 2 f₂ :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hf₂ with ⟨k, hk⟩; omega)
        exact (h2f.pow_left u).pow 2 2
      exact Nat.Coprime.isCoprime hnat_cop
    have hdvd_both : (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) := by
      have hmul_sq : (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) = (((2 ^ u : ℕ) : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) := by
        push_cast; ring
      rw [hmul_sq]
      exact hcop_f.mul_dvd hdvd1 hdvd2
    let q : ℤ := ((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2)
    let q₁ : ℤ := ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)
    have hq_rel : ((4 * 2 ^ v : ℕ) : ℤ) ∣ (q * ((f₂ : ℤ) ^ 2) - q₁) := by
      have hM₁_dvd_ap : ((M₁ : ℤ)) ∣ ((a : ℤ) - (p.1 : ℤ)) := by
        have hmeq : a ≡ p.1 [MOD M₁] := by rw [Nat.ModEq, hmod1, Nat.mod_eq_of_lt hp1.1]
        exact_mod_cast (Nat.modEq_iff_dvd.mp hmeq.symm)
      have hM₁_dvd_sq : ((M₁ : ℤ)) ∣ (((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ))) := by
        have : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((a : ℤ) - (p.1 : ℤ)) * ((a : ℤ) + (p.1 : ℤ)) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hM₁_dvd_ap _
      obtain ⟨t, ht⟩ := hM₁_dvd_sq
      refine ⟨t, ?_⟩
      have h2u_pos : (((2 ^ u : ℕ) : ℤ) ^ 2) ≠ 0 := by positivity
      apply mul_right_cancel₀ h2u_pos
      have hq_mul : q * ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) = (a : ℤ) ^ 2 - 4 * (n : ℤ) := by
        have : ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) = (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) := by
          push_cast; ring
        rw [mul_assoc, this]
        exact Int.ediv_mul_cancel hdvd_both
      have hq1_mul : q₁ * (((2 ^ u : ℕ) : ℤ) ^ 2) = (p.1 : ℤ) ^ 2 - 4 * (n : ℤ) :=
        Int.ediv_mul_cancel hp1.2.1
      have hM₁_eq : (M₁ : ℤ) = ((4 * 2 ^ v : ℕ) : ℤ) * (((2 ^ u : ℕ) : ℤ) ^ 2) := by
        dsimp [M₁]
      calc (q * ((f₂ : ℤ) ^ 2) - q₁) * (((2 ^ u : ℕ) : ℤ) ^ 2)
          = q * ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) -
              q₁ * (((2 ^ u : ℕ) : ℤ) ^ 2) := by ring
        _ = ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) := by
            rw [hq_mul, hq1_mul]
        _ = (M₁ : ℤ) * t := ht
        _ = ((4 * 2 ^ v : ℕ) : ℤ) * t * (((2 ^ u : ℕ) : ℤ) ^ 2) := by
            rw [hM₁_eq]; ring
    have hq_mod4 : q % 4 = q₁ % 4 := by
      obtain ⟨t, ht⟩ := hq_rel
      have h4 : (4 : ℤ) ∣ (q * ((f₂ : ℤ) ^ 2) - q₁) :=
        ⟨((2 ^ v : ℕ) : ℤ) * t, by rw [ht]; push_cast; ring⟩
      obtain ⟨s, hs⟩ := h4
      have hf4 := odd_sq_mod_four hf₂
      have hqf : (q * ((f₂ : ℤ) ^ 2)) % 4 = q % 4 := by
        rw [Int.mul_emod, hf4, mul_one, Int.emod_emod]
      have : (q * ((f₂ : ℤ) ^ 2)) % 4 = q₁ % 4 := by omega
      omega
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ha_lt, hdvd_both, ?_⟩
    change q % 4 = 0 ∨ q % 4 = 1
    rw [hq_mod4]
    exact hp1.2.2
  · intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have h1a : p₁.1 < M₁ := (Finset.mem_range.mp (Finset.mem_filter.mp hp₁.1).1)
    have h1b : p₁.2 < M₂ := (Finset.mem_range.mp (Finset.mem_filter.mp hp₁.2).1)
    have h2a : p₂.1 < M₁ := (Finset.mem_range.mp (Finset.mem_filter.mp hp₂.1).1)
    have h2b : p₂.2 < M₂ := (Finset.mem_range.mp (Finset.mem_filter.mp hp₂.2).1)
    dsimp at hEq
    apply Prod.ext
    · rw [← crt_mod_left hc h1a, ← crt_mod_left hc h2a, hEq]
    · rw [← crt_mod_right hc h1b, ← crt_mod_right hc h2b, hEq]
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    let x₁ : ℕ := a % M₁
    let x₂ : ℕ := a % M₂
    have hx₁_lt : x₁ < M₁ := Nat.mod_lt a (Nat.pos_of_ne_zero hM₁_ne)
    have hx₂_lt : x₂ < M₂ := Nat.mod_lt a (Nat.pos_of_ne_zero hM₂_ne)
    have hc_eq : (Nat.chineseRemainder hc x₁ x₂).1 = a := by
      have hmeq : a ≡ (Nat.chineseRemainder hc x₁ x₂).1 [MOD M₁ * M₂] :=
        Nat.chineseRemainder_modEq_unique hc (Nat.mod_modEq a M₁).symm (Nat.mod_modEq a M₂).symm
      exact (hmeq.eq_of_lt_of_lt ha.1
        (Nat.chineseRemainder_lt_mul hc x₁ x₂ hM₁_ne hM₂_ne)).symm
    have hdvd1_a : (((2 ^ u : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      dvd_trans ⟨(f₂ : ℤ) ^ 2, by push_cast; ring⟩ ha.2.1
    have hdvd2_a : ((f₂ : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      dvd_trans ⟨((2 ^ u : ℕ) : ℤ) ^ 2, by push_cast; ring⟩ ha.2.1
    have hdvd1 : (((2 ^ u : ℕ) : ℤ) ^ 2) ∣ ((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₁) ⟨4 * 2 ^ v, by dsimp [M₁]; ring⟩
        (by dsimp [x₁]; rw [Nat.mod_mod])).mp hdvd1_a
    have hdvd2 : ((f₂ : ℤ) ^ 2) ∣ ((x₂ : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₂) ⟨l₂, by dsimp [M₂]; ring⟩
        (by dsimp [x₂]; rw [Nat.mod_mod])).mp hdvd2_a
    let q : ℤ := ((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2)
    let q₁ : ℤ := ((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)
    have hq_mod4 : q % 4 = q₁ % 4 := by
      have hM₁_dvd_sq : ((M₁ : ℤ)) ∣ (((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((x₁ : ℤ) ^ 2 - 4 * (n : ℤ))) := by
        have hM₁_dvd : ((M₁ : ℤ)) ∣ ((a : ℤ) - (x₁ : ℤ)) := by
          have hmeq : a ≡ x₁ [MOD M₁] := (Nat.mod_modEq a M₁).symm
          exact_mod_cast (Nat.modEq_iff_dvd.mp hmeq.symm)
        have : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((a : ℤ) - (x₁ : ℤ)) * ((a : ℤ) + (x₁ : ℤ)) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hM₁_dvd _
      obtain ⟨t, ht⟩ := hM₁_dvd_sq
      have hrel : q * ((f₂ : ℤ) ^ 2) - q₁ = ((4 * 2 ^ v : ℕ) : ℤ) * t := by
        have h2u_pos : (((2 ^ u : ℕ) : ℤ) ^ 2) ≠ 0 := by positivity
        apply mul_right_cancel₀ h2u_pos
        have hq_mul : q * ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) = (a : ℤ) ^ 2 - 4 * (n : ℤ) := by
          have : ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) = (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) := by
            push_cast; ring
          rw [mul_assoc, this]
          exact Int.ediv_mul_cancel ha.2.1
        have hq1_mul : q₁ * (((2 ^ u : ℕ) : ℤ) ^ 2) = (x₁ : ℤ) ^ 2 - 4 * (n : ℤ) :=
          Int.ediv_mul_cancel hdvd1
        have hM₁_eq : (M₁ : ℤ) = ((4 * 2 ^ v : ℕ) : ℤ) * (((2 ^ u : ℕ) : ℤ) ^ 2) := by
          dsimp [M₁]
        calc (q * ((f₂ : ℤ) ^ 2) - q₁) * (((2 ^ u : ℕ) : ℤ) ^ 2)
            = q * ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) -
                q₁ * (((2 ^ u : ℕ) : ℤ) ^ 2) := by ring
          _ = ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) := by
              rw [hq_mul, hq1_mul]
          _ = (M₁ : ℤ) * t := ht
          _ = ((4 * 2 ^ v : ℕ) : ℤ) * t * (((2 ^ u : ℕ) : ℤ) ^ 2) := by
              rw [hM₁_eq]; ring
      have h4 : (4 : ℤ) ∣ (q * ((f₂ : ℤ) ^ 2) - q₁) :=
        ⟨((2 ^ v : ℕ) : ℤ) * t, by rw [hrel]; push_cast; ring⟩
      obtain ⟨s, hs⟩ := h4
      have hf4 := odd_sq_mod_four hf₂
      have hqf : (q * ((f₂ : ℤ) ^ 2)) % 4 = q % 4 := by
        rw [Int.mul_emod, hf4, mul_one, Int.emod_emod]
      omega
    refine ⟨(x₁, x₂), ?_, hc_eq⟩
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hx₁_lt, hdvd1, ?_⟩
      change q₁ % 4 = 0 ∨ q₁ % 4 = 1
      rw [← hq_mod4]
      exact ha.2.2
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hx₂_lt, hdvd2⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range] at hp1 hp2
    let a : ℕ := (Nat.chineseRemainder hc p.1 p.2).1
    have hmod1 : a % M₁ = p.1 := crt_mod_left hc hp1.1
    have hmod2 : a % M₂ = p.2 := crt_mod_right hc hp2.1
    have hdvd1 : (((2 ^ u : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₁) ⟨4 * 2 ^ v, by dsimp [M₁]; ring⟩
        (by rw [hmod1, Nat.mod_eq_of_lt hp1.1])).mpr hp1.2.1
    have hdvd2 : ((f₂ : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₂) ⟨l₂, by dsimp [M₂]; ring⟩
        (by rw [hmod2, Nat.mod_eq_of_lt hp2.1])).mpr hp2.2
    have hcop_f : IsCoprime (((2 ^ u : ℕ) : ℤ) ^ 2) ((f₂ : ℤ) ^ 2) := by
      have h2f : Nat.Coprime 2 f₂ :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hf₂ with ⟨k, hk⟩; omega)
      exact Nat.Coprime.isCoprime ((h2f.pow_left u).pow 2 2)
    have hdvd_both : (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) := by
      have hmul_sq : (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) = (((2 ^ u : ℕ) : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) := by
        push_cast; ring
      rw [hmul_sq]
      exact hcop_f.mul_dvd hdvd1 hdvd2
    let q : ℤ := ((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2)
    let q₁ : ℤ := ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)
    let q₂ : ℤ := ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f₂ : ℤ) ^ 2)
    change kroneckerPos q₁ (2 ^ v) * jacobiSym q₂ l₂ = kroneckerPos q (2 ^ v * l₂)
    rw [kroneckerPos_two_pow_mul_odd q v l₂ hl₂,
      show 2 ^ v = 2 ^ v * 1 by omega,
      kroneckerPos_two_pow_mul_odd q₁ v 1 odd_one,
      jacobiSym.one_right, mul_one]
    congr 1
    · rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · have hM₁_dvd_sq : ((M₁ : ℤ)) ∣ (((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ))) := by
          have hM₁_dvd : ((M₁ : ℤ)) ∣ ((a : ℤ) - (p.1 : ℤ)) := by
            have hmeq : a ≡ p.1 [MOD M₁] := by rw [Nat.ModEq, hmod1, Nat.mod_eq_of_lt hp1.1]
            exact_mod_cast (Nat.modEq_iff_dvd.mp hmeq.symm)
          have : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) =
              ((a : ℤ) - (p.1 : ℤ)) * ((a : ℤ) + (p.1 : ℤ)) := by ring
          rw [this]
          exact dvd_mul_of_dvd_left hM₁_dvd _
        obtain ⟨t, ht⟩ := hM₁_dvd_sq
        have hrel : q * ((f₂ : ℤ) ^ 2) - q₁ = ((4 * 2 ^ v : ℕ) : ℤ) * t := by
          have h2u_pos : (((2 ^ u : ℕ) : ℤ) ^ 2) ≠ 0 := by positivity
          apply mul_right_cancel₀ h2u_pos
          have hq_mul : q * ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) = (a : ℤ) ^ 2 - 4 * (n : ℤ) := by
            have : ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) = (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) := by
              push_cast; ring
            rw [mul_assoc, this]
            exact Int.ediv_mul_cancel hdvd_both
          have hq1_mul : q₁ * (((2 ^ u : ℕ) : ℤ) ^ 2) = (p.1 : ℤ) ^ 2 - 4 * (n : ℤ) :=
            Int.ediv_mul_cancel hp1.2.1
          have hM₁_eq : (M₁ : ℤ) = ((4 * 2 ^ v : ℕ) : ℤ) * (((2 ^ u : ℕ) : ℤ) ^ 2) := by
            dsimp [M₁]
          calc (q * ((f₂ : ℤ) ^ 2) - q₁) * (((2 ^ u : ℕ) : ℤ) ^ 2)
              = q * ((f₂ : ℤ) ^ 2) * (((2 ^ u : ℕ) : ℤ) ^ 2) -
                  q₁ * (((2 ^ u : ℕ) : ℤ) ^ 2) := by ring
            _ = ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) := by
                rw [hq_mul, hq1_mul]
            _ = (M₁ : ℤ) * t := ht
            _ = ((4 * 2 ^ v : ℕ) : ℤ) * t * (((2 ^ u : ℕ) : ℤ) ^ 2) := by
                rw [hM₁_eq]; ring
        have h8 : (8 : ℤ) ∣ (q * ((f₂ : ℤ) ^ 2) - q₁) := by
          obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv0
          refine ⟨((2 ^ w : ℕ) : ℤ) * t, ?_⟩
          rw [hrel, pow_succ]
          push_cast; ring
        obtain ⟨s, hs⟩ := h8
        have hf8 := odd_sq_mod_eight hf₂
        have hqf : (q * ((f₂ : ℤ) ^ 2)) % 8 = q % 8 := by
          rw [Int.mul_emod, hf8, mul_one, Int.emod_emod]
        have hmod8 : q₁ % 8 = q % 8 := by omega
        rw [kroneckerTwo_mod_eight hmod8]
    · have hM₂_dvd_sq : ((M₂ : ℤ)) ∣ (((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ))) := by
        have hM₂_dvd : ((M₂ : ℤ)) ∣ ((a : ℤ) - (p.2 : ℤ)) := by
          have hmeq : a ≡ p.2 [MOD M₂] := by rw [Nat.ModEq, hmod2, Nat.mod_eq_of_lt hp2.1]
          exact_mod_cast (Nat.modEq_iff_dvd.mp hmeq.symm)
        have : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((a : ℤ) - (p.2 : ℤ)) * ((a : ℤ) + (p.2 : ℤ)) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hM₂_dvd _
      obtain ⟨t, ht⟩ := hM₂_dvd_sq
      have hrel : q * (((2 ^ u : ℕ) : ℤ) ^ 2) - q₂ = (l₂ : ℤ) * t := by
        have hf₂_pos : ((f₂ : ℤ) ^ 2) ≠ 0 := by
          have hf₂_ne : f₂ ≠ 0 := by rcases hf₂ with ⟨k, hk⟩; omega
          positivity
        apply mul_right_cancel₀ hf₂_pos
        have hq_mul : q * (((2 ^ u : ℕ) : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) = (a : ℤ) ^ 2 - 4 * (n : ℤ) := by
          have : (((2 ^ u : ℕ) : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) = (((2 ^ u * f₂ : ℕ) : ℤ) ^ 2) := by
            push_cast; ring
          rw [mul_assoc, this]
          exact Int.ediv_mul_cancel hdvd_both
        have hq2_mul : q₂ * ((f₂ : ℤ) ^ 2) = (p.2 : ℤ) ^ 2 - 4 * (n : ℤ) :=
          Int.ediv_mul_cancel hp2.2
        have hM₂_eq : (M₂ : ℤ) = (l₂ : ℤ) * ((f₂ : ℤ) ^ 2) := by dsimp [M₂]
        calc (q * (((2 ^ u : ℕ) : ℤ) ^ 2) - q₂) * ((f₂ : ℤ) ^ 2)
            = q * (((2 ^ u : ℕ) : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) - q₂ * ((f₂ : ℤ) ^ 2) := by ring
          _ = ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ)) := by
              rw [hq_mul, hq2_mul]
          _ = (M₂ : ℤ) * t := ht
          _ = (l₂ : ℤ) * t * ((f₂ : ℤ) ^ 2) := by rw [hM₂_eq]; ring
      have hmod_l₂ : (q * (((2 ^ u : ℕ) : ℤ) ^ 2)) % (l₂ : ℤ) = q₂ % (l₂ : ℤ) := by
        have : q * (((2 ^ u : ℕ) : ℤ) ^ 2) = q₂ + t * (l₂ : ℤ) := by linarith
        rw [this, Int.add_mul_emod_self_right]
      have hcop_2u_l₂ : (((2 ^ u : ℕ) : ℤ)).gcd l₂ = 1 := by
        have h2l : Nat.Coprime 2 l₂ :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hl₂ with ⟨k, hk⟩; omega)
        exact h2l.pow_left u
      rw [← jacobiSym.mod_left' hmod_l₂, jacobiSym.mul_left,
        jacobiSym.sq_one' hcop_2u_l₂, mul_one]

/-- Coprime multiplicativity of the odd-modulus character sum `klOdd`. -/
lemma klOdd_mul_coprime (l₁ f₁ l₂ f₂ n : ℕ)
    (hl₁ : l₁ ≠ 0) (hf₁ : f₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hc : Nat.Coprime (l₁ * f₁) (l₂ * f₂)) :
    klOdd (l₁ * l₂) (f₁ * f₂) n = klOdd l₁ f₁ n * klOdd l₂ f₂ n := by
  let M₁ : ℕ := l₁ * f₁ ^ 2
  let M₂ : ℕ := l₂ * f₂ ^ 2
  have hM₁_ne : M₁ ≠ 0 := mul_ne_zero hl₁ (pow_ne_zero 2 hf₁)
  have hM₂_ne : M₂ ≠ 0 := mul_ne_zero hl₂ (pow_ne_zero 2 hf₂)
  have hc_ll : Nat.Coprime l₁ l₂ := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).1
  have hc_lf : Nat.Coprime l₁ f₂ := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).2
  have hc_fl : Nat.Coprime f₁ l₂ := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).2).1
  have hc_ff : Nat.Coprime f₁ f₂ := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).2).2
  have hcM : Nat.Coprime M₁ M₂ := by
    dsimp [M₁, M₂]
    exact (hc_ll.mul_right (hc_lf.pow_right 2)).mul_left
      ((hc_fl.pow_left 2).mul_right (hc_ff.pow 2 2))
  have hM_prod : (l₁ * l₂) * (f₁ * f₂) ^ 2 = M₁ * M₂ := by dsimp [M₁, M₂]; ring
  unfold klOdd
  rw [hM_prod, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => (Nat.chineseRemainder hcM p.1 p.2).1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range] at hp1 hp2
    let a : ℕ := (Nat.chineseRemainder hcM p.1 p.2).1
    have hmod1 : a % M₁ = p.1 := crt_mod_left hcM hp1.1
    have hmod2 : a % M₂ = p.2 := crt_mod_right hcM hp2.1
    have hdvd1 : ((f₁ : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₁) ⟨l₁, by dsimp [M₁]; ring⟩
        (by rw [hmod1, Nat.mod_eq_of_lt hp1.1])).mpr hp1.2
    have hdvd2 : ((f₂ : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₂) ⟨l₂, by dsimp [M₂]; ring⟩
        (by rw [hmod2, Nat.mod_eq_of_lt hp2.1])).mpr hp2.2
    have hdvd_both : (((f₁ * f₂ : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) := by
      have : (((f₁ * f₂ : ℕ) : ℤ) ^ 2) = ((f₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) := by
        push_cast; ring
      rw [this]
      exact (Nat.Coprime.isCoprime (hc_ff.pow 2 2)).mul_dvd hdvd1 hdvd2
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.chineseRemainder_lt_mul hcM p.1 p.2 hM₁_ne hM₂_ne, hdvd_both⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have h1a : p₁.1 < M₁ := Finset.mem_range.mp (Finset.mem_filter.mp hp₁.1).1
    have h1b : p₁.2 < M₂ := Finset.mem_range.mp (Finset.mem_filter.mp hp₁.2).1
    have h2a : p₂.1 < M₁ := Finset.mem_range.mp (Finset.mem_filter.mp hp₂.1).1
    have h2b : p₂.2 < M₂ := Finset.mem_range.mp (Finset.mem_filter.mp hp₂.2).1
    dsimp at hEq
    apply Prod.ext
    · rw [← crt_mod_left hcM h1a, ← crt_mod_left hcM h2a, hEq]
    · rw [← crt_mod_right hcM h1b, ← crt_mod_right hcM h2b, hEq]
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    let x₁ : ℕ := a % M₁
    let x₂ : ℕ := a % M₂
    have hx₁_lt : x₁ < M₁ := Nat.mod_lt a (Nat.pos_of_ne_zero hM₁_ne)
    have hx₂_lt : x₂ < M₂ := Nat.mod_lt a (Nat.pos_of_ne_zero hM₂_ne)
    have hc_eq : (Nat.chineseRemainder hcM x₁ x₂).1 = a := by
      have hmeq : a ≡ (Nat.chineseRemainder hcM x₁ x₂).1 [MOD M₁ * M₂] :=
        Nat.chineseRemainder_modEq_unique hcM (Nat.mod_modEq a M₁).symm (Nat.mod_modEq a M₂).symm
      exact (hmeq.eq_of_lt_of_lt ha.1
        (Nat.chineseRemainder_lt_mul hcM x₁ x₂ hM₁_ne hM₂_ne)).symm
    have hdvd1 : ((f₁ : ℤ) ^ 2) ∣ ((x₁ : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₁) ⟨l₁, by dsimp [M₁]; ring⟩
        (by dsimp [x₁]; rw [Nat.mod_mod])).mp
        (dvd_trans ⟨(f₂ : ℤ) ^ 2, by push_cast; ring⟩ ha.2)
    have hdvd2 : ((f₂ : ℤ) ^ 2) ∣ ((x₂ : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₂) ⟨l₂, by dsimp [M₂]; ring⟩
        (by dsimp [x₂]; rw [Nat.mod_mod])).mp
        (dvd_trans ⟨(f₁ : ℤ) ^ 2, by push_cast; ring⟩ ha.2)
    refine ⟨(x₁, x₂), ?_, hc_eq⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_range, Finset.mem_range]
    exact ⟨⟨hx₁_lt, hdvd1⟩, ⟨hx₂_lt, hdvd2⟩⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range] at hp1 hp2
    let a : ℕ := (Nat.chineseRemainder hcM p.1 p.2).1
    have hmod1 : a % M₁ = p.1 := crt_mod_left hcM hp1.1
    have hmod2 : a % M₂ = p.2 := crt_mod_right hcM hp2.1
    have hdvd1 : ((f₁ : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₁) ⟨l₁, by dsimp [M₁]; ring⟩
        (by rw [hmod1, Nat.mod_eq_of_lt hp1.1])).mpr hp1.2
    have hdvd2 : ((f₂ : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      (int_sq_sub_dvd_iff_of_mod (M := M₂) ⟨l₂, by dsimp [M₂]; ring⟩
        (by rw [hmod2, Nat.mod_eq_of_lt hp2.1])).mpr hp2.2
    have hdvd_both : (((f₁ * f₂ : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) := by
      have : (((f₁ * f₂ : ℕ) : ℤ) ^ 2) = ((f₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) := by
        push_cast; ring
      rw [this]
      exact (Nat.Coprime.isCoprime (hc_ff.pow 2 2)).mul_dvd hdvd1 hdvd2
    let q : ℤ := ((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((f₁ * f₂ : ℕ) : ℤ) ^ 2)
    let q₁ : ℤ := ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f₁ : ℤ) ^ 2)
    let q₂ : ℤ := ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f₂ : ℤ) ^ 2)
    change jacobiSym q₁ l₁ * jacobiSym q₂ l₂ = jacobiSym q (l₁ * l₂)
    rw [jacobiSym.mul_right' q hl₁ hl₂]
    congr 1
    · have hM₁_dvd_sq : ((M₁ : ℤ)) ∣ (((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ))) := by
        have hM₁_dvd : ((M₁ : ℤ)) ∣ ((a : ℤ) - (p.1 : ℤ)) := by
          have hmeq : a ≡ p.1 [MOD M₁] := by rw [Nat.ModEq, hmod1, Nat.mod_eq_of_lt hp1.1]
          exact_mod_cast (Nat.modEq_iff_dvd.mp hmeq.symm)
        have : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((a : ℤ) - (p.1 : ℤ)) * ((a : ℤ) + (p.1 : ℤ)) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hM₁_dvd _
      obtain ⟨t, ht⟩ := hM₁_dvd_sq
      have hrel : q * ((f₂ : ℤ) ^ 2) - q₁ = (l₁ : ℤ) * t := by
        have hf₁_pos : ((f₁ : ℤ) ^ 2) ≠ 0 := by positivity
        apply mul_right_cancel₀ hf₁_pos
        have hq_mul : q * ((f₂ : ℤ) ^ 2) * ((f₁ : ℤ) ^ 2) = (a : ℤ) ^ 2 - 4 * (n : ℤ) := by
          have : ((f₂ : ℤ) ^ 2) * ((f₁ : ℤ) ^ 2) = (((f₁ * f₂ : ℕ) : ℤ) ^ 2) := by
            push_cast; ring
          rw [mul_assoc, this]
          exact Int.ediv_mul_cancel hdvd_both
        have hq1_mul : q₁ * ((f₁ : ℤ) ^ 2) = (p.1 : ℤ) ^ 2 - 4 * (n : ℤ) :=
          Int.ediv_mul_cancel hp1.2
        have hM₁_eq : (M₁ : ℤ) = (l₁ : ℤ) * ((f₁ : ℤ) ^ 2) := by dsimp [M₁]
        calc (q * ((f₂ : ℤ) ^ 2) - q₁) * ((f₁ : ℤ) ^ 2)
            = q * ((f₂ : ℤ) ^ 2) * ((f₁ : ℤ) ^ 2) - q₁ * ((f₁ : ℤ) ^ 2) := by ring
          _ = ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.1 : ℤ) ^ 2 - 4 * (n : ℤ)) := by
              rw [hq_mul, hq1_mul]
          _ = (M₁ : ℤ) * t := ht
          _ = (l₁ : ℤ) * t * ((f₁ : ℤ) ^ 2) := by rw [hM₁_eq]; ring
      have hmod : (q * ((f₂ : ℤ) ^ 2)) % (l₁ : ℤ) = q₁ % (l₁ : ℤ) := by
        have : q * ((f₂ : ℤ) ^ 2) = q₁ + t * (l₁ : ℤ) := by linarith
        rw [this, Int.add_mul_emod_self_right]
      have hcop : ((f₂ : ℤ)).gcd l₁ = 1 := hc_lf.symm
      rw [← jacobiSym.mod_left' hmod, jacobiSym.mul_left,
        jacobiSym.sq_one' hcop, mul_one]
    · have hM₂_dvd_sq : ((M₂ : ℤ)) ∣ (((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ))) := by
        have hM₂_dvd : ((M₂ : ℤ)) ∣ ((a : ℤ) - (p.2 : ℤ)) := by
          have hmeq : a ≡ p.2 [MOD M₂] := by rw [Nat.ModEq, hmod2, Nat.mod_eq_of_lt hp2.1]
          exact_mod_cast (Nat.modEq_iff_dvd.mp hmeq.symm)
        have : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((a : ℤ) - (p.2 : ℤ)) * ((a : ℤ) + (p.2 : ℤ)) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hM₂_dvd _
      obtain ⟨t, ht⟩ := hM₂_dvd_sq
      have hrel : q * ((f₁ : ℤ) ^ 2) - q₂ = (l₂ : ℤ) * t := by
        have hf₂_pos : ((f₂ : ℤ) ^ 2) ≠ 0 := by positivity
        apply mul_right_cancel₀ hf₂_pos
        have hq_mul : q * ((f₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) = (a : ℤ) ^ 2 - 4 * (n : ℤ) := by
          have : ((f₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) = (((f₁ * f₂ : ℕ) : ℤ) ^ 2) := by
            push_cast; ring
          rw [mul_assoc, this]
          exact Int.ediv_mul_cancel hdvd_both
        have hq2_mul : q₂ * ((f₂ : ℤ) ^ 2) = (p.2 : ℤ) ^ 2 - 4 * (n : ℤ) :=
          Int.ediv_mul_cancel hp2.2
        have hM₂_eq : (M₂ : ℤ) = (l₂ : ℤ) * ((f₂ : ℤ) ^ 2) := by dsimp [M₂]
        calc (q * ((f₁ : ℤ) ^ 2) - q₂) * ((f₂ : ℤ) ^ 2)
            = q * ((f₁ : ℤ) ^ 2) * ((f₂ : ℤ) ^ 2) - q₂ * ((f₂ : ℤ) ^ 2) := by ring
          _ = ((a : ℤ) ^ 2 - 4 * (n : ℤ)) - ((p.2 : ℤ) ^ 2 - 4 * (n : ℤ)) := by
              rw [hq_mul, hq2_mul]
          _ = (M₂ : ℤ) * t := ht
          _ = (l₂ : ℤ) * t * ((f₂ : ℤ) ^ 2) := by rw [hM₂_eq]; ring
      have hmod : (q * ((f₁ : ℤ) ^ 2)) % (l₂ : ℤ) = q₂ % (l₂ : ℤ) := by
        have : q * ((f₁ : ℤ) ^ 2) = q₂ + t * (l₂ : ℤ) := by linarith
        rw [this, Int.add_mul_emod_self_right]
      have hcop : ((f₁ : ℤ)).gcd l₂ = 1 := hc_fl
      rw [← jacobiSym.mod_left' hmod, jacobiSym.mul_left,
        jacobiSym.sq_one' hcop, mul_one]

/-- Count of square factors $g \ge 1$ with $g^2 \mid M$ and $(M / g^2) \mid n$. -/
def sqDivCount (n M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun g => g ^ 2 ∣ M ∧ (M / g ^ 2) ∣ n)).card

def localSqDivCount (μ ν : ℕ) : ℕ :=
  ((Finset.range (μ / 2 + 1)).filter (fun γ => μ - 2 * γ ≤ ν)).card

private lemma localSqDivCount_zero (μ : ℕ) :
    localSqDivCount μ 0 = if Even μ then 1 else 0 := by
  unfold localSqDivCount
  by_cases h : Even μ
  · rw [ite_eq_left h]
    rcases h with ⟨m, rfl⟩
    have heq : (Finset.range ((m + m) / 2 + 1)).filter (fun γ => m + m - 2 * γ ≤ 0) = {m} := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right h]
    rcases Nat.not_even_iff_odd.mp h with ⟨m, rfl⟩
    have heq : (Finset.range ((2 * m + 1) / 2 + 1)).filter
        (fun γ => 2 * m + 1 - 2 * γ ≤ 0) = ∅ := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [heq, Finset.card_empty]

private lemma localSqDivCount_one (μ : ℕ) :
    localSqDivCount μ 1 = 1 := by
  unfold localSqDivCount
  have heq : (Finset.range (μ / 2 + 1)).filter (fun γ => μ - 2 * γ ≤ 1) = {μ / 2} := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [heq, Finset.card_singleton]

private lemma localSqDivCount_add_two_lt {μ : ℕ} (hμ : μ < 2) (ν : ℕ) :
    localSqDivCount μ (ν + 2) = 1 := by
  unfold localSqDivCount
  have heq : (Finset.range (μ / 2 + 1)).filter (fun γ => μ - 2 * γ ≤ ν + 2) = {0} := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [heq, Finset.card_singleton]

private lemma localSqDivCount_add_two_ge {μ : ℕ} (hμ : 2 ≤ μ) (ν : ℕ) :
    localSqDivCount μ (ν + 2) = localSqDivCount (μ - 2) ν + 1 := by
  unfold localSqDivCount
  have hdiv : μ / 2 = (μ - 2) / 2 + 1 := by omega
  rw [hdiv, Finset.range_add_one, Finset.filter_insert]
  have htop : μ - 2 * ((μ - 2) / 2 + 1) ≤ ν + 2 := by omega
  rw [ite_eq_left htop, Finset.card_insert_of_notMem (by simp)]
  congr 1
  refine Finset.card_bij (fun γ _ => γ) ?_ (fun _ _ _ _ h => h) ?_
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_range] at hγ ⊢
    omega
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_range] at hγ
    exact ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hγ.1, by omega⟩, rfl⟩

lemma sqDivCount_prime_pow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (μ : ℕ) :
    sqDivCount n (p ^ μ) = localSqDivCount μ (n.factorization p) := by
  unfold sqDivCount localSqDivCount
  symm
  refine Finset.card_bij (fun γ _ => p ^ γ) ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hγ ⊢
    have h2γ : 2 * γ ≤ μ := by omega
    refine ⟨⟨Nat.one_le_pow γ p hp.pos, Nat.pow_le_pow_right hp.pos (by omega)⟩, ?_, ?_⟩
    · rw [← pow_mul, mul_comm]
      exact Nat.pow_dvd_pow p h2γ
    · have hquot : p ^ μ / (p ^ γ) ^ 2 = p ^ (μ - 2 * γ) := by
        rw [← pow_mul, mul_comm γ 2, Nat.pow_div h2γ hp.pos]
      rw [hquot]
      exact (hp.pow_dvd_iff_le_factorization hn).mpr hγ.2
  · intro γ₁ _ γ₂ _ hEq
    exact Nat.pow_right_injective hp.two_le hEq
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg
    have hg_dvd : g ∣ p ^ μ := dvd_trans ⟨g, by ring⟩ hg.2.1
    obtain ⟨γ, hγ_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    have h2γ : 2 * γ ≤ μ := by
      have : p ^ (2 * γ) ∣ p ^ μ := by
        rw [mul_comm, pow_mul]
        exact hg.2.1
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp this
    have hquot : p ^ μ / (p ^ γ) ^ 2 = p ^ (μ - 2 * γ) := by
      rw [← pow_mul, mul_comm γ 2, Nat.pow_div h2γ hp.pos]
    have hle_fac : μ - 2 * γ ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn).mp (hquot ▸ hg.2.2)
    exact ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle_fac⟩, rfl⟩

lemma sqDivCount_mul_coprime (n : ℕ) {M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hc : Nat.Coprime M₁ M₂) :
    sqDivCount n (M₁ * M₂) = sqDivCount n M₁ * sqDivCount n M₂ := by
  unfold sqDivCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun q _ => q.1 * q.2) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨⟨hg1_lo, hg1_hi⟩, hd1, hq1⟩, ⟨⟨hg2_lo, hg2_hi⟩, hd2, hq2⟩⟩ := hq
    refine ⟨⟨Nat.mul_pos hg1_lo hg2_lo, Nat.mul_le_mul hg1_hi hg2_hi⟩, ?_, ?_⟩
    · rw [mul_pow]
      exact mul_dvd_mul hd1 hd2
    · obtain ⟨e₁, he₁⟩ := hd1
      obtain ⟨e₂, he₂⟩ := hd2
      have hdiv1 : M₁ / q.1 ^ 2 = e₁ :=
        Nat.div_eq_of_eq_mul_right (pow_pos hg1_lo 2) he₁
      have hdiv2 : M₂ / q.2 ^ 2 = e₂ :=
        Nat.div_eq_of_eq_mul_right (pow_pos hg2_lo 2) he₂
      have hdiv12 : (M₁ * M₂) / (q.1 * q.2) ^ 2 = e₁ * e₂ := by
        apply Nat.div_eq_of_eq_mul_right (pow_pos (Nat.mul_pos hg1_lo hg2_lo) 2)
        rw [he₁, he₂]; ring
      rw [hdiv1] at hq1
      rw [hdiv2] at hq2
      rw [hdiv12]
      have hce : Nat.Coprime e₁ e₂ :=
        (hc.of_dvd_left ⟨q.1 ^ 2, by rw [he₁]; ring⟩).of_dvd_right
          ⟨q.2 ^ 2, by rw [he₂]; ring⟩
      exact hce.mul_dvd_of_dvd_of_dvd hq1 hq2
  · intro q₁ hq₁ q₂ hq₂ hEq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    have hd1a : q₁.1 ∣ M₁ := dvd_trans ⟨q₁.1, by ring⟩ hq₁.1.2.1
    have hd1b : q₁.2 ∣ M₂ := dvd_trans ⟨q₁.2, by ring⟩ hq₁.2.2.1
    have hd2a : q₂.1 ∣ M₁ := dvd_trans ⟨q₂.1, by ring⟩ hq₂.1.2.1
    have hd2b : q₂.2 ∣ M₂ := dvd_trans ⟨q₂.2, by ring⟩ hq₂.2.2.1
    have hgcd1 : ∀ {a b : ℕ}, a ∣ M₁ → b ∣ M₂ → Nat.gcd (a * b) M₁ = a := by
      intro a b ha hb
      have hcb : Nat.Coprime b M₁ := (hc.of_dvd_right hb).symm
      rw [mul_comm, hcb.gcd_mul_left_cancel, Nat.gcd_eq_left ha]
    have h1 : q₁.1 = q₂.1 := by
      rw [← hgcd1 hd1a hd1b, ← hgcd1 hd2a hd2b, hEq]
    have h2 : q₁.2 = q₂.2 := by
      rw [h1] at hEq
      exact Nat.eq_of_mul_eq_mul_left hq₂.1.1.1 hEq
    exact Prod.ext h1 h2
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg
    let g₁ : ℕ := Nat.gcd g M₁
    let g₂ : ℕ := Nat.gcd g M₂
    have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
    have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
    have hg_dvd : g ∣ M₁ * M₂ := dvd_trans ⟨g, by ring⟩ hg.2.1
    have hprod_g : g₁ * g₂ = g := by
      dsimp [g₁, g₂]
      rw [← hc.gcd_mul, Nat.gcd_eq_left hg_dvd]
    have hd1 : g₁ ^ 2 ∣ M₁ := by
      have h1 : g₁ ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left g M₁) 2
      have h2 : g₁ ^ 2 ∣ M₁ * M₂ := dvd_trans h1 hg.2.1
      have hc1 : Nat.Coprime (g₁ ^ 2) M₂ :=
        (hc.of_dvd_left (Nat.gcd_dvd_right g M₁)).pow_left 2
      exact hc1.dvd_of_dvd_mul_right h2
    have hd2 : g₂ ^ 2 ∣ M₂ := by
      have h1 : g₂ ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left g M₂) 2
      have h2 : g₂ ^ 2 ∣ M₁ * M₂ := dvd_trans h1 hg.2.1
      have hc2 : Nat.Coprime (g₂ ^ 2) M₁ :=
        ((hc.of_dvd_right (Nat.gcd_dvd_right g M₂)).symm).pow_left 2
      exact hc2.dvd_of_dvd_mul_left h2
    obtain ⟨e₁, he₁⟩ := hd1
    obtain ⟨e₂, he₂⟩ := hd2
    have hdiv1 : M₁ / g₁ ^ 2 = e₁ := Nat.div_eq_of_eq_mul_right (pow_pos hg₁_pos 2) he₁
    have hdiv2 : M₂ / g₂ ^ 2 = e₂ := Nat.div_eq_of_eq_mul_right (pow_pos hg₂_pos 2) he₂
    have hdiv12 : (M₁ * M₂) / g ^ 2 = e₁ * e₂ := by
      apply Nat.div_eq_of_eq_mul_right (pow_pos hg.1.1 2)
      rw [← hprod_g, he₁, he₂]; ring
    have he12_dvd : e₁ * e₂ ∣ n := hdiv12 ▸ hg.2.2
    refine ⟨(g₁, g₂), ?_, hprod_g⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨hg₁_pos, Nat.le_of_dvd hM₁ (Nat.gcd_dvd_right g M₁)⟩,
        ⟨e₁, he₁⟩, hdiv1.symm ▸ dvd_trans ⟨e₂, rfl⟩ he12_dvd⟩,
      ⟨⟨hg₂_pos, Nat.le_of_dvd hM₂ (Nat.gcd_dvd_right g M₂)⟩,
        ⟨e₂, he₂⟩, hdiv2.symm ▸ dvd_trans ⟨e₁, mul_comm e₁ e₂⟩ he12_dvd⟩⟩

/-! ### Odd Prime-Power Evaluation of `klOdd` via Zero-Hensel Diagonal Telescoping -/

private lemma zmod_two_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact hp.1.ne_one h1
  · exact hp2 h2

private lemma sum_quadraticChar_sq_sub (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (c : ZMod p) (hc : c ≠ 0) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c)) = -1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hringChar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hfiber : ∀ y : ZMod p,
      ((((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = y)).card : ℕ) : ℤ) =
        1 + quadraticChar (ZMod p) y := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [quadraticChar_zero, add_zero]
      have hset : (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = 0) = {0} := by
        ext u
        simp
      rw [hset, Finset.card_singleton]
      rfl
    · by_cases hsq : IsSquare y
      · rw [(quadraticChar_one_iff_isSquare hy0).mpr hsq]
        rcases hsq with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hr; exact hy0 hr
        have hne_neg : r ≠ -r := by
          intro hEq
          have h2r : (2 : ZMod p) * r = 0 := by linear_combination hEq
          exact (mul_ne_zero h2ne hr0) h2r
        have hset : (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = y) = {r, -r} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [hr, ← sq r, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hne_neg]
        norm_num
      · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
        have hset : (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = y) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hu
          exact hsq ⟨u, by rw [← sq]; exact hu.symm⟩
        rw [hset, Finset.card_empty]
        norm_num
  have htotal_pair :
      (((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun q => q.2 ^ 2 = q.1 ^ 2 - c)).card : ℤ) = (p : ℤ) - 1 := by
    have hcard :
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun q => q.2 ^ 2 = q.1 ^ 2 - c)).card =
        ((Finset.univ : Finset (ZMod p)).erase 0).card := by
      refine Finset.card_bij
        (fun q _ => q.2 - q.1) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at hq ⊢
        refine ⟨?_, trivial⟩
        intro hsub0
        have hprod : (q.2 - q.1) * (q.2 + q.1) = -c := by linear_combination hq
        rw [hsub0, zero_mul] at hprod
        exact hc (neg_eq_zero.mp hprod.symm)
      · intro q₁ hq₁ q₂ hq₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        have hs_ne : q₁.2 - q₁.1 ≠ 0 := by
          intro h0
          have hprod : (q₁.2 - q₁.1) * (q₁.2 + q₁.1) = -c := by linear_combination hq₁
          rw [h0, zero_mul] at hprod
          exact hc (neg_eq_zero.mp hprod.symm)
        have hprod1 : (q₁.2 - q₁.1) * (q₁.2 + q₁.1) = -c := by linear_combination hq₁
        have hprod2 : (q₁.2 - q₁.1) * (q₂.2 + q₂.1) = -c := by
          rw [hEq]; linear_combination hq₂
        have hsum_eq : q₁.2 + q₁.1 = q₂.2 + q₂.1 :=
          mul_left_cancel₀ hs_ne (hprod1.trans hprod2.symm)
        have h2x : (2 : ZMod p) * q₁.1 = (2 : ZMod p) * q₂.1 := by
          linear_combination hsum_eq - hEq
        have h2u : (2 : ZMod p) * q₁.2 = (2 : ZMod p) * q₂.2 := by
          linear_combination hsum_eq + hEq
        exact Prod.ext (mul_left_cancel₀ h2ne h2x) (mul_left_cancel₀ h2ne h2u)
      · intro s hs
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
        let t : ZMod p := (-c) * s⁻¹
        let x : ZMod p := (t - s) * (2 : ZMod p)⁻¹
        let u : ZMod p := (t + s) * (2 : ZMod p)⁻¹
        have hu_sub_x : u - x = s := by
          dsimp [u, x]
          have : (t + s) * (2 : ZMod p)⁻¹ - (t - s) * (2 : ZMod p)⁻¹ =
              s * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ h2ne, mul_one]
        have hu_add_x : u + x = t := by
          dsimp [u, x]
          have : (t + s) * (2 : ZMod p)⁻¹ + (t - s) * (2 : ZMod p)⁻¹ =
              t * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ h2ne, mul_one]
        have hst : s * t = -c := by
          dsimp [t]
          rw [mul_comm (-c) s⁻¹, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
        refine ⟨(x, u), ?_, hu_sub_x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiff : u ^ 2 - x ^ 2 = (u - x) * (u + x) := by ring
        linear_combination hdiff + (by rw [hu_sub_x, hu_add_x]; exact hst : (u - x) * (u + x) = -c)
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
    have hp1 : 1 ≤ p := hp.1.pos
    omega
  have hsum_card :
      (∑ x : ZMod p,
        ((((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = x ^ 2 - c)).card : ℕ) : ℤ)) =
      (((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun q => q.2 ^ 2 = q.1 ^ 2 - c)).card : ℤ) := by
    rw [← Nat.cast_sum]
    congr 1
    have hprod_eq : (Finset.univ : Finset (ZMod p × ZMod p)) =
        (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      ext q; simp
    rw [hprod_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  have hsum_rhs :
      (∑ x : ZMod p, (1 + quadraticChar (ZMod p) (x ^ 2 - c))) =
        (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p,
      nsmul_eq_mul, mul_one]
  have hEq : (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) = (p : ℤ) - 1 := by
    rw [← hsum_rhs, ← htotal_pair, ← hsum_card]
    exact Finset.sum_congr rfl (fun x _ => (hfiber (x ^ 2 - c)).symm)
  linarith

private lemma linear_congruence_unique_mod_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (q₀ x₀ : ℤ) (hx₀ : ¬ ((p : ℤ) ∣ x₀)) :
    ((Finset.range p).filter (fun y : ℕ => (p : ℤ) ∣ (q₀ + 2 * x₀ * (y : ℤ)))).card = 1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hx₀_ne : (x₀ : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let m : ZMod p := 2 * (x₀ : ZMod p)
  have hm_ne : m ≠ 0 := mul_ne_zero h2ne hx₀_ne
  let y_sol : ℕ := (-(q₀ : ZMod p) * m⁻¹).val
  have heq : (Finset.range p).filter (fun y : ℕ => (p : ℤ) ∣ (q₀ + 2 * x₀ * (y : ℤ))) =
      {y_sol} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨hy_lt, h0⟩
      push_cast at h0
      have hmy : m * (y : ZMod p) = -(q₀ : ZMod p) := by
        dsimp [m]; linear_combination h0
      have hy_zmod : (y : ZMod p) = -(q₀ : ZMod p) * m⁻¹ := by
        calc (y : ZMod p) = m⁻¹ * (m * (y : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
          _ = -(q₀ : ZMod p) * m⁻¹ := by rw [hmy, mul_comm]
      have hval := congrArg ZMod.val hy_zmod
      rwa [ZMod.val_natCast_of_lt hy_lt] at hval
    · rintro rfl
      refine ⟨ZMod.val_lt _, ?_⟩
      push_cast
      dsimp [y_sol]
      rw [ZMod.natCast_zmod_val]
      have : (2 : ZMod p) * (x₀ : ZMod p) * (-(q₀ : ZMod p) * m⁻¹) =
          -(q₀ : ZMod p) * (m * m⁻¹) := by dsimp [m]; ring
      rw [this, mul_inv_cancel₀ hm_ne, mul_one, add_neg_cancel]
  rw [heq, Finset.card_singleton]

private lemma linear_jacobiSym_sum_zero_mod_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (q₀ x₀ : ℤ) (hx₀ : ¬ ((p : ℤ) ∣ x₀)) :
    (∑ y ∈ Finset.range p, jacobiSym (q₀ + 2 * x₀ * (y : ℤ)) p) = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hx₀_ne : (x₀ : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let m : ZMod p := 2 * (x₀ : ZMod p)
  have hm_ne : m ≠ 0 := mul_ne_zero h2ne hx₀_ne
  have hringChar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]; exact hp2
  have hbij :
      (∑ y ∈ Finset.range p, jacobiSym (q₀ + 2 * x₀ * (y : ℤ)) p) =
      ∑ w ∈ (Finset.univ : Finset (ZMod p)), quadraticChar (ZMod p) w := by
    refine Finset.sum_nbij (fun y => (q₀ : ZMod p) + m * (y : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ hEq
      rw [Finset.mem_coe, Finset.mem_range] at hy₁ hy₂
      dsimp at hEq
      have hm_eq : m * (y₁ : ZMod p) = m * (y₂ : ZMod p) := add_left_cancel hEq
      have hy_eq : (y₁ : ZMod p) = (y₂ : ZMod p) := mul_left_cancel₀ hm_ne hm_eq
      have hval := congrArg ZMod.val hy_eq
      rwa [ZMod.val_natCast_of_lt hy₁, ZMod.val_natCast_of_lt hy₂] at hval
    · intro w _
      let z : ZMod p := m⁻¹ * (w - (q₀ : ZMod p))
      refine ⟨z.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt z)), ?_⟩
      dsimp
      rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, add_sub_cancel]
    · intro y _
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      unfold legendreSym
      congr 1
      push_cast
      dsimp [m]
  rw [hbij]
  exact quadraticChar_sum_zero hringChar

private lemma jacobiSym_prime_eq_zero_iff {p : ℕ} [Fact p.Prime] (a : ℤ) :
    jacobiSym a p = 0 ↔ (p : ℤ) ∣ a := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  unfold legendreSym
  rw [quadraticChar_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma jacobiSym_prime_even_pow {p : ℕ} [Fact p.Prime] (a : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    jacobiSym a (p ^ (2 * t)) = if (p : ℤ) ∣ a then 0 else 1 := by
  rw [jacobiSym.pow_right]
  by_cases h : (p : ℤ) ∣ a
  · rw [ite_eq_left h, (jacobiSym_prime_eq_zero_iff a).mpr h, zero_pow (by omega)]
  · rw [ite_eq_right h]
    have hne : jacobiSym a p ≠ 0 := fun h0 => h ((jacobiSym_prime_eq_zero_iff a).mp h0)
    rcases jacobiSym.trichotomy a p with h0 | h1 | hm1
    · exact absurd h0 hne
    · rw [h1, one_pow]
    · rw [hm1, pow_mul, neg_one_sq, one_pow]

private lemma jacobiSym_prime_odd_pow (p : ℕ) (a : ℤ) (t : ℕ) :
    jacobiSym a (p ^ (2 * t + 1)) = jacobiSym a p := by
  rw [jacobiSym.pow_right]
  rcases jacobiSym.trichotomy a p with h0 | h1 | hm1
  · rw [h0, zero_pow (by omega)]
  · rw [h1, one_pow]
  · rw [hm1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

lemma klOdd_one_one (n : ℕ) : klOdd 1 1 n = 1 := by
  unfold klOdd
  have hset : (Finset.range (1 * 1 ^ 2)).filter
      (fun x : ℕ => ((1 : ℕ) : ℤ) ^ 2 ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, _⟩; omega
    · rintro rfl; exact ⟨by norm_num, one_dvd _⟩
  rw [hset, Finset.sum_singleton, jacobiSym.one_right]

private lemma card_sq_sub_dvd_mul (B d n : ℕ) (hd : 1 ≤ d) :
    ((Finset.range (B * d)).filter
        (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card =
      B * ((Finset.range d).filter
        (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card := by
  have hcard :
      ((Finset.range (B * d)).filter
          (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card =
        ((Finset.range B) ×ˢ ((Finset.range d).filter
          (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))))).card := by
    symm
    refine Finset.card_bij (fun qr _ => qr.1 * d + qr.2) ?_ ?_ ?_
    · intro qr hqr
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr ⊢
      obtain ⟨hq, hr_lt, hr_dvd⟩ := hqr
      refine ⟨?_, ?_⟩
      · calc qr.1 * d + qr.2 < qr.1 * d + d := Nat.add_lt_add_left hr_lt _
          _ = (qr.1 + 1) * d := by ring
          _ ≤ B * d := Nat.mul_le_mul_right d hq
      · have hdiff : (((qr.1 * d + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) +
              (d : ℤ) * ((qr.1 : ℤ) ^ 2 * (d : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ)) := by
          push_cast; ring
        rw [hdiff]
        exact dvd_add hr_dvd (dvd_mul_right _ _)
    · intro qr₁ hqr₁ qr₂ hqr₂ hEq
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr₁ hqr₂
      have hmod := congrArg (· % d) hEq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hqr₁.2.1, Nat.mod_eq_of_lt hqr₂.2.1] at hmod
      have hmul : qr₁.1 * d = qr₂.1 * d := by omega
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hd hmul) hmod
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      let q := x / d
      let r := x % d
      have hr_lt : r < d := Nat.mod_lt x hd
      have hq_lt : q < B := (Nat.div_lt_iff_lt_mul hd).mpr hx.1
      have hdecomp : q * d + r = x := by
        dsimp [q, r]
        rw [mul_comm, Nat.div_add_mod]
      have hr_dvd : (d : ℤ) ∣ ((r : ℤ) ^ 2 - 4 * (n : ℤ)) := by
        have hdiff : ((x : ℤ) ^ 2 - 4 * (n : ℤ)) -
            (d : ℤ) * ((q : ℤ) ^ 2 * (d : ℤ) + 2 * (q : ℤ) * (r : ℤ)) =
            ((r : ℤ) ^ 2 - 4 * (n : ℤ)) := by
          rw [← hdecomp]; push_cast; ring
        rw [← hdiff]
        exact dvd_sub hx.2 (dvd_mul_right _ _)
      exact ⟨(q, r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_dvd⟩⟩, hdecomp⟩
  rw [hcard, Finset.card_product, Finset.card_range]

private lemma not_prime_dvd_of_sq_sub_dvd {p n x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : ¬ (p ∣ n)) (hdvd : (p : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) :
    ¬ ((p : ℤ) ∣ (x : ℤ)) := by
  intro hpx
  have hpx_sq : (p : ℤ) ∣ ((x : ℤ) ^ 2) := by
    rw [sq]; exact dvd_mul_of_dvd_left hpx _
  have hp4n : (p : ℤ) ∣ (4 * (n : ℤ)) := by
    have := dvd_sub hpx_sq hdvd
    simpa using this
  have hp4n_nat : p ∣ 4 * n := by exact_mod_cast hp4n
  rcases hp.dvd_mul.mp hp4n_nat with hp4 | hpn'
  · have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2' with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  · exact hpn hpn'

private lemma card_sq_sub_prime_pow_eq_one {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpn : ¬ (p ∣ n)) :
    ∀ {r : ℕ}, 1 ≤ r →
      ((Finset.range (p ^ r)).filter
          (fun x : ℕ => ((p ^ r : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card =
        ((Finset.range p).filter
          (fun x : ℕ => (p : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [← ih]
    let S_r := (Finset.range (p ^ r)).filter
      (fun x : ℕ => ((p ^ r : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))
    let S_succ := (Finset.range (p ^ (r + 1))).filter
      (fun x : ℕ => ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))
    let F : ℕ → Finset ℕ := fun x₀ =>
      ((Finset.range p).filter (fun y : ℕ =>
        (p : ℤ) ∣ ((((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) / ((p ^ r : ℕ) : ℤ)) +
          2 * (x₀ : ℤ) * (y : ℤ)))).image (fun y => x₀ + p ^ r * y)
    have hpr_pos : 0 < p ^ r := pow_pos hp.1.pos r
    have hEq_set : S_succ = S_r.biUnion F := by
      ext x
      simp only [S_succ, S_r, F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨hx_lt, hdvd⟩
        let x₀ := x % (p ^ r)
        let y := x / (p ^ r)
        have hx₀_lt : x₀ < p ^ r := Nat.mod_lt x hpr_pos
        have hy_lt : y < p := by
          dsimp [y]
          rw [Nat.div_lt_iff_lt_mul hpr_pos, mul_comm, ← pow_succ]
          exact hx_lt
        have hx_eq : x₀ + p ^ r * y = x := by
          dsimp [x₀, y]
          rw [add_comm, Nat.div_add_mod]
        have hpr_dvd_x : ((p ^ r : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) :=
          dvd_trans ⟨(p : ℤ), by rw [pow_succ]; push_cast; ring⟩ hdvd
        have hpr_dvd_x₀ : ((p ^ r : ℕ) : ℤ) ∣ ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) := by
          have hdiff : ((x : ℤ) ^ 2 - 4 * (n : ℤ)) -
              ((p ^ r : ℕ) : ℤ) * (2 * (x₀ : ℤ) * (y : ℤ) +
                ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2) =
              ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) := by
            rw [← hx_eq]; push_cast; ring
          rw [← hdiff]
          exact dvd_sub hpr_dvd_x (dvd_mul_right _ _)
        let q₀ : ℤ := ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) / ((p ^ r : ℕ) : ℤ)
        have hq₀ : ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) = ((p ^ r : ℕ) : ℤ) * q₀ :=
          (Int.mul_ediv_cancel' hpr_dvd_x₀).symm
        have hx_sq : ((x : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((p ^ r : ℕ) : ℤ) *
              (q₀ + 2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2) := by
          rw [← hx_eq]
          have : ((x₀ + p ^ r * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ) =
              ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) +
                ((p ^ r : ℕ) : ℤ) *
                  (2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2) := by
            push_cast; ring
          rw [this, hq₀]; ring
        have hp_dvd_inner :
            (p : ℤ) ∣ (q₀ + 2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2) := by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨k, ?_⟩
          have hpr_ne : ((p ^ r : ℕ) : ℤ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hpr_ne
          calc ((p ^ r : ℕ) : ℤ) *
                (q₀ + 2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2)
              = (x : ℤ) ^ 2 - 4 * (n : ℤ) := hx_sq.symm
            _ = ((p ^ (r + 1) : ℕ) : ℤ) * k := hk
            _ = ((p ^ r : ℕ) : ℤ) * ((p : ℤ) * k) := by rw [pow_succ]; push_cast; ring
        have hp_dvd_pr : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2 := by
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          exact ⟨((p ^ r' : ℕ) : ℤ) * (y : ℤ) ^ 2, by rw [pow_succ]; push_cast; ring⟩
        have hp_dvd_lin : (p : ℤ) ∣ (q₀ + 2 * (x₀ : ℤ) * (y : ℤ)) := by
          have := dvd_sub hp_dvd_inner hp_dvd_pr
          simpa using this
        exact ⟨x₀, ⟨hx₀_lt, hpr_dvd_x₀⟩, y, ⟨hy_lt, hp_dvd_lin⟩, hx_eq⟩
      · rintro ⟨x₀, ⟨hx₀_lt, hpr_dvd_x₀⟩, y, ⟨hy_lt, hp_dvd_lin⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · calc x₀ + p ^ r * y < p ^ r + p ^ r * y := Nat.add_lt_add_right hx₀_lt _
            _ = p ^ r * (y + 1) := by ring
            _ ≤ p ^ r * p := Nat.mul_le_mul_left _ hy_lt
            _ = p ^ (r + 1) := (pow_succ p r).symm
        · let q₀ : ℤ := ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) / ((p ^ r : ℕ) : ℤ)
          have hq₀ : ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) = ((p ^ r : ℕ) : ℤ) * q₀ :=
            (Int.mul_ediv_cancel' hpr_dvd_x₀).symm
          have hp_dvd_pr : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2 := by
            obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
            exact ⟨((p ^ r' : ℕ) : ℤ) * (y : ℤ) ^ 2, by rw [pow_succ]; push_cast; ring⟩
          obtain ⟨t, ht⟩ := dvd_add hp_dvd_lin hp_dvd_pr
          refine ⟨t, ?_⟩
          calc ((x₀ + p ^ r * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)
              = ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) +
                  ((p ^ r : ℕ) : ℤ) *
                    (2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2) := by
                push_cast; ring
            _ = ((p ^ r : ℕ) : ℤ) *
                  ((q₀ + 2 * (x₀ : ℤ) * (y : ℤ)) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2) := by
                rw [hq₀]; ring
            _ = ((p ^ r : ℕ) : ℤ) * ((p : ℤ) * t) := by rw [ht]
            _ = ((p ^ (r + 1) : ℕ) : ℤ) * t := by rw [pow_succ]; push_cast; ring
    have hdisj : (S_r : Set ℕ).PairwiseDisjoint F := by
      intro x₁ hx₁ x₂ hx₂ hne
      change Disjoint (F x₁) (F x₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hz₁ hz₂
      obtain ⟨y₁, _, heq₁⟩ := hz₁
      obtain ⟨y₂, _, heq₂⟩ := hz₂
      have hx₁_lt : x₁ < p ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
      have hx₂_lt : x₂ < p ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
      have hmod := congrArg (· % (p ^ r)) (heq₁.trans heq₂.symm)
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx₁_lt, Nat.mod_eq_of_lt hx₂_lt] at hmod
      exact hne hmod
    change S_succ.card = S_r.card
    rw [hEq_set, Finset.card_biUnion hdisj]
    have hF_card : ∀ x₀ ∈ S_r, (F x₀).card = 1 := by
      intro x₀ hx₀
      simp only [S_r, Finset.mem_filter, Finset.mem_range] at hx₀
      dsimp [F]
      rw [Finset.card_image_of_injective _ (fun y₁ y₂ h =>
        Nat.eq_of_mul_eq_mul_left hpr_pos (Nat.add_left_cancel h))]
      have hp_dvd_x₀ : (p : ℤ) ∣ ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) := by
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        exact dvd_trans ⟨((p ^ r' : ℕ) : ℤ), by rw [Nat.succ_eq_add_one, pow_succ]; push_cast; ring⟩ hx₀.2
      have hnx₀ : ¬ ((p : ℤ) ∣ (x₀ : ℤ)) :=
        not_prime_dvd_of_sq_sub_dvd hp.1 hp2 hpn hp_dvd_x₀
      exact linear_congruence_unique_mod_prime hp2 _ _ hnx₀
    rw [Finset.sum_congr rfl hF_card, Finset.sum_const, smul_eq_mul, mul_one]

private lemma klOdd_prime_odd_pow (p t f n : ℕ) (hp : 1 ≤ p) (hf : 1 ≤ f) :
    klOdd (p ^ (2 * t + 1)) f n = ((p ^ (2 * t) : ℕ) : ℤ) * klOdd p f n := by
  unfold klOdd
  let B : ℕ := p ^ (2 * t)
  let M : ℕ := p * f ^ 2
  have hM_pos : 1 ≤ M := Nat.mul_pos hp (pow_pos hf 2)
  have hf_int_pos : (0 : ℤ) < (f : ℤ) := Nat.cast_pos.mpr hf
  have hf2_ne : ((f : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos hf_int_pos)
  have hrange : p ^ (2 * t + 1) * f ^ 2 = B * M := by
    dsimp [B, M]; rw [pow_succ]; ring
  rw [hrange]
  have hrhs :
      ((B : ℤ) *
        ∑ x ∈ (Finset.range M).filter
            (fun x : ℕ => ((f : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))),
          jacobiSym (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) p) =
      ∑ qr ∈ (Finset.range B) ×ˢ
          ((Finset.range M).filter
            (fun x : ℕ => ((f : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))),
        jacobiSym (((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) p := by
    rw [Finset.sum_product]; dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs]
  symm
  refine Finset.sum_nbij (fun qr : ℕ × ℕ => qr.1 * M + qr.2) ?_ ?_ ?_ ?_
  · intro qr hqr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr ⊢
    obtain ⟨hq, hr_lt, hr_dvd⟩ := hqr
    refine ⟨?_, ?_⟩
    · calc qr.1 * M + qr.2 < qr.1 * M + M := Nat.add_lt_add_left hr_lt _
        _ = (qr.1 + 1) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M hq
    · have hdiff : (((qr.1 * M + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) =
          ((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) +
            ((f : ℤ) ^ 2) * ((p : ℤ) *
              ((qr.1 : ℤ) ^ 2 * (M : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ))) := by
        dsimp [M]; ring
      rw [hdiff]
      exact dvd_add hr_dvd (dvd_mul_right _ _)
  · intro qr₁ hqr₁ qr₂ hqr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr₁ hqr₂
    dsimp at hEq
    have hmod := congrArg (· % M) hEq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hqr₁.2.1, Nat.mod_eq_of_lt hqr₂.2.1] at hmod
    have hmul : qr₁.1 * M = qr₂.1 * M := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hM_pos hmul) hmod
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    let q := x / M
    let r := x % M
    have hr_lt : r < M := Nat.mod_lt x hM_pos
    have hq_lt : q < B := (Nat.div_lt_iff_lt_mul hM_pos).mpr hx.1
    have hdecomp : q * M + r = x := by
      dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
    have hr_dvd : ((f : ℤ) ^ 2) ∣ ((r : ℤ) ^ 2 - 4 * (n : ℤ)) := by
      have hdiff : ((x : ℤ) ^ 2 - 4 * (n : ℤ)) -
          ((f : ℤ) ^ 2) * ((p : ℤ) *
            ((q : ℤ) ^ 2 * (M : ℤ) + 2 * (q : ℤ) * (r : ℤ))) =
          ((r : ℤ) ^ 2 - 4 * (n : ℤ)) := by
        rw [← hdecomp]; dsimp [M]; ring
      rw [← hdiff]
      exact dvd_sub hx.2 (dvd_mul_right _ _)
    exact ⟨(q, r), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_dvd⟩⟩), hdecomp⟩
  · intro qr _
    rw [jacobiSym_prime_odd_pow]
    have hdiff : (((qr.1 * M + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) =
        ((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) +
          ((p : ℤ) * ((qr.1 : ℤ) ^ 2 * (M : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ))) *
            ((f : ℤ) ^ 2) := by
      dsimp [M]; ring
    have hquot : (((qr.1 * M + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2) =
        (((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) +
          ((qr.1 : ℤ) ^ 2 * (M : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ)) * (p : ℤ) := by
      rw [hdiff, Int.add_mul_ediv_right _ _ hf2_ne]
      ring
    apply jacobiSym.mod_left'
    rw [hquot, Int.add_mul_emod_self_right]

private lemma klOdd_prime_one_unramified {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpn : ¬ (p ∣ n)) :
    klOdd p 1 n = -1 := by
  unfold klOdd
  have hfilt : (Finset.range (p * 1 ^ 2)).filter
      (fun x : ℕ => ((1 : ℕ) : ℤ) ^ 2 ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) = Finset.range p := by
    ext x
    simp
  rw [hfilt]
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hn_ne : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hc_ne : (4 * (n : ZMod p)) ≠ 0 := by
    have h4 : (4 : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by norm_num
    rw [h4, mul_assoc]
    exact mul_ne_zero h2ne (mul_ne_zero h2ne hn_ne)
  have hbij :
      (∑ x ∈ Finset.range p, jacobiSym (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) p) =
      ∑ u ∈ (Finset.univ : Finset (ZMod p)), quadraticChar (ZMod p) (u ^ 2 - 4 * (n : ZMod p)) := by
    refine Finset.sum_nbij (fun x : ℕ => (x : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ hEq
      rw [Finset.mem_coe, Finset.mem_range] at hx₁ hx₂
      have hval := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hx₂] at hval
    · intro u _
      exact ⟨u.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt u)),
        ZMod.natCast_zmod_val u⟩
    · intro x _
      have hdiv1 : (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) =
          (x : ℤ) ^ 2 - 4 * (n : ℤ) := by norm_num
      rw [hdiv1, ← jacobiSym.legendreSym.to_jacobiSym]
      unfold legendreSym
      congr 1
      push_cast
      ring
  rw [hbij]
  exact sum_quadraticChar_sq_sub p hp2 (4 * (n : ZMod p)) hc_ne

private lemma klOdd_prime_pow_unramified_pos {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpn : ¬ (p ∣ n)) {a : ℕ} (ha : 1 ≤ a) :
    klOdd p (p ^ a) n = 0 := by
  unfold klOdd
  let P2 : ℕ := (p ^ a) ^ 2
  have hP2_pos : 1 ≤ P2 := pow_pos (pow_pos hp.1.pos a) 2
  have hP2_int_pos : (0 : ℤ) < (P2 : ℤ) := Nat.cast_pos.mpr hP2_pos
  have hP2_ne : (P2 : ℤ) ≠ 0 := ne_of_gt hP2_int_pos
  let S₀ := (Finset.range P2).filter
    (fun x₀ : ℕ => (P2 : ℤ) ∣ ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)))
  have hrange : p * (p ^ a) ^ 2 = p * P2 := rfl
  have hEq :
      (∑ x ∈ (Finset.range (p * P2)).filter
          (fun x : ℕ => (P2 : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))),
        jacobiSym (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (P2 : ℤ)) p) =
      ∑ yx ∈ (Finset.range p) ×ˢ S₀,
        jacobiSym (((((yx.1 * P2 + yx.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (P2 : ℤ))) p := by
    symm
    refine Finset.sum_nbij (fun yx : ℕ × ℕ => yx.1 * P2 + yx.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro yx hyx
      simp only [S₀, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hyx ⊢
      obtain ⟨hy_lt, hx₀_lt, hx₀_dvd⟩ := hyx
      refine ⟨?_, ?_⟩
      · calc yx.1 * P2 + yx.2 < yx.1 * P2 + P2 := Nat.add_lt_add_left hx₀_lt _
          _ = (yx.1 + 1) * P2 := by ring
          _ ≤ p * P2 := Nat.mul_le_mul_right P2 hy_lt
      · have hdiff : (((yx.1 * P2 + yx.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) =
            ((yx.2 : ℤ) ^ 2 - 4 * (n : ℤ)) +
              (P2 : ℤ) * ((yx.1 : ℤ) ^ 2 * (P2 : ℤ) + 2 * (yx.1 : ℤ) * (yx.2 : ℤ)) := by
          push_cast; ring
        rw [hdiff]
        exact dvd_add hx₀_dvd (dvd_mul_right _ _)
    · intro yx₁ hyx₁ yx₂ hyx₂ hEq
      simp only [S₀, Finset.mem_coe, Finset.mem_product, Finset.mem_range,
        Finset.mem_filter] at hyx₁ hyx₂
      dsimp at hEq
      have hmod := congrArg (· % P2) hEq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hyx₁.2.1, Nat.mod_eq_of_lt hyx₂.2.1] at hmod
      have hmul : yx₁.1 * P2 = yx₂.1 * P2 := by omega
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hP2_pos hmul) hmod
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
      let y := x / P2
      let x₀ := x % P2
      have hx₀_lt : x₀ < P2 := Nat.mod_lt x hP2_pos
      have hy_lt : y < p := (Nat.div_lt_iff_lt_mul hP2_pos).mpr hx.1
      have hdecomp : y * P2 + x₀ = x := by
        dsimp [y, x₀]; rw [mul_comm, Nat.div_add_mod]
      have hx₀_dvd : (P2 : ℤ) ∣ ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) := by
        have hdiff : ((x : ℤ) ^ 2 - 4 * (n : ℤ)) -
            (P2 : ℤ) * ((y : ℤ) ^ 2 * (P2 : ℤ) + 2 * (y : ℤ) * (x₀ : ℤ)) =
            ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) := by
          rw [← hdecomp]; push_cast; ring
        rw [← hdiff]
        exact dvd_sub hx.2 (dvd_mul_right _ _)
      exact ⟨(y, x₀), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hy_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx₀_lt, hx₀_dvd⟩⟩), hdecomp⟩
  change (∑ x ∈ (Finset.range (p * P2)).filter
      (fun x : ℕ => (P2 : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))),
    jacobiSym (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (P2 : ℤ)) p) = 0
  rw [hEq, Finset.sum_product_right]
  refine Finset.sum_eq_zero (fun x₀ hx₀ => ?_)
  simp only [S₀, Finset.mem_filter, Finset.mem_range] at hx₀
  have hp_dvd_P2 : (p : ℤ) ∣ (P2 : ℤ) := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    dsimp [P2]
    exact ⟨((p ^ a' * p ^ (a' + 1) : ℕ) : ℤ), by push_cast; rw [pow_succ]; ring⟩
  have hnx₀ : ¬ ((p : ℤ) ∣ (x₀ : ℤ)) :=
    not_prime_dvd_of_sq_sub_dvd hp.1 hp2 hpn (dvd_trans hp_dvd_P2 hx₀.2)
  let q₀ : ℤ := ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) / (P2 : ℤ)
  have hcongr : ∀ y ∈ Finset.range p,
      jacobiSym (((((y * P2 + x₀ : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (P2 : ℤ))) p =
      jacobiSym (q₀ + 2 * (x₀ : ℤ) * (y : ℤ)) p := by
    intro y _
    obtain ⟨u, hu⟩ := hp_dvd_P2
    have hdiff : ((y : ℤ) * (P2 : ℤ) + (x₀ : ℤ)) ^ 2 - 4 * (n : ℤ) =
        ((x₀ : ℤ) ^ 2 - 4 * (n : ℤ)) +
          (2 * (x₀ : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 * (P2 : ℤ)) * (P2 : ℤ) := by
      ring
    have hquot : ((((y * P2 + x₀ : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (P2 : ℤ)) =
        (q₀ + 2 * (x₀ : ℤ) * (y : ℤ)) + ((y : ℤ) ^ 2 * u) * (p : ℤ) := by
      dsimp [q₀]
      rw [hdiff, Int.add_mul_ediv_right _ _ hP2_ne, hu]
      ring
    apply jacobiSym.mod_left'
    rw [hquot, Int.add_mul_emod_self_right]
  rw [Finset.sum_congr rfl hcongr]
  exact linear_jacobiSym_sum_zero_mod_prime hp2 q₀ (x₀ : ℤ) hnx₀

private lemma klOdd_prime_pow_one_ramified {p n : ℕ} [hp : Fact p.Prime] (hpn : p ∣ n)
    {b : ℕ} (hb : 1 ≤ b) :
    klOdd (p ^ b) 1 n = ((p ^ b : ℕ) : ℤ) - ((p ^ (b - 1) : ℕ) : ℤ) := by
  unfold klOdd
  have hfilt : (Finset.range (p ^ b * 1 ^ 2)).filter
      (fun x : ℕ => ((1 : ℕ) : ℤ) ^ 2 ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) =
      Finset.range (p ^ b) := by
    ext x; simp
  rw [hfilt]
  obtain ⟨m, rfl⟩ := hpn
  have hterm : ∀ x ∈ Finset.range (p ^ b),
      jacobiSym (((x : ℤ) ^ 2 - 4 * ((p * m : ℕ) : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) (p ^ b) =
        if p ∣ x then 0 else 1 := by
    intro x _
    have hdiv1 : (((x : ℤ) ^ 2 - 4 * ((p * m : ℕ) : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) =
        (x : ℤ) ^ 2 + (-4 * (m : ℤ)) * (p : ℤ) := by
      push_cast
      rw [Int.ediv_one]
      ring
    rw [hdiv1, jacobiSym.pow_right]
    have hmod : jacobiSym ((x : ℤ) ^ 2 + (-4 * (m : ℤ)) * (p : ℤ)) p =
        jacobiSym ((x : ℤ) ^ 2) p := by
      apply jacobiSym.mod_left'
      rw [Int.add_mul_emod_self_right]
    rw [hmod]
    by_cases hpx : p ∣ x
    · rw [ite_eq_left hpx]
      have hpx_sq : (p : ℤ) ∣ ((x : ℤ) ^ 2) := by
        obtain ⟨k, rfl⟩ := hpx
        exact ⟨(p : ℤ) * (k : ℤ) ^ 2, by push_cast; ring⟩
      rw [(jacobiSym_prime_eq_zero_iff _).mpr hpx_sq, zero_pow (by omega)]
    · rw [ite_eq_right hpx]
      have hcop : ((x : ℤ)).gcd p = 1 :=
        (hp.1.coprime_iff_not_dvd.mpr hpx).symm
      rw [jacobiSym.sq_one' hcop, one_pow]
  rw [Finset.sum_congr rfl hterm]
  let S_mult := (Finset.range (p ^ b)).filter (fun x => p ∣ x)
  have hsum_split :
      (∑ x ∈ Finset.range (p ^ b), (if p ∣ x then (0 : ℤ) else 1)) =
        ((p ^ b : ℕ) : ℤ) - (S_mult.card : ℤ) := by
    have h1 : (∑ x ∈ Finset.range (p ^ b), ((1 : ℤ) - (if p ∣ x then (1 : ℤ) else 0))) =
        (∑ x ∈ Finset.range (p ^ b), (if p ∣ x then (0 : ℤ) else 1)) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> norm_num
    rw [← h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_mult : S_mult.card = p ^ (b - 1) := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hsub1 : Nat.succ b' - 1 = b' := by omega
    rw [hsub1, ← Finset.card_range (p ^ b')]
    symm
    refine Finset.card_bij (fun y _ => p * y) ?_ ?_ ?_
    · intro y hy
      simp only [S_mult, Finset.mem_range, Finset.mem_filter] at hy ⊢
      refine ⟨?_, dvd_mul_right p y⟩
      rw [Nat.succ_eq_add_one, pow_succ, mul_comm (p ^ b') p]
      exact Nat.mul_lt_mul_of_pos_left hy hp.1.pos
    · intro y₁ _ y₂ _ hEq
      exact Nat.eq_of_mul_eq_mul_left hp.1.pos hEq
    · intro x hx
      simp only [S_mult, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨y, rfl⟩ := hx.2
      have hy_lt : y < p ^ b' := by
        have : p * y < p * p ^ b' := by
          calc p * y < p ^ (Nat.succ b') := hx.1
            _ = p * p ^ b' := by rw [Nat.succ_eq_add_one, pow_succ, mul_comm]
        exact (Nat.mul_lt_mul_left hp.1.pos).mp this
      exact ⟨y, Finset.mem_range.mpr hy_lt, rfl⟩
  rw [hsum_split, hcard_mult]

private lemma klOdd_prime_pow_ramified_once {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) (hpn2 : ¬ (p ^ 2 ∣ n)) (b : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    klOdd (p ^ b) (p ^ a) n = 0 := by
  unfold klOdd
  have hempty : (Finset.range (p ^ b * (p ^ a) ^ 2)).filter
      (fun x : ℕ => (((p ^ a : ℕ) : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro _ hdvd
    have hp2_dvd_pa : ((p : ℤ) ^ 2) ∣ (((p ^ a : ℕ) : ℤ) ^ 2) := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      exact ⟨((p ^ a' : ℕ) : ℤ) ^ 2, by rw [Nat.succ_eq_add_one, pow_succ]; push_cast; ring⟩
    have hp2_dvd_diff : ((p : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      dvd_trans hp2_dvd_pa hdvd
    have hp_dvd_diff : (p : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) :=
      dvd_trans ⟨(p : ℤ), by ring⟩ hp2_dvd_diff
    have hp_dvd_4n : (p : ℤ) ∣ (4 * (n : ℤ)) := by
      obtain ⟨m, rfl⟩ := hpn
      exact ⟨4 * (m : ℤ), by push_cast; ring⟩
    have hp_dvd_x2_int : (p : ℤ) ∣ ((x : ℤ) ^ 2) := by
      have := dvd_add hp_dvd_diff hp_dvd_4n
      simpa using this
    have hp_dvd_x : p ∣ x :=
      hp.dvd_of_dvd_pow (by exact_mod_cast hp_dvd_x2_int : p ∣ x ^ 2)
    have hp2_dvd_x2 : ((p : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2) := by
      obtain ⟨k, rfl⟩ := hp_dvd_x
      exact ⟨(k : ℤ) ^ 2, by push_cast; ring⟩
    have hp2_dvd_4n_int : ((p : ℤ) ^ 2) ∣ (4 * (n : ℤ)) := by
      have := dvd_sub hp2_dvd_x2 hp2_dvd_diff
      simpa using this
    have hp2_dvd_4n : p ^ 2 ∣ 4 * n := by exact_mod_cast hp2_dvd_4n_int
    have hcop_p_2 : Nat.Coprime p 2 :=
      hp.coprime_iff_not_dvd.mpr (fun hd => by
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
        · exact hp.ne_one h1
        · exact hp2 h2)
    have hcop_p2_4 : Nat.Coprime (p ^ 2) 4 := by
      simpa using hcop_p_2.pow 2 2
    exact hpn2 (hcop_p2_4.dvd_of_dvd_mul_left hp2_dvd_4n)
  rw [hempty, Finset.sum_empty]

private lemma klOdd_prime_pow_scale {p : ℕ} (hp : p.Prime) (b a' m : ℕ) :
    klOdd (p ^ b) (p ^ (a' + 1)) (p ^ 2 * m) = (p : ℤ) * klOdd (p ^ b) (p ^ a') m := by
  unfold klOdd
  let L' : ℕ := p ^ b * (p ^ a') ^ 2
  have hL'_pos : 1 ≤ L' := Nat.mul_pos (pow_pos hp.pos b) (pow_pos (pow_pos hp.pos a') 2)
  have hp_int_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  have hpa_pos : (0 : ℤ) < ((p ^ a' : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp.pos a')
  have hpa_ne : (((p ^ a' : ℕ) : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos hpa_pos)
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_int_pos
  have hrhs :
      ((p : ℤ) *
        ∑ y ∈ (Finset.range L').filter
            (fun y : ℕ => (((p ^ a' : ℕ) : ℤ) ^ 2) ∣ ((y : ℤ) ^ 2 - 4 * (m : ℤ))),
          jacobiSym (((y : ℤ) ^ 2 - 4 * (m : ℤ)) / (((p ^ a' : ℕ) : ℤ) ^ 2)) (p ^ b)) =
      ∑ qr ∈ (Finset.range p) ×ˢ
          ((Finset.range L').filter
            (fun y : ℕ => (((p ^ a' : ℕ) : ℤ) ^ 2) ∣ ((y : ℤ) ^ 2 - 4 * (m : ℤ)))),
        jacobiSym (((qr.2 : ℤ) ^ 2 - 4 * (m : ℤ)) / (((p ^ a' : ℕ) : ℤ) ^ 2)) (p ^ b) := by
    rw [Finset.sum_product]; dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs]
  symm
  refine Finset.sum_nbij (fun qr : ℕ × ℕ => p * (qr.1 * L' + qr.2)) ?_ ?_ ?_ ?_
  · intro qr hqr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr ⊢
    obtain ⟨hq_lt, hr_lt, hr_dvd⟩ := hqr
    have hy_lt : qr.1 * L' + qr.2 < p * L' := by
      calc qr.1 * L' + qr.2 < qr.1 * L' + L' := Nat.add_lt_add_left hr_lt _
        _ = (qr.1 + 1) * L' := by ring
        _ ≤ p * L' := Nat.mul_le_mul_right L' hq_lt
    refine ⟨?_, ?_⟩
    · have hrange : p ^ b * (p ^ (a' + 1)) ^ 2 = p * (p * L') := by
        dsimp [L']; rw [pow_succ]; ring
      rw [hrange]
      exact Nat.mul_lt_mul_of_pos_left hy_lt hp.pos
    · have hy_dvd : (((p ^ a' : ℕ) : ℤ) ^ 2) ∣
          (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) := by
        have hdiff : (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) =
            ((qr.2 : ℤ) ^ 2 - 4 * (m : ℤ)) +
              (((p ^ a' : ℕ) : ℤ) ^ 2) * (((p ^ b : ℕ) : ℤ) *
                ((qr.1 : ℤ) ^ 2 * (L' : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ))) := by
          dsimp [L']; ring
        rw [hdiff]
        exact dvd_add hr_dvd (dvd_mul_right _ _)
      obtain ⟨k, hk⟩ := hy_dvd
      refine ⟨k, ?_⟩
      have hscale : (((p * (qr.1 * L' + qr.2) : ℕ) : ℤ) ^ 2 - 4 * ((p ^ 2 * m : ℕ) : ℤ)) =
          ((p : ℤ) ^ 2) * (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) := by
        push_cast; ring
      rw [hscale, hk, pow_succ]
      push_cast; ring
  · intro qr₁ hqr₁ qr₂ hqr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr₁ hqr₂
    dsimp at hEq
    have hy_eq : qr₁.1 * L' + qr₁.2 = qr₂.1 * L' + qr₂.2 :=
      Nat.eq_of_mul_eq_mul_left hp.pos hEq
    have hmod := congrArg (· % L') hy_eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hqr₁.2.1, Nat.mod_eq_of_lt hqr₂.2.1] at hmod
    have hmul : qr₁.1 * L' = qr₂.1 * L' := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hL'_pos hmul) hmod
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    have hp_dvd_pa : (p : ℤ) ∣ (((p ^ (a' + 1) : ℕ) : ℤ) ^ 2) :=
      ⟨((p ^ a' * p ^ (a' + 1) : ℕ) : ℤ), by rw [pow_succ]; push_cast; ring⟩
    have hp_dvd_4 : (p : ℤ) ∣ (4 * ((p ^ 2 * m : ℕ) : ℤ)) :=
      ⟨4 * ((p * m : ℕ) : ℤ), by push_cast; ring⟩
    have hp_dvd_x2 : (p : ℤ) ∣ ((x : ℤ) ^ 2) := by
      have := dvd_add (dvd_trans hp_dvd_pa hx.2) hp_dvd_4
      simpa using this
    have hp_dvd_x : p ∣ x :=
      hp.dvd_of_dvd_pow (by exact_mod_cast hp_dvd_x2 : p ∣ x ^ 2)
    obtain ⟨y, rfl⟩ := hp_dvd_x
    have hy_lt : y < p * L' := by
      have hrange : p ^ b * (p ^ (a' + 1)) ^ 2 = p * (p * L') := by
        dsimp [L']; rw [pow_succ]; ring
      rw [hrange] at hx
      exact (Nat.mul_lt_mul_left hp.pos).mp hx.1
    have hy_dvd : (((p ^ a' : ℕ) : ℤ) ^ 2) ∣ ((y : ℤ) ^ 2 - 4 * (m : ℤ)) := by
      obtain ⟨k, hk⟩ := hx.2
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ (ne_of_gt hp2_pos)
      calc ((p : ℤ) ^ 2) * ((y : ℤ) ^ 2 - 4 * (m : ℤ))
          = (((p * y : ℕ) : ℤ) ^ 2 - 4 * ((p ^ 2 * m : ℕ) : ℤ)) := by push_cast; ring
        _ = (((p ^ (a' + 1) : ℕ) : ℤ) ^ 2) * k := hk
        _ = ((p : ℤ) ^ 2) * ((((p ^ a' : ℕ) : ℤ) ^ 2) * k) := by
            rw [pow_succ]; push_cast; ring
    let q := y / L'
    let r := y % L'
    have hr_lt : r < L' := Nat.mod_lt y hL'_pos
    have hq_lt : q < p := (Nat.div_lt_iff_lt_mul hL'_pos).mpr hy_lt
    have hdecomp : q * L' + r = y := by
      dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
    have hr_dvd : (((p ^ a' : ℕ) : ℤ) ^ 2) ∣ ((r : ℤ) ^ 2 - 4 * (m : ℤ)) := by
      have hdiff : ((y : ℤ) ^ 2 - 4 * (m : ℤ)) -
          (((p ^ a' : ℕ) : ℤ) ^ 2) * (((p ^ b : ℕ) : ℤ) *
            ((q : ℤ) ^ 2 * (L' : ℤ) + 2 * (q : ℤ) * (r : ℤ))) =
          ((r : ℤ) ^ 2 - 4 * (m : ℤ)) := by
        rw [← hdecomp]; dsimp [L']; ring
      rw [← hdiff]
      exact dvd_sub hy_dvd (dvd_mul_right _ _)
    exact ⟨(q, r), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_dvd⟩⟩), by dsimp only; rw [hdecomp]⟩
  · intro qr _
    have hscale_num : (((p * (qr.1 * L' + qr.2) : ℕ) : ℤ) ^ 2 - 4 * ((p ^ 2 * m : ℕ) : ℤ)) =
        ((p : ℤ) ^ 2) * (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) := by
      push_cast; ring
    have hscale_den : (((p ^ (a' + 1) : ℕ) : ℤ) ^ 2) =
        ((p : ℤ) ^ 2) * (((p ^ a' : ℕ) : ℤ) ^ 2) := by
      rw [pow_succ]; push_cast; ring
    rw [hscale_num, hscale_den, Int.mul_ediv_mul_of_pos _ _ hp2_pos]
    have hdiff : (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) =
        ((qr.2 : ℤ) ^ 2 - 4 * (m : ℤ)) +
          (((qr.1 : ℤ) ^ 2 * (L' : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ)) * ((p ^ b : ℕ) : ℤ)) *
            (((p ^ a' : ℕ) : ℤ) ^ 2) := by
      dsimp [L']; ring
    have hquot : (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) / (((p ^ a' : ℕ) : ℤ) ^ 2) =
        (((qr.2 : ℤ) ^ 2 - 4 * (m : ℤ)) / (((p ^ a' : ℕ) : ℤ) ^ 2)) +
          ((qr.1 : ℤ) ^ 2 * (L' : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ)) * ((p ^ b : ℕ) : ℤ) := by
      rw [hdiff, Int.add_mul_ediv_right _ _ hpa_ne]
    symm
    apply jacobiSym.mod_left'
    rw [hquot, Int.add_mul_emod_self_right]

private lemma sum_klOdd_even_diag_unramified {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpn : ¬ (p ∣ n)) (m : ℕ) :
    (∑ a ∈ Finset.range ((2 * m) / 2 + 1),
      ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (2 * m - 2 * a)) (p ^ a) n) =
      ((p ^ (2 * m) : ℕ) : ℤ) := by
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [klOdd_one_one]
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let N : ℕ → ℕ := fun r =>
      ((Finset.range (p ^ (2 * m))).filter
        (fun x : ℕ => ((p ^ r : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card
    have hN0 : N 0 = p ^ (2 * m) := by
      dsimp only [N]
      have : (Finset.range (p ^ (2 * m))).filter
          (fun x : ℕ => ((p ^ 0 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) =
          Finset.range (p ^ (2 * m)) := by
        ext x; simp
      rw [this, Finset.card_range]
    let C₁ : ℕ := ((Finset.range p).filter
      (fun x : ℕ => (p : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card
    have hNr : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * m → N r = p ^ (2 * m - r) * C₁ := by
      intro r hr1 hrm
      dsimp only [N]
      have hdecomp : p ^ (2 * m) = p ^ (2 * m - r) * p ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrm]
      rw [hdecomp, card_sq_sub_dvd_mul _ _ _ (pow_pos hp.1.pos r),
        card_sq_sub_prime_pow_eq_one hp2 hpn hr1]
    have hN_step : ∀ a < m, N (2 * a + 1) = p * N (2 * a + 2) := by
      intro a ha
      rw [hNr (2 * a + 1) (by omega) (by omega), hNr (2 * a + 2) (by omega) (by omega)]
      have hexp : 2 * m - (2 * a + 1) = (2 * m - (2 * a + 2)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hterm_lt : ∀ a < m,
        klOdd (p ^ (2 * m - 2 * a)) (p ^ a) n = (N (2 * a) : ℤ) - (N (2 * a + 1) : ℤ) := by
      intro a ha
      unfold klOdd
      have hrange : p ^ (2 * m - 2 * a) * (p ^ a) ^ 2 = p ^ (2 * m) := by
        calc p ^ (2 * m - 2 * a) * (p ^ a) ^ 2
            = p ^ (2 * m - 2 * a) * p ^ (2 * a) := by rw [← pow_mul, mul_comm a 2]
          _ = p ^ (2 * m) := by rw [← pow_add]; congr 1; omega
      have hpa2 : (((p ^ a : ℕ) : ℤ) ^ 2) = ((p ^ (2 * a) : ℕ) : ℤ) := by
        norm_cast
        rw [← pow_mul, mul_comm]
      have hpow_even : p ^ (2 * m - 2 * a) = p ^ (2 * (m - a)) := by congr 1; omega
      rw [hrange, hpow_even]
      let S_all := (Finset.range (p ^ (2 * m))).filter
        (fun x : ℕ => (((p ^ a : ℕ) : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))
      let S_sub := (Finset.range (p ^ (2 * m))).filter
        (fun x : ℕ => ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))
      have hjac : ∀ x ∈ S_all,
          jacobiSym (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (((p ^ a : ℕ) : ℤ) ^ 2)) (p ^ (2 * (m - a))) =
            if x ∈ S_sub then 0 else 1 := by
        intro x hx
        simp only [S_all, S_sub, Finset.mem_filter, Finset.mem_range] at hx ⊢
        rw [jacobiSym_prime_even_pow _ (by omega : 1 ≤ m - a)]
        have hiff : ((p : ℤ) ∣ (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (((p ^ a : ℕ) : ℤ) ^ 2))) ↔
            (x < p ^ (2 * m) ∧ ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) := by
          have hq := (Int.mul_ediv_cancel' hx.2).symm
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨hx.1, k, ?_⟩
            rw [hq, hk, hpa2, pow_succ]
            push_cast; ring
          · rintro ⟨_, k, hk⟩
            refine ⟨k, ?_⟩
            have hpa_pos : (0 : ℤ) < ((p ^ a : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp.1.pos a)
            have hpa_ne : (((p ^ a : ℕ) : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos hpa_pos)
            apply mul_left_cancel₀ hpa_ne
            calc (((p ^ a : ℕ) : ℤ) ^ 2) *
                  (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (((p ^ a : ℕ) : ℤ) ^ 2))
                = (x : ℤ) ^ 2 - 4 * (n : ℤ) := hq.symm
              _ = ((p ^ (2 * a + 1) : ℕ) : ℤ) * k := hk
              _ = (((p ^ a : ℕ) : ℤ) ^ 2) * ((p : ℤ) * k) := by
                  rw [hpa2, pow_succ]; push_cast; ring
        by_cases hcond : (p : ℤ) ∣ (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (((p ^ a : ℕ) : ℤ) ^ 2))
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
        · rw [ite_eq_right hcond, ite_eq_right (fun hc => hcond (hiff.mpr hc))]
      change (∑ x ∈ S_all,
          jacobiSym (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (((p ^ a : ℕ) : ℤ) ^ 2)) (p ^ (2 * (m - a)))) =
        (N (2 * a) : ℤ) - (N (2 * a + 1) : ℤ)
      rw [Finset.sum_congr rfl hjac]
      have hsub : S_sub ⊆ S_all := by
        intro x hx
        simp only [S_sub, S_all, Finset.mem_filter, Finset.mem_range] at hx ⊢
        refine ⟨hx.1, dvd_trans ?_ hx.2⟩
        rw [hpa2, pow_succ]
        exact ⟨(p : ℤ), by push_cast; ring⟩
      have hsplit : (∑ x ∈ S_all, (if x ∈ S_sub then (0 : ℤ) else 1)) =
          (S_all.card : ℤ) - (S_sub.card : ℤ) := by
        have h1 : (∑ x ∈ S_all, ((1 : ℤ) - (if x ∈ S_sub then (1 : ℤ) else 0))) =
            (∑ x ∈ S_all, (if x ∈ S_sub then (0 : ℤ) else 1)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs <;> norm_num
        rw [← h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hS_all_card : S_all.card = N (2 * a) := by
        dsimp only [S_all, N]
        have hset_eq : (Finset.range (p ^ (2 * m))).filter
            (fun x : ℕ => (((p ^ a : ℕ) : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) =
          (Finset.range (p ^ (2 * m))).filter
            (fun x : ℕ => ((p ^ (2 * a) : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) := by
          ext x; simp only [Finset.mem_filter, hpa2]
        rw [hset_eq]
      rw [hsplit, hS_all_card]
    have hterm_top : klOdd 1 (p ^ m) n = (N (2 * m) : ℤ) := by
      unfold klOdd
      have hpa2 : (((p ^ m : ℕ) : ℤ) ^ 2) = ((p ^ (2 * m) : ℕ) : ℤ) := by
        norm_cast
        rw [← pow_mul, mul_comm]
      have hrange : 1 * (p ^ m) ^ 2 = p ^ (2 * m) := by
        rw [one_mul, ← pow_mul, mul_comm]
      rw [hrange]
      simp only [jacobiSym.one_right, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [N]
      have hset_eq : (Finset.range (p ^ (2 * m))).filter
          (fun x : ℕ => (((p ^ m : ℕ) : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) =
        (Finset.range (p ^ (2 * m))).filter
          (fun x : ℕ => ((p ^ (2 * m) : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) := by
        ext x; simp only [Finset.mem_filter, hpa2]
      rw [hset_eq]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, hterm_top]
    let g : ℕ → ℤ := fun a => ((p ^ a : ℕ) : ℤ) * (N (2 * a) : ℤ)
    have htele : ∀ a ∈ Finset.range m,
        ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (2 * m - 2 * a)) (p ^ a) n = g a - g (a + 1) := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [hterm_lt a ha, hN_step a ha]
      dsimp [g]
      have : 2 * (a + 1) = 2 * a + 2 := by omega
      rw [this, pow_succ]
      ring
    rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
    dsimp only [g]
    simp only [mul_zero, pow_zero, Nat.cast_one, one_mul, hN0]
    ring

private lemma sum_klOdd_odd_diag_unramified {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpn : ¬ (p ∣ n)) (m : ℕ) :
    (∑ a ∈ Finset.range ((2 * m + 1) / 2 + 1),
      ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (2 * m + 1 - 2 * a)) (p ^ a) n) =
      -((p ^ (2 * m) : ℕ) : ℤ) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, Finset.sum_range_succ']
  have htail : ∀ j ∈ Finset.range m,
      ((p ^ (j + 1) : ℕ) : ℤ) * klOdd (p ^ (2 * m + 1 - 2 * (j + 1))) (p ^ (j + 1)) n = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hexp : 2 * m + 1 - 2 * (j + 1) = 2 * (m - 1 - j) + 1 := by omega
    rw [hexp, klOdd_prime_odd_pow p (m - 1 - j) (p ^ (j + 1)) n hp.1.pos (pow_pos hp.1.pos _),
      klOdd_prime_pow_unramified_pos hp2 hpn (by omega : 1 ≤ j + 1), mul_zero, mul_zero]
  rw [Finset.sum_eq_zero htail, zero_add, pow_zero, Nat.cast_one, one_mul, Nat.sub_zero,
    klOdd_prime_odd_pow p m 1 n hp.1.pos le_rfl, klOdd_prime_one_unramified hp2 hpn, mul_neg_one]

/-- Odd prime-power diagonal convolution evaluation of `klOdd`. -/
lemma sum_klOdd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (μ : ℕ),
      (∑ k ∈ Finset.range (μ + 1),
        ∑ a ∈ Finset.range (k / 2 + 1),
          ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (k - 2 * a)) (p ^ a) n) =
        ((p ^ μ : ℕ) : ℤ) * (localSqDivCount μ (n.factorization p) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn μ
    have hn_ne : n ≠ 0 := by omega
    by_cases hpn : p ∣ n
    · have hrow0 :
          (∑ k ∈ Finset.range (μ + 1), klOdd (p ^ k) 1 n) = ((p ^ μ : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ', pow_zero, klOdd_one_one]
        have hstep : ∀ j ∈ Finset.range μ,
            klOdd (p ^ (j + 1)) 1 n = ((p ^ (j + 1) : ℕ) : ℤ) - ((p ^ j : ℕ) : ℤ) := by
          intro j _
          simpa using klOdd_prime_pow_one_ramified hpn (by omega : 1 ≤ j + 1)
        rw [Finset.sum_congr rfl hstep]
        have htele := Finset.sum_range_sub (fun j => ((p ^ j : ℕ) : ℤ)) μ
        rw [htele, pow_zero, Nat.cast_one]
        ring
      by_cases hpn2 : p ^ 2 ∣ n
      · obtain ⟨m, rfl⟩ := hpn2
        have hm_pos : 1 ≤ m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp at hn
          · exact Nat.pos_of_ne_zero hm0
        have hm_ne : m ≠ 0 := by omega
        have hm_lt : m < p ^ 2 * m := by
          have hp2_gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by norm_num)
          nlinarith
        have hfac : (p ^ 2 * m).factorization p = m.factorization p + 2 := by
          rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same, add_comm]
        rw [hfac]
        by_cases hμ2 : μ < 2
        · rw [localSqDivCount_add_two_lt hμ2]
          have honly0 : ∀ k ∈ Finset.range (μ + 1),
              (∑ a ∈ Finset.range (k / 2 + 1),
                ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (k - 2 * a)) (p ^ a) (p ^ 2 * m)) =
              klOdd (p ^ k) 1 (p ^ 2 * m) := by
            intro k hk
            rw [Finset.mem_range] at hk
            have hk2 : k / 2 = 0 := by omega
            rw [hk2]
            simp
          rw [Finset.sum_congr rfl honly0, hrow0]
          ring
        · have hμ2' : 2 ≤ μ := by omega
          rw [localSqDivCount_add_two_ge hμ2']
          have hsplit_inner : ∀ k : ℕ,
              (∑ a ∈ Finset.range (k / 2 + 1),
                ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (k - 2 * a)) (p ^ a) (p ^ 2 * m)) =
              klOdd (p ^ k) 1 (p ^ 2 * m) +
                ∑ a' ∈ Finset.range (k / 2),
                  ((p ^ 2 : ℕ) : ℤ) *
                    (((p ^ a' : ℕ) : ℤ) * klOdd (p ^ (k - 2 - 2 * a')) (p ^ a') m) := by
            intro k
            rw [Finset.sum_range_succ', pow_zero, Nat.cast_one, one_mul, Nat.sub_zero, add_comm]
            congr 1
            refine Finset.sum_congr rfl (fun a' ha' => ?_)
            rw [Finset.mem_range] at ha'
            have hexp : k - 2 * (a' + 1) = k - 2 - 2 * a' := by omega
            rw [hexp, klOdd_prime_pow_scale hp, pow_succ]
            push_cast; ring
          simp_rw [hsplit_inner]
          rw [Finset.sum_add_distrib, hrow0]
          have hshift :
              (∑ k ∈ Finset.range (μ + 1),
                ∑ a' ∈ Finset.range (k / 2),
                  ((p ^ 2 : ℕ) : ℤ) *
                    (((p ^ a' : ℕ) : ℤ) * klOdd (p ^ (k - 2 - 2 * a')) (p ^ a') m)) =
              ((p ^ 2 : ℕ) : ℤ) *
                (∑ k' ∈ Finset.range (μ - 2 + 1),
                  ∑ a' ∈ Finset.range (k' / 2 + 1),
                    ((p ^ a' : ℕ) : ℤ) * klOdd (p ^ (k' - 2 * a')) (p ^ a') m) := by
            have hμ_eq : μ + 1 = 2 + (μ - 2 + 1) := by omega
            rw [hμ_eq, Finset.sum_range_add _ 2 (μ - 2 + 1)]
            have hfirst2 :
                (∑ k ∈ Finset.range 2,
                  ∑ a' ∈ Finset.range (k / 2),
                    ((p ^ 2 : ℕ) : ℤ) *
                      (((p ^ a' : ℕ) : ℤ) * klOdd (p ^ (k - 2 - 2 * a')) (p ^ a') m)) = 0 := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
              simp
            rw [hfirst2, zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k' _ => ?_)
            rw [Finset.mul_sum]
            have hdiv2 : (2 + k') / 2 = k' / 2 + 1 := by omega
            have hsub2 : 2 + k' - 2 = k' := by omega
            rw [hdiv2, hsub2]
          rw [hshift, ih m hm_lt hm_pos (μ - 2)]
          have hp_pow : ((p ^ 2 : ℕ) : ℤ) * ((p ^ (μ - 2) : ℕ) : ℤ) = ((p ^ μ : ℕ) : ℤ) := by
            norm_cast
            rw [← pow_add]
            congr 1; omega
          rw [Nat.cast_add, Nat.cast_one]
          linear_combination (localSqDivCount (μ - 2) (m.factorization p) : ℤ) * hp_pow
      · have hfac1 : n.factorization p = 1 := by
          have hge1 : 1 ≤ n.factorization p :=
            (hp.pow_dvd_iff_le_factorization hn_ne).mp (by simpa using hpn)
          have hnot2 : ¬ (2 ≤ n.factorization p) :=
            fun h2 => hpn2 ((hp.pow_dvd_iff_le_factorization hn_ne).mpr h2)
          omega
        rw [hfac1, localSqDivCount_one]
        have honly0 : ∀ k ∈ Finset.range (μ + 1),
            (∑ a ∈ Finset.range (k / 2 + 1),
              ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (k - 2 * a)) (p ^ a) n) =
            klOdd (p ^ k) 1 n := by
          intro k _
          rw [Finset.sum_range_succ', pow_zero, Nat.cast_one, one_mul, Nat.sub_zero]
          have hzero : ∀ a' ∈ Finset.range (k / 2),
              ((p ^ (a' + 1) : ℕ) : ℤ) * klOdd (p ^ (k - 2 * (a' + 1))) (p ^ (a' + 1)) n = 0 := by
            intro a' _
            rw [klOdd_prime_pow_ramified_once hp hp2 hpn hpn2 _ (by omega : 1 ≤ a' + 1), mul_zero]
          rw [Finset.sum_eq_zero hzero, zero_add]
        rw [Finset.sum_congr rfl honly0, hrow0]
        ring
    · have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
      rw [hfac0, localSqDivCount_zero]
      induction μ with
      | zero =>
        simp [klOdd_one_one]
      | succ μ ihμ =>
        rw [Finset.sum_range_succ, ihμ]
        rcases Nat.even_or_odd μ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have heven : Even (m + m) := ⟨m, rfl⟩
          have hnot_even : ¬ Even (m + m + 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m, by ring⟩
          rw [ite_eq_left heven, ite_eq_right hnot_even]
          have hodd_diag : m + m + 1 = 2 * m + 1 := by ring
          rw [hodd_diag, sum_klOdd_odd_diag_unramified hp2 hpn m]
          have h2m : m + m = 2 * m := by ring
          rw [h2m]
          ring
        · have hnot_even : ¬ Even (2 * m + 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
          have heven : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
          rw [ite_eq_right hnot_even, ite_eq_left heven]
          have heven_diag : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
          rw [heven_diag, sum_klOdd_even_diag_unramified hp2 hpn (m + 1)]
          ring

/-! ### $2$-Adic Prime-Power Evaluation of `klZero` via Zero-Hensel Involution Telescoping -/

private def klZeroPred (f n x : ℕ) : Prop :=
  ((f : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) ∧
    ((((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 0 ∨
      (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 1)

private instance instDecidableKlZeroPred (f n x : ℕ) : Decidable (klZeroPred f n x) := by
  unfold klZeroPred
  infer_instance

private lemma int_sq_mod_four_eq_zero_or_one (a : ℤ) :
    a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

private lemma kroneckerPos_two_pow (Δ : ℤ) (v : ℕ) :
    kroneckerPos Δ (2 ^ v) = (kroneckerTwo Δ) ^ v := by
  have h1 : 2 ^ v = 2 ^ v * 1 := by omega
  rw [h1, kroneckerPos_two_pow_mul_odd Δ v 1 odd_one, jacobiSym.one_right, mul_one]

private lemma kroneckerPos_one (Δ : ℤ) : kroneckerPos Δ 1 = 1 := by
  have := kroneckerPos_two_pow Δ 0
  simpa using this

private lemma kroneckerPos_two (Δ : ℤ) : kroneckerPos Δ 2 = kroneckerTwo Δ := by
  have := kroneckerPos_two_pow Δ 1
  simpa using this

private lemma kroneckerTwo_even_pow (Δ : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    (kroneckerTwo Δ) ^ (2 * t) = if Δ % 2 = 0 then 0 else 1 := by
  by_cases h2 : Δ % 2 = 0
  · rw [ite_eq_left h2]
    unfold kroneckerTwo
    rw [ite_eq_left h2, zero_pow (by omega)]
  · rw [ite_eq_right h2]
    unfold kroneckerTwo
    rw [ite_eq_right h2]
    split_ifs
    · rw [one_pow]
    · rw [pow_mul, neg_one_sq, one_pow]

private lemma kroneckerTwo_odd_pow (Δ : ℤ) (t : ℕ) :
    (kroneckerTwo Δ) ^ (2 * t + 1) = kroneckerTwo Δ := by
  unfold kroneckerTwo
  split_ifs
  · rw [zero_pow (by omega)]
  · rw [one_pow]
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

private lemma kroneckerTwo_add_four_mod_eight {Δ₁ Δ₂ : ℤ} (h : Δ₁ % 8 = (Δ₂ + 4) % 8) :
    kroneckerTwo Δ₁ = -kroneckerTwo Δ₂ := by
  unfold kroneckerTwo
  omega

private lemma two_dvd_of_four_dvd_sq_sub {x : ℕ} {c : ℤ}
    (h : (4 : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * c)) : 2 ∣ x := by
  obtain ⟨k, hk⟩ := h
  have h2_int : (2 : ℤ) ∣ ((x : ℤ) ^ 2) := ⟨2 * (k + c), by linarith⟩
  have h2_nat : 2 ∣ x ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    simpa using h2_int
  exact Nat.prime_two.dvd_of_dvd_pow h2_nat

private lemma klZeroPred_one (n x : ℕ) : klZeroPred 1 n x := by
  unfold klZeroPred
  refine ⟨by norm_num, ?_⟩
  have hdiv : (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) =
      (x : ℤ) ^ 2 + (-1) * (4 * (n : ℤ)) := by
    push_cast
    rw [Int.ediv_one]
    ring
  rw [hdiv]
  have hmod : ((x : ℤ) ^ 2 + (-1) * (4 * (n : ℤ))) % 4 = ((x : ℤ) ^ 2) % 4 := by
    omega
  rw [hmod]
  exact int_sq_mod_four_eq_zero_or_one (x : ℤ)

lemma klZero_one_one (n : ℕ) : klZero 1 1 n = 4 := by
  unfold klZero
  have hfilt : (Finset.range (4 * 1 * 1 ^ 2)).filter
      (fun a : ℕ => klZeroPred 1 n a) = Finset.range 4 := by
    ext a
    simp [klZeroPred_one]
  change (∑ a ∈ (Finset.range (4 * 1 * 1 ^ 2)).filter (fun a : ℕ => klZeroPred 1 n a),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) 1) = 4
  rw [hfilt]
  have hkr1 : ∀ a ∈ Finset.range 4,
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) 1 = 1 := by
    intro a _
    exact kroneckerPos_one _
  rw [Finset.sum_congr rfl hkr1, Finset.sum_const, Finset.card_range]
  norm_num

private lemma klZeroPred_shift_four_mul_sq {f n x r : ℕ} (hf : 1 ≤ f)
    (hmod : ((x : ℤ) - (r : ℤ)) % ((4 * f ^ 2 : ℕ) : ℤ) = 0) :
    klZeroPred f n x ↔ klZeroPred f n r := by
  unfold klZeroPred
  have hf_int_pos : (0 : ℤ) < (f : ℤ) := Nat.cast_pos.mpr hf
  have hf2_ne : ((f : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos hf_int_pos)
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
  have hdiff : ((x : ℤ) ^ 2 - 4 * (n : ℤ)) - ((r : ℤ) ^ 2 - 4 * (n : ℤ)) =
      (4 * t * ((x : ℤ) + (r : ℤ))) * ((f : ℤ) ^ 2) := by
    have hxr : (x : ℤ) - (r : ℤ) = 4 * ((f : ℤ) ^ 2) * t := by
      push_cast at ht
      linarith
    calc ((x : ℤ) ^ 2 - 4 * (n : ℤ)) - ((r : ℤ) ^ 2 - 4 * (n : ℤ))
        = ((x : ℤ) - (r : ℤ)) * ((x : ℤ) + (r : ℤ)) := by ring
      _ = (4 * t * ((x : ℤ) + (r : ℤ))) * ((f : ℤ) ^ 2) := by rw [hxr]; ring
  have hdvd_diff : ((f : ℤ) ^ 2) ∣
      (((x : ℤ) ^ 2 - 4 * (n : ℤ)) - ((r : ℤ) ^ 2 - 4 * (n : ℤ))) :=
    ⟨4 * t * ((x : ℤ) + (r : ℤ)), by rw [hdiff]; ring⟩
  have hdvd_iff :
      ((f : ℤ) ^ 2) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) ↔
        ((f : ℤ) ^ 2) ∣ ((r : ℤ) ^ 2 - 4 * (n : ℤ)) := by
    constructor
    · intro hx
      have hsub := dvd_sub hx hdvd_diff
      simpa using hsub
    · intro hr
      have hadd := dvd_add hdvd_diff hr
      simpa using hadd
  have hquot :
      (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 =
        (((r : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 := by
    have heq : ((x : ℤ) ^ 2 - 4 * (n : ℤ)) =
        ((r : ℤ) ^ 2 - 4 * (n : ℤ)) + ((t * ((x : ℤ) + (r : ℤ))) * 4) * ((f : ℤ) ^ 2) := by
      linarith
    rw [heq, Int.add_mul_ediv_right _ _ hf2_ne, Int.add_mul_emod_self_right]
  rw [hdvd_iff, hquot]

private lemma card_klZeroPred_mul (B f n : ℕ) (hf : 1 ≤ f) :
    ((Finset.range (B * (4 * f ^ 2))).filter (klZeroPred f n)).card =
      B * ((Finset.range (4 * f ^ 2)).filter (klZeroPred f n)).card := by
  let M : ℕ := 4 * f ^ 2
  have hM_pos : 1 ≤ M := by
    have : 0 < f ^ 2 := pow_pos (by omega : 0 < f) 2
    dsimp [M]; omega
  have hcard :
      ((Finset.range (B * M)).filter (klZeroPred f n)).card =
        ((Finset.range B) ×ˢ ((Finset.range M).filter (klZeroPred f n))).card := by
    symm
    refine Finset.card_bij (fun qr _ => qr.1 * M + qr.2) ?_ ?_ ?_
    · intro qr hqr
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr ⊢
      obtain ⟨hq_lt, hr_lt, hr_pred⟩ := hqr
      refine ⟨?_, ?_⟩
      · calc qr.1 * M + qr.2 < qr.1 * M + M := Nat.add_lt_add_left hr_lt _
          _ = (qr.1 + 1) * M := by ring
          _ ≤ B * M := Nat.mul_le_mul_right M hq_lt
      · refine (klZeroPred_shift_four_mul_sq hf ?_).mpr hr_pred
        have : ((qr.1 * M + qr.2 : ℕ) : ℤ) - (qr.2 : ℤ) = (qr.1 : ℤ) * ((M : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, Int.mul_emod_left]
    · intro qr₁ hqr₁ qr₂ hqr₂ hEq
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr₁ hqr₂
      have hmod := congrArg (· % M) hEq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hqr₁.2.1, Nat.mod_eq_of_lt hqr₂.2.1] at hmod
      have hmul : qr₁.1 * M = qr₂.1 * M := by omega
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hM_pos hmul) hmod
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      let q := x / M
      let r := x % M
      have hr_lt : r < M := Nat.mod_lt x hM_pos
      have hq_lt : q < B := (Nat.div_lt_iff_lt_mul hM_pos).mpr hx.1
      have hdecomp : q * M + r = x := by
        dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
      have hr_pred : klZeroPred f n r := by
        refine (klZeroPred_shift_four_mul_sq hf (x := x) (r := r) ?_).mp hx.2
        have : (x : ℤ) - (r : ℤ) = (q : ℤ) * ((M : ℕ) : ℤ) := by
          rw [← hdecomp]; push_cast; ring
        rw [this, Int.mul_emod_left]
      exact ⟨(q, r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_pred⟩⟩, hdecomp⟩
  rw [hcard, Finset.card_product, Finset.card_range]

private lemma klZero_two_odd_pow (t f n : ℕ) (hf : 1 ≤ f) :
    klZero (2 ^ (2 * t + 1)) f n = ((2 ^ (2 * t) : ℕ) : ℤ) * klZero 2 f n := by
  unfold klZero
  let B : ℕ := 2 ^ (2 * t)
  let M : ℕ := 8 * f ^ 2
  have hM_pos : 1 ≤ M := by
    have : 0 < f ^ 2 := pow_pos (by omega : 0 < f) 2
    dsimp [M]; omega
  have hf_int_pos : (0 : ℤ) < (f : ℤ) := Nat.cast_pos.mpr hf
  have hf2_ne : ((f : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos hf_int_pos)
  have hrange1 : 4 * 2 ^ (2 * t + 1) * f ^ 2 = B * M := by
    dsimp [B, M]; rw [pow_succ]; ring
  change (∑ a ∈ (Finset.range (4 * 2 ^ (2 * t + 1) * f ^ 2)).filter (klZeroPred f n),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) (2 ^ (2 * t + 1))) =
    (B : ℤ) * (∑ a ∈ (Finset.range M).filter (klZeroPred f n),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) 2)
  rw [hrange1]
  have hrhs :
      ((B : ℤ) * (∑ a ∈ (Finset.range M).filter (klZeroPred f n),
        kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) 2)) =
      ∑ qr ∈ (Finset.range B) ×ˢ ((Finset.range M).filter (klZeroPred f n)),
        kroneckerPos (((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) 2 := by
    rw [Finset.sum_product]; dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs]
  symm
  refine Finset.sum_nbij (fun qr : ℕ × ℕ => qr.1 * M + qr.2) ?_ ?_ ?_ ?_
  · intro qr hqr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr ⊢
    obtain ⟨hq_lt, hr_lt, hr_pred⟩ := hqr
    refine ⟨?_, ?_⟩
    · calc qr.1 * M + qr.2 < qr.1 * M + M := Nat.add_lt_add_left hr_lt _
        _ = (qr.1 + 1) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M hq_lt
    · refine (klZeroPred_shift_four_mul_sq hf ?_).mpr hr_pred
      have : ((qr.1 * M + qr.2 : ℕ) : ℤ) - (qr.2 : ℤ) = (2 * (qr.1 : ℤ)) * ((4 * f ^ 2 : ℕ) : ℤ) := by
        dsimp [M]; ring
      rw [this, Int.mul_emod_left]
  · intro qr₁ hqr₁ qr₂ hqr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr₁ hqr₂
    dsimp at hEq
    have hmod := congrArg (· % M) hEq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hqr₁.2.1, Nat.mod_eq_of_lt hqr₂.2.1] at hmod
    have hmul : qr₁.1 * M = qr₂.1 * M := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hM_pos hmul) hmod
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    let q := x / M
    let r := x % M
    have hr_lt : r < M := Nat.mod_lt x hM_pos
    have hq_lt : q < B := (Nat.div_lt_iff_lt_mul hM_pos).mpr hx.1
    have hdecomp : q * M + r = x := by
      dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
    have hr_pred : klZeroPred f n r := by
      refine (klZeroPred_shift_four_mul_sq hf (x := x) (r := r) ?_).mp hx.2
      have : (x : ℤ) - (r : ℤ) = (2 * (q : ℤ)) * ((4 * f ^ 2 : ℕ) : ℤ) := by
        rw [← hdecomp]; dsimp [M]; ring
      rw [this, Int.mul_emod_left]
    exact ⟨(q, r), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_pred⟩⟩), hdecomp⟩
  · intro qr _
    rw [kroneckerPos_two_pow _ (2 * t + 1), kroneckerTwo_odd_pow, kroneckerPos_two]
    have hdiff : (((qr.1 * M + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) =
        ((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) +
          (((qr.1 : ℤ) ^ 2 * (M : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ)) * 8) * ((f : ℤ) ^ 2) := by
      dsimp [M]; ring
    have hquot : (((qr.1 * M + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2) =
        (((qr.2 : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) +
          ((qr.1 : ℤ) ^ 2 * (M : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ)) * 8 := by
      rw [hdiff, Int.add_mul_ediv_right _ _ hf2_ne]
    symm
    apply kroneckerTwo_mod_eight
    rw [hquot, Int.add_mul_emod_self_right]

private lemma even_and_odd_half_of_eight_dvd_sq_sub {n x : ℕ} (hn : Odd n)
    (hdvd : (8 : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ))) :
    ∃ y : ℕ, x = 2 * y ∧ Odd y := by
  have hx2 : 2 ∣ x := two_dvd_of_four_dvd_sq_sub (dvd_trans ⟨2, by norm_num⟩ hdvd)
  obtain ⟨y, rfl⟩ := hx2
  refine ⟨y, rfl, ?_⟩
  rcases Nat.even_or_odd y with ⟨s, rfl⟩ | hy_odd
  · exfalso
    rcases hn with ⟨t, rfl⟩
    obtain ⟨k, hk⟩ := hdvd
    have h4 : 4 * (4 * (s : ℤ) ^ 2 - 2 * (t : ℤ) - 1) = 8 * k := by
      have : (((2 * (s + s) : ℕ) : ℤ) ^ 2 - 4 * ((2 * t + 1 : ℕ) : ℤ)) =
          4 * (4 * (s : ℤ) ^ 2 - 2 * (t : ℤ) - 1) := by
        push_cast; ring
      linarith
    omega
  · exact hy_odd

private lemma card_klZeroPred_step_unramified {n : ℕ} (hn : Odd n) (u : ℕ) :
    ((Finset.range (4 * (2 ^ (u + 1)) ^ 2)).filter (klZeroPred (2 ^ (u + 1)) n)).card =
      2 * ((Finset.range (4 * (2 ^ u) ^ 2)).filter
        (fun x : ℕ => ((4 * (2 ^ u) ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card := by
  rcases eq_or_ne u 0 with rfl | hu0
  · have hB0 : ((Finset.range (4 * (2 ^ 0) ^ 2)).filter
        (fun x : ℕ => ((4 * (2 ^ 0) ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))) =
        {0, 2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      have hdvd4 : ((4 * (2 ^ 0) ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) ↔
          ((x : ℤ) ^ 2) % 4 = 0 := by
        change (4 : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)) ↔ ((x : ℤ) ^ 2) % 4 = 0
        rw [Int.dvd_iff_emod_eq_zero]
        omega
      rw [hdvd4]
      change (x < 4 ∧ ((x : ℤ) ^ 2) % 4 = 0) ↔ (x = 0 ∨ x = 2)
      constructor
      · rintro ⟨hx, h0⟩
        rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> omega
      · rintro (rfl | rfl) <;> norm_num
    rw [hB0, Finset.card_pair (by norm_num)]
    rcases hn with ⟨t, rfl⟩
    have h4_1 : 4 * (2 ^ (0 + 1)) ^ 2 = 16 := by norm_num
    have h2_1 : 2 ^ (0 + 1) = 2 := by norm_num
    rw [h4_1, h2_1]
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hA1 : (Finset.range 16).filter (klZeroPred 2 (2 * (s + s) + 1)) =
          (Finset.range 4).image (fun k => 4 * k + 2) := by
        ext x
        simp only [klZeroPred, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hx, hdvd, hmod⟩
          have hx_even : 2 ∣ x := two_dvd_of_four_dvd_sq_sub (by simpa using hdvd)
          obtain ⟨y, rfl⟩ := hx_even
          have hq : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (s + s) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
              (y : ℤ) ^ 2 - 4 * (s : ℤ) - 1 := by
            have : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (s + s) + 1 : ℕ) : ℤ)) =
                ((y : ℤ) ^ 2 - 4 * (s : ℤ) - 1) * 4 := by push_cast; ring
            rw [this]
            exact Int.mul_ediv_cancel _ (by norm_num)
          rw [hq] at hmod
          have hy_odd : y % 2 = 1 := by
            rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · exfalso
              have : (((m + m : ℕ) : ℤ) ^ 2 - 4 * (s : ℤ) - 1) % 4 = 3 := by
                have hsq : ((m + m : ℕ) : ℤ) ^ 2 = 4 * (m : ℤ) ^ 2 := by push_cast; ring
                omega
              omega
            · omega
          exact ⟨y / 2, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨by omega, ⟨(2 * (k : ℤ) + 1) ^ 2 - 4 * (s : ℤ) - 1, by push_cast; ring⟩, ?_⟩
          have hq : (((4 * k + 2 : ℕ) : ℤ) ^ 2 - 4 * ((2 * (s + s) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
              4 * ((k : ℤ) ^ 2 + (k : ℤ) - (s : ℤ)) := by
            have : (((4 * k + 2 : ℕ) : ℤ) ^ 2 - 4 * ((2 * (s + s) + 1 : ℕ) : ℤ)) =
                (4 * ((k : ℤ) ^ 2 + (k : ℤ) - (s : ℤ))) * 4 := by push_cast; ring
            rw [this]
            exact Int.mul_ediv_cancel _ (by norm_num)
          rw [hq]
          left; omega
      rw [hA1, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    · have hA1 : (Finset.range 16).filter (klZeroPred 2 (2 * (2 * s + 1) + 1)) =
          (Finset.range 4).image (fun k => 4 * k) := by
        ext x
        simp only [klZeroPred, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hx, hdvd, hmod⟩
          have hx_even : 2 ∣ x := two_dvd_of_four_dvd_sq_sub (by simpa using hdvd)
          obtain ⟨y, rfl⟩ := hx_even
          have hq : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
              (y : ℤ) ^ 2 - 4 * (s : ℤ) - 3 := by
            have : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) =
                ((y : ℤ) ^ 2 - 4 * (s : ℤ) - 3) * 4 := by push_cast; ring
            rw [this]
            exact Int.mul_ediv_cancel _ (by norm_num)
          rw [hq] at hmod
          have hy_even : y % 2 = 0 := by
            rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · omega
            · exfalso
              have : (((2 * m + 1 : ℕ) : ℤ) ^ 2 - 4 * (s : ℤ) - 3) % 4 = 2 := by
                have hsq : ((2 * m + 1 : ℕ) : ℤ) ^ 2 = 4 * ((m : ℤ) ^ 2 + (m : ℤ)) + 1 := by
                  push_cast; ring
                omega
              omega
          exact ⟨y / 2, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨by omega, ⟨4 * (k : ℤ) ^ 2 - 4 * (s : ℤ) - 3, by push_cast; ring⟩, ?_⟩
          have hq : (((4 * k : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
              4 * ((k : ℤ) ^ 2 - (s : ℤ) - 1) + 1 := by
            have : (((4 * k : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) =
                (4 * ((k : ℤ) ^ 2 - (s : ℤ) - 1) + 1) * 4 := by push_cast; ring
            rw [this]
            exact Int.mul_ediv_cancel _ (by norm_num)
          rw [hq]
          right; omega
      rw [hA1, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  · have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu0
    let h : ℕ := 2 * (2 ^ u) ^ 2
    let d : ℕ := 4 * (2 ^ u) ^ 2
    have hd_eq : (2 ^ (u + 1)) ^ 2 = d := by dsimp [d]; rw [pow_succ]; ring
    have hd_pos : 1 ≤ d := by
      have : 0 < (2 ^ u) ^ 2 := pow_pos (pow_pos (by norm_num : 0 < 2) u) 2
      dsimp [d]; omega
    have hd_int_ne : (d : ℤ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd_pos)
    have h4d_eq : 8 * h = 4 * d := by dsimp [h, d]; ring
    have h8_dvd_d : (8 : ℤ) ∣ (d : ℤ) := by
      have hu_eq : u = (u - 1) + 1 := by omega
      dsimp [d]
      rw [hu_eq, pow_add]
      exact ⟨2 * ((2 ^ (u - 1) : ℕ) : ℤ) ^ 2, by push_cast; ring⟩
    let T := (Finset.range (4 * d)).filter
      (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))
    let P : ℕ → Prop := fun x =>
      (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4 = 0 ∨
        (((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4 = 1
    let T₁ := T.filter P
    let T₂ := T.filter (fun x => ¬ P x)
    have hT_card : T.card =
        4 * ((Finset.range d).filter
          (fun x : ℕ => (d : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card :=
      card_sq_sub_dvd_mul 4 d n hd_pos
    have hT_union : T₁.card + T₂.card = T.card := by
      have hsum : (T₁.card : ℤ) + (T₂.card : ℤ) = (T.card : ℤ) := by
        simp only [T₁, T₂, Finset.card_filter]
        push_cast
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ x ∈ T, ((if P x then (1 : ℤ) else 0) + (if ¬ P x then 1 else 0)) = 1 := by
          intro x _; by_cases hx : P x <;> simp [hx]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hsum
    have hT₁_eq :
        ((Finset.range (4 * (2 ^ (u + 1)) ^ 2)).filter (klZeroPred (2 ^ (u + 1)) n)) = T₁ := by
      ext x
      simp only [T₁, T, P, klZeroPred, Finset.mem_filter, Finset.mem_range]
      rw [hd_eq]
      have hd_cast : (((2 ^ (u + 1) : ℕ) : ℤ) ^ 2) = (d : ℤ) := by
        norm_cast
      rw [hd_cast, and_assoc]
    have hshift : ∀ x ∈ T,
        (x + h) % (4 * d) ∈ T ∧
          ((((((x + h) % (4 * d) : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4 =
            ((((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) + 2) % 4) := by
      intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_range] at hx ⊢
      obtain ⟨y, rfl, hy_odd⟩ :=
        even_and_odd_half_of_eight_dvd_sq_sub hn (dvd_trans h8_dvd_d hx.2)
      let x' : ℕ := (2 * y + h) % (4 * d)
      have hx'_lt : x' < 4 * d := Nat.mod_lt _ (by omega)
      have hx'_cong : ((2 * y + h : ℕ) : ℤ) - (x' : ℤ) =
          (((2 * y + h) / (4 * d) : ℕ) : ℤ) * ((4 * d : ℕ) : ℤ) := by
        have hdiv := Nat.div_add_mod (2 * y + h) (4 * d)
        dsimp [x'] at hdiv ⊢
        have : (4 * d) * ((2 * y + h) / (4 * d)) + x' = 2 * y + h := hdiv
        have hcast : (((4 * d) * ((2 * y + h) / (4 * d)) + x' : ℕ) : ℤ) =
            ((2 * y + h : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at hcast ⊢
        linarith
      let q_wrap : ℤ := (((2 * y + h) / (4 * d) : ℕ) : ℤ)
      have hsq_wrap : ((x' : ℤ) ^ 2 - 4 * (n : ℤ)) =
          (((2 * y + h : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
            ((-4 * q_wrap * (((2 * y + h : ℕ) : ℤ) + (x' : ℤ))) * (d : ℤ)) := by
        have hsub : (x' : ℤ) - ((2 * y + h : ℕ) : ℤ) = -4 * q_wrap * (d : ℤ) := by
          dsimp [q_wrap] at hx'_cong ⊢
          linarith
        calc ((x' : ℤ) ^ 2 - 4 * (n : ℤ))
            = (((2 * y + h : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
                ((x' : ℤ) - ((2 * y + h : ℕ) : ℤ)) *
                  (((2 * y + h : ℕ) : ℤ) + (x' : ℤ)) := by ring
          _ = (((2 * y + h : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
                ((-4 * q_wrap * (((2 * y + h : ℕ) : ℤ) + (x' : ℤ))) * (d : ℤ)) := by
              rw [hsub]; ring
      have hsq_add : (((2 * y + h : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) =
          (((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
            (2 * (y : ℤ) + ((2 ^ u : ℕ) : ℤ) ^ 2) * (d : ℤ) := by
        dsimp [h, d]; ring
      have hx'_eq : ((x' : ℤ) ^ 2 - 4 * (n : ℤ)) =
          (((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
            (2 * (y : ℤ) + ((2 ^ u : ℕ) : ℤ) ^ 2 -
              4 * q_wrap * (((2 * y + h : ℕ) : ℤ) + (x' : ℤ))) * (d : ℤ) := by
        rw [hsq_wrap, hsq_add]; ring
      have hx'_dvd : (d : ℤ) ∣ ((x' : ℤ) ^ 2 - 4 * (n : ℤ)) := by
        rw [hx'_eq]
        exact dvd_add hx.2 (dvd_mul_left (d : ℤ) _)
      refine ⟨⟨hx'_lt, hx'_dvd⟩, ?_⟩
      change (((x' : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4 =
        (((((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) + 2) % 4
      rw [hx'_eq, Int.add_mul_ediv_right _ _ hd_int_ne]
      have h4_2u : (4 : ℤ) ∣ (((2 ^ u : ℕ) : ℤ) ^ 2) := by
        have hu_eq : u = (u - 1) + 1 := by omega
        rw [hu_eq, pow_add]
        exact ⟨((2 ^ (u - 1) : ℕ) : ℤ) ^ 2, by push_cast; ring⟩
      obtain ⟨k₁, hk₁⟩ := h4_2u
      rcases hy_odd with ⟨m_y, rfl⟩
      have h2y : 2 * ((2 * m_y + 1 : ℕ) : ℤ) = 4 * (m_y : ℤ) + 2 := by push_cast; ring
      have hgrouping :
          ((((2 * (2 * m_y + 1) : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ) +
            (2 * ((2 * m_y + 1 : ℕ) : ℤ) + ((2 ^ u : ℕ) : ℤ) ^ 2 -
              4 * q_wrap * (((2 * (2 * m_y + 1) + h : ℕ) : ℤ) + (x' : ℤ)))) =
          (((((2 * (2 * m_y + 1) : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) + 2) +
            ((m_y : ℤ) + k₁ - q_wrap * (((2 * (2 * m_y + 1) + h : ℕ) : ℤ) + (x' : ℤ))) * 4 := by
        rw [hk₁, h2y]; ring
      rw [hgrouping, Int.add_mul_emod_self_right]
    have hbij : T₁.card = T₂.card := by
      refine Finset.card_bij (fun x _ => (x + h) % (4 * d)) ?_ ?_ ?_
      · intro x hx
        simp only [T₁, T₂, P, Finset.mem_filter] at hx ⊢
        obtain ⟨hxT_mem, hq_mod⟩ := hshift x hx.1
        refine ⟨hxT_mem, ?_⟩
        rw [hq_mod]
        have := hx.2
        omega
      · intro x₁ hx₁ x₂ hx₂ hEq
        simp only [T₁, T, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
        have h1 : ((x₁ + h) % (4 * d) + 7 * h) % (4 * d) = x₁ := by
          rw [Nat.mod_add_mod]
          have : x₁ + h + 7 * h = x₁ + (4 * d) * 1 := by rw [← h4d_eq]; ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx₁.1.1]
        have h2 : ((x₂ + h) % (4 * d) + 7 * h) % (4 * d) = x₂ := by
          rw [Nat.mod_add_mod]
          have : x₂ + h + 7 * h = x₂ + (4 * d) * 1 := by rw [← h4d_eq]; ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx₂.1.1]
        rw [← h1, ← h2, hEq]
      · intro y hy
        simp only [T₂, P, Finset.mem_filter] at hy
        have hy_lt : y < 4 * d := (Finset.mem_range.mp (Finset.mem_filter.mp hy.1).1)
        let x : ℕ := (y + 7 * h) % (4 * d)
        have hxy : (x + h) % (4 * d) = y := by
          dsimp [x]
          rw [Nat.mod_add_mod]
          have : y + 7 * h + h = y + (4 * d) * 1 := by rw [← h4d_eq]; ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy_lt]
        have hx_in_T : x ∈ T := by
          have hiter : ∀ k : ℕ, ∀ z ∈ T, (z + k * h) % (4 * d) ∈ T := by
            intro k
            induction k with
            | zero =>
              intro z hz
              have hz_lt : z < 4 * d := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
              simpa [Nat.mod_eq_of_lt hz_lt] using hz
            | succ k ihk =>
              intro z hz
              have hstep := (hshift ((z + k * h) % (4 * d)) (ihk z hz)).1
              rw [Nat.mod_add_mod] at hstep
              have : z + k * h + h = z + (k + 1) * h := by ring
              rwa [this] at hstep
          exact hiter 7 y hy.1
        obtain ⟨_, hq_mod⟩ := hshift x hx_in_T
        rw [hxy] at hq_mod
        refine ⟨x, Finset.mem_filter.mpr ⟨hx_in_T, ?_⟩, hxy⟩
        dsimp [P]
        have hnotP := hy.2
        have hrem : ((((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4) = 0 ∨
            ((((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4) = 1 ∨
            ((((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4) = 2 ∨
            ((((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4) = 3 := by omega
        omega
    rw [hT₁_eq]
    dsimp only [d] at hT_card
    omega

private lemma sum_klZero_even_diag_unramified {n : ℕ} (hn : Odd n) (m : ℕ) :
    (∑ u ∈ Finset.range ((2 * m) / 2 + 1),
      ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (2 * m - 2 * u)) (2 ^ u) n) =
      4 * ((2 ^ (2 * m) : ℕ) : ℤ) := by
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [klZero_one_one]
  · let A : ℕ → ℕ := fun u =>
      ((Finset.range (4 * (2 ^ u) ^ 2)).filter (klZeroPred (2 ^ u) n)).card
    let B : ℕ → ℕ := fun u =>
      ((Finset.range (4 * (2 ^ u) ^ 2)).filter
        (fun x : ℕ => ((4 * (2 ^ u) ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))).card
    have hA0 : A 0 = 4 := by
      dsimp only [A]
      have : (Finset.range (4 * (2 ^ 0) ^ 2)).filter (klZeroPred (2 ^ 0) n) = Finset.range 4 := by
        ext x; simp [klZeroPred_one]
      rw [this, Finset.card_range]
    have hAB : ∀ u : ℕ, A (u + 1) = 2 * B u :=
      card_klZeroPred_step_unramified hn
    have hterm_lt : ∀ u < m,
        klZero (2 ^ (2 * m - 2 * u)) (2 ^ u) n =
          ((2 ^ (2 * m - 2 * u) : ℕ) : ℤ) * ((A u : ℤ) - (B u : ℤ)) := by
      intro u hu
      unfold klZero
      have hrange : 4 * 2 ^ (2 * m - 2 * u) * (2 ^ u) ^ 2 =
          2 ^ (2 * m - 2 * u) * (4 * (2 ^ u) ^ 2) := by ring
      have hpow_even : 2 ^ (2 * m - 2 * u) = 2 ^ (2 * (m - u)) := by congr 1; omega
      let S_all := (Finset.range (2 ^ (2 * m - 2 * u) * (4 * (2 ^ u) ^ 2))).filter
        (klZeroPred (2 ^ u) n)
      let S_sub := (Finset.range (2 ^ (2 * m - 2 * u) * (4 * (2 ^ u) ^ 2))).filter
        (fun x : ℕ => ((4 * (2 ^ u) ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 - 4 * (n : ℤ)))
      change (∑ a ∈ (Finset.range (4 * 2 ^ (2 * m - 2 * u) * (2 ^ u) ^ 2)).filter
          (klZeroPred (2 ^ u) n),
        kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2))
          (2 ^ (2 * m - 2 * u))) =
        ((2 ^ (2 * m - 2 * u) : ℕ) : ℤ) * ((A u : ℤ) - (B u : ℤ))
      rw [hrange]
      have hkr : ∀ a ∈ S_all,
          kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2))
              (2 ^ (2 * m - 2 * u)) =
            if a ∈ S_sub then 0 else 1 := by
        intro a ha
        simp only [S_all, S_sub, klZeroPred, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hkr_val :
            kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2))
              (2 ^ (2 * m - 2 * u)) =
            if (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) % 2 = 0 then 0 else 1 := by
          rw [hpow_even, kroneckerPos_two_pow, kroneckerTwo_even_pow _ (by omega : 1 ≤ m - u)]
        rw [hkr_val]
        have hiff :
            ((((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) % 2 = 0) ↔
              (a < 2 ^ (2 * m - 2 * u) * (4 * (2 ^ u) ^ 2) ∧
                ((4 * (2 ^ u) ^ 2 : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ))) := by
          have hq := (Int.mul_ediv_cancel' ha.2.1).symm
          have hmod4 := ha.2.2
          constructor
          · intro hmod2
            have hmod4_0 : (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) % 4 = 0 := by
              omega
            obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod4_0
            refine ⟨ha.1, k, ?_⟩
            rw [hq, hk]
            push_cast; ring
          · rintro ⟨_, k, hk⟩
            have h2u_pos : (0 : ℤ) < ((2 ^ u : ℕ) : ℤ) :=
              Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < 2) u)
            have h2u_ne : (((2 ^ u : ℕ) : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos h2u_pos)
            have hq_eq : (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) = 4 * k := by
              apply mul_left_cancel₀ h2u_ne
              calc (((2 ^ u : ℕ) : ℤ) ^ 2) *
                    (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2))
                  = (a : ℤ) ^ 2 - 4 * (n : ℤ) := hq.symm
                _ = ((4 * (2 ^ u) ^ 2 : ℕ) : ℤ) * k := hk
                _ = (((2 ^ u : ℕ) : ℤ) ^ 2) * (4 * k) := by push_cast; ring
            omega
        by_cases hcond : (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) % 2 = 0
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
        · rw [ite_eq_right hcond, ite_eq_right (fun hc => hcond (hiff.mpr hc))]
      change (∑ a ∈ S_all,
          kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2))
            (2 ^ (2 * m - 2 * u))) =
        ((2 ^ (2 * m - 2 * u) : ℕ) : ℤ) * ((A u : ℤ) - (B u : ℤ))
      rw [Finset.sum_congr rfl hkr]
      have hsub : S_sub ⊆ S_all := by
        intro a ha
        simp only [S_sub, S_all, klZeroPred, Finset.mem_filter, Finset.mem_range] at ha ⊢
        obtain ⟨k, hk⟩ := ha.2
        have hdvd_2u : (((2 ^ u : ℕ) : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) :=
          ⟨4 * k, by rw [hk]; push_cast; ring⟩
        have h2u_pos : (0 : ℤ) < ((2 ^ u : ℕ) : ℤ) :=
          Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < 2) u)
        have h2u_ne : (((2 ^ u : ℕ) : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos h2u_pos)
        have hq_eq : (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) = 4 * k := by
          have : ((a : ℤ) ^ 2 - 4 * (n : ℤ)) = (4 * k) * (((2 ^ u : ℕ) : ℤ) ^ 2) := by
            rw [hk]; push_cast; ring
          rw [this, Int.mul_ediv_cancel _ h2u_ne]
        exact ⟨ha.1, hdvd_2u, Or.inl (by rw [hq_eq]; omega)⟩
      have hsplit : (∑ a ∈ S_all, (if a ∈ S_sub then (0 : ℤ) else 1)) =
          (S_all.card : ℤ) - (S_sub.card : ℤ) := by
        have h1 : (∑ a ∈ S_all, ((1 : ℤ) - (if a ∈ S_sub then (1 : ℤ) else 0))) =
            (∑ a ∈ S_all, (if a ∈ S_sub then (0 : ℤ) else 1)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          split_ifs <;> norm_num
        rw [← h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hS_all : S_all.card = 2 ^ (2 * m - 2 * u) * A u :=
        card_klZeroPred_mul (2 ^ (2 * m - 2 * u)) (2 ^ u) n (pow_pos (by norm_num : 0 < 2) u)
      have hS_sub : S_sub.card = 2 ^ (2 * m - 2 * u) * B u := by
        have h4pos : 1 ≤ 4 * (2 ^ u) ^ 2 := by
          have : 0 < (2 ^ u) ^ 2 := pow_pos (pow_pos (by norm_num : 0 < 2) u) 2
          omega
        exact card_sq_sub_dvd_mul (2 ^ (2 * m - 2 * u)) (4 * (2 ^ u) ^ 2) n h4pos
      rw [hsplit, hS_all, hS_sub]
      push_cast; ring
    have hterm_top : klZero 1 (2 ^ m) n = (A m : ℤ) := by
      unfold klZero
      have h1 : 4 * 1 * (2 ^ m) ^ 2 = 4 * (2 ^ m) ^ 2 := by ring
      change (∑ a ∈ (Finset.range (4 * 1 * (2 ^ m) ^ 2)).filter (klZeroPred (2 ^ m) n),
          kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ m : ℕ) : ℤ) ^ 2)) 1) = (A m : ℤ)
      rw [h1]
      have hkr1 : ∀ a ∈ (Finset.range (4 * (2 ^ m) ^ 2)).filter (klZeroPred (2 ^ m) n),
          kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ m : ℕ) : ℤ) ^ 2)) 1 = 1 := by
        intro a _
        exact kroneckerPos_one _
      rw [Finset.sum_congr rfl hkr1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, hterm_top]
    let g : ℕ → ℤ := fun u => ((2 ^ (2 * m - u) : ℕ) : ℤ) * (A u : ℤ)
    have htele : ∀ u ∈ Finset.range m,
        ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (2 * m - 2 * u)) (2 ^ u) n = g u - g (u + 1) := by
      intro u hu
      rw [Finset.mem_range] at hu
      rw [hterm_lt u hu]
      dsimp only [g]
      have hpow1 : ((2 ^ u : ℕ) : ℤ) * ((2 ^ (2 * m - 2 * u) : ℕ) : ℤ) =
          ((2 ^ (2 * m - u) : ℕ) : ℤ) := by
        norm_cast; rw [← pow_add]; congr 1; omega
      have hpow2 : ((2 ^ (2 * m - u) : ℕ) : ℤ) =
          2 * ((2 ^ (2 * m - (u + 1)) : ℕ) : ℤ) := by
        have hexp : 2 * m - u = (2 * m - (u + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        push_cast; ring
      have hABu : (A (u + 1) : ℤ) = 2 * (B u : ℤ) := by exact_mod_cast hAB u
      rw [hABu]
      calc ((2 ^ u : ℕ) : ℤ) * (((2 ^ (2 * m - 2 * u) : ℕ) : ℤ) * ((A u : ℤ) - (B u : ℤ)))
          = (((2 ^ u : ℕ) : ℤ) * ((2 ^ (2 * m - 2 * u) : ℕ) : ℤ)) * ((A u : ℤ) - (B u : ℤ)) := by
            ring
        _ = ((2 ^ (2 * m - u) : ℕ) : ℤ) * (A u : ℤ) -
              ((2 ^ (2 * m - u) : ℕ) : ℤ) * (B u : ℤ) := by rw [hpow1]; ring
        _ = ((2 ^ (2 * m - u) : ℕ) : ℤ) * (A u : ℤ) -
              ((2 ^ (2 * m - (u + 1)) : ℕ) : ℤ) * (2 * (B u : ℤ)) := by rw [hpow2]; ring
    rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
    dsimp only [g]
    have hsubm : 2 * m - m = m := by omega
    rw [Nat.sub_zero, hsubm, hA0]
    push_cast; ring

private lemma klZero_two_one_unramified {n : ℕ} (hn : Odd n) :
    klZero 2 1 n = -4 := by
  unfold klZero
  have hfilt : (Finset.range (4 * 2 * 1 ^ 2)).filter (klZeroPred 1 n) = Finset.range 8 := by
    ext x; simp [klZeroPred_one]
  change (∑ a ∈ (Finset.range (4 * 2 * 1 ^ 2)).filter (klZeroPred 1 n),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) 2) = -4
  rw [hfilt]
  rcases hn with ⟨t, rfl⟩
  have hterm : ∀ a : ℕ,
      kroneckerPos (((a : ℤ) ^ 2 - 4 * ((2 * t + 1 : ℕ) : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) 2 =
        if a % 2 = 0 then 0 else -1 := by
    intro a
    rw [kroneckerPos_two]
    have hdiv : (((a : ℤ) ^ 2 - 4 * ((2 * t + 1 : ℕ) : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) =
        (a : ℤ) ^ 2 - 8 * (t : ℤ) - 4 := by
      push_cast; rw [Int.ediv_one]; ring
    rw [hdiv]
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have ha2 : (k + k) % 2 = 0 := by omega
      rw [ite_eq_left ha2]
      unfold kroneckerTwo
      have hsq : ((k + k : ℕ) : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 := by push_cast; ring
      rw [hsq]
      omega
    · have ha2 : ¬ ((2 * k + 1) % 2 = 0) := by omega
      rw [ite_eq_right ha2]
      have hodd_sq := odd_sq_mod_eight (f := 2 * k + 1) ⟨k, rfl⟩
      unfold kroneckerTwo
      omega
  simp_rw [hterm]
  decide

private lemma klZero_two_two_unramified {n : ℕ} (hn : Odd n) :
    klZero 2 2 n = 0 := by
  unfold klZero
  change (∑ a ∈ (Finset.range (4 * 2 * 2 ^ 2)).filter (klZeroPred 2 n),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((2 : ℕ) : ℤ) ^ 2) 2) = 0
  rcases hn with ⟨t, rfl⟩
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · refine Finset.sum_eq_zero (fun a ha => ?_)
    simp only [klZeroPred, Finset.mem_filter, Finset.mem_range] at ha
    have ha_even : 2 ∣ a := two_dvd_of_four_dvd_sq_sub (by simpa using ha.2.1)
    obtain ⟨y, rfl⟩ := ha_even
    have hq : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (s + s) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
        (y : ℤ) ^ 2 - 4 * (s : ℤ) - 1 := by
      have : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (s + s) + 1 : ℕ) : ℤ)) =
          ((y : ℤ) ^ 2 - 4 * (s : ℤ) - 1) * 4 := by push_cast; ring
      rw [this]
      exact Int.mul_ediv_cancel _ (by norm_num)
    have hmod := ha.2.2
    rw [hq] at hmod ⊢
    rw [kroneckerPos_two]
    unfold kroneckerTwo
    have heven_q : ((y : ℤ) ^ 2 - 4 * (s : ℤ) - 1) % 2 = 0 := by
      rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exfalso
        have hsq : ((m + m : ℕ) : ℤ) ^ 2 = 4 * (m : ℤ) ^ 2 := by push_cast; ring
        omega
      · have hsq : ((2 * m + 1 : ℕ) : ℤ) ^ 2 = 4 * ((m : ℤ) ^ 2 + (m : ℤ)) + 1 := by
          push_cast; ring
        omega
    rw [ite_eq_left heven_q]
  · have hset : (Finset.range (4 * 2 * 2 ^ 2)).filter
        (klZeroPred 2 (2 * (2 * s + 1) + 1)) =
        (Finset.range 8).image (fun k => 4 * k) := by
      ext x
      simp only [klZeroPred, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx, hdvd, hmod⟩
        have hx_even : 2 ∣ x := two_dvd_of_four_dvd_sq_sub (by simpa using hdvd)
        obtain ⟨y, rfl⟩ := hx_even
        have hq : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
            (y : ℤ) ^ 2 - 4 * (s : ℤ) - 3 := by
          have : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) =
              ((y : ℤ) ^ 2 - 4 * (s : ℤ) - 3) * 4 := by push_cast; ring
          rw [this]
          exact Int.mul_ediv_cancel _ (by norm_num)
        rw [hq] at hmod
        have hy_even : y % 2 = 0 := by
          rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · omega
          · exfalso
            have : (((2 * m + 1 : ℕ) : ℤ) ^ 2 - 4 * (s : ℤ) - 3) % 4 = 2 := by
              have hsq : ((2 * m + 1 : ℕ) : ℤ) ^ 2 = 4 * ((m : ℤ) ^ 2 + (m : ℤ)) + 1 := by
                push_cast; ring
              omega
            omega
        norm_num at hx
        exact ⟨y / 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨by omega, ⟨4 * (k : ℤ) ^ 2 - 4 * (s : ℤ) - 3, by push_cast; ring⟩, ?_⟩
        have hq : (((4 * k : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
            4 * ((k : ℤ) ^ 2 - (s : ℤ) - 1) + 1 := by
          have : (((4 * k : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) =
              (4 * ((k : ℤ) ^ 2 - (s : ℤ) - 1) + 1) * 4 := by push_cast; ring
          rw [this]
          exact Int.mul_ediv_cancel _ (by norm_num)
        rw [hq]
        right; omega
    rw [hset, Finset.sum_image (fun a _ b _ h => by omega)]
    have hval : ∀ k : ℕ,
        kroneckerPos ((((4 * k : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) /
          ((2 : ℕ) : ℤ) ^ 2) 2 =
        if k % 2 = 0 then kroneckerTwo (-4 * (s : ℤ) - 3)
        else -kroneckerTwo (-4 * (s : ℤ) - 3) := by
      intro k
      rw [kroneckerPos_two]
      have hq : (((4 * k : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) ^ 2 =
          4 * (k : ℤ) ^ 2 - 4 * (s : ℤ) - 3 := by
        have : (((4 * k : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * s + 1) + 1 : ℕ) : ℤ)) =
            (4 * (k : ℤ) ^ 2 - 4 * (s : ℤ) - 3) * 4 := by push_cast; ring
        rw [this]
        exact Int.mul_ediv_cancel _ (by norm_num)
      rw [hq]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hk0 : (m + m) % 2 = 0 := by omega
        rw [ite_eq_left hk0]
        apply kroneckerTwo_mod_eight
        have : 4 * ((m + m : ℕ) : ℤ) ^ 2 = 8 * (2 * (m : ℤ) ^ 2) := by push_cast; ring
        rw [this]
        omega
      · have hk1 : ¬ ((2 * m + 1) % 2 = 0) := by omega
        rw [ite_eq_right hk1]
        apply kroneckerTwo_add_four_mod_eight
        have : 4 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 = 8 * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ)) + 4 := by
          push_cast; ring
        rw [this]
        omega
    simp_rw [hval]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

private lemma klZero_two_pow_unramified_ge_two {n : ℕ} (hn : Odd n) {u : ℕ} (hu : 2 ≤ u) :
    klZero 2 (2 ^ u) n = 0 := by
  unfold klZero
  let d : ℕ := (2 ^ u) ^ 2
  have hd_pos : 1 ≤ d := pow_pos (pow_pos (by norm_num : 0 < 2) u) 2
  have hd_int_ne : (d : ℤ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd_pos)
  have h8_dvd_d : (8 : ℤ) ∣ (d : ℤ) := by
    have hu_eq : u = (u - 2) + 2 := by omega
    dsimp [d]
    rw [hu_eq, pow_add]
    exact ⟨2 * ((2 ^ (u - 2) : ℕ) : ℤ) ^ 2, by push_cast; ring⟩
  let S := (Finset.range (8 * d)).filter (klZeroPred (2 ^ u) n)
  have hrange : 4 * 2 * (2 ^ u) ^ 2 = 8 * d := rfl
  change (∑ a ∈ (Finset.range (4 * 2 * (2 ^ u) ^ 2)).filter (klZeroPred (2 ^ u) n),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) 2) = 0
  rw [hrange]
  change (∑ a ∈ S,
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) 2) = 0
  have hshift : ∀ x ∈ S,
      (x + d) % (8 * d) ∈ S ∧
        ((((((x + d) % (8 * d) : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 8 =
          ((((x : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) + 4) % 8) := by
    intro x hx
    simp only [S, klZeroPred, Finset.mem_filter, Finset.mem_range] at hx ⊢
    have hd_cast : (((2 ^ u : ℕ) : ℤ) ^ 2) = (d : ℤ) := by norm_cast
    rw [hd_cast] at hx ⊢
    obtain ⟨y, rfl, hy_odd⟩ :=
      even_and_odd_half_of_eight_dvd_sq_sub hn (dvd_trans h8_dvd_d hx.2.1)
    let x' : ℕ := (2 * y + d) % (8 * d)
    have hx'_lt : x' < 8 * d := Nat.mod_lt _ (by omega)
    let q_wrap : ℤ := (((2 * y + d) / (8 * d) : ℕ) : ℤ)
    have hsub : (x' : ℤ) - ((2 * y + d : ℕ) : ℤ) = -8 * q_wrap * (d : ℤ) := by
      have hdiv := Nat.div_add_mod (2 * y + d) (8 * d)
      dsimp [x'] at hdiv ⊢
      have hcast : (((8 * d) * ((2 * y + d) / (8 * d)) + x' : ℕ) : ℤ) =
          ((2 * y + d : ℕ) : ℤ) := by exact_mod_cast hdiv
      dsimp [q_wrap]
      push_cast at hcast
      linarith
    have hx'_eq : ((x' : ℤ) ^ 2 - 4 * (n : ℤ)) =
        (((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
          (4 * (y : ℤ) + (d : ℤ) -
            8 * q_wrap * (((2 * y + d : ℕ) : ℤ) + (x' : ℤ))) * (d : ℤ) := by
      calc ((x' : ℤ) ^ 2 - 4 * (n : ℤ))
          = (((2 * y + d : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
              ((x' : ℤ) - ((2 * y + d : ℕ) : ℤ)) *
                (((2 * y + d : ℕ) : ℤ) + (x' : ℤ)) := by ring
        _ = (((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
              (4 * (y : ℤ) + (d : ℤ)) * (d : ℤ) +
              (-8 * q_wrap * (d : ℤ)) *
                (((2 * y + d : ℕ) : ℤ) + (x' : ℤ)) := by
            rw [hsub]; push_cast; ring
        _ = (((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) +
              (4 * (y : ℤ) + (d : ℤ) -
                8 * q_wrap * (((2 * y + d : ℕ) : ℤ) + (x' : ℤ))) * (d : ℤ) := by ring
    have hx'_dvd : (d : ℤ) ∣ ((x' : ℤ) ^ 2 - 4 * (n : ℤ)) := by
      rw [hx'_eq]
      exact dvd_add hx.2.1 (dvd_mul_left (d : ℤ) _)
    have hq_mod8 :
        (((x' : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 8 =
          (((((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) + 4) % 8 := by
      rw [hx'_eq, Int.add_mul_ediv_right _ _ hd_int_ne]
      obtain ⟨k₁, hk₁⟩ := h8_dvd_d
      rcases hy_odd with ⟨m_y, rfl⟩
      have h4y : 4 * ((2 * m_y + 1 : ℕ) : ℤ) = 8 * (m_y : ℤ) + 4 := by push_cast; ring
      have hgrouping :
          ((((2 * (2 * m_y + 1) : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ) +
            (4 * ((2 * m_y + 1 : ℕ) : ℤ) + (d : ℤ) -
              8 * q_wrap * (((2 * (2 * m_y + 1) + d : ℕ) : ℤ) + (x' : ℤ)))) =
          (((((2 * (2 * m_y + 1) : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) + 4) +
            ((m_y : ℤ) + k₁ - q_wrap * (((2 * (2 * m_y + 1) + d : ℕ) : ℤ) + (x' : ℤ))) * 8 := by
        rw [hk₁, h4y]; ring
      rw [hgrouping, Int.add_mul_emod_self_right]
    have hq_mod4 :
        (((x' : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4 =
          ((((2 * y : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) % 4 := by
      omega
    exact ⟨⟨hx'_lt, hx'_dvd, by rw [hq_mod4]; exact hx.2.2⟩, hq_mod8⟩
  have hneg :
      (∑ a ∈ S, kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) 2) =
      -(∑ a ∈ S, kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / (d : ℤ)) 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun x => (x + d) % (8 * d)) ?_ ?_ ?_ ?_
    · intro x hx
      exact (hshift x hx).1
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      dsimp at hEq
      have h1 : ((x₁ + d) % (8 * d) + 7 * d) % (8 * d) = x₁ := by
        rw [Nat.mod_add_mod]
        have : x₁ + d + 7 * d = x₁ + (8 * d) * 1 := by ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx₁.1]
      have h2 : ((x₂ + d) % (8 * d) + 7 * d) % (8 * d) = x₂ := by
        rw [Nat.mod_add_mod]
        have : x₂ + d + 7 * d = x₂ + (8 * d) * 1 := by ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx₂.1]
      rw [← h1, ← h2, hEq]
    · intro y hy
      rw [Finset.mem_coe] at hy
      have hy_lt : y < 8 * d := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      let x : ℕ := (y + 7 * d) % (8 * d)
      have hxy : (x + d) % (8 * d) = y := by
        dsimp [x]
        rw [Nat.mod_add_mod]
        have : y + 7 * d + d = y + (8 * d) * 1 := by ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy_lt]
      have hx_in_S : x ∈ S := by
        have hiter : ∀ k : ℕ, ∀ z ∈ S, (z + k * d) % (8 * d) ∈ S := by
          intro k
          induction k with
          | zero =>
            intro z hz
            have hz_lt : z < 8 * d := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
            simpa [Nat.mod_eq_of_lt hz_lt] using hz
          | succ k ihk =>
            intro z hz
            have hstep := (hshift ((z + k * d) % (8 * d)) (ihk z hz)).1
            rw [Nat.mod_add_mod] at hstep
            have : z + k * d + d = z + (k + 1) * d := by ring
            rwa [this] at hstep
        exact hiter 7 y hy
      exact ⟨x, Finset.mem_coe.mpr hx_in_S, hxy⟩
    · intro x hx
      rw [kroneckerPos_two, kroneckerPos_two]
      have h1 := kroneckerTwo_add_four_mod_eight (hshift x hx).2
      linarith
  omega

private lemma sum_klZero_odd_diag_unramified {n : ℕ} (hn : Odd n) (m : ℕ) :
    (∑ u ∈ Finset.range ((2 * m + 1) / 2 + 1),
      ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (2 * m + 1 - 2 * u)) (2 ^ u) n) =
      -4 * ((2 ^ (2 * m) : ℕ) : ℤ) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, Finset.sum_range_succ']
  have htail : ∀ j ∈ Finset.range m,
      ((2 ^ (j + 1) : ℕ) : ℤ) * klZero (2 ^ (2 * m + 1 - 2 * (j + 1))) (2 ^ (j + 1)) n = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hexp : 2 * m + 1 - 2 * (j + 1) = 2 * (m - 1 - j) + 1 := by omega
    rw [hexp, klZero_two_odd_pow (m - 1 - j) (2 ^ (j + 1)) n (pow_pos (by norm_num : 0 < 2) _)]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [klZero_two_two_unramified hn]
    · rw [klZero_two_pow_unramified_ge_two hn (by omega : 2 ≤ j + 1), mul_zero, mul_zero]
  rw [Finset.sum_eq_zero htail, zero_add, pow_zero, Nat.cast_one, one_mul, Nat.sub_zero,
    klZero_two_odd_pow m 1 n le_rfl, klZero_two_one_unramified hn]
  ring

private lemma klZero_two_pow_one_ramified {n : ℕ} (h2n : 2 ∣ n) {v : ℕ} (hv : 1 ≤ v) :
    klZero (2 ^ v) 1 n = 4 * (((2 ^ v : ℕ) : ℤ) - ((2 ^ (v - 1) : ℕ) : ℤ)) := by
  unfold klZero
  have hfilt : (Finset.range (4 * 2 ^ v * 1 ^ 2)).filter (klZeroPred 1 n) =
      Finset.range (4 * 2 ^ v) := by
    ext x; simp [klZeroPred_one]
  change (∑ a ∈ (Finset.range (4 * 2 ^ v * 1 ^ 2)).filter (klZeroPred 1 n),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) (2 ^ v)) =
    4 * (((2 ^ v : ℕ) : ℤ) - ((2 ^ (v - 1) : ℕ) : ℤ))
  rw [hfilt]
  obtain ⟨m, rfl⟩ := h2n
  have hterm : ∀ a ∈ Finset.range (4 * 2 ^ v),
      kroneckerPos (((a : ℤ) ^ 2 - 4 * ((2 * m : ℕ) : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) (2 ^ v) =
        if 2 ∣ a then 0 else 1 := by
    intro a _
    rw [kroneckerPos_two_pow]
    have hdiv1 : (((a : ℤ) ^ 2 - 4 * ((2 * m : ℕ) : ℤ)) / ((1 : ℕ) : ℤ) ^ 2) =
        (a : ℤ) ^ 2 - 8 * (m : ℤ) := by
      push_cast; rw [Int.ediv_one]; ring
    rw [hdiv1]
    have hkr2 : kroneckerTwo ((a : ℤ) ^ 2 - 8 * (m : ℤ)) = kroneckerTwo ((a : ℤ) ^ 2) := by
      apply kroneckerTwo_mod_eight
      omega
    rw [hkr2]
    by_cases ha2 : 2 ∣ a
    · rw [ite_eq_left ha2]
      obtain ⟨k, rfl⟩ := ha2
      have : kroneckerTwo (((2 * k : ℕ) : ℤ) ^ 2) = 0 := by
        unfold kroneckerTwo
        have hsq : ((2 * k : ℕ) : ℤ) ^ 2 = 2 * (2 * (k : ℤ) ^ 2) := by push_cast; ring
        rw [hsq]; omega
      rw [this, zero_pow (by omega)]
    · rw [ite_eq_right ha2]
      have ha_odd : Odd a := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      have h8 := odd_sq_mod_eight ha_odd
      have : kroneckerTwo ((a : ℤ) ^ 2) = 1 := by
        unfold kroneckerTwo
        omega
      rw [this, one_pow]
  rw [Finset.sum_congr rfl hterm]
  let S_even := (Finset.range (4 * 2 ^ v)).filter (fun a => 2 ∣ a)
  have hsplit : (∑ a ∈ Finset.range (4 * 2 ^ v), (if 2 ∣ a then (0 : ℤ) else 1)) =
      ((4 * 2 ^ v : ℕ) : ℤ) - (S_even.card : ℤ) := by
    have h1 : (∑ a ∈ Finset.range (4 * 2 ^ v), ((1 : ℤ) - (if 2 ∣ a then (1 : ℤ) else 0))) =
        (∑ a ∈ Finset.range (4 * 2 ^ v), (if 2 ∣ a then (0 : ℤ) else 1)) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs <;> norm_num
    rw [← h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_even : S_even.card = 2 * 2 ^ v := by
    rw [← Finset.card_range (2 * 2 ^ v)]
    symm
    refine Finset.card_bij (fun y _ => 2 * y) ?_ ?_ ?_
    · intro y hy
      simp only [S_even, Finset.mem_range, Finset.mem_filter] at hy ⊢
      exact ⟨by omega, dvd_mul_right 2 y⟩
    · intro y₁ _ y₂ _ hEq
      omega
    · intro a ha
      simp only [S_even, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨y, rfl⟩ := ha.2
      exact ⟨y, Finset.mem_range.mpr (by omega), rfl⟩
  rw [hsplit, hcard_even]
  obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have hsub1 : Nat.succ v' - 1 = v' := by omega
  rw [hsub1, Nat.succ_eq_add_one, pow_succ]
  push_cast; ring

private lemma klZero_two_pow_ramified_once {n : ℕ} (h2n : 2 ∣ n) (h4n : ¬ (4 ∣ n))
    (v : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    klZero (2 ^ v) (2 ^ u) n = 0 := by
  unfold klZero
  obtain ⟨m, rfl⟩ := h2n
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2m
    obtain ⟨k, rfl⟩ := h2m
    exact h4n ⟨k, by ring⟩
  have hempty : (Finset.range (4 * 2 ^ v * (2 ^ u) ^ 2)).filter
      (klZeroPred (2 ^ u) (2 * m)) = ∅ := by
    ext x
    simp only [klZeroPred, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
      not_and]
    intro _ hdvd hmod
    rcases eq_or_ne u 1 with rfl | hu1
    · have hx2 : 2 ∣ x := two_dvd_of_four_dvd_sq_sub (by simpa using hdvd)
      obtain ⟨y, rfl⟩ := hx2
      rcases hm_odd with ⟨t, rfl⟩
      have hq : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * t + 1) : ℕ) : ℤ)) /
          (((2 ^ 1 : ℕ) : ℤ) ^ 2) =
          (y : ℤ) ^ 2 - 4 * (t : ℤ) - 2 := by
        have : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((2 * (2 * t + 1) : ℕ) : ℤ)) =
            ((y : ℤ) ^ 2 - 4 * (t : ℤ) - 2) * 4 := by push_cast; ring
        rw [this]
        exact Int.mul_ediv_cancel _ (by norm_num)
      rw [hq] at hmod
      have hysq := int_sq_mod_four_eq_zero_or_one (y : ℤ)
      omega
    · have hu2 : 2 ≤ u := by omega
      have h16_dvd : (16 : ℤ) ∣ (((2 ^ u : ℕ) : ℤ) ^ 2) := by
        have hu_eq : u = (u - 2) + 2 := by omega
        rw [hu_eq, pow_add]
        exact ⟨((2 ^ (u - 2) : ℕ) : ℤ) ^ 2, by push_cast; ring⟩
      obtain ⟨k, hk⟩ := dvd_trans h16_dvd hdvd
      have hx_eq : (x : ℤ) ^ 2 = 16 * k + 8 * (m : ℤ) := by
        push_cast at hk; linarith
      have hx2 : 2 ∣ x := by
        have h2_int : (2 : ℤ) ∣ ((x : ℤ) ^ 2) := ⟨8 * k + 4 * (m : ℤ), by linarith⟩
        have h2_nat : 2 ∣ x ^ 2 := by rw [← Int.natCast_dvd_natCast]; simpa using h2_int
        exact Nat.prime_two.dvd_of_dvd_pow h2_nat
      obtain ⟨y, rfl⟩ := hx2
      have hy_eq : (y : ℤ) ^ 2 = 4 * k + 2 * (m : ℤ) := by
        have : ((2 * y : ℕ) : ℤ) ^ 2 = 4 * (y : ℤ) ^ 2 := by push_cast; ring
        linarith
      have hy2 : 2 ∣ y := by
        have h2_int : (2 : ℤ) ∣ ((y : ℤ) ^ 2) := ⟨2 * k + (m : ℤ), by linarith⟩
        have h2_nat : 2 ∣ y ^ 2 := by rw [← Int.natCast_dvd_natCast]; simpa using h2_int
        exact Nat.prime_two.dvd_of_dvd_pow h2_nat
      obtain ⟨z, rfl⟩ := hy2
      rcases hm_odd with ⟨t, rfl⟩
      have hz_eq : 4 * (z : ℤ) ^ 2 = 4 * k + 2 * (2 * (t : ℤ) + 1) := by
        have : ((2 * z : ℕ) : ℤ) ^ 2 = 4 * (z : ℤ) ^ 2 := by push_cast; ring
        push_cast at hy_eq
        linarith
      omega
  change (∑ a ∈ (Finset.range (4 * 2 ^ v * (2 ^ u) ^ 2)).filter
      (klZeroPred (2 ^ u) (2 * m)),
    kroneckerPos (((a : ℤ) ^ 2 - 4 * ((2 * m : ℕ) : ℤ)) / (((2 ^ u : ℕ) : ℤ) ^ 2)) (2 ^ v)) = 0
  rw [hempty, Finset.sum_empty]

private lemma klZero_two_pow_scale (v u' m : ℕ) :
    klZero (2 ^ v) (2 ^ (u' + 1)) (4 * m) = 2 * klZero (2 ^ v) (2 ^ u') m := by
  unfold klZero
  let L' : ℕ := 4 * 2 ^ v * (2 ^ u') ^ 2
  have hL'_pos : 1 ≤ L' := by
    have : 0 < (2 ^ u') ^ 2 := pow_pos (pow_pos (by norm_num : 0 < 2) u') 2
    have : 0 < 2 ^ v := pow_pos (by norm_num : 0 < 2) v
    dsimp [L']; nlinarith
  have h2u_pos : (0 : ℤ) < ((2 ^ u' : ℕ) : ℤ) :=
    Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < 2) u')
  have h2u_ne : (((2 ^ u' : ℕ) : ℤ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos h2u_pos)
  change (∑ a ∈ (Finset.range (4 * 2 ^ v * (2 ^ (u' + 1)) ^ 2)).filter
      (klZeroPred (2 ^ (u' + 1)) (4 * m)),
    kroneckerPos (((a : ℤ) ^ 2 - 4 * ((4 * m : ℕ) : ℤ)) /
      (((2 ^ (u' + 1) : ℕ) : ℤ) ^ 2)) (2 ^ v)) =
    2 * (∑ y ∈ (Finset.range L').filter (klZeroPred (2 ^ u') m),
      kroneckerPos (((y : ℤ) ^ 2 - 4 * (m : ℤ)) / (((2 ^ u' : ℕ) : ℤ) ^ 2)) (2 ^ v))
  have hrhs :
      (2 : ℤ) * (∑ y ∈ (Finset.range L').filter (klZeroPred (2 ^ u') m),
        kroneckerPos (((y : ℤ) ^ 2 - 4 * (m : ℤ)) / (((2 ^ u' : ℕ) : ℤ) ^ 2)) (2 ^ v)) =
      ∑ qr ∈ (Finset.range 2) ×ˢ ((Finset.range L').filter (klZeroPred (2 ^ u') m)),
        kroneckerPos (((qr.2 : ℤ) ^ 2 - 4 * (m : ℤ)) / (((2 ^ u' : ℕ) : ℤ) ^ 2)) (2 ^ v) := by
    rw [Finset.sum_product]; dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  rw [hrhs]
  symm
  refine Finset.sum_nbij (fun qr : ℕ × ℕ => 2 * (qr.1 * L' + qr.2)) ?_ ?_ ?_ ?_
  · intro qr hqr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr ⊢
    obtain ⟨hq_lt, hr_lt, hr_pred⟩ := hqr
    have hy_lt : qr.1 * L' + qr.2 < 2 * L' := by
      calc qr.1 * L' + qr.2 < qr.1 * L' + L' := Nat.add_lt_add_left hr_lt _
        _ = (qr.1 + 1) * L' := by ring
        _ ≤ 2 * L' := Nat.mul_le_mul_right L' hq_lt
    refine ⟨?_, ?_⟩
    · have hrange : 4 * 2 ^ v * (2 ^ (u' + 1)) ^ 2 = 2 * (2 * L') := by
        dsimp [L']; rw [pow_succ]; ring
      rw [hrange]; omega
    · have hy_pred : klZeroPred (2 ^ u') m (qr.1 * L' + qr.2) := by
        refine (klZeroPred_shift_four_mul_sq (pow_pos (by norm_num : 0 < 2) u') ?_).mpr hr_pred
        have : ((qr.1 * L' + qr.2 : ℕ) : ℤ) - (qr.2 : ℤ) =
            ((qr.1 : ℤ) * ((2 ^ v : ℕ) : ℤ)) * ((4 * (2 ^ u') ^ 2 : ℕ) : ℤ) := by
          dsimp [L']; ring
        rw [this, Int.mul_emod_left]
      unfold klZeroPred at hy_pred ⊢
      have hscale_num : (((2 * (qr.1 * L' + qr.2) : ℕ) : ℤ) ^ 2 - 4 * ((4 * m : ℕ) : ℤ)) =
          (4 : ℤ) * (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) := by
        push_cast; ring
      have hscale_den : (((2 ^ (u' + 1) : ℕ) : ℤ) ^ 2) =
          (4 : ℤ) * (((2 ^ u' : ℕ) : ℤ) ^ 2) := by
        rw [pow_succ]; push_cast; ring
      rw [hscale_num, hscale_den, Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 4)]
      exact ⟨mul_dvd_mul_left 4 hy_pred.1, hy_pred.2⟩
  · intro qr₁ hqr₁ qr₂ hqr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr₁ hqr₂
    dsimp at hEq
    have hy_eq : qr₁.1 * L' + qr₁.2 = qr₂.1 * L' + qr₂.2 := by omega
    have hmod := congrArg (· % L') hy_eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hqr₁.2.1, Nat.mod_eq_of_lt hqr₂.2.1] at hmod
    have hmul : qr₁.1 * L' = qr₂.1 * L' := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hL'_pos hmul) hmod
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    have h4_pa : (4 : ℤ) ∣ (((2 ^ (u' + 1) : ℕ) : ℤ) ^ 2) :=
      ⟨((2 ^ u' : ℕ) : ℤ) ^ 2, by rw [pow_succ]; push_cast; ring⟩
    have hx2 : 2 ∣ x :=
      two_dvd_of_four_dvd_sq_sub (c := ((4 * m : ℕ) : ℤ)) (dvd_trans h4_pa hx.2.1)
    obtain ⟨y, rfl⟩ := hx2
    have hy_lt : y < 2 * L' := by
      have hrange : 4 * 2 ^ v * (2 ^ (u' + 1)) ^ 2 = 2 * (2 * L') := by
        dsimp [L']; rw [pow_succ]; ring
      have := hx.1; omega
    have hy_pred : klZeroPred (2 ^ u') m y := by
      have hx_pred := hx.2
      unfold klZeroPred at hx_pred ⊢
      have hscale_num : (((2 * y : ℕ) : ℤ) ^ 2 - 4 * ((4 * m : ℕ) : ℤ)) =
          (4 : ℤ) * ((y : ℤ) ^ 2 - 4 * (m : ℤ)) := by
        push_cast; ring
      have hscale_den : (((2 ^ (u' + 1) : ℕ) : ℤ) ^ 2) =
          (4 : ℤ) * (((2 ^ u' : ℕ) : ℤ) ^ 2) := by
        rw [pow_succ]; push_cast; ring
      rw [hscale_num, hscale_den,
        Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 4)] at hx_pred
      obtain ⟨k, hk⟩ := hx_pred.1
      refine ⟨⟨k, ?_⟩, hx_pred.2⟩
      linarith
    let q := y / L'
    let r := y % L'
    have hr_lt : r < L' := Nat.mod_lt y hL'_pos
    have hq_lt : q < 2 := (Nat.div_lt_iff_lt_mul hL'_pos).mpr hy_lt
    have hdecomp : q * L' + r = y := by
      dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
    have hr_pred : klZeroPred (2 ^ u') m r := by
      refine (klZeroPred_shift_four_mul_sq (pow_pos (by norm_num : 0 < 2) u')
        (x := y) (r := r) ?_).mp hy_pred
      have : (y : ℤ) - (r : ℤ) =
          ((q : ℤ) * ((2 ^ v : ℕ) : ℤ)) * ((4 * (2 ^ u') ^ 2 : ℕ) : ℤ) := by
        rw [← hdecomp]; dsimp [L']; ring
      rw [this, Int.mul_emod_left]
    exact ⟨(q, r), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_pred⟩⟩), by dsimp only; rw [hdecomp]⟩
  · intro qr _
    have hscale_num : (((2 * (qr.1 * L' + qr.2) : ℕ) : ℤ) ^ 2 - 4 * ((4 * m : ℕ) : ℤ)) =
        (4 : ℤ) * (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) := by
      push_cast; ring
    have hscale_den : (((2 ^ (u' + 1) : ℕ) : ℤ) ^ 2) =
        (4 : ℤ) * (((2 ^ u' : ℕ) : ℤ) ^ 2) := by
      rw [pow_succ]; push_cast; ring
    rw [hscale_num, hscale_den, Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 4)]
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [pow_zero, kroneckerPos_one, kroneckerPos_one]
    · rw [kroneckerPos_two_pow, kroneckerPos_two_pow]
      congr 1
      obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv0
      have hdiff : (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) =
          ((qr.2 : ℤ) ^ 2 - 4 * (m : ℤ)) +
            ((((2 ^ v' : ℕ) : ℤ) *
              ((qr.1 : ℤ) ^ 2 * (L' : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ))) * 8) *
              (((2 ^ u' : ℕ) : ℤ) ^ 2) := by
        dsimp [L']
        rw [pow_succ]
        ring
      have hquot : (((qr.1 * L' + qr.2 : ℕ) : ℤ) ^ 2 - 4 * (m : ℤ)) / (((2 ^ u' : ℕ) : ℤ) ^ 2) =
          (((qr.2 : ℤ) ^ 2 - 4 * (m : ℤ)) / (((2 ^ u' : ℕ) : ℤ) ^ 2)) +
            (((2 ^ v' : ℕ) : ℤ) *
              ((qr.1 : ℤ) ^ 2 * (L' : ℤ) + 2 * (qr.1 : ℤ) * (qr.2 : ℤ))) * 8 := by
        rw [hdiff, Int.add_mul_ediv_right _ _ h2u_ne]
      symm
      apply kroneckerTwo_mod_eight
      rw [hquot, Int.add_mul_emod_self_right]

/-- $2$-adic prime-power diagonal convolution evaluation of `klZero`. -/
lemma sum_klZero_two_pow :
    ∀ (n : ℕ), 1 ≤ n → ∀ (μ : ℕ),
      (∑ k ∈ Finset.range (μ + 1),
        ∑ u ∈ Finset.range (k / 2 + 1),
          ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (k - 2 * u)) (2 ^ u) n) =
        4 * ((2 ^ μ : ℕ) : ℤ) * (localSqDivCount μ (n.factorization 2) : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn μ
    have hn_ne : n ≠ 0 := by omega
    by_cases h2n : 2 ∣ n
    · have hrow0 :
          (∑ k ∈ Finset.range (μ + 1), klZero (2 ^ k) 1 n) = 4 * ((2 ^ μ : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ', pow_zero, klZero_one_one]
        have hstep : ∀ j ∈ Finset.range μ,
            klZero (2 ^ (j + 1)) 1 n =
              4 * ((2 ^ (j + 1) : ℕ) : ℤ) - 4 * ((2 ^ j : ℕ) : ℤ) := by
          intro j _
          have h1 := klZero_two_pow_one_ramified h2n (by omega : 1 ≤ j + 1)
          simp only [Nat.add_sub_cancel] at h1
          linarith
        rw [Finset.sum_congr rfl hstep]
        have htele := Finset.sum_range_sub (fun j => 4 * ((2 ^ j : ℕ) : ℤ)) μ
        rw [htele, pow_zero, Nat.cast_one]
        ring
      by_cases h4n : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4n
        have hm_pos : 1 ≤ m := by omega
        have hm_ne : m ≠ 0 := by omega
        have hm_lt : m < 4 * m := by omega
        have hfac : (4 * m).factorization 2 = m.factorization 2 + 2 := by
          have h4_eq : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [h4_eq, Nat.factorization_mul (by norm_num) hm_ne, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, add_comm]
        rw [hfac]
        by_cases hμ2 : μ < 2
        · rw [localSqDivCount_add_two_lt hμ2]
          have honly0 : ∀ k ∈ Finset.range (μ + 1),
              (∑ u ∈ Finset.range (k / 2 + 1),
                ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (k - 2 * u)) (2 ^ u) (4 * m)) =
              klZero (2 ^ k) 1 (4 * m) := by
            intro k hk
            rw [Finset.mem_range] at hk
            have hk2 : k / 2 = 0 := by omega
            rw [hk2]
            simp
          rw [Finset.sum_congr rfl honly0, hrow0]
          ring
        · have hμ2' : 2 ≤ μ := by omega
          rw [localSqDivCount_add_two_ge hμ2']
          have hsplit_inner : ∀ k : ℕ,
              (∑ u ∈ Finset.range (k / 2 + 1),
                ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (k - 2 * u)) (2 ^ u) (4 * m)) =
              klZero (2 ^ k) 1 (4 * m) +
                ∑ u' ∈ Finset.range (k / 2),
                  4 * (((2 ^ u' : ℕ) : ℤ) * klZero (2 ^ (k - 2 - 2 * u')) (2 ^ u') m) := by
            intro k
            rw [Finset.sum_range_succ', pow_zero, Nat.cast_one, one_mul, Nat.sub_zero, add_comm]
            congr 1
            refine Finset.sum_congr rfl (fun u' hu' => ?_)
            rw [Finset.mem_range] at hu'
            have hexp : k - 2 * (u' + 1) = k - 2 - 2 * u' := by omega
            rw [hexp, klZero_two_pow_scale, pow_succ]
            push_cast; ring
          simp_rw [hsplit_inner]
          rw [Finset.sum_add_distrib, hrow0]
          have hshift :
              (∑ k ∈ Finset.range (μ + 1),
                ∑ u' ∈ Finset.range (k / 2),
                  4 * (((2 ^ u' : ℕ) : ℤ) * klZero (2 ^ (k - 2 - 2 * u')) (2 ^ u') m)) =
              4 * (∑ k' ∈ Finset.range (μ - 2 + 1),
                  ∑ u' ∈ Finset.range (k' / 2 + 1),
                    ((2 ^ u' : ℕ) : ℤ) * klZero (2 ^ (k' - 2 * u')) (2 ^ u') m) := by
            have hμ_eq : μ + 1 = 2 + (μ - 2 + 1) := by omega
            rw [hμ_eq, Finset.sum_range_add _ 2 (μ - 2 + 1)]
            have hfirst2 :
                (∑ k ∈ Finset.range 2,
                  ∑ u' ∈ Finset.range (k / 2),
                    4 * (((2 ^ u' : ℕ) : ℤ) * klZero (2 ^ (k - 2 - 2 * u')) (2 ^ u') m)) = 0 := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
              simp
            rw [hfirst2, zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k' _ => ?_)
            rw [Finset.mul_sum]
            have hdiv2 : (2 + k') / 2 = k' / 2 + 1 := by omega
            have hsub2 : 2 + k' - 2 = k' := by omega
            rw [hdiv2, hsub2]
          rw [hshift, ih m hm_lt hm_pos (μ - 2)]
          have h2_pow : (4 : ℤ) * ((2 ^ (μ - 2) : ℕ) : ℤ) = ((2 ^ μ : ℕ) : ℤ) := by
            have h4_eq : (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) := by norm_num
            rw [h4_eq]
            norm_cast
            rw [← pow_add]
            congr 1; omega
          rw [Nat.cast_add, Nat.cast_one]
          linear_combination 4 * (localSqDivCount (μ - 2) (m.factorization 2) : ℤ) * h2_pow
      · have hfac1 : n.factorization 2 = 1 := by
          have hge1 : 1 ≤ n.factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization hn_ne).mp (by simpa using h2n)
          have hnot2 : ¬ (2 ≤ n.factorization 2) :=
            fun h2 => h4n (by simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn_ne).mpr h2)
          omega
        rw [hfac1, localSqDivCount_one]
        have honly0 : ∀ k ∈ Finset.range (μ + 1),
            (∑ u ∈ Finset.range (k / 2 + 1),
              ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (k - 2 * u)) (2 ^ u) n) =
            klZero (2 ^ k) 1 n := by
          intro k _
          rw [Finset.sum_range_succ', pow_zero, Nat.cast_one, one_mul, Nat.sub_zero]
          have hzero : ∀ u' ∈ Finset.range (k / 2),
              ((2 ^ (u' + 1) : ℕ) : ℤ) * klZero (2 ^ (k - 2 * (u' + 1))) (2 ^ (u' + 1)) n = 0 := by
            intro u' _
            rw [klZero_two_pow_ramified_once h2n h4n _ (by omega : 1 ≤ u' + 1), mul_zero]
          rw [Finset.sum_eq_zero hzero, zero_add]
        rw [Finset.sum_congr rfl honly0, hrow0]
        ring
    · have hn_odd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      have hfac0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2n
      rw [hfac0, localSqDivCount_zero]
      induction μ with
      | zero =>
        simp [klZero_one_one]
      | succ μ ihμ =>
        rw [Finset.sum_range_succ, ihμ]
        rcases Nat.even_or_odd μ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have heven : Even (m + m) := ⟨m, rfl⟩
          have hnot_even : ¬ Even (m + m + 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m, by ring⟩
          rw [ite_eq_left heven, ite_eq_right hnot_even]
          have hodd_diag : m + m + 1 = 2 * m + 1 := by ring
          rw [hodd_diag, sum_klZero_odd_diag_unramified hn_odd m]
          have h2m : m + m = 2 * m := by ring
          rw [h2m]
          ring
        · have hnot_even : ¬ Even (2 * m + 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
          have heven : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
          rw [ite_eq_right hnot_even, ite_eq_left heven]
          have heven_diag : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
          rw [heven_diag, sum_klZero_even_diag_unramified hn_odd (m + 1)]
          ring

end

end TruthMines.Results.BeyondEndoscopySymPower
