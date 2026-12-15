import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TruthMines.UnconditionalPrimeGaps.TypeICharacterBoundsAndStripL2

/-!
# Explicit Bounds on Dirichlet L-Functions and the Riemann Zeta Function

Provides completely elementary, explicit bounds on `L(s, χ)` and `ζ(s)` in the right half-plane
`Re(s) > 0` without Stirling asymptotics or Hadamard products:
1. `tsum_rpow_neg_le`: integral-test bound `∑'_{n ≥ 1} n^{-σ} ≤ 1 + 1/(σ - 1)` for `σ > 1`.
2. `inv_norm_LFunction_le` & `inv_norm_riemannZeta_le`: `‖L(s, χ)⁻¹‖ ≤ 1 + 1/(Re(s) - 1)` for `Re(s) > 1`.
3. `norm_LFunction_le_of_re_pos`: discrete Abel summation + identity theorem yields
   `‖L(s, χ)‖ ≤ q * ‖s‖ * (1 + 1 / Re(s))` for all `χ ≠ 1` and `Re(s) > 0`.
4. `norm_riemannZeta_sub_pole_le_of_re_pos`: discrete Euler–Maclaurin + identity theorem yields
   `‖ζ(s) - 1/(s - 1)‖ ≤ ‖s‖ * (1 + 1 / Re(s))` for all `Re(s) > 0`, `s ≠ 1`.
-/

set_option autoImplicit false

open scoped BigOperators LSeries.notation
open Complex DirichletCharacter ArithmeticFunction Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Integral test for `∑_{n ≥ 1} n^{-σ}` -/

lemma summable_nat_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine h1.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · simp [hn, Real.rpow_neg (Nat.cast_nonneg n)]

lemma sum_Icc_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  by_cases hN : N = 0
  · subst hN
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
    have : (0 : ℝ) < 1 / (σ - 1) := by positivity
    linarith
  have hN1 : 1 ≤ N := by omega
  have hsplit : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) =
      1 + ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-σ) := by
    have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  rw [hsplit]
  have hstep : ∀ n ∈ Finset.Icc 2 N,
      (n : ℝ) ^ (-σ) ≤ ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-σ) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have ha_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_
      linarith [hu.1]
    have hle : ∀ u ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ), (n : ℝ) ^ (-σ) ≤ u ^ (-σ) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
      exact Real.rpow_le_rpow_of_nonpos hu_pos hu.2 (by linarith)
    calc (n : ℝ) ^ (-σ)
        = (n : ℝ) ^ (-σ) * ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
          have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
            have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = n - 1 + 1)
            linarith
          rw [hsub, mul_one]
      _ = ∫ _u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-σ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-σ) :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const hcont.intervalIntegrable hle
  have htel : (∑ n ∈ Finset.Icc 2 N, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-σ)) =
      ∫ u in (1 : ℝ)..(N : ℝ), u ^ (-σ) := by
    have hrew : (∑ n ∈ Finset.Icc 2 N, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-σ)) =
        ∑ k ∈ Finset.range (N - 1), ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-σ) := by
      refine Finset.sum_nbij (fun n => n - 2) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : n - 2 + 1 = n - 1 := by omega
        have h2 : n - 2 + 2 = n := by omega
        rw [h1, h2]
    rw [hrew]
    have hconcat := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := fun u : ℝ => u ^ (-σ)) (a := fun k : ℕ => ((k + 1 : ℕ) : ℝ)) (n := N - 1)
      (fun k _ => by
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1)
        refine (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).intervalIntegrable
        rw [Set.uIcc_of_le hle] at hu
        change u ≠ 0
        linarith [hu.1])
    have hNcast : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
    have hcon2 : (∑ k ∈ Finset.range (N - 1), ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-σ)) =
        ∑ k ∈ Finset.range (N - 1), ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), u ^ (-σ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk2 : k + 2 = k + 1 + 1 := by omega
      rw [hk2]
    rw [hcon2]
    simpa [hNcast] using hconcat
  have hint : ∫ u in (1 : ℝ)..(N : ℝ), u ^ (-σ) ≤ 1 / (σ - 1) := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hne : (-σ) ≠ -1 := by linarith
    have h0not : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le h1N]; intro h0; linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
    have hNpow : (0 : ℝ) ≤ (N : ℝ) ^ (-σ + 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hdiv : ((N : ℝ) ^ (-σ + 1) - 1) / (-σ + 1) = (1 - (N : ℝ) ^ (-σ + 1)) / (σ - 1) := by
      have h1 : -σ + 1 = -(σ - 1) := by ring
      rw [h1, div_neg]
      ring
    rw [Real.one_rpow, hdiv]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hsum_le := (Finset.sum_le_sum hstep).trans (le_of_eq htel)
  linarith

lemma tsum_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  refine Real.tsum_le_of_sum_range_le (fun n => ?_) (fun N => ?_)
  · split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · by_cases hN : N = 0
    · subst hN; simp; positivity
    have hrew : (∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-σ) := by
      have h1 : (∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
          ∑ n ∈ Finset.range N, if n ≠ 0 then (n : ℝ) ^ (-σ) else 0 :=
        Finset.sum_congr rfl fun n _ => by by_cases hn : n = 0 <;> simp [hn]
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hrew]
    exact sum_Icc_rpow_neg_le hσ (N - 1)

/-! ### 2. Lower bounds on `‖L(s, χ)‖` and `‖ζ(s)‖` for `Re(s) > 1` -/

private lemma norm_moebius_cast_le_one (n : ℕ) :
    ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

/-- For `Re(s) > 1`, `‖L(s, χ)⁻¹‖ ≤ 1 + 1 / (Re(s) - 1)`. -/
theorem inv_norm_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    ‖(LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← LFunction_eq_LSeries χ hs] at hmul
  have hinv : (LFunction χ s)⁻¹ = L (↗χ * ↗ArithmeticFunction.moebius) s :=
    (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv]
  have hs_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) :=
    summable_nat_rpow_neg hs
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗ArithmeticFunction.moebius) s n‖ ≤
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term, Pi.mul_apply, norm_div, norm_mul]
      have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := norm_dirichletChar_le_one hq χ (n : ZMod q)
      have hμ1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_cast_le_one n
      have hnum : ‖χ (n : ZMod q)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
        nlinarith [norm_nonneg (χ (n : ZMod q)), norm_nonneg (((ArithmeticFunction.moebius n : ℤ) : ℂ))]
      have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re :=
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) s
      rw [hden, Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
      exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc ‖L (↗χ * ↗ArithmeticFunction.moebius) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (↗χ * ↗ArithmeticFunction.moebius) s n‖ :=
        norm_tsum_le_tsum_norm (hs_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)
    _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) :=
        Summable.tsum_le_tsum hterm_le (hs_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hs_sum
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_neg_le hs

/-- For `Re(s) > 1`, `‖ζ(s)⁻¹‖ ≤ 1 + 1 / (Re(s) - 1)`. -/
theorem inv_norm_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hmul := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hmul
  have hinv : (riemannZeta s)⁻¹ = L ↗ArithmeticFunction.moebius s :=
    (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv]
  have hs_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) :=
    summable_nat_rpow_neg hs
  have hterm_le : ∀ n : ℕ, ‖LSeries.term ↗ArithmeticFunction.moebius s n‖ ≤
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term, norm_div]
      have hμ1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_cast_le_one n
      have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re :=
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) s
      rw [hden, Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
      exact div_le_div_of_nonneg_right hμ1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc ‖L ↗ArithmeticFunction.moebius s‖
      ≤ ∑' n : ℕ, ‖LSeries.term ↗ArithmeticFunction.moebius s n‖ :=
        norm_tsum_le_tsum_norm (hs_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)
    _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) :=
        Summable.tsum_le_tsum hterm_le (hs_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hs_sum
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_neg_le hs

/-! ### 3. Discrete Abel summation for `L(s, χ)` on `Re(s) > 0` -/

lemma hasDerivAt_ofReal_cpow_const {u : ℝ} (hu : 0 < u) (c : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (u : ℂ) ^ (c - 1) * 1) (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by exact_mod_cast hu))
  rw [mul_one] at h1
  simpa using h1.comp_ofReal

lemma norm_cpow_neg_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hftc : (((n + 1 : ℕ) : ℂ) ^ (-s)) - ((n : ℂ) ^ (-s)) =
      ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (-s) * (u : ℂ) ^ (-s - 1) := by
    have hderiv : ∀ u ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hu.1
      exact hasDerivAt_ofReal_cpow_const hu_pos (-s)
    have hcont : ContinuousOn (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1))
        (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun u hu => Or.inl ?_)
      have hu_pos : 0 < u := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hu.1
      simpa using hu_pos
    simpa [Nat.cast_add, Nat.cast_one] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
  have hneg : ((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)) =
      -(∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (-s) * (u : ℂ) ^ (-s - 1)) := by
    rw [← hftc]; ring
  rw [hneg, norm_neg]
  have hbound : ∀ u ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1.le
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn_pos hu.1.le (by linarith)) (norm_nonneg s)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by
    push_cast; norm_num
  rw [hlen, mul_one] at hint_le
  exact hint_le

/-- Discrete Abel summation term for `L(s, χ)`. -/
noncomputable def abelTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) : ℂ :=
  if n = 0 then 0
  else (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))

/-- Discrete Abel summation representation of `L(s, χ)` on `Re(s) > 0`. -/
noncomputable def abelSum {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' n : ℕ, abelTerm χ n s

lemma norm_abelTerm_le {q : ℕ} (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖abelTerm χ n s‖ ≤ if n = 0 then (0 : ℝ) else (q : ℝ) * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  by_cases hn : n = 0
  · subst hn; simp [abelTerm]
  · simp only [abelTerm, hn, ↓reduceIte, norm_mul]
    have hS : ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤ (q : ℝ) :=
      norm_sum_Icc_dirichletChar_le (by omega) χ hχ n
    have hdiff := norm_cpow_neg_sub_succ_le (by omega : 1 ≤ n) hs
    calc ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ * ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (q : ℝ) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul hS hdiff (norm_nonneg _) (Nat.cast_nonneg q)
      _ = (q : ℝ) * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by ring

lemma differentiableOn_abelSum {q : ℕ} (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (abelSum χ) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  let ε : ℝ := s₀.re / 2
  let R : ℝ := ‖s₀‖ + 1
  have hε : 0 < ε := by positivity
  let U : Set ℂ := {s : ℂ | ε < s.re ∧ ‖s‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs₀_mem : s₀ ∈ U := ⟨by dsimp [ε]; linarith, by dsimp [R]; linarith⟩
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else (q : ℝ) * R * (n : ℝ) ^ (-(ε + 1))
  have hu_sum : Summable u := by
    have h1 := (summable_nat_rpow_neg (by linarith : 1 < ε + 1)).mul_left ((q : ℝ) * R)
    refine h1.congr fun n => ?_
    by_cases hn : n = 0 <;> simp [u, hn]
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (abelTerm χ n) U := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : abelTerm χ 0 = fun _ => (0 : ℂ) := by funext s; simp [abelTerm]
      rw [h0]; exact differentiableOn_const 0
    · have hfn : abelTerm χ n = fun s =>
          (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))) := by
        funext s; simp [abelTerm, hn]
      rw [hfn]
      refine (differentiableOn_const _).mul ?_
      have h1 : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr hn))
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      exact (h1.sub h2).differentiableOn
  have hF_le : ∀ n : ℕ, ∀ w ∈ U, ‖abelTerm χ n w‖ ≤ u n := by
    intro n w hw
    have hw_re : 0 < w.re := lt_trans hε hw.1
    refine (norm_abelTerm_le hq hχ n hw_re).trans ?_
    by_cases hn : n = 0
    · simp [u, hn]
    · simp only [u, hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpow : (n : ℝ) ^ (-w.re - 1) ≤ (n : ℝ) ^ (-(ε + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hw.1])
      have hqR : (q : ℝ) * ‖w‖ ≤ (q : ℝ) * R :=
        mul_le_mul_of_nonneg_left hw.2.le (Nat.cast_nonneg q)
      exact mul_le_mul hqR hpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
  have hdiffU : DifferentiableOn ℂ (abelSum χ) U :=
    differentiableOn_tsum_of_summable_norm hu_sum hf_diff hU_open hF_le
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_mem)).differentiableWithinAt

lemma LFunction_eq_abelSum_of_one_lt_re {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = abelSum χ s := by
  rw [LFunction_eq_LSeries χ hs]
  have hs_pos : 0 < s.re := by linarith
  have hsum_abel : Summable (fun n : ℕ => abelTerm χ n s) := by
    have hu : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (q : ℝ) * ‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
      have h1 := (summable_nat_rpow_neg (by linarith : 1 < s.re + 1)).mul_left ((q : ℝ) * ‖s‖)
      refine h1.congr fun n => ?_
      have hexp : -(s.re + 1) = -s.re - 1 := by ring
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, hexp]
    exact Summable.of_norm_bounded hu (fun n => norm_abelTerm_le hq hχ n hs_pos)
  have hsum_L : LSeriesSummable ↗χ s := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have htel : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), abelTerm χ n s) =
      (∑ n ∈ Finset.range (N + 1), LSeries.term ↗χ s n) -
      (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro N
    induction N with
    | zero => simp [abelTerm, LSeries.term]
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (n := N + 1), ih]
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hSsucc : (∑ m ∈ Finset.Icc 1 (N + 1), χ (m : ZMod q)) =
            (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)) + χ ((N + 1 : ℕ) : ZMod q) := by
          rw [hIcc, Finset.sum_insert (by simp), add_comm]
        have htermL : LSeries.term ↗χ s (N + 1) =
            χ ((N + 1 : ℕ) : ZMod q) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
          simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, div_eq_mul_inv,
            Complex.cpow_neg]
        simp only [abelTerm, Nat.succ_ne_zero, ↓reduceIte, hSsucc, htermL]
        ring
  have htend_abel : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), abelTerm χ n s)
      atTop (nhds (abelSum χ s)) :=
    (hsum_abel.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have htend_L : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term ↗χ s n)
      atTop (nhds (L ↗χ s)) :=
    (hsum_L.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have htend_rem : Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)) * (((N + 1 : ℕ) : ℂ) ^ (-s)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N) (-s), Complex.neg_re]
      exact mul_le_mul_of_nonneg_right (norm_sum_Icc_dirichletChar_le (by omega) χ hχ N)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hs_pos).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h0.const_mul (q : ℝ)
  have htend_rhs : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range (N + 1), LSeries.term ↗χ s n) -
      (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)) * (((N + 1 : ℕ) : ℂ) ^ (-s)))
      atTop (nhds (L ↗χ s - 0)) := htend_L.sub htend_rem
  rw [sub_zero] at htend_rhs
  have hlim_eq : abelSum χ s = L ↗χ s :=
    tendsto_nhds_unique htend_abel (by simpa only [← htel] using htend_rhs)
  exact hlim_eq.symm

/-- For every non-principal character `χ ≠ 1` mod `q ≥ 2` and every `s : ℂ` with `Re(s) > 0`,
`‖L(s, χ)‖ ≤ q * ‖s‖ * (1 + 1 / Re(s))`. -/
theorem norm_LFunction_le_of_re_pos {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    by_cases ha0 : a = 0
    · subst ha0; simp at hab; subst hab; simpa using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := hconv.isPreconnected
  have hanL : AnalyticOnNhd ℂ (LFunction χ) {z : ℂ | 0 < z.re} :=
    (differentiable_LFunction hχ).differentiableOn.analyticOnNhd hopen
  have hanA : AnalyticOnNhd ℂ (abelSum χ) {z : ℂ | 0 < z.re} :=
    (differentiableOn_abelSum hq hχ).analyticOnNhd hopen
  have hev : LFunction χ =ᶠ[nhds (2 : ℂ)] abelSum χ := by
    have hmem : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem hmem fun z hz => LFunction_eq_abelSum_of_one_lt_re hq hχ hz
  have heq_on : Set.EqOn (LFunction χ) (abelSum χ) {z : ℂ | 0 < z.re} :=
    hanL.eqOn_of_preconnected_of_eventuallyEq hanA hpre (by simp) hev
  rw [heq_on hs]
  have hsum_u : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (q : ℝ) * ‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
    have h1 := (summable_nat_rpow_neg (by linarith : 1 < s.re + 1)).mul_left ((q : ℝ) * ‖s‖)
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · have hexp : -(s.re + 1) = -s.re - 1 := by ring
      simp [hn, hexp]
  calc ‖abelSum χ s‖
      ≤ ∑' n : ℕ, ‖abelTerm χ n s‖ :=
        norm_tsum_le_tsum_norm (hsum_u.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_abelTerm_le hq hχ n hs))
    _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (q : ℝ) * ‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
        Summable.tsum_le_tsum (fun n => norm_abelTerm_le hq hχ n hs)
          (hsum_u.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_abelTerm_le hq hχ n hs)) hsum_u
    _ = (q : ℝ) * ‖s‖ * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(s.re + 1))) := by
        rw [← tsum_mul_left]
        congr 1; ext n
        have hexp : -(s.re + 1) = -s.re - 1 := by ring
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn, hexp]
    _ ≤ (q : ℝ) * ‖s‖ * (1 + 1 / (s.re + 1 - 1)) :=
        mul_le_mul_of_nonneg_left (tsum_rpow_neg_le (by linarith : 1 < s.re + 1)) (by positivity)
    _ = (q : ℝ) * ‖s‖ * (1 + 1 / s.re) := by ring

/-! ### 4. Discrete Euler–Maclaurin bound for `ζ(s) - 1 / (s - 1)` on `Re(s) > 0` -/

/-- Discrete Euler–Maclaurin term `n^{-s} - ((n+1)^{1-s} - n^{1-s}) / (1 - s)` for `ζ(s) - 1/(s-1)`. -/
noncomputable def zetaEulerTerm (n : ℕ) (s : ℂ) : ℂ :=
  if n = 0 then 0
  else (n : ℂ) ^ (-s) - ((((n + 1 : ℕ) : ℂ) ^ (1 - s)) - ((n : ℂ) ^ (1 - s))) / (1 - s)

/-- Discrete Euler–Maclaurin representation of `ζ(s) - 1 / (s - 1)` on `Re(s) > 0, s ≠ 1`. -/
noncomputable def zetaEulerSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, zetaEulerTerm n s

lemma norm_zetaEulerTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖zetaEulerTerm n s‖ ≤ if n = 0 then (0 : ℝ) else ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  by_cases hn : n = 0
  · subst hn; simp [zetaEulerTerm]
  simp only [zetaEulerTerm, hn, ↓reduceIte]
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  -- First, rewrite the divided difference as ∫_n^{n+1} u^{-s} du.
  have hint_pow : ((((n + 1 : ℕ) : ℂ) ^ (1 - s)) - ((n : ℂ) ^ (1 - s))) / (1 - s) =
      ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s) := by
    have hderiv : ∀ u ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => ((x : ℂ) ^ (1 - s)) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
      have h1 := (hasDerivAt_ofReal_cpow_const hu_pos (1 - s)).div_const (1 - s)
      have hexp : (1 - s) - 1 = -s := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1s_ne] at h1
      exact h1
    have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
        (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun u hu => Or.inl ?_
      have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
      simpa using hu_pos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hftc, sub_div]; push_cast; rfl
  -- Next, apply FTC to g(u) = (u - (n + 1)) * u^{-s} on [n, n + 1].
  have hderiv_g : ∀ u ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => ((x : ℂ) - ((n + 1 : ℕ) : ℂ)) * (x : ℂ) ^ (-s))
        ((u : ℂ) ^ (-s) + s * (((n + 1 : ℕ) : ℂ) - (u : ℂ)) * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
    have hlin : HasDerivAt (fun x : ℝ => ((x : ℂ) - ((n + 1 : ℕ) : ℂ))) 1 u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).sub_const ((n + 1 : ℕ) : ℂ)
    have hpow := hasDerivAt_ofReal_cpow_const hu_pos (-s)
    have hprod := hlin.mul hpow
    convert hprod using 1
    ring
  have hcont_g1 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun u hu => Or.inl ?_
    simpa using (lt_of_lt_of_le hn_pos hu.1)
  have hcont_g2 : ContinuousOn (fun u : ℝ => s * (((n + 1 : ℕ) : ℂ) - (u : ℂ)) * (u : ℂ) ^ (-s - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    refine (continuousOn_const.mul (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)).mul ?_
    refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun u hu => Or.inl ?_
    simpa using (lt_of_lt_of_le hn_pos hu.1)
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g
    (hcont_g1.add hcont_g2).intervalIntegrable
  rw [intervalIntegral.integral_add hcont_g1.intervalIntegrable hcont_g2.intervalIntegrable] at hftc_g
  have hval_g : (((((n + 1 : ℕ) : ℝ) : ℂ) - ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) -
      (((n : ℝ) : ℂ) - ((n + 1 : ℕ) : ℂ)) * ((n : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
    push_cast; ring
  rw [hval_g] at hftc_g
  have hterm_eq : (n : ℂ) ^ (-s) - ((((n + 1 : ℕ) : ℂ) ^ (1 - s)) - ((n : ℂ) ^ (1 - s))) / (1 - s) =
      ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), s * (((n + 1 : ℕ) : ℂ) - (u : ℂ)) * (u : ℂ) ^ (-s - 1) := by
    rw [hint_pow, ← hftc_g]; ring
  rw [hterm_eq]
  have hbound : ∀ u ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖s * (((n + 1 : ℕ) : ℂ) - (u : ℂ)) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1.le
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hdiff_le1 : ‖((n + 1 : ℕ) : ℂ) - (u : ℂ)‖ ≤ 1 := by
      have hcast : (((n + 1 : ℕ) : ℂ) - (u : ℂ)) = ((((n + 1 : ℕ) : ℝ) - u : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]
      push_cast; linarith [hu.1]
    have hpow_le : u ^ (-s.re - 1) ≤ (n : ℝ) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hu.1.le (by linarith)
    calc ‖s‖ * ‖((n + 1 : ℕ) : ℂ) - (u : ℂ)‖ * u ^ (-s.re - 1)
        ≤ ‖s‖ * 1 * (n : ℝ) ^ (-s.re - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le1 (norm_nonneg s)) hpow_le
            (Real.rpow_nonneg hu_pos.le _) (by positivity)
      _ = ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by push_cast; norm_num
  rw [hlen, mul_one] at hint_le
  exact hint_le

lemma differentiableOn_zetaEulerSum :
    DifferentiableOn ℂ zetaEulerSum {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  intro s₀ hs₀
  let ε : ℝ := s₀.re / 2
  let R : ℝ := ‖s₀‖ + 1
  have hε : 0 < ε := by dsimp [ε]; linarith [hs₀.1]
  let U : Set ℂ := {s : ℂ | ε < s.re ∧ ‖s‖ < R ∧ s ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)
  have hs₀_mem : s₀ ∈ U := ⟨by dsimp [ε]; linarith [hs₀.1], by dsimp [R]; linarith, hs₀.2⟩
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else R * (n : ℝ) ^ (-(ε + 1))
  have hu_sum : Summable u := by
    have h1 := (summable_nat_rpow_neg (by linarith : 1 < ε + 1)).mul_left R
    refine h1.congr fun n => ?_
    by_cases hn : n = 0 <;> simp [u, hn]
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (zetaEulerTerm n) U := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : zetaEulerTerm 0 = fun _ => (0 : ℂ) := by funext s; simp [zetaEulerTerm]
      rw [h0]; exact differentiableOn_const 0
    · have hfn : zetaEulerTerm n = fun s =>
          (n : ℂ) ^ (-s) - ((((n + 1 : ℕ) : ℂ) ^ (1 - s)) - ((n : ℂ) ^ (1 - s))) / (1 - s) := by
        funext s; simp [zetaEulerTerm, hn]
      rw [hfn]
      have h1 : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr hn))
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      have h3 : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr hn))
      have hden : DifferentiableOn ℂ (fun s : ℂ => (1 : ℂ) - s) U :=
        (differentiable_const 1 |>.sub differentiable_id).differentiableOn
      exact h1.differentiableOn.sub
        ((h2.sub h3).differentiableOn.div hden fun w hw => sub_ne_zero.mpr hw.2.2.symm)
  have hF_le : ∀ n : ℕ, ∀ w ∈ U, ‖zetaEulerTerm n w‖ ≤ u n := by
    intro n w hw
    refine (norm_zetaEulerTerm_le n (lt_trans hε hw.1) hw.2.2).trans ?_
    by_cases hn : n = 0
    · simp [u, hn]
    · simp only [u, hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpow : (n : ℝ) ^ (-w.re - 1) ≤ (n : ℝ) ^ (-(ε + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hw.1])
      exact mul_le_mul hw.2.1.le hpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
  have hdiffU : DifferentiableOn ℂ zetaEulerSum U :=
    differentiableOn_tsum_of_summable_norm hu_sum hf_diff hU_open hF_le
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_mem)).differentiableWithinAt

lemma riemannZeta_sub_pole_eq_zetaEulerSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s - 1 / (s - 1) = zetaEulerSum s := by
  have hs_pos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; subst h; simp at hs
  rw [← LSeries_one_eq_riemannZeta hs]
  have hsum_e : Summable (fun n : ℕ => zetaEulerTerm n s) := by
    have hu : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
      have h1 := (summable_nat_rpow_neg (by linarith : 1 < s.re + 1)).mul_left ‖s‖
      refine h1.congr fun n => ?_
      have hexp : -(s.re + 1) = -s.re - 1 := by ring
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, hexp]
    exact Summable.of_norm_bounded hu (fun n => norm_zetaEulerTerm_le n hs_pos hs1)
  have hsum_L : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  have htel : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), zetaEulerTerm n s) =
      (∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n) -
      ((((N + 1 : ℕ) : ℂ) ^ (1 - s)) - 1) / (1 - s) := by
    intro N
    induction N with
    | zero => simp [zetaEulerTerm, LSeries.term]
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (n := N + 1), ih]
        have htermL : LSeries.term 1 s (N + 1) = (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
          simp [LSeries.term, Complex.cpow_neg]
        simp only [zetaEulerTerm, Nat.succ_ne_zero, ↓reduceIte, htermL]
        ring
  have htend_e : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), zetaEulerTerm n s)
      atTop (nhds (zetaEulerSum s)) :=
    (hsum_e.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have htend_L : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n)
      atTop (nhds (L 1 s)) :=
    (hsum_L.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have htend_pow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : (1 - s).re = -(s.re - 1) := by simp
    have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine h0.congr fun N => ?_
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N) (1 - s), hre]
  have htend_frac : Tendsto (fun N : ℕ => ((((N + 1 : ℕ) : ℂ) ^ (1 - s)) - 1) / (1 - s))
      atTop (nhds (1 / (s - 1))) := by
    have h1 := (htend_pow.sub (tendsto_const_nhds (x := (1 : ℂ)))).div_const (1 - s)
    have heq : ((0 : ℂ) - 1) / (1 - s) = 1 / (s - 1) := by
      have hne1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      have hne2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hne1, hne2]; ring
    rwa [heq] at h1
  have htend_rhs := htend_L.sub htend_frac
  have hlim_eq : zetaEulerSum s = L 1 s - 1 / (s - 1) :=
    tendsto_nhds_unique htend_e (by simpa only [← htel] using htend_rhs)
  exact hlim_eq.symm

/-- For every `s : ℂ` with `Re(s) > 0` and `s ≠ 1`,
`‖ζ(s) - 1 / (s - 1)‖ ≤ ‖s‖ * (1 + 1 / Re(s))`. -/
theorem norm_riemannZeta_sub_pole_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - 1 / (s - 1)‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hopen : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  -- Ω is path-connected (hence preconnected): connect any z ∈ Ω to 2 via a broken line avoiding 1.
  have hpre : IsPreconnected Ω := by
    have hpc : IsPathConnected Ω := by
      refine ⟨(2 : ℂ), ⟨by simp, by norm_num⟩, ?_⟩
      intro z hz
      have hpos_comb : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → 0 < (1 - t) * 2 + t * z.re := by
        intro t ht
        by_cases ht1 : t = 1
        · subst ht1; linarith [hz.1]
        · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
          nlinarith [ht.1, hz.1]
      have hseg : ∀ (a b : ℂ), a ∈ Ω → b ∈ Ω →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ Ω) → JoinedIn Ω a b := by
        intro a b _ _ hmem
        refine ⟨{
          toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp
        }, fun t => hmem t t.2⟩
      by_cases him : z.im ≠ 0
      · refine hseg 2 z ⟨by simp, by norm_num⟩ hz fun t ht => ?_
        refine ⟨?_, ?_⟩
        · simp only [add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.re_ofNat]
          exact hpos_comb ht
        · intro h1
          have him0 := congrArg Complex.im h1
          simp only [add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.im_ofNat, mul_zero, zero_add, Complex.one_im] at him0
          have ht0 : t = 0 := (mul_eq_zero.mp him0).resolve_right him
          subst ht0
          simp at h1
      · push Not at him
        have h1 : JoinedIn Ω 2 (2 + Complex.I) :=
          hseg 2 (2 + Complex.I) ⟨by simp, by norm_num⟩ ⟨by simp, by intro h; simpa using congrArg Complex.im h⟩
            fun t ht => ⟨by simp [Complex.real_smul]; linarith, fun h => by
              have := congrArg Complex.re h; simp [Complex.real_smul] at this; linarith⟩
        have h2 : JoinedIn Ω (2 + Complex.I) (z + Complex.I) :=
          hseg (2 + Complex.I) (z + Complex.I)
            ⟨by simp, by intro h; simpa using congrArg Complex.im h⟩
            ⟨by simp [hz.1], by intro h; have := congrArg Complex.im h; simp [him] at this⟩
            fun t ht => ⟨by simp [Complex.real_smul]; exact hpos_comb ht, fun h => by
              have := congrArg Complex.im h; simp [Complex.real_smul, him] at this⟩
        have h3 : JoinedIn Ω (z + Complex.I) z :=
          hseg (z + Complex.I) z
            ⟨by simp [hz.1], by intro h; have := congrArg Complex.im h; simp [him] at this⟩ hz
            fun t ht => ⟨by simp [Complex.real_smul]; nlinarith [ht.1, ht.2, hz.1], fun h => by
              have hre := congrArg Complex.re h
              simp [Complex.real_smul] at hre
              have hz1 : z.re = 1 := by linarith
              exact hz.2 (Complex.ext hz1 him)⟩
        exact (h1.trans h2).trans h3
    exact hpc.isConnected.isPreconnected
  have hanZ : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) Ω := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    have hdiff_z : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz.2
    have hdiff_p : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) z :=
      (differentiableAt_const 1).div (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz.2)
    exact (hdiff_z.sub hdiff_p).differentiableWithinAt
  have hanE : AnalyticOnNhd ℂ zetaEulerSum Ω :=
    differentiableOn_zetaEulerSum.analyticOnNhd hopen
  have hev : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[nhds (2 : ℂ)] zetaEulerSum := by
    have hmem : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem hmem fun z hz => riemannZeta_sub_pole_eq_zetaEulerSum_of_one_lt_re hz
  have heq_on : Set.EqOn (fun z : ℂ => riemannZeta z - 1 / (z - 1)) zetaEulerSum Ω :=
    hanZ.eqOn_of_preconnected_of_eventuallyEq hanE hpre ⟨by simp, by norm_num⟩ hev
  have hs_eq : riemannZeta s - 1 / (s - 1) = zetaEulerSum s := heq_on ⟨hs, hs1⟩
  rw [hs_eq]
  have hsum_u : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by
    have h1 := (summable_nat_rpow_neg (by linarith : 1 < s.re + 1)).mul_left ‖s‖
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · have hexp : -(s.re + 1) = -s.re - 1 := by ring
      simp [hn, hexp]
  calc ‖zetaEulerSum s‖
      ≤ ∑' n : ℕ, ‖zetaEulerTerm n s‖ :=
        norm_tsum_le_tsum_norm (hsum_u.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_zetaEulerTerm_le n hs hs1))
    _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
        Summable.tsum_le_tsum (fun n => norm_zetaEulerTerm_le n hs hs1)
          (hsum_u.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_zetaEulerTerm_le n hs hs1)) hsum_u
    _ = ‖s‖ * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(s.re + 1))) := by
        rw [← tsum_mul_left]
        congr 1; ext n
        have hexp : -(s.re + 1) = -s.re - 1 := by ring
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn, hexp]
    _ ≤ ‖s‖ * (1 + 1 / (s.re + 1 - 1)) :=
        mul_le_mul_of_nonneg_left (tsum_rpow_neg_le (by linarith : 1 < s.re + 1)) (norm_nonneg s)
    _ = ‖s‖ * (1 + 1 / s.re) := by ring

end TruthMines.UnconditionalPrimeGaps
