/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import TruthMines.Core.NumberTheory.Arith.Prime.Tauberian
public import TruthMines.GoldbachConjecture.VaughanIdentityAndMinorArcBound

/-!
# Unconditional Prime Number Theorem in Arithmetic Progressions, Critical-Strip Dirichlet $L$-Function Bounds, and Exact Fourth-Moment Cancellation

This module advances the binary strong Goldbach campaign (`GoldbachStatement`) along three tightly
coupled unconditional axes:

1. **Unconditional Prime Number Theorem in Arithmetic Progressions (`Section 1`)**:
   coupling Mathlib's Dirichlet $L$-function nonvanishing on $\operatorname{Re}(s) \ge 1$
   (`ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux`,
   `eqOn_LFunctionResidueClassAux`) with the Fourier–Tauberian slow-decrease theorem
   (`TruthMines.Core.NumberTheory.Arith.Prime.PIT.Tauberian.tendsto_of_slowDecrease`), we prove
   100% unconditionally for **every** modulus $q \ge 1$ and **every** coprime residue $b < q$:
   - `tendsto_fullPrimeCountAP_div_self`:
     $\lim_{x \to \infty} \psi(x; q, b) / x = 1 / \varphi(q)$,
   - `tendsto_oddPrimeCountAP_div_self`:
     $\lim_{t \to \infty} \operatorname{oddPrimeCountAP}(t, q, b) / t = 1 / \varphi(q)$,
   - `eventually_unconditional_fareyAP_uniform_error`:
     for every cutoff $Q_* \ge 1$ and every $\eta > 0$, eventually for all $X \ge X_0(Q_*, \eta)$,
     every $q \in [1, Q_*]$, every coprime $b < q$, and every $t \in [1, X - 1]$,
     $|\operatorname{oddPrimeCountAP}(t, q, b) - t / \varphi(q)| \le \eta X$.

2. **Critical-Strip Analytic Continuation & Explicit Polynomial-Log Bounds for Nontrivial Dirichlet
   $L$-Functions (`Section 2`)**:
   proving the uniform character partial-sum bound
   `norm_sum_Icc_dirichletCharacter_le` ($\|\sum_{n=1}^N \chi(n)\| \le q$ for $\chi \ne 1$),
   exact Mellin–Abel continuation of `DirichletCharacter.LFunction χ s` and `deriv (LFunction χ) s`
   across the entire open half-plane $\operatorname{Re}(s) > 0$
   (`LFunction_eq_mul_mellin_charStepSum`, `deriv_LFunction_eq_mellin_charStepSum`), and the exact
   finite-sum + tail-integral formula (`LFunction_eq_sum_Icc_add_tail`) yielding explicit strip
   growth bounds (`norm_LFunction_le_log_of_nontriv`) inside $\operatorname{Re}(s) \ge 1 - 1 / \log U$.

3. **Exact Half-Spectrum Truncated-Convolution Fourth-Moment Subtraction Identity & Unconditional
   Arbitrary-Cutoff Major-Arc / Exceptional-Set Theorems (`Section 3`)**:
   - Proves the **exact equality**
     `sum_range_sq_signedMinorArcExcess_eq_sum_truncatedGoldbachConv_sq_sub_majorArc_l4`
     (and specializations to `concreteMajorArcs` and `fareyMajorArcs`), retaining
     `truncatedGoldbachConv X` without any $X < 2m < 2X$ leakage.
   - Discharges all unproved AP hypotheses for arbitrary fixed cutoffs $Q_* \ge 2$ and arbitrary
     squarefree even moduli $Q_0$, proving unconditional Farey major-arc positivity
     `arcMainTerm_fareyMajorArcs_eventually_margin` (at explicit $H = 4 Q_* (Q_*!) \ge 1$),
     unconditional enlarged major-arc fourth-moment lower bounds
     `halfSpectrum_majorArc_l4_eventually_ge`, and unconditional arbitrary-cutoff dyadic
     exceptional-set bounds `eventually_card_dyadicGoldbachFailures_le_unconditional_farey`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Filter MeasureTheory Real
open scoped BigOperators ArithmeticFunction Topology

/-! ### Section 1: Unconditional Prime Number Theorem in Arithmetic Progressions -/

/-- Full von Mangoldt summatory function $\psi(x; q, b) = \sum_{1 \le n \le \lfloor x \rfloor,\, n \equiv b \pmod q} \Lambda(n)$
defined via Mathlib's `ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q)`. -/
def fullPrimeCountAP (x : ℝ) (q b : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q) n

theorem fullPrimeCountAP_nonneg (x : ℝ) (q b : ℕ) :
    0 ≤ fullPrimeCountAP x q b :=
  sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg (b : ZMod q) n

theorem fullPrimeCountAP_mono (q b : ℕ) :
    Monotone (fun x : ℝ => fullPrimeCountAP x q b) := by
  intro x y hxy
  refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ =>
    ArithmeticFunction.vonMangoldt.residueClass_nonneg (b : ZMod q) n
  intro n hn
  rcases mem_Icc.mp hn with ⟨hn1, hnx⟩
  exact mem_Icc.mpr ⟨hn1, hnx.trans (Nat.floor_mono hxy)⟩

theorem fullPrimeCountAP_le_psi (x : ℝ) (q b : ℕ) :
    fullPrimeCountAP x q b ≤ Chebyshev.psi x := by
  have h1 :
      fullPrimeCountAP x q b ≤ ∑ n ∈ Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n :=
    sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le (b : ZMod q) n
  have hIcc : Icc 1 (Nat.floor x) = Ioc 0 (Nat.floor x) := rfl
  rw [Chebyshev.psi, ← hIcc]
  exact h1

theorem fullPrimeCountAP_le_const_mul {x : ℝ} (hx : 0 ≤ x) (q b : ℕ) :
    fullPrimeCountAP x q b ≤ (Real.log 4 + 4) * x :=
  (fullPrimeCountAP_le_psi x q b).trans (Chebyshev.psi_le_const_mul_self hx)

private lemma zmod_natCast_eq_iff_mod_eq {q b : ℕ} (hb : b < q) (n : ℕ) :
    (n : ZMod q) = (b : ZMod q) ↔ n % q = b := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hb]

/-- For `b < q`, `fullPrimeCountAP (t : ℝ) q b - oddPrimeCountAP t q b` is the sum of `Λ(n)` over
even `n ∈ [1, t]` satisfying `n % q = b`. -/
theorem fullPrimeCountAP_sub_oddPrimeCountAP_eq {q b : ℕ} (hb : b < q) (t : ℕ) :
    fullPrimeCountAP (t : ℝ) q b - oddPrimeCountAP t q b =
      ∑ n ∈ (Icc 1 t).filter (fun n => n % q = b ∧ Even n),
        (ArithmeticFunction.vonMangoldt n : ℝ) := by
  have hfull :
      fullPrimeCountAP (t : ℝ) q b =
        ∑ n ∈ (Icc 1 t).filter (fun n => n % q = b), (ArithmeticFunction.vonMangoldt n : ℝ) := by
    unfold fullPrimeCountAP
    rw [Nat.floor_natCast, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    unfold ArithmeticFunction.vonMangoldt.residueClass
    by_cases hmod : n % q = b
    · have hz : (n : ZMod q) = (b : ZMod q) := (zmod_natCast_eq_iff_mod_eq hb n).mpr hmod
      simp [hz, hmod]
    · have hz : (n : ZMod q) ≠ (b : ZMod q) :=
        fun h => hmod ((zmod_natCast_eq_iff_mod_eq hb n).mp h)
      simp [hz, hmod]
  rw [hfull, oddPrimeCountAP, ← sum_sub_distrib]
  have hpt : ∀ n ∈ (Icc 1 t).filter (fun n => n % q = b),
      (ArithmeticFunction.vonMangoldt n : ℝ) - oddVonMangoldt n =
        if Even n then (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := by
    intro n _
    rw [oddVonMangoldt_eq_ite_even n]
    split_ifs <;> ring
  rw [sum_congr rfl hpt, ← sum_filter, filter_filter]

/-- Pointwise bridge `|oddPrimeCountAP t q b - fullPrimeCountAP t q b| ≤ ⌊log₂ t⌋ * log 2`
for every `b < q` and `t : ℕ`. -/
theorem abs_oddPrimeCountAP_sub_fullPrimeCountAP_le {q b : ℕ} (hb : b < q) (t : ℕ) :
    |oddPrimeCountAP t q b - fullPrimeCountAP (t : ℝ) q b| ≤
      (Nat.log 2 t : ℝ) * Real.log 2 := by
  rw [abs_sub_comm, fullPrimeCountAP_sub_oddPrimeCountAP_eq hb t]
  have hnn :
      0 ≤ ∑ n ∈ (Icc 1 t).filter (fun n => n % q = b ∧ Even n),
        (ArithmeticFunction.vonMangoldt n : ℝ) :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg hnn, ← sum_even_vonMangoldt_eq_natLog_mul_log_two t]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  intro n hn
  rcases mem_filter.mp hn with ⟨hI, _, hev⟩
  exact mem_filter.mpr ⟨hI, hev⟩

/-- When `Even q` and `q.Coprime b` (`b < q`), no `n ≡ b (mod q)` is even, so `oddPrimeCountAP`
agrees identically with `fullPrimeCountAP`. -/
theorem oddPrimeCountAP_eq_fullPrimeCountAP_of_even {q b : ℕ}
    (hq_even : Even q) (hb : b < q) (hcop : q.Coprime b) (t : ℕ) :
    oddPrimeCountAP t q b = fullPrimeCountAP (t : ℝ) q b := by
  have hdiff := fullPrimeCountAP_sub_oddPrimeCountAP_eq hb t
  have hzero :
      ∑ n ∈ (Icc 1 t).filter (fun n => n % q = b ∧ Even n),
        (ArithmeticFunction.vonMangoldt n : ℝ) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    rcases mem_filter.mp hn with ⟨_, hmod, hn_even⟩
    exfalso
    rcases hq_even with ⟨k, hk⟩
    rcases hn_even with ⟨m, hm⟩
    have h2q : 2 ∣ q := ⟨k, by omega⟩
    have h2n : 2 ∣ n := ⟨m, by omega⟩
    have h2qn : 2 ∣ q * (n / q) := dvd_mul_of_dvd_left h2q (n / q)
    have hb_even : 2 ∣ b := by
      have hdiv := Nat.div_add_mod n q
      rw [hmod] at hdiv
      exact (Nat.dvd_add_right h2qn).mp (hdiv.symm ▸ h2n)
    have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h2q hb_even
    omega
  linarith

private def apDampedError (q b : ℕ) : ℝ → ℝ :=
  (Set.Ici (0 : ℝ)).indicator
    (fun u => (q.totient : ℝ) * fullPrimeCountAP (Real.exp u) q b * Real.exp (-u) - 1)

/-- Opaque wrapper around Mathlib's `abbrev LFunctionResidueClassAux` so higher-order continuity
tactics never unfold the `abbrev` into character sums during WHNF unification. -/
private def apResidueAux (q : ℕ) [NeZero q] (b : ℕ) (s : ℂ) : ℂ :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (b : ZMod q) s

private def apLaplace (q : ℕ) [NeZero q] (b : ℕ) (s : ℂ) : ℂ :=
  ((q.totient : ℂ) * apResidueAux q b (s + 1) - 1) / (s + 1)

private lemma apDampedError_measurable (q b : ℕ) :
    Measurable (apDampedError q b) := by
  unfold apDampedError
  refine Measurable.indicator ?_ measurableSet_Ici
  exact (((measurable_const.mul
    ((fullPrimeCountAP_mono q b).measurable.comp Real.measurable_exp)).mul
      (Real.measurable_exp.comp measurable_id.neg)).sub measurable_const)

private lemma apDampedError_bound (q b : ℕ) (u : ℝ) :
    |apDampedError q b u| ≤ (q.totient : ℝ) * (Real.log 4 + 4) + 1 := by
  have hC_nn : 0 ≤ (q.totient : ℝ) * (Real.log 4 + 4) := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  unfold apDampedError Set.indicator
  split_ifs with hu
  · have hg_nn :
        0 ≤ (q.totient : ℝ) * fullPrimeCountAP (Real.exp u) q b * Real.exp (-u) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (fullPrimeCountAP_nonneg _ q b))
        (Real.exp_pos _).le
    have hg_le :
        (q.totient : ℝ) * fullPrimeCountAP (Real.exp u) q b * Real.exp (-u) ≤
          (q.totient : ℝ) * (Real.log 4 + 4) := by
      have h1 := fullPrimeCountAP_le_const_mul (Real.exp_pos u).le q b
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q.totient)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u)).le
      have hexp_cancel : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        (q.totient : ℝ) * fullPrimeCountAP (Real.exp u) q b * Real.exp (-u)
            ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp u) * Real.exp (-u) := h3
        _ = (q.totient : ℝ) * (Real.log 4 + 4) * (Real.exp u * Real.exp (-u)) := by ring
        _ = (q.totient : ℝ) * (Real.log 4 + 4) := by rw [hexp_cancel, mul_one]
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_zero]
    linarith

private lemma apDampedError_neg (q b : ℕ) (u : ℝ) (hu : u < 0) :
    apDampedError q b u = 0 := by
  unfold apDampedError
  exact Set.indicator_of_notMem (fun h => not_le_of_gt hu (Set.mem_Ici.mp h)) _

private lemma apDampedError_slow (q b : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ →
        apDampedError q b x ≤ apDampedError q b y + ε := by
  intro ε hε
  let M : ℝ := (q.totient : ℝ) * (Real.log 4 + 4)
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hcts : Continuous (fun δ : ℝ => (M + 1) * (Real.exp δ - 1)) := by fun_prop
  have hlim : Tendsto (fun δ : ℝ => (M + 1) * (Real.exp δ - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (M + 1) * (Real.exp 0 - 1) = 0 := by simp
    have ht0 := hcts.tendsto 0
    rw [h0] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ_lt, hδ_pos⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  change 0 < δ at hδ_pos
  change (M + 1) * (Real.exp δ - 1) < ε at hδ_lt
  refine ⟨δ, hδ_pos, fun x y hx hxy hyx => ?_⟩
  have hy0 : 0 ≤ y := hx.trans hxy
  unfold apDampedError
  rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx),
    Set.indicator_of_mem (Set.mem_Ici.mpr hy0)]
  set gx : ℝ := (q.totient : ℝ) * fullPrimeCountAP (Real.exp x) q b * Real.exp (-x)
  set gy : ℝ := (q.totient : ℝ) * fullPrimeCountAP (Real.exp y) q b * Real.exp (-y)
  have hgy_le : gy ≤ M := by
    dsimp [gy, M]
    have h1 := fullPrimeCountAP_le_const_mul (Real.exp_pos y).le q b
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q.totient)) (Real.exp_pos (-y)).le
    have hexp : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (q.totient : ℝ) * fullPrimeCountAP (Real.exp y) q b * Real.exp (-y)
          ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp y) * Real.exp (-y) := h2
      _ = (q.totient : ℝ) * (Real.log 4 + 4) * (Real.exp y * Real.exp (-y)) := by ring
      _ = (q.totient : ℝ) * (Real.log 4 + 4) := by rw [hexp, mul_one]
  have hgx_le_gy : gx ≤ gy * Real.exp δ := by
    dsimp [gx, gy]
    have hmono : fullPrimeCountAP (Real.exp x) q b ≤ fullPrimeCountAP (Real.exp y) q b :=
      fullPrimeCountAP_mono q b (Real.exp_le_exp.mpr hxy)
    have hexp_le : Real.exp (-x) ≤ Real.exp (-y) * Real.exp δ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      (q.totient : ℝ) * fullPrimeCountAP (Real.exp x) q b * Real.exp (-x)
          ≤ (q.totient : ℝ) * fullPrimeCountAP (Real.exp y) q b *
              (Real.exp (-y) * Real.exp δ) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _))
              hexp_le (Real.exp_pos _).le
              (mul_nonneg (Nat.cast_nonneg _) (fullPrimeCountAP_nonneg _ q b))
      _ = (q.totient : ℝ) * fullPrimeCountAP (Real.exp y) q b * Real.exp (-y) * Real.exp δ := by
            ring
  have hdiff_le : gy * (Real.exp δ - 1) ≤ (M + 1) * (Real.exp δ - 1) := by
    have hexp1 : 0 ≤ Real.exp δ - 1 := sub_nonneg.mpr (Real.one_le_exp hδ_pos.le)
    exact mul_le_mul_of_nonneg_right (by linarith) hexp1
  linarith

private lemma apResidueAux_continuousOn {q : ℕ} [NeZero q] (b : ℕ) :
    ContinuousOn (apResidueAux q b) {w : ℂ | 1 ≤ w.re} :=
  ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (b : ZMod q)

private lemma apLaplace_continuousOn {q : ℕ} [NeZero q] (b : ℕ) :
    ContinuousOn (apLaplace q b) {s : ℂ | 0 ≤ s.re} := by
  unfold apLaplace
  have hshift : Continuous (fun s : ℂ => s + 1) := continuous_id.add continuous_const
  have hmaps : Set.MapsTo (fun s : ℂ => s + 1) {s : ℂ | 0 ≤ s.re} {w : ℂ | 1 ≤ w.re} := by
    intro s hs
    change 1 ≤ (s + 1).re
    have hs0 : 0 ≤ s.re := hs
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have haux : ContinuousOn (fun s : ℂ => apResidueAux q b (s + 1)) {s : ℂ | 0 ≤ s.re} :=
    (apResidueAux_continuousOn (q := q) b).comp hshift.continuousOn hmaps
  refine ((continuousOn_const.mul haux).sub continuousOn_const).div hshift.continuousOn ?_
  intro s hs hzero
  have hre : (s + 1).re = 0 := by rw [hzero, Complex.zero_re]
  have hs0 : 0 ≤ s.re := hs
  simp only [Complex.add_re, Complex.one_re] at hre
  linarith

private lemma apLaplace_eq_integral {q : ℕ} [NeZero q] {b : ℕ}
    (ha : IsUnit (b : ZMod q)) {s : ℂ} (hs : 0 < s.re) :
    apLaplace q b s =
      ∫ u : ℝ, Complex.exp (-s * (u : ℂ)) * (apDampedError q b u : ℂ) := by
  have hs1 : 1 < (s + 1).re := by simp [Complex.add_re, hs]
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
  have hs1_ne : s + 1 ≠ 0 := by
    intro h
    have hre : (s + 1).re = 0 := by rw [h, Complex.zero_re]
    linarith
  have htot_pos : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have htot_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htot_pos.ne'
  -- Step 1: LSeries integral representation at `s + 1`.
  let f_res : ℕ → ℝ := ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q)
  have hf_nn : ∀ n : ℕ, 0 ≤ f_res n :=
    ArithmeticFunction.vonMangoldt.residueClass_nonneg (b : ZMod q)
  have hf_bigO :
      (fun n : ℕ => ∑ k ∈ Icc 1 n, f_res k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le' (c := Real.log 4 + 4) atTop fun n => ?_
    have hsum_eq : ∑ k ∈ Icc 1 n, f_res k = fullPrimeCountAP (n : ℝ) q b := by
      unfold fullPrimeCountAP f_res
      rw [Nat.floor_natCast]
    rw [hsum_eq, Real.rpow_one,
      Real.norm_of_nonneg (fullPrimeCountAP_nonneg (n : ℝ) q b),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact fullPrimeCountAP_le_const_mul (Nat.cast_nonneg n) q b
  have hLS :=
    LSeries_eq_mul_integral_of_nonneg f_res zero_le_one hs1 hf_bigO hf_nn
  have hAux_eq :
      apResidueAux q b (s + 1) =
        LSeries (fun n => (f_res n : ℂ)) (s + 1) - (q.totient : ℂ)⁻¹ / s := by
    have hraw :=
      ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha
        (show 1 < (s + 1).re from hs1)
    change apResidueAux q b (s + 1) =
      LSeries (fun n => (f_res n : ℂ)) (s + 1) - (q.totient : ℂ)⁻¹ / ((s + 1) - 1) at hraw
    have hAux_sub : (s + 1) - 1 = s := by ring
    rwa [hAux_sub] at hraw
  -- Step 2: Change of variables `y = exp u` on `Ioi 0`.
  have hexp_cov :
      ∫ y in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor y), (f_res k : ℂ)) * (y : ℂ) ^ (-((s + 1) + 1)) =
        ∫ u in Set.Ioi (0 : ℝ),
          (fullPrimeCountAP (Real.exp u) q b : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)) := by
    have hcomp :=
      MeasureTheory.integral_comp_exp_Ioi
        (fun y : ℝ => (fullPrimeCountAP y q b : ℂ) * (y : ℂ) ^ (-((s + 1) + 1))) 0
    rw [Real.exp_zero] at hcomp
    have hrhs :
        ∫ y in Set.Ioi (1 : ℝ),
            (fullPrimeCountAP y q b : ℂ) * (y : ℂ) ^ (-((s + 1) + 1)) =
          ∫ y in Set.Ioi (1 : ℝ),
            (∑ k ∈ Icc 1 (Nat.floor y), (f_res k : ℂ)) * (y : ℂ) ^ (-((s + 1) + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      unfold fullPrimeCountAP f_res
      push_cast
      rfl
    rw [← hrhs, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Complex.real_smul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
      Complex.ofReal_exp]
    rw [show (Complex.exp (u : ℂ)) *
        ((fullPrimeCountAP (Real.exp u) q b : ℂ) *
          Complex.exp ((u : ℂ) * (-((s + 1) + 1)))) =
      (fullPrimeCountAP (Real.exp u) q b : ℂ) *
        (Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (-((s + 1) + 1)))) by ring,
      ← Complex.exp_add]
    congr 2
    ring
  -- Step 3: Rewrite the RHS Laplace integral over `Ici 0 =ᵐ Ioi 0` and split into two integrals.
  have hrhs_ind :
      (fun u : ℝ => Complex.exp (-s * (u : ℂ)) * (apDampedError q b u : ℂ)) =
        (Set.Ici (0 : ℝ)).indicator
          (fun u : ℝ =>
            (q.totient : ℂ) *
                ((fullPrimeCountAP (Real.exp u) q b : ℂ) *
                  Complex.exp (-(s + 1) * (u : ℂ))) -
              Complex.exp (-s * (u : ℂ))) := by
    ext u
    unfold apDampedError
    by_cases hu : u ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      push_cast
      have hexp_add :
          Complex.exp (-s * (u : ℂ)) * Complex.exp (-(u : ℂ)) =
            Complex.exp (-(s + 1) * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; ring
      calc
        Complex.exp (-s * (u : ℂ)) *
            ((q.totient : ℂ) * (fullPrimeCountAP (Real.exp u) q b : ℂ) *
              Complex.exp (-(u : ℂ)) - 1)
            = (q.totient : ℂ) * (fullPrimeCountAP (Real.exp u) q b : ℂ) *
                (Complex.exp (-s * (u : ℂ)) * Complex.exp (-(u : ℂ))) -
              Complex.exp (-s * (u : ℂ)) := by ring
        _ = (q.totient : ℂ) *
              ((fullPrimeCountAP (Real.exp u) q b : ℂ) *
                Complex.exp (-(s + 1) * (u : ℂ))) -
            Complex.exp (-s * (u : ℂ)) := by rw [hexp_add]; ring
    · simp [Set.indicator_of_notMem hu]
  have hint_exp : IntegrableOn (fun u : ℝ => Complex.exp (-s * (u : ℂ))) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simp [hs]) 0
  have hint_psi :
      IntegrableOn
        (fun u : ℝ =>
          (q.totient : ℂ) *
            ((fullPrimeCountAP (Real.exp u) q b : ℂ) *
              Complex.exp (-(s + 1) * (u : ℂ))))
        (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-s.re * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ =>
          (q.totient : ℂ) *
            ((fullPrimeCountAP (Real.exp u) q b : ℂ) *
              Complex.exp (-(s + 1) * (u : ℂ))))
        (volume.restrict (Set.Ioi 0)) := by
      refine Measurable.aestronglyMeasurable ?_
      exact measurable_const.mul
        ((Complex.continuous_ofReal.measurable.comp
          ((fullPrimeCountAP_mono q b).measurable.comp Real.measurable_exp)).mul
            (by fun_prop))
    refine (hdom.mul_const ((q.totient : ℝ) * (Real.log 4 + 4))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (fullPrimeCountAP_nonneg _ q b), Complex.norm_exp]
    have hre : (-(s + 1) * (u : ℂ)).re = -s.re * u - u := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre, sub_eq_add_neg, Real.exp_add]
    have h1 := fullPrimeCountAP_le_const_mul (Real.exp_pos u).le q b
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q.totient))
      (mul_nonneg (Real.exp_pos (-s.re * u)).le (Real.exp_pos (-u)).le)
    have hexp_cancel : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (q.totient : ℝ) * (fullPrimeCountAP (Real.exp u) q b *
          (Real.exp (-s.re * u) * Real.exp (-u)))
          = (q.totient : ℝ) * fullPrimeCountAP (Real.exp u) q b *
              (Real.exp (-s.re * u) * Real.exp (-u)) := by ring
      _ ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp u) *
            (Real.exp (-s.re * u) * Real.exp (-u)) := h2
      _ = Real.exp (-s.re * u) * ((q.totient : ℝ) * (Real.log 4 + 4)) *
            (Real.exp u * Real.exp (-u)) := by ring
      _ = Real.exp (-s.re * u) * ((q.totient : ℝ) * (Real.log 4 + 4)) := by
            rw [hexp_cancel, mul_one]
  rw [hrhs_ind, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_sub hint_psi hint_exp,
    MeasureTheory.integral_const_mul,
    integral_exp_mul_complex_Ioi (by simp [hs] : (-s).re < 0) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [← hexp_cov]
  have hint_eq_LS :
      ∫ y in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor y), (f_res k : ℂ)) * (y : ℂ) ^ (-((s + 1) + 1)) =
        LSeries (fun n => (f_res n : ℂ)) (s + 1) / (s + 1) := by
    rw [hLS, mul_div_cancel_left₀ _ hs1_ne]
  have hLS_eq_Aux :
      LSeries (fun n => (f_res n : ℂ)) (s + 1) =
        apResidueAux q b (s + 1) + (q.totient : ℂ)⁻¹ / s := by
    linear_combination -hAux_eq
  rw [hint_eq_LS, hLS_eq_Aux]
  unfold apLaplace
  field_simp [hs_ne, hs1_ne, htot_ne]
  ring

/-- **Unconditional Prime Number Theorem in Arithmetic Progressions (Real Variable Form)**:
for **every** modulus `1 ≤ q` and **every** `b : ℕ` with `q.Coprime b`,
`fullPrimeCountAP x q b / x → 1 / φ(q)` as `x → +∞`. -/
theorem tendsto_fullPrimeCountAP_div_self {q : ℕ} (hq : 1 ≤ q) {b : ℕ} (hcop : q.Coprime b) :
    Tendsto (fun x : ℝ => fullPrimeCountAP x q b / x) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have ha : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hcop.symm
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have htaub : Tendsto (apDampedError q b) atTop (𝓝 0) :=
    TruthMines.Core.NumberTheory.Arith.Prime.PIT.Tauberian.tendsto_of_slowDecrease
      (apDampedError_measurable q b)
      (apDampedError_bound q b)
      (apDampedError_neg q b)
      (apLaplace_continuousOn (q := q) b)
      (fun s hs => apLaplace_eq_integral ha hs)
      (apDampedError_slow q b)
  have hcomp :=
    ((htaub.comp Real.tendsto_log_atTop).add_const (1 : ℝ)).div_const (q.totient : ℝ)
  rw [zero_add] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  dsimp only [Function.comp_apply, apDampedError]
  rw [Set.indicator_of_mem (Set.mem_Ici.mpr hlog_nn),
    Real.exp_log hx_pos, Real.exp_neg, Real.exp_log hx_pos, sub_add_cancel]
  field_simp [htot_pos.ne', hx_pos.ne']

private lemma nat_sq_le_two_mul_two_pow : ∀ k : ℕ, k ^ 2 ≤ 2 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
      have ih := nat_sq_le_two_mul_two_pow (k + 3)
      have hstep : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        ring_nf; omega
      calc
        (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := hstep
        _ ≤ 2 * (2 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (k + 4) := by rw [pow_succ]; ring

private lemma tendsto_natLog_two_div_self :
    Tendsto (fun t : ℕ => (Nat.log 2 t : ℝ) * Real.log 2 / (t : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T₀ : ℕ := max 1 (Nat.ceil (2 * (Real.log 2) ^ 2 / ε ^ 2) + 1)
  refine ⟨T₀, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_gt : Nat.ceil (2 * (Real.log 2) ^ 2 / ε ^ 2) + 1 ≤ t :=
    le_trans (le_max_right _ _) ht
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
  have hk_pow : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hk_sq_nat : (Nat.log 2 t) ^ 2 ≤ 2 * t :=
    (nat_sq_le_two_mul_two_pow (Nat.log 2 t)).trans (Nat.mul_le_mul_left 2 hk_pow)
  have hk_sq : (Nat.log 2 t : ℝ) ^ 2 ≤ 2 * (t : ℝ) := by exact_mod_cast hk_sq_nat
  have htR_gt : 2 * (Real.log 2) ^ 2 / ε ^ 2 < (t : ℝ) := by
    have h1 : 2 * (Real.log 2) ^ 2 / ε ^ 2 ≤
        (Nat.ceil (2 * (Real.log 2) ^ 2 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * (Real.log 2) ^ 2 / ε ^ 2) : ℝ) < (t : ℝ) := by
      exact_mod_cast (Nat.lt_of_succ_le ht_gt)
    exact h1.trans_lt h2
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2_pos.le) htR_pos.le)]
  rw [div_lt_iff₀ htR_pos]
  have hsq_lt : ((Nat.log 2 t : ℝ) * Real.log 2) ^ 2 < (ε * (t : ℝ)) ^ 2 := by
    have hmul := (div_lt_iff₀ (pow_pos hε 2)).mp htR_gt
    calc
      ((Nat.log 2 t : ℝ) * Real.log 2) ^ 2
          = (Nat.log 2 t : ℝ) ^ 2 * (Real.log 2) ^ 2 := by ring
      _ ≤ (2 * (t : ℝ)) * (Real.log 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)
      _ = (t : ℝ) * (2 * (Real.log 2) ^ 2) := by ring
      _ < (t : ℝ) * ((t : ℝ) * ε ^ 2) :=
          mul_lt_mul_of_pos_left hmul htR_pos
      _ = (ε * (t : ℝ)) ^ 2 := by ring
  nlinarith [mul_pos hε htR_pos, mul_nonneg (Nat.cast_nonneg (Nat.log 2 t)) hlog2_pos.le]

/-- **Unconditional Prime Number Theorem in Arithmetic Progressions for `oddPrimeCountAP`**:
for **every** modulus `1 ≤ q` and **every** coprime residue `b < q`,
`oddPrimeCountAP t q b / t → 1 / φ(q)` as `t → +∞` (100% unconditionally, zero hypotheses). -/
theorem tendsto_oddPrimeCountAP_div_self {q b : ℕ}
    (hq : 1 ≤ q) (hb : b < q) (hcop : q.Coprime b) :
    Tendsto (fun t : ℕ => oddPrimeCountAP t q b / (t : ℝ)) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  have hfull_nat :
      Tendsto (fun t : ℕ => fullPrimeCountAP (t : ℝ) q b / (t : ℝ))
        atTop (𝓝 (1 / (q.totient : ℝ))) :=
    (tendsto_fullPrimeCountAP_div_self hq hcop).comp tendsto_natCast_atTop_atTop
  have hdiff_zero :
      Tendsto (fun t : ℕ => (oddPrimeCountAP t q b - fullPrimeCountAP (t : ℝ) q b) / (t : ℝ))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_natLog_two_div_self
    filter_upwards [eventually_ge_atTop 1] with t ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
    exact div_le_div_of_nonneg_right (abs_oddPrimeCountAP_sub_fullPrimeCountAP_le hb t) ht_pos.le
  have hsum := hfull_nat.add hdiff_zero
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t _
  ring

private lemma exists_uniform_oddPrimeCountAP_error_single {q b : ℕ}
    (hq : 1 ≤ q) (hb : b < q) (hcop : q.Coprime b) {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ t ∈ Icc 1 (X - 1),
      |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ η * (X : ℝ) := by
  have hlim := Metric.tendsto_atTop.mp (tendsto_oddPrimeCountAP_div_self hq hb hcop) (η / 2)
    (half_pos hη)
  rcases hlim with ⟨T₀, hT₀⟩
  -- Finite initial range `t ≤ T₀`: bound `|oddPrimeCountAP t q b - t / φ(q)| ≤ 3 * T₀`.
  have hsmall : ∀ t : ℕ, t ≤ T₀ →
      |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ 3 * (T₀ : ℝ) := by
    intro t ht
    have hpsi : oddPrimeCountAP t q b ≤ 2 * (T₀ : ℝ) := by
      have h1 : oddPrimeCountAP t q b ≤ Chebyshev.psi (t : ℝ) := by
        rw [oddPrimeCountAP]
        calc
          ∑ n ∈ (Icc 1 t).filter (fun n => n % q = b), oddVonMangoldt n
              ≤ ∑ n ∈ Icc 1 t, oddVonMangoldt n :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
                  unfold oddVonMangoldt coprimeVonMangoldt
                  split_ifs
                  · exact ArithmeticFunction.vonMangoldt_nonneg
                  · exact le_rfl
          _ ≤ Chebyshev.psi (t : ℝ) := by
                rw [sum_Icc_oddVonMangoldt_eq_psi_sub]
                have : 0 ≤ (Nat.log 2 t : ℝ) * Real.log 2 :=
                  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
                linarith
      have h2 := chebyshev_psi_nat_le_fifteen_eighths t
      have ht_cast : (t : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr ht
      linarith
    have hnn1 : 0 ≤ oddPrimeCountAP t q b :=
      sum_nonneg fun _ _ => by
        unfold oddVonMangoldt coprimeVonMangoldt
        split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) :=
      Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
    have hdiv_le : (t : ℝ) / (q.totient : ℝ) ≤ (T₀ : ℝ) :=
      (div_le_self (Nat.cast_nonneg t) htot1).trans (Nat.cast_le.mpr ht)
    have hdiv_nn : 0 ≤ (t : ℝ) / (q.totient : ℝ) :=
      div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  let X₀ : ℕ := Nat.ceil (3 * (T₀ : ℝ) / η) + 1
  refine ⟨X₀, fun X hX t ht => ?_⟩
  rcases mem_Icc.mp ht with ⟨ht1, htX⟩
  by_cases hle : t ≤ T₀
  · have h1 := hsmall t hle
    have hX_ge : 3 * (T₀ : ℝ) / η ≤ (X : ℝ) := by
      have hc : 3 * (T₀ : ℝ) / η ≤ (Nat.ceil (3 * (T₀ : ℝ) / η) : ℝ) := Nat.le_ceil _
      have hc2 : (Nat.ceil (3 * (T₀ : ℝ) / η) : ℝ) ≤ (X : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.le_succ _) hX)
      exact hc.trans hc2
    have h3T : 3 * (T₀ : ℝ) ≤ η * (X : ℝ) := by
      have hm := (div_le_iff₀ hη).mp hX_ge
      linarith
    exact h1.trans h3T
  · have hgt : T₀ ≤ t := by omega
    have hdist := hT₀ t hgt
    rw [Real.dist_eq] at hdist
    have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
    have hsub :
        oddPrimeCountAP t q b / (t : ℝ) - 1 / (q.totient : ℝ) =
          (oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)) / (t : ℝ) := by
      field_simp [htR_pos.ne']
    rw [hsub, abs_div, abs_of_pos htR_pos, div_lt_iff₀ htR_pos] at hdist
    have ht_le_X : (t : ℝ) ≤ (X : ℝ) :=
      Nat.cast_le.mpr (htX.trans (Nat.sub_le X 1))
    nlinarith

/-- **Unconditional Uniform Farey Major-Arc AP Error Theorem**:
for **every** Farey cutoff `Q_* : ℕ` and **every** `η > 0`, there exists `X₀ : ℕ` such that for
all `X ≥ X₀`, all `q ∈ Icc 1 Q_*`, all reduced residues `b ∈ (range q).filter q.Coprime`, and all
`t ∈ Icc 1 (X - 1)`,
`|oddPrimeCountAP t q b - t / φ(q)| ≤ η * X` (100% unconditionally, zero hypotheses). -/
theorem eventually_unconditional_fareyAP_uniform_error (Q_star : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime, ∀ t ∈ Icc 1 (X - 1),
        |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ η * (X : ℝ) := by
  induction Q_star with
  | zero =>
      refine ⟨0, fun X _ q hq => ?_⟩
      rcases mem_Icc.mp hq with ⟨hq1, hq0⟩
      omega
  | succ Q ih =>
      rcases ih with ⟨X₁, hX₁⟩
      have hq_pos : 1 ≤ Q + 1 := by omega
      -- Finite induction over `b ∈ (range (Q + 1)).filter (Q + 1).Coprime`.
      have hfin : ∀ S : Finset ℕ, S ⊆ (range (Q + 1)).filter (Q + 1).Coprime →
          ∃ X₂ : ℕ, ∀ X ≥ X₂, ∀ b ∈ S, ∀ t ∈ Icc 1 (X - 1),
            |oddPrimeCountAP t (Q + 1) b - (t : ℝ) / ((Q + 1).totient : ℝ)| ≤ η * (X : ℝ) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
            intro _
            exact ⟨0, fun _ _ b hb => (notMem_empty b hb).elim⟩
        | @insert b₀ S hb₀ ihS =>
            intro hsub
            have hb₀_mem : b₀ ∈ (range (Q + 1)).filter (Q + 1).Coprime :=
              hsub (mem_insert_self b₀ S)
            rcases mem_filter.mp hb₀_mem with ⟨hb₀_range, hb₀_cop⟩
            rcases ihS (fun x hx => hsub (mem_insert_of_mem hx)) with ⟨X_S, hX_S⟩
            rcases exists_uniform_oddPrimeCountAP_error_single
              hq_pos (mem_range.mp hb₀_range) hb₀_cop hη with ⟨X_b, hX_b⟩
            refine ⟨max X_S X_b, fun X hX b hb t ht => ?_⟩
            rcases mem_insert.mp hb with rfl | hbS
            · exact hX_b X (le_trans (le_max_right _ _) hX) t ht
            · exact hX_S X (le_trans (le_max_left _ _) hX) b hbS t ht
      rcases hfin _ (Subset.refl _) with ⟨X₂, hX₂⟩
      refine ⟨max X₁ X₂, fun X hX q hq b hb t ht => ?_⟩
      rcases mem_Icc.mp hq with ⟨hq1, hq_le⟩
      by_cases hq_eq : q = Q + 1
      · subst hq_eq
        exact hX₂ X (le_trans (le_max_right _ _) hX) b hb t ht
      · exact hX₁ X (le_trans (le_max_left _ _) hX) q (mem_Icc.mpr ⟨hq1, by omega⟩) b hb t ht

/-! ### Section 2: Critical-Strip Mellin–Abel Continuation & Polynomial-Log Bounds for Nontrivial Dirichlet $L$-Functions -/

/-- Complete-period cancellation `∑_{j = 0}^{q - 1} χ(c₀ + j) = 0` for any nontrivial Dirichlet
character `χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `[NeZero q]`). -/
theorem sum_range_shift_dirichletCharacter_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (c₀ : ℕ) :
    ∑ j ∈ range q, χ ((c₀ + j : ℕ) : ZMod q) = 0 := by
  have hbij :
      ∑ j ∈ range q, χ ((c₀ + j : ℕ) : ZMod q) =
        ∑ a ∈ (Finset.univ : Finset (ZMod q)), χ ((c₀ : ZMod q) + a) := by
    refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ range q) => (j : ZMod q)) ?_ ?_ ?_ ?_
    · intro j _; exact mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := ZMod.val_natCast_of_lt (mem_range.mp hj₁)
      have h2 := ZMod.val_natCast_of_lt (mem_range.mp hj₂)
      rw [← h1, ← h2, heq]
    · intro a _
      refine ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    · intro j _
      push_cast; rfl
  rw [hbij]
  have hshift :
      ∑ a ∈ (Finset.univ : Finset (ZMod q)), χ ((c₀ : ZMod q) + a) =
        ∑ b ∈ (Finset.univ : Finset (ZMod q)), χ b :=
    Equiv.sum_comp (Equiv.addLeft (c₀ : ZMod q)) (fun b => χ b)
  rw [hshift]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- Uniform partial-sum bound `‖∑_{n = 1}^N χ(n)‖ ≤ min N q` (and `≤ q`) for any nontrivial
Dirichlet character `χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `[NeZero q]`). -/
theorem norm_sum_Icc_dirichletCharacter_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ min (N : ℝ) (q : ℝ) := by
  have htriv : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ (N : ℝ) := by
    calc
      ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖
          ≤ ∑ n ∈ Icc 1 N, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
      _ = (N : ℝ) := by simp
  have hmod : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
    have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hmult_zero : ∀ m : ℕ, ∑ n ∈ Icc 1 (m * q), χ (n : ZMod q) = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have hsplit :
              Icc 1 ((m + 1) * q) =
                Icc 1 (m * q) ∪ (range q).image (fun j => m * q + 1 + j) := by
            ext x
            simp only [mem_Icc, mem_union, mem_image, mem_range]
            constructor
            · intro hx
              by_cases hle : x ≤ m * q
              · exact Or.inl ⟨hx.1, hle⟩
              · refine Or.inr ⟨x - (m * q + 1), ?_, by omega⟩
                have : (m + 1) * q = m * q + q := by ring
                omega
            · rintro (hx | ⟨j, hj, rfl⟩)
              · refine ⟨hx.1, hx.2.trans ?_⟩
                exact Nat.mul_le_mul_right q (Nat.le_succ m)
              · refine ⟨by omega, ?_⟩
                have : (m + 1) * q = m * q + q := by ring
                omega
          have hdisj : Disjoint (Icc 1 (m * q)) ((range q).image (fun j => m * q + 1 + j)) := by
            rw [disjoint_left]
            intro x hx1 hx2
            rcases mem_Icc.mp hx1 with ⟨_, hle⟩
            rcases mem_image.mp hx2 with ⟨j, _, rfl⟩
            omega
          have hinj : Set.InjOn (fun j => m * q + 1 + j) (range q : Set ℕ) :=
            fun j₁ _ j₂ _ heq => by dsimp only at heq; omega
          rw [hsplit, sum_union hdisj, ih, zero_add, sum_image hinj]
          exact sum_range_shift_dirichletCharacter_eq_zero hχ (m * q + 1)
    set m := N / q
    have hm_le : m * q ≤ N := by
      dsimp [m]; rw [Nat.mul_comm]; exact Nat.mul_div_le N q
    have hrem_lt : N - m * q < q := by
      have hdiv := Nat.div_add_mod N q
      have hlt := Nat.mod_lt N hq_pos
      change q * m + N % q = N at hdiv
      have hqm : m * q = q * m := Nat.mul_comm m q
      omega
    have hsplitN : Icc 1 N = Icc 1 (m * q) ∪ Ioc (m * q) N := by
      ext x
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    have hdisjN : Disjoint (Icc 1 (m * q)) (Ioc (m * q) N) := by
      rw [disjoint_left]
      intro x hx1 hx2
      have h1 := (mem_Icc.mp hx1).2
      have h2 := (mem_Ioc.mp hx2).1
      omega
    rw [hsplitN, sum_union hdisjN, hmult_zero m, zero_add]
    calc
      ‖∑ n ∈ Ioc (m * q) N, χ (n : ZMod q)‖
          ≤ ∑ n ∈ Ioc (m * q) N, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc (m * q) N, (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
      _ = ((N - m * q : ℕ) : ℝ) := by simp
      _ ≤ (q : ℝ) := by exact_mod_cast hrem_lt.le
  exact le_min htriv hmod

/-- Step-sum profile `t ↦ 1_{(1, ∞)}(t) ∑_{k = 1}^{⌊t⌋} χ(k)` for Mellin–Abel continuation of
`DirichletCharacter.LFunction χ`. -/
def charStepSum {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t => ∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q))

theorem norm_charStepSum_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    ‖charStepSum χ t‖ ≤ (q : ℝ) := by
  unfold charStepSum Set.indicator
  split_ifs
  · exact (norm_sum_Icc_dirichletCharacter_le hχ (Nat.floor t)).trans (min_le_right _ _)
  · simp

private lemma charStepSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (charStepSum χ) := by
  unfold charStepSum
  refine Measurable.indicator ?_ measurableSet_Ioi
  have hfn : Measurable (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q)) := measurable_of_countable _
  have hfl : Measurable (Nat.floor : ℝ → ℕ) :=
    Monotone.measurable (fun _ _ h => Nat.floor_mono h)
  exact hfn.comp hfl

private lemma charStepSum_locallyIntegrableOn {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    LocallyIntegrableOn (charStepSum χ) (Set.Ioi 0) volume := by
  refine MeasureTheory.LocallyIntegrable.locallyIntegrableOn ?_ (Set.Ioi 0)
  refine (MeasureTheory.locallyIntegrable_const (q : ℝ)).mono
    (charStepSum_measurable χ).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Nat.cast_nonneg q)]
  exact norm_charStepSum_le hχ t

private lemma charStepSum_isBigO_top {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    charStepSum χ =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
  refine Asymptotics.isBigO_of_le' (c := (q : ℝ)) atTop fun x => ?_
  simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact norm_charStepSum_le hχ x

private lemma charStepSum_isBigO_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℝ) :
    charStepSum χ =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (-b) := by
  refine (Asymptotics.isBigO_zero (fun x : ℝ => x ^ (-b)) (𝓝[>] (0 : ℝ))).congr' ?_
    EventuallyEq.rfl
  have hlt1 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt1] with x hx
  unfold charStepSum
  exact (Set.indicator_of_notMem (fun h => not_lt_of_ge (Set.mem_Ioi.mp h).le hx) _).symm

/-- Exact derivative of `z ↦ z * mellin (charStepSum χ) (-z)` on the entire open half-plane
`0 < s.re` for any nontrivial `χ ≠ 1`. -/
theorem hasDerivAt_mul_mellin_charStepSum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => Real.log t • charStepSum χ t) (-s) ∧
      HasDerivAt (fun z : ℂ => z * mellin (charStepSum χ) (-z))
        (mellin (charStepSum χ) (-s) -
          s * mellin (fun t => Real.log t • charStepSum χ t) (-s)) s := by
  have hs_top : (-s).re < (0 : ℝ) := by simp [hs]
  have hs_bot : -(s.re + 1) < (-s).re := by simp
  obtain ⟨hconv, hderiv_m⟩ :=
    mellin_hasDerivAt_of_isBigO_rpow
      (charStepSum_locallyIntegrableOn hχ)
      (charStepSum_isBigO_top hχ) hs_top
      (charStepSum_isBigO_zero χ (-(s.re + 1))) hs_bot
  refine ⟨hconv, ?_⟩
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id s).neg
  have hcomp := HasDerivAt.comp s hderiv_m hneg
  have hprod : HasDerivAt (fun z : ℂ => z * mellin (charStepSum χ) (-z))
      ((1 : ℂ) * mellin (charStepSum χ) (-s) +
        s * (mellin (fun t => Real.log t • charStepSum χ t) (-s) * (-1))) s :=
    (hasDerivAt_id s).mul hcomp
  exact hprod.congr_deriv (by ring)

/-- **Critical-Strip Mellin–Abel Integral Representation of `DirichletCharacter.LFunction χ`**:
for **every** nontrivial Dirichlet character `χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `[NeZero q]`)
and **every** `s : ℂ` in the open right half-plane `0 < s.re`,
`DirichletCharacter.LFunction χ s = s * mellin (charStepSum χ) (-s) =
  s * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * t ^ (-(s + 1))`. -/
theorem LFunction_eq_mul_mellin_charStepSum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * mellin (charStepSum χ) (-s) ∧
      s * mellin (charStepSum χ) (-s) =
        s * ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  have hmellin_eq : ∀ z : ℂ,
      mellin (charStepSum χ) (-z) =
        ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(z + 1)) := by
    intro z
    unfold mellin charStepSum
    have hind_eq :
        (fun t : ℝ => (t : ℂ) ^ (-z - 1) •
            (Set.Ioi (1 : ℝ)).indicator (fun u => ∑ k ∈ Icc 1 (Nat.floor u), χ (k : ZMod q)) t) =
          (Set.Ioi (1 : ℝ)).indicator
            (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(z + 1))) := by
      ext t
      by_cases ht : t ∈ Set.Ioi (1 : ℝ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
        congr 2; ring
      · simp [Set.indicator_of_notMem ht]
    rw [hind_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_right zero_le_one]
  -- Equality on `1 < z.re` via `LFunction_eq_LSeries` and `LSeries_eq_mul_integral`.
  have heq_gt1 : ∀ z : ℂ, 1 < z.re →
      DirichletCharacter.LFunction χ z = z * mellin (charStepSum χ) (-z) := by
    intro z hz
    rw [hmellin_eq z, DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod q)) z :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have hO :
        (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.isBigO_of_le' (c := (q : ℝ)) atTop fun n => ?_
      simp only [Real.rpow_zero, norm_one, mul_one]
      exact (norm_sum_Icc_dirichletCharacter_le hχ n).trans (min_le_right _ _)
    exact LSeries_eq_mul_integral (fun n : ℕ => χ (n : ZMod q))
      le_rfl (zero_lt_one.trans hz) hsum hO
  -- Analytic continuation on the open convex half-plane `{z : ℂ | 0 < z.re}`.
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hana_L : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
  have hdiff_F : DifferentiableOn ℂ (fun z : ℂ => z * mellin (charStepSum χ) (-z)) U :=
    fun z hz => (hasDerivAt_mul_mellin_charStepSum hχ hz).2.differentiableAt.differentiableWithinAt
  have hana_F : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin (charStepSum χ) (-z)) U :=
    hdiff_F.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by change (0 : ℝ) < (2 : ℂ).re; norm_num
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => z * mellin (charStepSum χ) (-z)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_gt1 z hz
  have hall := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    hana_L hana_F hU_pre h2_mem hev hs
  exact ⟨hall, by rw [hmellin_eq s]⟩

/-- **Critical-Strip Derivative Formula for `DirichletCharacter.LFunction χ`** on `0 < s.re`. -/
theorem deriv_LFunction_eq_mellin_charStepSum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    deriv (DirichletCharacter.LFunction χ) s =
      mellin (charStepSum χ) (-s) -
        s * mellin (fun t => Real.log t • charStepSum χ t) (-s) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      (fun z : ℂ => z * mellin (charStepSum χ) (-z)) := by
    filter_upwards [hU_open.mem_nhds hs] with z hz
    exact (LFunction_eq_mul_mellin_charStepSum hχ hz).1
  exact (hev.hasDerivAt_iff.mpr (hasDerivAt_mul_mellin_charStepSum hχ hs).2).deriv

/-- Finite Abel-summation identity on `(1, U]` (`1 ≤ U`):
`s * ∫_{1 < t ≤ U} (∑_{k=1}^{⌊t⌋} χ(k)) t^{-(s + 1)} dt =
  ∑_{n = 1}^U χ(n) n^{-s} - (∑_{n = 1}^U χ(n)) U^{-s}`. -/
theorem mul_integral_Ioc_charStepSum_eq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ∀ {U : ℕ}, 1 ≤ U →
      s * ∫ t in Set.Ioc (1 : ℝ) (U : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) =
        ∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-s) -
          (∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (U : ℂ) ^ (-s) := by
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
  have hint_on : ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      IntegrableOn
        (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
        (Set.Ioc A B) := by
    intro A B hA _
    have hdom : IntegrableOn (fun _ : ℝ => (q : ℝ)) (Set.Ioc A B) := by simp
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
        (volume.restrict (Set.Ioc A B)) := by
      have hm1 : Measurable (fun t : ℝ => ∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) :=
        (measurable_of_countable (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q))).comp
          (Monotone.measurable (fun _ _ h => Nat.floor_mono h))
      have hcts2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioc A B) := by
        refine continuousOn_of_forall_continuousAt fun t ht => ?_
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hA.trans ht.1.le)
        exact Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr ht_pos.ne')
      exact hm1.aestronglyMeasurable.mul (hcts2.aestronglyMeasurable measurableSet_Ioc)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt hA ht.1
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hpow_le1 : t ^ ((-(s + 1)).re) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ht1.le ?_
      simp [Complex.add_re]; linarith
    have hsum_le : ‖∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)‖ ≤ (q : ℝ) :=
      (norm_sum_Icc_dirichletCharacter_le hχ (Nat.floor t)).trans (min_le_right _ _)
    calc
      ‖∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)‖ * t ^ ((-(s + 1)).re)
          ≤ (q : ℝ) * 1 := mul_le_mul hsum_le hpow_le1 (Real.rpow_nonneg ht_pos.le _)
              (Nat.cast_nonneg q)
      _ = (q : ℝ) := mul_one _
  intro U hU
  induction U with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hm1 : 1 ≤ m := by omega
        have hmR1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        have hm_le_succ : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hunion :
            Set.Ioc (1 : ℝ) ((m + 1 : ℕ) : ℝ) =
              Set.Ioc (1 : ℝ) (m : ℝ) ∪ Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc hmR1 hm_le_succ).symm
        have hdisj : Disjoint (Set.Ioc (1 : ℝ) (m : ℝ)) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
          Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
        rw [hunion,
          MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
            (hint_on (1 : ℝ) (m : ℝ) le_rfl hmR1)
            (hint_on (m : ℝ) ((m + 1 : ℕ) : ℝ) hmR1 hm_le_succ),
          mul_add, ih hm1]
        -- Evaluate the single unit-step integral on `Ioc m (m + 1) =ᵐ Ioo m (m + 1)`.
        have hstep_int :
            s * ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
                (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) =
              (∑ k ∈ Icc 1 m, χ (k : ZMod q)) *
                ((m : ℂ) ^ (-s) - ((m + 1 : ℕ) : ℂ) ^ (-s)) := by
          rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
          have hcongr :
              ∫ t in Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
                  (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) =
                ∫ t in Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
                  (∑ k ∈ Icc 1 m, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
            have hfl : Nat.floor t = m :=
              Nat.floor_eq_iff (lt_of_lt_of_le zero_lt_one (hmR1.trans ht.1.le)).le |>.mpr
                ⟨ht.1.le, by simpa [Nat.cast_add, Nat.cast_one] using ht.2⟩
            rw [hfl]
          rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_const_mul,
            ← intervalIntegral.integral_of_le hm_le_succ]
          have hr_ne : -(s + 1) ≠ (-1 : ℂ) := by
            intro h
            apply hs_ne
            linear_combination -h
          have h0_notMem : (0 : ℝ) ∉ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
            rw [Set.uIcc_of_le hm_le_succ]
            intro h0
            linarith [h0.1, hmR1]
          rw [integral_cpow (Or.inr ⟨hr_ne, h0_notMem⟩)]
          have hexp_simp : -(s + 1) + 1 = -s := by ring
          rw [hexp_simp]
          have hneg_s : (-s : ℂ) ≠ 0 := neg_ne_zero.mpr hs_ne
          field_simp [hs_ne, hneg_s]
          push_cast
          ring
        rw [hstep_int]
        have hIcc_succ : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnotMem : m + 1 ∉ Icc 1 m := by simp
        rw [hIcc_succ, sum_insert hnotMem, sum_insert hnotMem]
        push_cast
        ring

/-- **Exact Truncated Dirichlet-Polynomial + Tail-Integral Formula for `LFunction χ`** on `0 < s.re`:
for every nontrivial `χ ≠ 1`, `0 < s.re`, and `1 ≤ U`,
`LFunction χ s = ∑_{n=1}^U χ(n) n^{-s} - (∑_{n=1}^U χ(n)) U^{-s} +
  s * ∫_{t > U} (∑_{k=1}^{⌊t⌋} χ(k)) t^{-(s + 1)} dt`. -/
theorem LFunction_eq_sum_Icc_add_tail {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    {U : ℕ} (hU : 1 ≤ U) :
    DirichletCharacter.LFunction χ s =
      (∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-s) -
          (∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (U : ℂ) ^ (-s)) +
        s * ∫ t in Set.Ioi (U : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  rcases LFunction_eq_mul_mellin_charStepSum hχ hs with ⟨hL1, hL2⟩
  rw [hL1, hL2]
  have hUR1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (U : ℝ) ∪ Set.Ioi (U : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi hUR1).symm
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) (U : ℝ)) (Set.Ioi (U : ℝ)) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2
  -- Integrability on `Ioi 1` comes from `MellinConvergent` of `charStepSum χ` at `-s`.
  have hmconv : MellinConvergent (charStepSum χ) (-s) :=
    mellinConvergent_of_isBigO_rpow
      (charStepSum_locallyIntegrableOn hχ)
      (charStepSum_isBigO_top hχ) (by simp [hs] : (-s).re < 0)
      (charStepSum_isBigO_zero χ (-(s.re + 1))) (by simp)
  have hint_all :
      IntegrableOn
        (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
        (Set.Ioi (1 : ℝ)) := by
    unfold MellinConvergent charStepSum at hmconv
    have hind :
        (fun t : ℝ => (t : ℂ) ^ (-s - 1) •
            (Set.Ioi (1 : ℝ)).indicator (fun u => ∑ k ∈ Icc 1 (Nat.floor u), χ (k : ZMod q)) t) =
          (Set.Ioi (1 : ℝ)).indicator
            (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))) := by
      ext t
      by_cases ht : t ∈ Set.Ioi (1 : ℝ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
        congr 2; ring
      · simp [Set.indicator_of_notMem ht]
    rw [IntegrableOn, hind, MeasureTheory.integrable_indicator_iff measurableSet_Ioi] at hmconv
    unfold IntegrableOn at hmconv
    rwa [MeasureTheory.Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left zero_le_one] at hmconv
  have hint_left : IntegrableOn
      (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioc (1 : ℝ) (U : ℝ)) :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hint_right : IntegrableOn
      (fun t : ℝ => (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (U : ℝ)) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi hUR1)
  rw [hunion,
    MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_left hint_right,
    mul_add, mul_integral_Ioc_charStepSum_eq hχ hs hU]

/-- **Explicit Critical-Strip Logarithmic Growth Bound for Nontrivial Dirichlet $L$-Functions**:
for any nontrivial `χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `[NeZero q]`) and any `s : ℂ` inside the
de la Vallée Poussin boundary region
`1 / 2 ≤ s.re` and `1 - 1 / (1 + log (q * (⌈‖s‖⌉₊ + 4))) ≤ s.re`,
`‖DirichletCharacter.LFunction χ s‖ ≤ 15 * (1 + Real.log (q * (⌈‖s‖⌉₊ + 4)))`. -/
theorem norm_LFunction_le_log_of_nontriv {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs_half : (1 / 2 : ℝ) ≤ s.re)
    (hs_strip :
      let U : ℕ := q * (Nat.ceil ‖s‖ + 4)
      1 - 1 / (1 + Real.log (U : ℝ)) ≤ s.re) :
    let U : ℕ := q * (Nat.ceil ‖s‖ + 4)
    ‖DirichletCharacter.LFunction χ s‖ ≤ 15 * (1 + Real.log (U : ℝ)) := by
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
  have hLU_pos : 0 < 1 + Real.log (U : ℝ) := by linarith
  have hs_pos : 0 < s.re := lt_of_lt_of_le (by norm_num) hs_half
  change 1 - 1 / (1 + Real.log (U : ℝ)) ≤ s.re at hs_strip
  -- Key factor: for any `1 ≤ y ≤ U`, `y ^ (-s.re) ≤ 3 * y⁻¹` because `y ^ (1 - s.re) ≤ exp 1 ≤ 3`.
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hrpow_le_three_div : ∀ y : ℝ, 1 ≤ y → y ≤ (U : ℝ) → y ^ (-s.re) ≤ 3 / y := by
    intro y hy1 hyU
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have h1_sub : y ^ (1 - s.re) ≤ 3 := by
      by_cases hle1 : s.re ≤ 1
      · have hexp_le : (1 - s.re) * Real.log y ≤ 1 := by
          have h1s_nn : 0 ≤ 1 - s.re := by linarith
          have h1s_le : 1 - s.re ≤ 1 / (1 + Real.log (U : ℝ)) := by linarith
          have hlogy_le : Real.log y ≤ 1 + Real.log (U : ℝ) := by
            have hl := Real.log_le_log hy_pos hyU
            linarith
          calc
            (1 - s.re) * Real.log y
                ≤ (1 / (1 + Real.log (U : ℝ))) * (1 + Real.log (U : ℝ)) :=
                  mul_le_mul h1s_le hlogy_le (Real.log_nonneg hy1) (by positivity)
            _ = 1 := one_div_mul_cancel hLU_pos.ne'
        rw [Real.rpow_def_of_pos hy_pos, mul_comm]
        exact (Real.exp_le_exp.mpr hexp_le).trans hexp1_le3
      · have h1s_neg : 1 - s.re ≤ 0 := by linarith
        exact (Real.rpow_le_one_of_one_le_of_nonpos hy1 h1s_neg).trans (by norm_num)
    have hdecomp : y ^ (-s.re) = y ^ (1 - s.re) / y := by
      rw [show 1 - s.re = -s.re + 1 by ring, Real.rpow_add hy_pos, Real.rpow_one,
        mul_div_cancel_right₀ _ hy_pos.ne']
    rw [hdecomp]
    exact div_le_div_of_nonneg_right h1_sub hy_pos.le
  -- Bound the three pieces of `LFunction_eq_sum_Icc_add_tail`.
  rw [LFunction_eq_sum_Icc_add_tail hχ hs_pos hU1]
  -- Piece 1: `‖∑_{n=1}^U χ(n) n^{-s}‖ ≤ 3 * (1 + log U)`.
  have hp1 :
      ‖∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-s)‖ ≤ 3 * (1 + Real.log (U : ℝ)) := by
    calc
      ‖∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ Icc 1 U, ‖χ (n : ZMod q) * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 U, 3 * ((n : ℝ)⁻¹) := by
            refine sum_le_sum fun n hn => ?_
            rcases mem_Icc.mp hn with ⟨hn1, hnU⟩
            have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
            rw [norm_mul, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hnR_pos, Complex.neg_re]
            have h1 := χ.norm_le_one (n : ZMod q)
            have h2 := hrpow_le_three_div (n : ℝ) (Nat.one_le_cast.mpr hn1) (Nat.cast_le.mpr hnU)
            calc
              ‖χ (n : ZMod q)‖ * (n : ℝ) ^ (-s.re)
                  ≤ 1 * (3 / (n : ℝ)) := mul_le_mul h1 h2 (Real.rpow_nonneg hnR_pos.le _) zero_le_one
              _ = 3 * (n : ℝ)⁻¹ := by ring
      _ = 3 * ∑ n ∈ Icc 1 U, (n : ℝ)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ 3 * (1 + Real.log (U : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log U hU1) (by norm_num)
  -- Piece 2: `‖(∑_{n=1}^U χ(n)) * U^{-s}‖ ≤ 3`.
  have hp2 :
      ‖(∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (U : ℂ) ^ (-s)‖ ≤ 3 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hUR_pos, Complex.neg_re]
    have hsum_q : ‖∑ n ∈ Icc 1 U, χ (n : ZMod q)‖ ≤ (q : ℝ) :=
      (norm_sum_Icc_dirichletCharacter_le hχ U).trans (min_le_right _ _)
    have hU_rpow : (U : ℝ) ^ (-s.re) ≤ 3 / (U : ℝ) :=
      hrpow_le_three_div (U : ℝ) hUR1 le_rfl
    have hq_le_U : (q : ℝ) ≤ (U : ℝ) := by
      have : q * 1 ≤ q * (Nat.ceil ‖s‖ + 4) := Nat.mul_le_mul_left q (by omega)
      exact_mod_cast (by simpa [U] using this)
    calc
      ‖∑ n ∈ Icc 1 U, χ (n : ZMod q)‖ * (U : ℝ) ^ (-s.re)
          ≤ (q : ℝ) * (3 / (U : ℝ)) :=
            mul_le_mul hsum_q hU_rpow (Real.rpow_nonneg hUR_pos.le _) (Nat.cast_nonneg q)
      _ ≤ (U : ℝ) * (3 / (U : ℝ)) :=
            mul_le_mul_of_nonneg_right hq_le_U (by positivity)
      _ = 3 := mul_div_cancel₀ 3 hUR_pos.ne'
  -- Piece 3: `‖s * ∫_{t > U} (∑_{k=1}^{⌊t⌋} χ(k)) t^{-(s + 1)} dt‖ ≤ 6`.
  have hp3 :
      ‖s * ∫ t in Set.Ioi (U : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤ 6 := by
    rw [norm_mul]
    have hint_dom : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-s.re - 1)) (Set.Ioi (U : ℝ)) := by
      have hr : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi (U : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hUR_pos
      exact hr.const_mul (q : ℝ)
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
      rw [hexp]
      field_simp [hs_pos.ne']
    have htail_le : (q : ℝ) * ((U : ℝ) ^ (-s.re) / s.re) ≤ 6 * (q : ℝ) / (U : ℝ) := by
      have hU_rpow := hrpow_le_three_div (U : ℝ) hUR1 le_rfl
      have hdiv_sre : (U : ℝ) ^ (-s.re) / s.re ≤ 2 * (3 / (U : ℝ)) := by
        rw [div_le_iff₀ hs_pos]
        have h1 : (U : ℝ) ^ (-s.re) ≤ 2 * (3 / (U : ℝ)) * (1 / 2) := by linarith
        have h2 : 2 * (3 / (U : ℝ)) * (1 / 2) ≤ 2 * (3 / (U : ℝ)) * s.re :=
          mul_le_mul_of_nonneg_left hs_half (by positivity)
        exact h1.trans h2
      calc
        (q : ℝ) * ((U : ℝ) ^ (-s.re) / s.re)
            ≤ (q : ℝ) * (2 * (3 / (U : ℝ))) :=
              mul_le_mul_of_nonneg_left hdiv_sre (Nat.cast_nonneg q)
        _ = 6 * (q : ℝ) / (U : ℝ) := by ring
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
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖
          ≤ ‖s‖ * (6 * (q : ℝ) / (U : ℝ)) :=
            mul_le_mul_of_nonneg_left (hint_norm.trans (hint_eval.trans_le htail_le))
              (norm_nonneg s)
      _ = 6 * (‖s‖ * (q : ℝ)) / (U : ℝ) := by ring
      _ ≤ 6 * (U : ℝ) / (U : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs_norm_q (by norm_num)) hUR_pos.le
      _ = 6 := mul_div_cancel_right₀ 6 hUR_pos.ne'
  have htri1 := norm_add_le
    (∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-s) -
      (∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (U : ℂ) ^ (-s))
    (s * ∫ t in Set.Ioi (U : ℝ),
      (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
  have htri2 := norm_sub_le
    (∑ n ∈ Icc 1 U, χ (n : ZMod q) * (n : ℂ) ^ (-s))
    ((∑ n ∈ Icc 1 U, χ (n : ZMod q)) * (U : ℂ) ^ (-s))
  linarith

/-! ### Section 3: Exact Half-Spectrum Truncated-Convolution Fourth-Moment Subtraction Identity & Unconditional Arbitrary-Cutoff Major-Arc / Exceptional-Set Theorems -/

/-- **Exact Half-Spectrum Truncated-Convolution Fourth-Moment Subtraction Identity**:
for every `1 ≤ X ≤ K` and every major-arc set `𝓜` satisfying half-periodicity
(`r < K → (r ∈ 𝓜 ↔ r + K ∈ 𝓜)`) and half-reflection symmetry
(`r ∈ Icc 1 (K - 1) → (r ∈ 𝓜 ↔ K - r ∈ 𝓜)`), the mean-square signed minor-arc excess equals
the truncated Goldbach convolution $L^2$ norm minus the half-spectrum major-arc fourth moment
with **zero** $X < 2m < 2X$ leakage:
`∑_{m < K} (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m)^2 =
  ∑_{m = 1}^{X - 1} (truncatedGoldbachConv X oddVonMangoldt (2 * m))^2 -
    (1 / K) ∑_{r ∈ range K ∩ 𝓜} ‖expSum (2 * K) X oddVonMangoldt r‖^4`. -/
theorem sum_range_sq_signedMinorArcExcess_eq_sum_truncatedGoldbachConv_sq_sub_majorArc_l4
    {K X : ℕ} (hX : 1 ≤ X) (hXK : X ≤ K) {𝓜 : Finset ℕ}
    (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜))
    (hrefl : ∀ r ∈ Icc 1 (K - 1), (r ∈ 𝓜 ↔ K - r ∈ 𝓜)) :
    ∑ m ∈ range K, (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2 =
      ∑ m ∈ Icc 1 (X - 1), (truncatedGoldbachConv X oddVonMangoldt (2 * m)) ^ 2 -
        (1 / (K : ℝ)) * ∑ r ∈ range K ∩ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  have hvar := sum_range_sq_signedMinorArcExcess_eq_halfSpectrum_l4 hK_pos X hper hrefl
  have hsplit :
      (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 +
          (1 / (K : ℝ)) * ∑ r ∈ range K ∩ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 =
        (1 / (K : ℝ)) * ∑ r ∈ range K, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
    rw [← mul_add, ← sum_union (disjoint_sdiff_inter (range K) 𝓜), sdiff_union_inter]
  have hconv := halfSpectrum_l4_eq_sum_even_truncatedConv_sq hX hXK
  linarith

/-- Specialization of the exact truncated-convolution fourth-moment subtraction identity to
`concreteMajorArcs (2 * K) Q₀ H` whenever `1 ≤ X ≤ K`, `Q₀ ≠ 0`, `2 ∣ Q₀`, and `Q₀ ∣ K`. -/
theorem sum_range_sq_signedMinorArcExcess_concreteMajorArcs_eq_truncatedConv_sub_majorArc_l4
    {K X Q₀ H : ℕ} (hX : 1 ≤ X) (hXK : X ≤ K)
    (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K) :
    ∑ m ∈ range K,
        (signedMinorArcExcess (2 * K) X oddVonMangoldt
          (concreteMajorArcs (2 * K) Q₀ H) m) ^ 2 =
      ∑ m ∈ Icc 1 (X - 1), (truncatedGoldbachConv X oddVonMangoldt (2 * m)) ^ 2 -
        (1 / (K : ℝ)) *
          ∑ r ∈ range K ∩ concreteMajorArcs (2 * K) Q₀ H,
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  exact sum_range_sq_signedMinorArcExcess_eq_sum_truncatedGoldbachConv_sq_sub_majorArc_l4 hX hXK
    (concreteMajorArcs_half_periodic hK_pos hQ hQ_even hQK)
    (concreteMajorArcs_sub_from_half_iff hK_pos hQ hQ_even hQK)

/-- Elementary `Real.sqrt` sublinear bound `(1 + log X)^2 ≤ 1025 * X^{1/4}` (`X ≥ 1`) used to bound
polylogarithmic terms against powers of `X` without `Real.rpow`. -/
private lemma one_add_log_sq_le_fourth_root {X : ℕ} (hX1 : 1 ≤ X) :
    (1 + Real.log (X : ℝ)) ^ 2 ≤ 1025 * Real.sqrt (Real.sqrt (X : ℝ)) := by
  set u : ℝ := eighthRootReal (X : ℝ)
  have hu1 : 1 ≤ u := one_le_eighthRootReal (Nat.one_le_cast.mpr hX1)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu8 : u ^ 8 = (X : ℝ) := eighthRootReal_pow_eight (Nat.cast_nonneg X)
  have hfourth : Real.sqrt (Real.sqrt (X : ℝ)) = u ^ 2 := by
    have h1 : Real.sqrt (X : ℝ) = u ^ 4 := by
      have : (u ^ 4) ^ 2 = (X : ℝ) := by rw [← pow_mul, hu8]
      rw [← this, Real.sqrt_sq (pow_nonneg hu_pos.le 4)]
    rw [h1]
    have : (u ^ 2) ^ 2 = u ^ 4 := by ring
    rw [← this, Real.sqrt_sq (pow_nonneg hu_pos.le 2)]
  have hlog : 1 + Real.log (X : ℝ) ≤ 9 * u := by
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hlogX : Real.log (X : ℝ) = 8 * Real.log u := by
      rw [← hu8, Real.log_pow]; norm_num
    linarith
  have h1_pos : 0 ≤ 1 + Real.log (X : ℝ) := by
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hX1)
    linarith
  rw [hfourth]
  calc
    (1 + Real.log (X : ℝ)) ^ 2 ≤ (9 * u) ^ 2 := pow_le_pow_left₀ h1_pos hlog 2
    _ = 81 * u ^ 2 := by ring
    _ ≤ 1025 * u ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg u)

/-- Fixed-`Q_*` factorial-grid harmonic error bound keeping `log H` independent of `X`:
for `Q₀ = Q_*!`, `M = 2 Q₀ X`, `H = 4 Q_* Q₀` (`Q_* ≥ 2`, `X ≥ 2`), and uniform AP error
`0 ≤ E_unif ≤ X`,
`∑_{q = 1}^{Q_*} majorArcModulusHarmonicError M X H (fun _ => E_unif) q ≤
  C_log(Q_*) * (1 + log X)^2 + C_lin(Q_*) * E_unif`. -/
private lemma sum_Icc_majorArcModulusHarmonicError_fixed_cutoff_le
    {X Q_star : ℕ} (hX2 : 2 ≤ X) (hQs : 2 ≤ Q_star)
    {E_unif : ℝ} (hE_nn : 0 ≤ E_unif) (hE_le_X : E_unif ≤ (X : ℝ)) :
    let Q₀ : ℕ := Nat.factorial Q_star
    let M : ℕ := 2 * Q₀ * X
    let H : ℕ := 4 * Q_star * Q₀
    let L_H : ℝ := 2 + Real.log (H : ℝ)
    ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H (fun _ => E_unif) q ≤
      (10 * ((Q_star : ℝ) ^ 5) + 2 * ((Q_star : ℝ) ^ 2) * L_H) *
          (1 + Real.log (X : ℝ)) ^ 2 +
        (3000 * ((Q_star : ℝ) ^ 7) +
          2 * ((Q_star : ℝ) ^ 2) * L_H + 32 * ((Q_star : ℝ) ^ 3)) * E_unif := by
  intro Q₀ M H L_H
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hQ₀R_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  have hQ₀R_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXR_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQsR_ge1 : (1 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q_star)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := lt_of_lt_of_le zero_lt_one hQsR_ge1
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hQ₀_pos) (by omega)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by
    have : 1 ≤ H := by dsimp [H]; exact Nat.mul_pos (by omega) hQ₀_pos
    exact_mod_cast this
  have hLH_pos : 0 ≤ L_H := by
    dsimp [L_H]; have := Real.log_nonneg hH_ge1; linarith
  have hℒ_ge1 : 1 ≤ ℒ := by
    dsimp [ℒ]; have := Real.log_nonneg hXR_ge1; linarith
  have hpt : ∀ q ∈ Icc 1 Q_star,
      majorArcModulusHarmonicError M X H (fun _ => E_unif) q ≤
        (10 * ((Q_star : ℝ) ^ 4) + 2 * (Q_star : ℝ) * L_H) * ℒ ^ 2 +
          (3000 * ((Q_star : ℝ) ^ 6) +
            2 * (Q_star : ℝ) * L_H + 32 * ((Q_star : ℝ) ^ 2)) * E_unif := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hqQs⟩
    unfold majorArcModulusHarmonicError
    dsimp only
    set A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
      (q.totient : ℝ) * E_unif
    set B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E_unif * ((X - 1 : ℕ) : ℝ) / (M : ℝ)
    have hXm1_le_X : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
    have hlogXm1 : Real.log ((X - 1 : ℕ) : ℝ) ≤ ℒ := by
      have h2 : (1 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ X - 1)
      have hl := Real.log_le_log (by positivity) hXm1_le_X
      dsimp [ℒ]; linarith
    have hlogXm1_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X - 1))
    have htot_le : (q.totient : ℝ) ≤ (Q_star : ℝ) := by
      exact_mod_cast (Nat.totient_le q).trans hqQs
    have hcard_le : ((q.primeFactors.erase 2).card : ℝ) ≤ (Q_star : ℝ) := by
      have hsub : q.primeFactors.erase 2 ⊆ Icc 1 Q_star := by
        intro p hp
        have hp_mem := (mem_erase.mp hp).2
        have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp_mem).pos
        have hp_le_q : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
        exact mem_Icc.mpr ⟨hp_pos, hp_le_q.trans hqQs⟩
      have hnat : (q.primeFactors.erase 2).card ≤ Q_star := by
        calc
          (q.primeFactors.erase 2).card ≤ (Icc 1 Q_star).card := card_le_card hsub
          _ = Q_star := by rw [Nat.card_Icc]; omega
      exact_mod_cast hnat
    have hAq_nn : 0 ≤ A_q := by dsimp [A_q]; positivity
    have hBq_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
    have hAq_le : A_q ≤ (Q_star : ℝ) * ℒ + (Q_star : ℝ) * E_unif := by
      dsimp [A_q]
      exact add_le_add
        (mul_le_mul hcard_le hlogXm1 hlogXm1_nn hQsR_pos.le)
        (mul_le_mul_of_nonneg_right htot_le hE_nn)
    have hBqH_le : B_q * (H : ℝ) ≤ 16 * ((Q_star : ℝ) ^ 2) * E_unif := by
      have hrew : B_q * (H : ℝ) =
          4 * Real.pi * (q.totient : ℝ) * (Q_star : ℝ) * E_unif *
            (((X - 1 : ℕ) : ℝ) / (X : ℝ)) := by
        dsimp [B_q, M, H]
        push_cast
        field_simp [hQ₀R_pos.ne', hXR_pos.ne']
      rw [hrew]
      have hdiv1 : ((X - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 := (div_le_one hXR_pos).mpr hXm1_le_X
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hm1 : 4 * Real.pi * (q.totient : ℝ) ≤ 16 * (Q_star : ℝ) := by
        have h4pi : 4 * Real.pi ≤ 16 := by linarith
        exact mul_le_mul h4pi htot_le (Nat.cast_nonneg _) (by norm_num)
      have hm2 : (4 * Real.pi * (q.totient : ℝ)) * ((Q_star : ℝ) * E_unif) ≤
          (16 * (Q_star : ℝ)) * ((Q_star : ℝ) * E_unif) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
      have hm3 : (4 * Real.pi * (q.totient : ℝ) * (Q_star : ℝ) * E_unif) *
          (((X - 1 : ℕ) : ℝ) / (X : ℝ)) ≤
          (16 * ((Q_star : ℝ) ^ 2) * E_unif) * 1 := by
        have hl : 4 * Real.pi * (q.totient : ℝ) * (Q_star : ℝ) * E_unif ≤
            16 * ((Q_star : ℝ) ^ 2) * E_unif := by linarith
        exact mul_le_mul hl hdiv1 (by positivity) (by positivity)
      linarith
    have hAB_sq : (A_q + B_q * (H : ℝ)) ^ 2 ≤
        2 * ((Q_star : ℝ) ^ 2) * ℒ ^ 2 + 578 * ((Q_star : ℝ) ^ 4) * E_unif ^ 2 := by
      have hQs_le_sq : (Q_star : ℝ) ≤ (Q_star : ℝ) ^ 2 := by nlinarith
      have hQE : (Q_star : ℝ) * E_unif ≤ ((Q_star : ℝ) ^ 2) * E_unif :=
        mul_le_mul_of_nonneg_right hQs_le_sq hE_nn
      have hsum_le : A_q + B_q * (H : ℝ) ≤
          (Q_star : ℝ) * ℒ + 17 * ((Q_star : ℝ) ^ 2) * E_unif := by linarith
      have hsq1 : (A_q + B_q * (H : ℝ)) ^ 2 ≤
          ((Q_star : ℝ) * ℒ + 17 * ((Q_star : ℝ) ^ 2) * E_unif) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_le 2
      have hcs : 0 ≤ ((Q_star : ℝ) * ℒ - 17 * ((Q_star : ℝ) ^ 2) * E_unif) ^ 2 := sq_nonneg _
      linarith [show ((Q_star : ℝ) * ℒ + 17 * ((Q_star : ℝ) ^ 2) * E_unif) ^ 2 +
          ((Q_star : ℝ) * ℒ - 17 * ((Q_star : ℝ) ^ 2) * E_unif) ^ 2 =
          2 * ((Q_star : ℝ) ^ 2) * ℒ ^ 2 + 578 * ((Q_star : ℝ) ^ 4) * E_unif ^ 2 by ring]
    have hpref : (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) / (M : ℝ) ≤
        5 * ((Q_star : ℝ) ^ 2) / (X : ℝ) := by
      have h1 : ((2 * H + 1 : ℕ) : ℝ) ≤ 10 * (Q_star : ℝ) * (Q₀ : ℝ) := by
        dsimp [H]; push_cast
        have : (1 : ℝ) ≤ (Q_star : ℝ) * (Q₀ : ℝ) := one_le_mul_of_one_le_of_one_le hQsR_ge1 hQ₀R_ge1
        linarith
      have h2 : (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ≤
          10 * ((Q_star : ℝ) ^ 2) * (Q₀ : ℝ) := by
        have hm := mul_le_mul htot_le h1 (by positivity) hQsR_pos.le
        linarith [show (Q_star : ℝ) * (10 * (Q_star : ℝ) * (Q₀ : ℝ)) =
          10 * ((Q_star : ℝ) ^ 2) * (Q₀ : ℝ) by ring]
      have hdiv := div_le_div_of_nonneg_right h2 hMR_pos.le
      have heq : 10 * ((Q_star : ℝ) ^ 2) * (Q₀ : ℝ) / (M : ℝ) =
          5 * ((Q_star : ℝ) ^ 2) / (X : ℝ) := by
        dsimp [M]; push_cast; field_simp [hQ₀R_pos.ne', hXR_pos.ne']; ring
      exact hdiv.trans_eq heq
    have hterm1 :
        ((q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) / (M : ℝ)) * (A_q + B_q * (H : ℝ)) ^ 2 ≤
          10 * ((Q_star : ℝ) ^ 4) * ℒ ^ 2 + 3000 * ((Q_star : ℝ) ^ 6) * E_unif := by
      have hm := mul_le_mul hpref hAB_sq (sq_nonneg _) (by positivity)
      have hexp :
          (5 * ((Q_star : ℝ) ^ 2) / (X : ℝ)) *
              (2 * ((Q_star : ℝ) ^ 2) * ℒ ^ 2 + 578 * ((Q_star : ℝ) ^ 4) * E_unif ^ 2) =
            10 * ((Q_star : ℝ) ^ 4) * (ℒ ^ 2 / (X : ℝ)) +
              2890 * ((Q_star : ℝ) ^ 6) * ((E_unif / (X : ℝ)) * E_unif) := by
        ring
      have hL_div : ℒ ^ 2 / (X : ℝ) ≤ ℒ ^ 2 := div_le_self (sq_nonneg ℒ) hXR_ge1
      have hE_div : (E_unif / (X : ℝ)) * E_unif ≤ 1 * E_unif :=
        mul_le_mul_of_nonneg_right ((div_le_one hXR_pos).mpr hE_le_X) hE_nn
      have h1 : 10 * ((Q_star : ℝ) ^ 4) * (ℒ ^ 2 / (X : ℝ)) ≤
          10 * ((Q_star : ℝ) ^ 4) * ℒ ^ 2 :=
        mul_le_mul_of_nonneg_left hL_div (by positivity)
      have h2 : 2890 * ((Q_star : ℝ) ^ 6) * ((E_unif / (X : ℝ)) * E_unif) ≤
          3000 * ((Q_star : ℝ) ^ 6) * E_unif := by
        have ha := mul_le_mul_of_nonneg_left hE_div (by positivity : (0 : ℝ) ≤ 2890 * ((Q_star : ℝ) ^ 6))
        have hb : 2890 * ((Q_star : ℝ) ^ 6) * E_unif ≤ 3000 * ((Q_star : ℝ) ^ 6) * E_unif :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hE_nn
        linarith
      linarith
    have hterm2 :
        2 * A_q * (((X - 1 : ℕ) : ℝ) / (M : ℝ) + 1 + Real.log (H : ℝ)) ≤
          2 * (Q_star : ℝ) * L_H * ℒ ^ 2 + 2 * (Q_star : ℝ) * L_H * E_unif := by
      have hXm1_M : ((X - 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
        refine (div_le_one hMR_pos).mpr ?_
        have hnat : X - 1 ≤ M := by
          dsimp [M]
          have : 1 * X ≤ (2 * Q₀) * X := Nat.mul_le_mul_right X (by omega)
          omega
        exact_mod_cast hnat
      have hbrack : ((X - 1 : ℕ) : ℝ) / (M : ℝ) + 1 + Real.log (H : ℝ) ≤ L_H := by
        dsimp [L_H]; linarith
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hAq_le (by norm_num : (0 : ℝ) ≤ 2))
        hbrack (by positivity) (by positivity)
      have hℒ_sq : ℒ ≤ ℒ ^ 2 := by nlinarith
      have hL2 : (2 * (Q_star : ℝ) * L_H) * ℒ ≤ (2 * (Q_star : ℝ) * L_H) * ℒ ^ 2 :=
        mul_le_mul_of_nonneg_left hℒ_sq (by positivity)
      linarith [show 2 * ((Q_star : ℝ) * ℒ + (Q_star : ℝ) * E_unif) * L_H =
        (2 * (Q_star : ℝ) * L_H) * ℒ + 2 * (Q_star : ℝ) * L_H * E_unif by ring]
    have hterm3 : 2 * B_q * (H : ℝ) ≤ 32 * ((Q_star : ℝ) ^ 2) * E_unif := by
      linarith
    linarith
  calc
    ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H (fun _ => E_unif) q
        ≤ ∑ _q ∈ Icc 1 Q_star,
            ((10 * ((Q_star : ℝ) ^ 4) + 2 * (Q_star : ℝ) * L_H) * ℒ ^ 2 +
              (3000 * ((Q_star : ℝ) ^ 6) +
                2 * (Q_star : ℝ) * L_H + 32 * ((Q_star : ℝ) ^ 2)) * E_unif) :=
          sum_le_sum hpt
    _ = (10 * ((Q_star : ℝ) ^ 5) + 2 * ((Q_star : ℝ) ^ 2) * L_H) * ℒ ^ 2 +
          (3000 * ((Q_star : ℝ) ^ 7) +
            2 * ((Q_star : ℝ) ^ 2) * L_H + 32 * ((Q_star : ℝ) ^ 3)) * E_unif := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring

/-- **Unconditional Complete-Farey Major-Arc Positive-Margin Theorem at Arbitrary Cutoff `Q_* ≥ 2`**:
for every fixed Farey modulus cutoff `2 ≤ Q_*`, on the explicit factorial phantom grid
`Q₀ = Q_*!`, `M = 2 * Q₀ * X`, `H = 4 * Q_* * Q₀` (where `H ≥ 1` and
`M / (2 * H) = X / (4 * Q_*) ≤ X / 8` across the entire dyadic interval `N ∈ Ioc (X / 2) X`),
there exists `X₀ : ℕ` (`2048 ≤ X₀` and `5 * Q_* ^ 3 ≤ X₀`) such that for all `X ≥ X₀` and every
even `N ∈ Ioc (X / 2) X`,
`(X : ℝ) / 8 + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
  arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_* H) N`
with **zero** unproved AP or zero-free-region hypotheses. -/
theorem arcMainTerm_fareyMajorArcs_eventually_margin (Q_star : ℕ) (hQs : 2 ≤ Q_star) :
    ∃ X₀ : ℕ, 2048 ≤ X₀ ∧ 5 * Q_star ^ 3 ≤ X₀ ∧
      ∀ X ≥ X₀,
        let Q₀ : ℕ := Nat.factorial Q_star
        let M : ℕ := 2 * Q₀ * X
        let H : ℕ := 4 * Q_star * Q₀
        ∀ N ∈ Ioc (X / 2) X, Even N →
          (X : ℝ) / 8 + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
            arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N := by
  set Q₀ : ℕ := Nat.factorial Q_star
  set H : ℕ := 4 * Q_star * Q₀
  set L_H : ℝ := 2 + Real.log (H : ℝ)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hQ₀R_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  have hQsR_ge2 : (2 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hQs
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := by linarith
  have hH_pos : 1 ≤ H := by dsimp [H]; exact Nat.mul_pos (by omega) hQ₀_pos
  have hLH_nn : 0 ≤ L_H := by
    dsimp [L_H]
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
    linarith [Real.log_nonneg this]
  set C_log : ℝ := 10 * ((Q_star : ℝ) ^ 5) + 2 * ((Q_star : ℝ) ^ 2) * L_H
  set C_lin : ℝ := 3000 * ((Q_star : ℝ) ^ 7) + 2 * ((Q_star : ℝ) ^ 2) * L_H +
    32 * ((Q_star : ℝ) ^ 3)
  have hClog_pos : 0 < C_log := by dsimp [C_log]; positivity
  have hClin_ge1 : 1 ≤ C_lin := by
    dsimp [C_lin]
    have : (1 : ℝ) ≤ (Q_star : ℝ) ^ 7 := one_le_pow₀ (by linarith)
    have : (0 : ℝ) ≤ 2 * ((Q_star : ℝ) ^ 2) * L_H + 32 * ((Q_star : ℝ) ^ 3) := by positivity
    linarith
  set η : ℝ := 1 / (32 * C_lin)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le1 : η ≤ 1 := by
    dsimp [η]
    rw [div_le_one (by linarith)]
    linarith
  have hClin_η : C_lin * η = 1 / 32 := by
    dsimp [η]
    have hne : C_lin ≠ 0 := by linarith
    field_simp [hne]
  obtain ⟨X_AP, hAP⟩ := eventually_unconditional_fareyAP_uniform_error Q_star hη_pos
  set U_thresh : ℝ := 16 * (8200 + 1025 * C_log)
  have hU_pos : 0 < U_thresh := by dsimp [U_thresh]; positivity
  refine ⟨max X_AP (max (2048 + 5 * Q_star ^ 3) (Nat.ceil (U_thresh ^ 4) + 1)),
    ?_, ?_, ?_⟩
  · exact le_trans (by omega : 2048 ≤ 2048 + 5 * Q_star ^ 3)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by omega : 5 * Q_star ^ 3 ≤ 2048 + 5 * Q_star ^ 3)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · intro X hX
    dsimp only
    have hX_AP : X_AP ≤ X := le_trans (le_max_left _ _) hX
    have hX_2048_cube : 2048 + 5 * Q_star ^ 3 ≤ X :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
    have hX_U4 : Nat.ceil (U_thresh ^ 4) + 1 ≤ X :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
    have hX2048 : 2048 ≤ X := by omega
    have hQs_cube : 5 * Q_star ^ 3 ≤ X := by omega
    have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    set M : ℕ := 2 * Q₀ * X
    set ℒ : ℝ := 1 + Real.log (X : ℝ)
    have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hQ₀_pos) (by omega)
    have h2X_le_M : 2 * X ≤ M := by
      dsimp [M]
      exact Nat.mul_le_mul_right X (by omega : 2 ≤ 2 * Q₀)
    have hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M := by
      intro q hq
      rcases mem_Icc.mp hq with ⟨hq1, hqQs⟩
      exact dvd_trans (Nat.dvd_factorial hq1 hqQs) ⟨2 * X, by dsimp [M]; ring⟩
    have hsep : Q_star ^ 2 * (2 * H + 1) ≤ M := by
      dsimp [H, M]
      have h1 : Q_star ^ 2 ≤ Q_star ^ 3 * Q₀ := by
        have ha : Q_star ^ 2 * 1 ≤ Q_star ^ 2 * Q_star :=
          Nat.mul_le_mul_left (Q_star ^ 2) (by omega)
        have hb : Q_star ^ 3 * 1 ≤ Q_star ^ 3 * Q₀ :=
          Nat.mul_le_mul_left (Q_star ^ 3) hQ₀_pos
        have hc : Q_star ^ 2 * Q_star = Q_star ^ 3 := by ring
        omega
      have h2 : Q_star ^ 2 * (2 * (4 * Q_star * Q₀) + 1) =
          8 * (Q_star ^ 3 * Q₀) + Q_star ^ 2 := by ring
      have h3 : 9 * (Q_star ^ 3 * Q₀) ≤ 2 * Q₀ * (5 * Q_star ^ 3) := by
        have : 9 * (Q_star ^ 3 * Q₀) ≤ 10 * (Q_star ^ 3 * Q₀) :=
          Nat.mul_le_mul_right _ (by decide)
        linarith [show 2 * Q₀ * (5 * Q_star ^ 3) = 10 * (Q_star ^ 3 * Q₀) by ring]
      have h4 : 2 * Q₀ * (5 * Q_star ^ 3) ≤ 2 * Q₀ * X :=
        Nat.mul_le_mul_left (2 * Q₀) hQs_cube
      omega
    -- Sublinear polylog + prime-power bound `(8 * √X + C_log) * ℒ^2 ≤ X / 16`.
    have hsublin : (8 * Real.sqrt (X : ℝ) + C_log) * ℒ ^ 2 ≤ (X : ℝ) / 16 := by
      set u : ℝ := eighthRootReal (X : ℝ)
      have hu1 : 1 ≤ u := one_le_eighthRootReal (by exact_mod_cast (by omega : 1 ≤ X))
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
      have hu8 : u ^ 8 = (X : ℝ) := eighthRootReal_pow_eight (Nat.cast_nonneg X)
      have hsqrtX : Real.sqrt (X : ℝ) = u ^ 4 := by
        have : (u ^ 4) ^ 2 = (X : ℝ) := by rw [← pow_mul, hu8]
        rw [← this, Real.sqrt_sq (pow_nonneg hu_pos.le 4)]
      have hfourthX : Real.sqrt (Real.sqrt (X : ℝ)) = u ^ 2 := by
        rw [hsqrtX]
        have : (u ^ 2) ^ 2 = u ^ 4 := by ring
        rw [← this, Real.sqrt_sq (pow_nonneg hu_pos.le 2)]
      have hlog_u2 : ℒ ^ 2 ≤ 1025 * u ^ 2 := by
        have h := one_add_log_sq_le_fourth_root (by omega : 1 ≤ X)
        rwa [hfourthX] at h
      have hu4_ge1 : 1 ≤ u ^ 4 := one_le_pow₀ hu1
      have hpref_u4 : 8 * Real.sqrt (X : ℝ) + C_log ≤ (8 + C_log) * u ^ 4 := by
        rw [hsqrtX]
        nlinarith [mul_le_mul_of_nonneg_left hu4_ge1 hClog_pos.le]
      have hprod_u6 :
          (8 * Real.sqrt (X : ℝ) + C_log) * ℒ ^ 2 ≤ (8200 + 1025 * C_log) * u ^ 6 := by
        have hm := mul_le_mul hpref_u4 hlog_u2 (sq_nonneg ℒ) (by positivity)
        exact hm.trans_eq (by ring)
      have hU_le_u2 : U_thresh ≤ u ^ 2 := by
        have hU4_le : U_thresh ^ 4 ≤ (u ^ 2) ^ 4 := by
          have hpow8 : (u ^ 2) ^ 4 = (X : ℝ) := by rw [← pow_mul, hu8]
          rw [hpow8]
          have h1 : U_thresh ^ 4 ≤ (Nat.ceil (U_thresh ^ 4) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (U_thresh ^ 4) : ℝ) ≤ (X : ℝ) :=
            Nat.cast_le.mpr (le_trans (Nat.le_succ _) hX_U4)
          exact h1.trans h2
        by_contra hlt
        push Not at hlt
        have hp : (u ^ 2) ^ 4 < U_thresh ^ 4 :=
          pow_lt_pow_left₀ hlt (sq_nonneg u) (by decide : 4 ≠ 0)
        linarith
      have hu8_div : (8200 + 1025 * C_log) * u ^ 6 ≤ (X : ℝ) / 16 := by
        rw [← hu8]
        have hm := mul_le_mul_of_nonneg_right hU_le_u2
          (by positivity : (0 : ℝ) ≤ u ^ 6 / 16)
        dsimp [U_thresh] at hm
        linarith [show 16 * (8200 + 1025 * C_log) * (u ^ 6 / 16) =
          (8200 + 1025 * C_log) * u ^ 6 by ring,
          show u ^ 2 * (u ^ 6 / 16) = u ^ 8 / 16 by ring]
      exact hprod_u6.trans hu8_div
    intro N hNI hEven
    rcases mem_Ioc.mp hNI with ⟨hgt_half, hleX⟩
    rcases hEven with ⟨m, hm_add⟩
    have hN2m : N = 2 * m := by omega
    have hmI : 2 * m ∈ Icc 1 X := mem_Icc.mpr ⟨by omega, by omega⟩
    have h2H1_le_M : 2 * H + 1 ≤ M := by
      have : 1 * (2 * H + 1) ≤ Q_star ^ 2 * (2 * H + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
      omega
    have harch := archimedeanKernelIntegral_ge (by omega : 1 ≤ X) h2X_le_M hH_pos h2H1_le_M hmI
    have hMH_eq : (M : ℝ) / (2 * (H : ℝ)) = (X : ℝ) / (4 * (Q_star : ℝ)) := by
      dsimp [M, H]; push_cast
      field_simp [hQsR_pos.ne', hQ₀R_pos.ne']
    have hMH_le : (M : ℝ) / (2 * (H : ℝ)) ≤ (X : ℝ) / 8 := by
      rw [hMH_eq]
      exact div_le_div_of_nonneg_left hXR_pos.le (by norm_num) (by linarith)
    have h2m1_ge : (X : ℝ) / 2 - 1 ≤ ((2 * m - 1 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 * (2 * m - 1) + 2 := by omega
      have hc : (X : ℝ) ≤ ((2 * (2 * m - 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc; linarith
    have harch_ge : (X : ℝ) / 4 ≤ archimedeanKernelIntegral M X H (2 * m) := by
      have hX2048R : (2048 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2048
      linarith
    have hss := one_le_cutoffSingularSeries_two_mul hQs m
    have hmodel_ge : (X : ℝ) / 4 ≤
        cutoffSingularSeries Q_star (2 * m) * archimedeanKernelIntegral M X H (2 * m) := by
      have hm := mul_le_mul hss harch_ge (by positivity) (by linarith)
      linarith
    set E_unif : ℝ := η * (X : ℝ)
    have hE_nn : 0 ≤ E_unif := mul_nonneg hη_pos.le hXR_pos.le
    have hE_le_X : E_unif ≤ (X : ℝ) := by
      dsimp [E_unif]
      have := mul_le_mul_of_nonneg_right hη_le1 hXR_pos.le
      linarith
    have hSW : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
        ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_unif :=
      hAP X hX_AP
    have herr_abs :=
      abs_arcMainTerm_fareyMajorArcs_sub_cutoffSingularSeries_mul_archimedean_le_harmonic
        (N := 2 * m) (E := fun _ => E_unif) (by omega : 1 ≤ Q_star) hdvdM hH_pos hsep
        (fun _ _ => hE_nn) hSW
    have herr_sum := sum_Icc_majorArcModulusHarmonicError_fixed_cutoff_le
      (by omega : 2 ≤ X) hQs hE_nn hE_le_X
    have herr_lo := (abs_le.mp herr_abs).1
    have hClin_E : C_lin * E_unif = (X : ℝ) / 32 := by
      dsimp [E_unif]
      calc
        C_lin * (η * (X : ℝ)) = (C_lin * η) * (X : ℝ) := by ring
        _ = (X : ℝ) / 32 := by rw [hClin_η]; ring
    have herr_bound :
        ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H (fun _ => E_unif) q ≤
          C_log * ℒ ^ 2 + (X : ℝ) / 32 := by
      change ∑ q ∈ Icc 1 Q_star, majorArcModulusHarmonicError M X H (fun _ => E_unif) q ≤
        C_log * ℒ ^ 2 + C_lin * E_unif at herr_sum
      linarith
    -- Bound `2 * oddProperPrimePowSum N * log(N - 9) ≤ 8 * √X * ℒ^2`.
    have hpp_le : 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
      have h1 := oddProperPrimePowSum_le_natLog_three_mul_psi_sqrt N
      have hℒ_ge1 : 1 ≤ ℒ := by
        dsimp [ℒ]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))]
      have hlog3 : (Nat.log 3 (N - 1) : ℝ) ≤ 2 * ℒ := by
        by_cases hN1 : N - 1 = 0
        · rw [hN1]; simp; linarith
        · have hp3 : ((3 ^ Nat.log 3 (N - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast (Nat.pow_log_le_self 3 hN1).trans (by omega : N - 1 ≤ X)
          have hl := Real.log_le_log (by positivity) hp3
          rw [Nat.cast_pow, Real.log_pow] at hl
          have hlog3_1 : (1 : ℝ) ≤ Real.log 3 := by
            have he : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
            have h' := Real.log_le_log (Real.exp_pos 1) he
            rwa [Real.log_exp] at h'
          have hm := le_mul_of_one_le_right (Nat.cast_nonneg (Nat.log 3 (N - 1))) hlog3_1
          norm_num at hl
          dsimp [ℒ] at hℒ_ge1 ⊢
          linarith
      have hpsi_sqrt : Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (15 / 8 : ℝ) * Real.sqrt (X : ℝ) := by
        have hs_le : (Nat.sqrt (N - 1) : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have hn : Nat.sqrt (N - 1) * Nat.sqrt (N - 1) ≤ X :=
            (Nat.sqrt_le (N - 1)).trans (by omega)
          have hc : (Nat.sqrt (N - 1) : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hXR_pos.le]
            have h' : ((Nat.sqrt (N - 1) * Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
              exact_mod_cast hn
            simpa [sq, Nat.cast_mul] using h'
          by_contra hlt
          push Not at hlt
          nlinarith [Real.sqrt_nonneg (X : ℝ)]
        exact (chebyshev_psi_nat_le_fifteen_eighths _).trans
          (mul_le_mul_of_nonneg_left hs_le (by positivity))
      have hlogN9 : Real.log ((N - 9 : ℕ) : ℝ) ≤ ℒ := by
        by_cases hN9 : N - 9 = 0
        · rw [hN9]; simp; linarith
        · have hl := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN9))
            (by exact_mod_cast (by omega : N - 9 ≤ X) : ((N - 9 : ℕ) : ℝ) ≤ (X : ℝ))
          dsimp [ℒ]; linarith
      have hpp_nn : 0 ≤ oddProperPrimePowSum N :=
        sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hpsi_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hpp_prod : oddProperPrimePowSum N ≤ (15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ := by
        have hm := mul_le_mul hlog3 hpsi_sqrt hpsi_nn (by positivity)
        exact h1.trans (hm.trans_eq (by ring))
      have h2 : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
          ((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ := by
        by_cases hlog_nn : 0 ≤ Real.log ((N - 9 : ℕ) : ℝ)
        · exact mul_le_mul hpp_prod hlogN9 hlog_nn (by positivity)
        · have hneg : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hpp_nn (le_of_not_ge hlog_nn)
          exact hneg.trans (by positivity)
      have h3 : 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) ≤
          8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
        have : 0 ≤ Real.sqrt (X : ℝ) * ℒ ^ 2 := by positivity
        linarith [show 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) =
          (15 / 2 : ℝ) * (Real.sqrt (X : ℝ) * ℒ ^ 2) by ring]
      linarith
    rw [hN2m] at hpp_le ⊢
    linarith [hmodel_ge, herr_lo, herr_bound, hpp_le, hsublin,
      show (8 * Real.sqrt (X : ℝ) + C_log) * ℒ ^ 2 =
        8 * Real.sqrt (X : ℝ) * ℒ ^ 2 + C_log * ℒ ^ 2 by ring]

/-- **Unconditional Arbitrary-Cutoff Dyadic Goldbach Exceptional-Set Bound**:
for **every** fixed Farey cutoff `2 ≤ Q_*`, there exists `X₀ : ℕ` (`2048 ≤ X₀`) such that for all
`X ≥ X₀`,
`(dyadicGoldbachFailures X).card / X ≤
  6200000 * (1 + log X)^9 * (1 / Q_* + 1 / (eighthRootReal X)^2)`
with **zero** unproved AP or zero-free-region hypotheses. -/
theorem eventually_card_dyadicGoldbachFailures_le_unconditional_farey
    (Q_star : ℕ) (hQs : 2 ≤ Q_star) :
    ∃ X₀ : ℕ, 2048 ≤ X₀ ∧
      ∀ X ≥ X₀,
        ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) ≤
          6200000 * (1 + Real.log (X : ℝ)) ^ 9 *
            (1 / (Q_star : ℝ) + 1 / (eighthRootReal (X : ℝ)) ^ 2) := by
  obtain ⟨X₀, hX₀_2048, hX₀_cube, hmaj₀⟩ := arcMainTerm_fareyMajorArcs_eventually_margin Q_star hQs
  refine ⟨X₀, hX₀_2048, ?_⟩
  intro X hX
  have hX2048 : 2048 ≤ X := le_trans hX₀_2048 hX
  have hQs_cube : 5 * Q_star ^ 3 ≤ X := le_trans hX₀_cube hX
  set Q₀ : ℕ := Nat.factorial Q_star
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := by exact_mod_cast (by omega : 0 < Q_star)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hQ₀_pos) (by omega)
  have h2X_le_M : 2 * X ≤ M := by
    dsimp [M]; exact Nat.mul_le_mul_right X (by omega : 2 ≤ 2 * Q₀)
  have hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hqQs⟩
    exact dvd_trans (Nat.dvd_factorial hq1 hqQs) ⟨2 * X, by dsimp [M]; ring⟩
  have hQs_sq : Q_star ^ 2 ≤ X := by
    have : Q_star ^ 2 ≤ 5 * Q_star ^ 3 := by
      have h1 : Q_star ^ 2 * 1 ≤ Q_star ^ 2 * Q_star :=
        Nat.mul_le_mul_left (Q_star ^ 2) (by omega)
      have h2 : Q_star ^ 2 * Q_star = Q_star ^ 3 := by ring
      omega
    exact this.trans hQs_cube
  have hcover : M ≤ (H + 1) * (X / Q_star) := by
    set Q : ℕ := X / Q_star
    have hQs_le_X : Q_star ≤ X :=
      (Nat.le_mul_of_pos_right Q_star (by omega : 0 < Q_star)).trans (by simpa [sq] using hQs_sq)
    have hQ1 : 1 ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hQs_le_X)
    have hX_lt : X < Q_star * (Q + 1) := by
      have hdiv := Nat.div_add_mod X Q_star
      have hmod := Nat.mod_lt X (by omega : 0 < Q_star)
      change Q_star * Q + X % Q_star = X at hdiv
      nlinarith
    have hX_le : X ≤ 2 * Q_star * Q := by
      have h2Q : Q + 1 ≤ 2 * Q := by omega
      have hm : Q_star * (Q + 1) ≤ Q_star * (2 * Q) := Nat.mul_le_mul_left Q_star h2Q
      have hr : Q_star * (2 * Q) = 2 * Q_star * Q := by ring
      omega
    calc
      M = 2 * Q₀ * X := rfl
      _ ≤ 2 * Q₀ * (2 * Q_star * Q) := Nat.mul_le_mul_left (2 * Q₀) hX_le
      _ = H * Q := by dsimp [H]; ring
      _ ≤ (H + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ H)
  have hmaj : ∀ N ∈ Ioc (X / 2) X, 6 ≤ N → Even N →
      (X : ℝ) / 8 + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N := by
    intro N hNI _ hEven
    exact hmaj₀ X hX N hNI hEven
  set B : ℝ := 155 * (X : ℝ) * ℒ ^ 4 *
    (1 / Real.sqrt (Q_star : ℝ) + 1 / eighthRootReal (X : ℝ))
  have hfail := card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4
    (by omega : 1 ≤ X) h2X_le_M (fareyMajorArcs_subset_range hM_pos)
    (by positivity : (0 : ℝ) ≤ (X : ℝ) / 8) hmaj
  have hsup_sq : ∀ r ∈ range M \ fareyMajorArcs M Q_star H,
      ‖expSum M X oddVonMangoldt r‖ ^ 2 ≤ B ^ 2 := by
    intro r hr
    have hle := norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs hM_pos (by omega : 2 ≤ X)
      (by omega : 1 ≤ Q_star) hQs_sq hcover hdvdM hr
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hl4 := minorArc_l4_le_sup_mul_sum_sq hM_pos (by omega : X ≤ M)
    oddVonMangoldt (fareyMajorArcs M Q_star H) (sq_nonneg B) hsup_sq
  have hl2 := sum_Icc_oddVonMangoldt_sq_le X
  have hlog_le_ℒ : Real.log (X : ℝ) ≤ ℒ := by dsimp [ℒ]; linarith
  have hℒ_ge1 : 1 ≤ ℒ := by
    dsimp [ℒ]
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))]
  have hcomb1 : ((dyadicGoldbachFailures X).card : ℝ) * ((X : ℝ) / 8) ^ 2 ≤
      (15 / 8 : ℝ) * B ^ 2 * (X : ℝ) * ℒ := by
    have hm1 : (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤ (15 / 8 : ℝ) * (X : ℝ) * ℒ :=
      mul_le_mul_of_nonneg_left hlog_le_ℒ (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (hl2.trans hm1) (sq_nonneg B)
    linarith
  set y : ℝ := eighthRootReal (X : ℝ)
  have hy_pos : 0 < y :=
    lt_of_lt_of_le zero_lt_one (one_le_eighthRootReal (by exact_mod_cast (by omega : 1 ≤ X)))
  have hB_sq_le :
      B ^ 2 ≤ 48050 * (X : ℝ) ^ 2 * ℒ ^ 8 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    have hcs2 : (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 ≤
        2 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
      have hdiff_sq : 0 ≤ (1 / Real.sqrt (Q_star : ℝ) - 1 / y) ^ 2 := sq_nonneg _
      have hsq1 : (1 / Real.sqrt (Q_star : ℝ)) ^ 2 = 1 / (Q_star : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hQsR_pos.le]
      have hsq2 : (1 / y) ^ 2 = 1 / y ^ 2 := by rw [div_pow, one_pow]
      linarith [show (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 +
          (1 / Real.sqrt (Q_star : ℝ) - 1 / y) ^ 2 =
        2 * ((1 / Real.sqrt (Q_star : ℝ)) ^ 2 + (1 / y) ^ 2) by ring]
    have hB_expand : B ^ 2 = (155 ^ 2 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 8 *
        (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 := by
      dsimp [B]; ring
    rw [hB_expand]
    have hm := mul_le_mul_of_nonneg_left hcs2
      (by positivity : (0 : ℝ) ≤ (155 ^ 2 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 8)
    exact hm.trans_eq (by ring)
  rw [div_le_iff₀ hXR_pos]
  have hmul_B := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB_sq_le (by positivity : (0 : ℝ) ≤ 15 / 8))
    (by positivity : (0 : ℝ) ≤ (X : ℝ) * ℒ)
  have hrhs_scale :
      ((15 / 8 : ℝ) * (48050 * (X : ℝ) ^ 2 * ℒ ^ 8 * (1 / (Q_star : ℝ) + 1 / y ^ 2))) *
          ((X : ℝ) * ℒ) ≤
        (6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) * (X : ℝ)) * ((X : ℝ) / 8) ^ 2 := by
    have hcoef : (15 / 8 : ℝ) * 48050 ≤ 6200000 / 64 := by norm_num
    have hcommon_nn : 0 ≤ (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by positivity
    have hm := mul_le_mul_of_nonneg_right hcoef hcommon_nn
    linarith [show ((15 / 8 : ℝ) * (48050 * (X : ℝ) ^ 2 * ℒ ^ 8 *
        (1 / (Q_star : ℝ) + 1 / y ^ 2))) * ((X : ℝ) * ℒ) =
        ((15 / 8 : ℝ) * 48050) * ((X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2)) by ring,
      show (6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) * (X : ℝ)) * ((X : ℝ) / 8) ^ 2 =
        (6200000 / 64) * ((X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2)) by ring]
  have hfinal_mul :
      ((dyadicGoldbachFailures X).card : ℝ) * ((X : ℝ) / 8) ^ 2 ≤
        (6200000 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) * (X : ℝ)) * ((X : ℝ) / 8) ^ 2 := by
    have hcomb1' : ((dyadicGoldbachFailures X).card : ℝ) * ((X : ℝ) / 8) ^ 2 ≤
        ((15 / 8 : ℝ) * B ^ 2) * ((X : ℝ) * ℒ) := by linarith
    exact hcomb1'.trans (hmul_B.trans hrhs_scale)
  exact le_of_mul_le_mul_right hfinal_mul (by positivity : (0 : ℝ) < ((X : ℝ) / 8) ^ 2)

/-- Fixed-`Q₀` bound on `∑_{q ∣ Q₀, Squarefree q} majorArcFourthMomentModulusError (2 * K) X H (fun _ => E_unif) q`
for `K = Q₀ * X`, `H = C_H * Q₀` (`Q₀ ≥ 1`, `C_H ≥ 1`, `X ≥ 2`, `0 ≤ E_unif`), keeping `log H`
independent of `X`. -/
private lemma sum_majorArcFourthMomentModulusError_fixed_modulus_le
    {Q₀ C_H X : ℕ} (hQ : 1 ≤ Q₀) (hCH : 1 ≤ C_H) (hX2 : 2 ≤ X)
    {E_unif : ℝ} (hE_nn : 0 ≤ E_unif) :
    let K : ℕ := Q₀ * X
    let H : ℕ := C_H * Q₀
    let L_H : ℝ := 2 + Real.log (H : ℝ)
    ∑ q ∈ Q₀.divisors.filter Squarefree,
        majorArcFourthMomentModulusError (2 * K) X H (fun _ => E_unif) q ≤
      4 * ((Q₀ : ℝ) ^ 2) * L_H * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 +
        4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 * E_unif := by
  intro K H L_H
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hQR_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXR_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h2K_pos : 0 < 2 * K := Nat.mul_pos (by decide) (Nat.mul_pos hQ (by omega))
  have h2KR_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by exact_mod_cast h2K_pos
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by
    have : 1 ≤ H := Nat.mul_pos hCH hQ
    exact_mod_cast this
  have hLH_nn : 0 ≤ L_H := by
    dsimp [L_H]; linarith [Real.log_nonneg hH_ge1]
  have hℒ_ge1 : 1 ≤ ℒ := by
    dsimp [ℒ]; linarith [Real.log_nonneg hXR_ge1]
  have hXm1_le_X : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
  have hXm1_nn : 0 ≤ ((X - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpt : ∀ q ∈ Q₀.divisors.filter Squarefree,
      majorArcFourthMomentModulusError (2 * K) X H (fun _ => E_unif) q ≤
        4 * (Q₀ : ℝ) * L_H * (X : ℝ) ^ 2 * ℒ ^ 2 +
          4 * (Q₀ : ℝ) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 * E_unif := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hq_div, _⟩
    have hq_dvd : q ∣ Q₀ := (Nat.mem_divisors.mp hq_div).1
    have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hq_dvd hQ
    have hq_le : q ≤ Q₀ := Nat.le_of_dvd hQ hq_dvd
    unfold majorArcFourthMomentModulusError
    dsimp only
    set A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
      (q.totient : ℝ) * E_unif
    set B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E_unif * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)
    have htot_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
    have htot_le : (q.totient : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (Nat.totient_le q).trans hq_le
    have hcard_le : ((q.primeFactors.erase 2).card : ℝ) ≤ (Q₀ : ℝ) := by
      have hsub : q.primeFactors.erase 2 ⊆ Icc 1 Q₀ := by
        intro p hp
        have hp_mem := (mem_erase.mp hp).2
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem).pos,
          (Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_primeFactors hp_mem)).trans hq_le⟩
      have hnat : (q.primeFactors.erase 2).card ≤ Q₀ := by
        calc
          (q.primeFactors.erase 2).card ≤ (Icc 1 Q₀).card := card_le_card hsub
          _ = Q₀ := by rw [Nat.card_Icc]; omega
      exact_mod_cast hnat
    have hlogXm1 : Real.log ((X - 1 : ℕ) : ℝ) ≤ ℒ := by
      have h2 : (1 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ X - 1)
      have hl := Real.log_le_log (by positivity) hXm1_le_X
      dsimp [ℒ]; linarith
    have hlogXm1_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X - 1))
    have hAq_nn : 0 ≤ A_q := by dsimp [A_q]; positivity
    have hAq_le : A_q ≤ (Q₀ : ℝ) * ℒ + (Q₀ : ℝ) * E_unif := by
      dsimp [A_q]
      exact add_le_add
        (mul_le_mul hcard_le hlogXm1 hlogXm1_nn hQR_pos.le)
        (mul_le_mul_of_nonneg_right htot_le hE_nn)
    have hbrack : ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) + 1 + Real.log (H : ℝ) ≤ L_H := by
      have h1 : ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) ≤ 1 := by
        refine (div_le_one h2KR_pos).mpr ?_
        have hnat : X - 1 ≤ 2 * K := by
          dsimp [K]
          have : 1 * X ≤ 2 * (Q₀ * X) := by
            calc
              1 * X = X := one_mul X
              _ ≤ Q₀ * X := Nat.le_mul_of_pos_left X hQ
              _ ≤ 2 * (Q₀ * X) := Nat.le_mul_of_pos_left _ (by decide)
          omega
        exact_mod_cast hnat
      dsimp [L_H]; linarith
    have hBqH_le : B_q * (H : ℝ) ≤ 4 * (Q₀ : ℝ) * (C_H : ℝ) * E_unif := by
      have hrew : B_q * (H : ℝ) =
          Real.pi * (q.totient : ℝ) * (C_H : ℝ) * E_unif *
            (((X - 1 : ℕ) : ℝ) / (X : ℝ)) := by
        dsimp [B_q, K, H]; push_cast
        field_simp [hQR_pos.ne', hXR_pos.ne']
      rw [hrew]
      have hdiv1 : ((X - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 := (div_le_one hXR_pos).mpr hXm1_le_X
      have hm1 : Real.pi * (q.totient : ℝ) ≤ 4 * (Q₀ : ℝ) :=
        mul_le_mul Real.pi_le_four htot_le (Nat.cast_nonneg _) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right hm1
        (by positivity : (0 : ℝ) ≤ (C_H : ℝ) * E_unif)
      have hm3 : (Real.pi * (q.totient : ℝ) * (C_H : ℝ) * E_unif) *
          (((X - 1 : ℕ) : ℝ) / (X : ℝ)) ≤
          (4 * (Q₀ : ℝ) * (C_H : ℝ) * E_unif) * 1 :=
        mul_le_mul (by linarith) hdiv1 (by positivity) (by positivity)
      linarith
    have hpref : 4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by
      have h1 : 4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 ≤ 4 * ((X - 1 : ℕ) : ℝ) ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ htot_ge1)
      have h2 : 4 * ((X - 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXm1_nn hXm1_le_X 2) (by norm_num)
      exact h1.trans h2
    have hinner :
        A_q * (((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) + 1 + Real.log (H : ℝ)) + B_q * (H : ℝ) ≤
          (Q₀ : ℝ) * L_H * ℒ ^ 2 + (Q₀ : ℝ) * (L_H + 4 * (C_H : ℝ)) * E_unif := by
      have hmA := mul_le_mul hAq_le hbrack (by positivity) (by positivity)
      have hℒ_sq : ℒ ≤ ℒ ^ 2 := by nlinarith
      have hL2 : ((Q₀ : ℝ) * L_H) * ℒ ≤ ((Q₀ : ℝ) * L_H) * ℒ ^ 2 :=
        mul_le_mul_of_nonneg_left hℒ_sq (by positivity)
      linarith [show ((Q₀ : ℝ) * ℒ + (Q₀ : ℝ) * E_unif) * L_H =
        ((Q₀ : ℝ) * L_H) * ℒ + (Q₀ : ℝ) * L_H * E_unif by ring,
        show (Q₀ : ℝ) * L_H * E_unif + 4 * (Q₀ : ℝ) * (C_H : ℝ) * E_unif =
        (Q₀ : ℝ) * (L_H + 4 * (C_H : ℝ)) * E_unif by ring]
    have hmul := mul_le_mul hpref hinner (by positivity) (by positivity)
    exact hmul.trans_eq (by ring)
  have hcard_div : ((Q₀.divisors.filter Squarefree).card : ℝ) ≤ (Q₀ : ℝ) := by
    have hsub : Q₀.divisors.filter Squarefree ⊆ Icc 1 Q₀ := by
      intro q hq
      have hqd := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hqd hQ, Nat.le_of_dvd hQ hqd⟩
    have hnat : (Q₀.divisors.filter Squarefree).card ≤ Q₀ := by
      calc
        (Q₀.divisors.filter Squarefree).card ≤ (Icc 1 Q₀).card := card_le_card hsub
        _ = Q₀ := by rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  calc
    ∑ q ∈ Q₀.divisors.filter Squarefree,
        majorArcFourthMomentModulusError (2 * K) X H (fun _ => E_unif) q
        ≤ ∑ _q ∈ Q₀.divisors.filter Squarefree,
            (4 * (Q₀ : ℝ) * L_H * (X : ℝ) ^ 2 * ℒ ^ 2 +
              4 * (Q₀ : ℝ) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 * E_unif) :=
          sum_le_sum hpt
    _ = ((Q₀.divisors.filter Squarefree).card : ℝ) *
          (4 * (Q₀ : ℝ) * L_H * (X : ℝ) ^ 2 * ℒ ^ 2 +
            4 * (Q₀ : ℝ) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 * E_unif) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ (Q₀ : ℝ) *
          (4 * (Q₀ : ℝ) * L_H * (X : ℝ) ^ 2 * ℒ ^ 2 +
            4 * (Q₀ : ℝ) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 * E_unif) :=
          mul_le_mul_of_nonneg_right hcard_div (by positivity)
    _ = 4 * ((Q₀ : ℝ) ^ 2) * L_H * (X : ℝ) ^ 2 * ℒ ^ 2 +
          4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 * E_unif := by ring

/-- **Unconditional Enlarged Major-Arc Fourth-Moment Asymptotic Lower Bound**:
for **every** squarefree even modulus `Q₀` (`Squarefree Q₀`, `2 ∣ Q₀`) and **every** `ε > 0`,
there exist a bandwidth multiplier `C_H ≥ 1` and threshold `X₀ ≥ 2` such that for `H = C_H * Q₀`,
`K = Q₀ * X`, and all `X ≥ X₀`,
`((1 / (3 * Q₀)) * ∑_{m < Q₀} 𝔖_{Q₀}(2m)^2 - ε) * X^3 ≤
  (1 / K) ∑_{r ∈ range K ∩ concreteMajorArcs (2 * K) Q₀ H} ‖expSum (2 * K) X oddVonMangoldt r‖^4`
with **zero** unproved AP or zero-free-region hypotheses. -/
theorem halfSpectrum_majorArc_l4_eventually_ge {Q₀ : ℕ}
    (hsq : Squarefree Q₀) (hQ_even : 2 ∣ Q₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_H X₀ : ℕ, 1 ≤ C_H ∧ 2 ≤ X₀ ∧
      ∀ X ≥ X₀,
        let K : ℕ := Q₀ * X
        let H : ℕ := C_H * Q₀
        (((1 / (3 * (Q₀ : ℝ))) *
            ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2) - ε) *
          (X : ℝ) ^ 3 ≤
          (1 / (K : ℝ)) *
            ∑ r ∈ range K ∩ concreteMajorArcs (2 * K) Q₀ H,
              ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  have hQ_ne : Q₀ ≠ 0 := hsq.ne_zero
  have hQ_pos : 1 ≤ Q₀ := Nat.pos_of_ne_zero hQ_ne
  have hQR_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ_pos
  set S4 : ℝ := majorArcFourthMomentSeries Q₀
  have hS4_nn : 0 ≤ S4 := majorArcFourthMomentSeries_nonneg Q₀
  have hss_eq := sum_range_sq_truncatedSingularSeries_two_mul hsq hQ_even
  have hmain_coeff :
      (1 / (3 * (Q₀ : ℝ))) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2 =
        (2 / 3 : ℝ) * S4 := by
    have h1 : (1 / (3 * (Q₀ : ℝ))) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2 =
        (1 / 3 : ℝ) * ((1 / (Q₀ : ℝ)) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2) := by
      ring
    rw [h1, hss_eq]
    dsimp [S4]; ring
  -- Choose `C_H` so `S4 / (3 * C_H^3) ≤ ε / 3`.
  set C_H : ℕ := Nat.ceil ((S4 + 1) / ε) + 1
  have hCH_pos : 1 ≤ C_H := by dsimp [C_H]; omega
  have hCHR_ge1 : (1 : ℝ) ≤ (C_H : ℝ) := by exact_mod_cast hCH_pos
  have hCHR_pos : (0 : ℝ) < (C_H : ℝ) := lt_of_lt_of_le zero_lt_one hCHR_ge1
  have htail_H : S4 / (3 * (C_H : ℝ) ^ 3) ≤ ε / 3 := by
    have hCH_ge : (S4 + 1) / ε ≤ (C_H : ℝ) := by
      have h1 : (S4 + 1) / ε ≤ (Nat.ceil ((S4 + 1) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((S4 + 1) / ε) : ℝ) ≤ (C_H : ℝ) := by dsimp [C_H]; push_cast; linarith
      exact h1.trans h2
    have hCH3_ge : (C_H : ℝ) ≤ (C_H : ℝ) ^ 3 := by
      have : (C_H : ℝ) ^ 1 ≤ (C_H : ℝ) ^ 3 := pow_le_pow_right₀ hCHR_ge1 (by decide)
      simpa using this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm := (div_le_iff₀ hε).mp (hCH_ge.trans hCH3_ge)
    nlinarith
  set H : ℕ := C_H * Q₀
  set L_H : ℝ := 2 + Real.log (H : ℝ)
  have hH_pos : 1 ≤ H := Nat.mul_pos hCH_pos hQ_pos
  have hLH_nn : 0 ≤ L_H := by
    dsimp [L_H]
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
    linarith [Real.log_nonneg this]
  -- Choose `η > 0` so `4 * Q₀^2 * (L_H + 4 * C_H) * η ≤ ε / 3`.
  set D_lin : ℝ := 4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) + 1
  have hDlin_pos : 0 < D_lin := by dsimp [D_lin]; positivity
  set η : ℝ := ε / (3 * D_lin)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨X_AP, hAP⟩ := eventually_unconditional_fareyAP_uniform_error Q₀ hη_pos
  -- Choose sublinear threshold `W_sub` so `(2 * S4 + 4 * Q₀^2 * L_H) * 1025 * u^2 ≤ (ε / 3) * u^8`.
  set D_sub : ℝ := 3 * (2 * S4 + 4 * ((Q₀ : ℝ) ^ 2) * L_H + 1) * 1025 / ε
  have hDsub_pos : 0 < D_sub := by dsimp [D_sub]; positivity
  refine ⟨C_H, max X_AP (max (C_H * Q₀ + 2) (Nat.ceil (D_sub ^ 2) + 2)), hCH_pos, ?_, ?_⟩
  · exact le_trans (by omega : 2 ≤ C_H * Q₀ + 2)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · intro X hX
    dsimp only
    have hX_AP : X_AP ≤ X := le_trans (le_max_left _ _) hX
    have hX_sep : C_H * Q₀ + 2 ≤ X :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
    have hX_sub : Nat.ceil (D_sub ^ 2) + 2 ≤ X :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
    have hX2 : 2 ≤ X := by omega
    have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    set K : ℕ := Q₀ * X
    have hXK : X ≤ K := Nat.le_mul_of_pos_left X hQ_pos
    have hQK : Q₀ ∣ K := dvd_mul_right Q₀ X
    have hsep : Q₀ * (2 * H + 1) ≤ 2 * K := by
      dsimp [H, K]
      have h2X : 2 * (C_H * Q₀) + 1 ≤ 2 * X := by omega
      have hm := Nat.mul_le_mul_left Q₀ h2X
      linarith [show Q₀ * (2 * X) = 2 * (Q₀ * X) by ring]
    set E_unif : ℝ := η * (X : ℝ)
    have hE_nn : 0 ≤ E_unif := mul_nonneg hη_pos.le hXR_pos.le
    have hSW : ∀ q ∈ Q₀.divisors.filter Squarefree,
        ∀ b ∈ (range q).filter q.Coprime,
          ∀ t ∈ Icc 1 (X - 1),
            |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_unif := by
      intro q hq b hb t ht
      have hqd := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
      have hqI : q ∈ Icc 1 Q₀ :=
        mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hqd hQ_pos, Nat.le_of_dvd hQ_pos hqd⟩
      exact hAP X hX_AP q hqI b hb t ht
    have hl4_ge := halfSpectrum_majorArc_l4_ge_model_sub_harmonic
      (by omega : 1 ≤ X) hXK hQ_ne hQ_even hQK hH_pos hsep (fun _ _ => hE_nn) hSW
    have herr_sum := sum_majorArcFourthMomentModulusError_fixed_modulus_le
      hQ_pos hCH_pos hX2 hE_nn
    -- Lower bound the Archimedean fourth moment `(X - 1)(2(X - 1)^2 + 1) / 3 ≥ (2 / 3) X^3 - 2 X^2`.
    have harch_poly :
        (2 / 3 : ℝ) * (X : ℝ) ^ 3 - 2 * (X : ℝ) ^ 2 ≤
          ((X - 1 : ℕ) : ℝ) * (2 * ((X - 1 : ℕ) : ℝ) ^ 2 + 1) / 3 := by
      have hcast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ X)]; push_cast; rfl
      rw [hcast]
      have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      nlinarith
    have hKH_cube : (K : ℝ) ^ 3 / (3 * (H : ℝ) ^ 3) = (X : ℝ) ^ 3 / (3 * (C_H : ℝ) ^ 3) := by
      dsimp [K, H]; push_cast
      field_simp [hQR_pos.ne', hCHR_pos.ne']
    -- Bound the three losses from `(2 / 3) * S4 * X^3` by `(ε / 3) * X^3` each.
    have hloss1 : S4 * ((X : ℝ) ^ 3 / (3 * (C_H : ℝ) ^ 3)) ≤ (ε / 3) * (X : ℝ) ^ 3 := by
      have h1 : S4 * ((X : ℝ) ^ 3 / (3 * (C_H : ℝ) ^ 3)) =
          (S4 / (3 * (C_H : ℝ) ^ 3)) * (X : ℝ) ^ 3 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right htail_H (by positivity)
    have hloss2 :
        4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 * E_unif ≤
          (ε / 3) * (X : ℝ) ^ 3 := by
      dsimp [E_unif, η]
      have hle : 4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) ≤ D_lin := by
        dsimp [D_lin]; linarith
      have hdiv : 4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) * (ε / (3 * D_lin)) ≤ ε / 3 := by
        have hm := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ε / (3 * D_lin))
        have heq : D_lin * (ε / (3 * D_lin)) = ε / 3 := by field_simp [hDlin_pos.ne']
        linarith
      have hm := mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ 3)
      linarith [show 4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) * (X : ℝ) ^ 2 *
          (ε / (3 * D_lin) * (X : ℝ)) =
        (4 * ((Q₀ : ℝ) ^ 2) * (L_H + 4 * (C_H : ℝ)) * (ε / (3 * D_lin))) * (X : ℝ) ^ 3 by ring]
    have hloss3 :
        2 * S4 * (X : ℝ) ^ 2 +
          4 * ((Q₀ : ℝ) ^ 2) * L_H * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 ≤
          (ε / 3) * (X : ℝ) ^ 3 := by
      set u : ℝ := eighthRootReal (X : ℝ)
      have hu1 : 1 ≤ u := one_le_eighthRootReal (by exact_mod_cast (by omega : 1 ≤ X))
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
      have hu8 : u ^ 8 = (X : ℝ) := eighthRootReal_pow_eight (Nat.cast_nonneg X)
      have hsqrtX : Real.sqrt (X : ℝ) = u ^ 4 := by
        have : (u ^ 4) ^ 2 = (X : ℝ) := by rw [← pow_mul, hu8]
        rw [← this, Real.sqrt_sq (pow_nonneg hu_pos.le 4)]
      have hfourthX : Real.sqrt (Real.sqrt (X : ℝ)) = u ^ 2 := by
        rw [hsqrtX]
        have : (u ^ 2) ^ 2 = u ^ 4 := by ring
        rw [← this, Real.sqrt_sq (pow_nonneg hu_pos.le 2)]
      have hlog_u2 : (1 + Real.log (X : ℝ)) ^ 2 ≤ 1025 * u ^ 2 := by
        have h := one_add_log_sq_le_fourth_root (by omega : 1 ≤ X)
        rwa [hfourthX] at h
      have h1_le_log2 : 1 ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
        one_le_pow₀ (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))])
      have hcomb_log :
          2 * S4 * (X : ℝ) ^ 2 +
            4 * ((Q₀ : ℝ) ^ 2) * L_H * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 ≤
          (2 * S4 + 4 * ((Q₀ : ℝ) ^ 2) * L_H + 1) * 1025 * (X : ℝ) ^ 2 * u ^ 2 := by
        have h1 : 2 * S4 * (X : ℝ) ^ 2 ≤ 2 * S4 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left h1_le_log2 (by positivity : (0 : ℝ) ≤ 2 * S4 * (X : ℝ) ^ 2)]
        have h2 : (2 * S4 + 4 * ((Q₀ : ℝ) ^ 2) * L_H + 1) * (X : ℝ) ^ 2 *
            (1 + Real.log (X : ℝ)) ^ 2 ≤
            (2 * S4 + 4 * ((Q₀ : ℝ) ^ 2) * L_H + 1) * (X : ℝ) ^ 2 * (1025 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_u2 (by positivity)
        have h3 : (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 ≥ 0 := by positivity
        linarith
      have hD_le_u4 : D_sub ≤ u ^ 4 := by
        have hsq_le : D_sub ^ 2 ≤ (u ^ 4) ^ 2 := by
          have hp : (u ^ 4) ^ 2 = (X : ℝ) := by rw [← pow_mul, hu8]
          rw [hp]
          have h1 : D_sub ^ 2 ≤ (Nat.ceil (D_sub ^ 2) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (D_sub ^ 2) : ℝ) ≤ (X : ℝ) :=
            Nat.cast_le.mpr (le_trans (Nat.le_succ _) (by omega : Nat.ceil (D_sub ^ 2) + 1 ≤ X))
          exact h1.trans h2
        by_contra hlt
        push Not at hlt
        have hp : (u ^ 4) ^ 2 < D_sub ^ 2 :=
          pow_lt_pow_left₀ hlt (pow_nonneg hu_pos.le 4) (by decide : 2 ≠ 0)
        linarith
      have hu6_le : D_sub * u ^ 2 ≤ (X : ℝ) := by
        rw [← hu8]
        have hu2_le_u4 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by decide)
        have hm := mul_le_mul hD_le_u4 hu2_le_u4 (sq_nonneg u) (pow_nonneg hu_pos.le 4)
        exact hm.trans_eq (by ring)
      have hscale :
          (2 * S4 + 4 * ((Q₀ : ℝ) ^ 2) * L_H + 1) * 1025 * (X : ℝ) ^ 2 * u ^ 2 ≤
            (ε / 3) * (X : ℝ) ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left hu6_le
          (by positivity : (0 : ℝ) ≤ (ε / 3) * (X : ℝ) ^ 2)
        have hd : (ε / 3) * (X : ℝ) ^ 2 * (D_sub * u ^ 2) =
            (2 * S4 + 4 * ((Q₀ : ℝ) ^ 2) * L_H + 1) * 1025 * (X : ℝ) ^ 2 * u ^ 2 := by
          dsimp [D_sub]
          field_simp [hε.ne']
        linarith
      exact hcomb_log.trans hscale
    rw [hmain_coeff]
    have hmodel_step :
        (2 / 3 : ℝ) * S4 * (X : ℝ) ^ 3 - 2 * S4 * (X : ℝ) ^ 2 -
          S4 * ((X : ℝ) ^ 3 / (3 * (C_H : ℝ) ^ 3)) ≤
          S4 * (((X - 1 : ℕ) : ℝ) * (2 * ((X - 1 : ℕ) : ℝ) ^ 2 + 1) / 3 -
            (K : ℝ) ^ 3 / (3 * (H : ℝ) ^ 3)) := by
      rw [hKH_cube]
      have hm := mul_le_mul_of_nonneg_left harch_poly hS4_nn
      linarith
    change _ ≤ _ at herr_sum hl4_ge
    linarith [hl4_ge, herr_sum, hmodel_step, hloss1, hloss2, hloss3]

end TruthMines.GoldbachConjecture
