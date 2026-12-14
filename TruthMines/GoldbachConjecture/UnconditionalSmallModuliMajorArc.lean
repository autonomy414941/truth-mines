/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds
public import TruthMines.GoldbachConjecture.AbelSummationAndParitySymmetry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional Small-Moduli AP Prime Counting, $(q, h)$-Harmonic Major-Arc Summation & Scale Alignment

Advances Phase 6 (Part A) of the binary strong Goldbach campaign and resolves the quantitative
major-arc calibration issues identified in Early Draft Feedback:

1. **Unconditional Exact Identities & Explicit Chebyshev Bounds for `oddPrimeCountAP` at $q \in \{1, 2\}$**
   (`oddPrimeCountAP_one_zero_eq_psi_sub`, `oddPrimeCountAP_two_one_eq_psi_sub`,
   `oddPrimeCountAP_two_zero_eq_zero`, `oddPrimeCountAP_one_zero_bounds`,
   `oddPrimeCountAP_two_one_bounds`):
   * Evaluates $\psi_{\text{odd}}(t; 1, 0) = \psi_{\text{odd}}(t; 2, 1) = \psi(t) - \lfloor\log_2 t\rfloor \log 2$
     and $\psi_{\text{odd}}(t; 2, 0) = 0$ unconditionally for all $t \in \mathbb{N}$, deriving
     explicit two-sided bounds for all $t \ge 30$ from `ChebyshevEffective`.
2. **Odd-Only Ramification & $(q, h)$-Harmonic Major-Arc Error Summation**
   (`oddNonCoprimeSum_le_oddPrimeFactors_mul_log`,
   `norm_oddMajorArcPointError_le_oddPrimeCountAP`,
   `sum_Icc_norm_flatExpSum_le_harmonic`,
   `abs_arcMainTerm_sub_singularSeries_mul_archimedean_le_harmonic`,
   `truncatedSingularSeries_two_two_mul`,
   `goldbachPartition_of_perModulusAP_and_halfSpectrumPhase`):
   * Eliminates the spurious $p = 2$ ramification term ($\omega_{\text{odd}}(1) = \omega_{\text{odd}}(2) = 0$).
   * Replaces the uniform worst-case bound $\|L(q, h)\| \le X$ across all `|majorArcTriples Q₀ H|`
     triples by exact $(q, h)$-dependent summation $\|L(q, h)\| = \|U_{M, X}(h)\| / \varphi(q)$ via
     `DivisorHarmonicBounds.sum_inv_le_log`, cancelling $1 / \varphi(q)$ against the $\varphi(q)$
     reduced residues and cancelling $|h|$ in Abel summation against $M / (2 |h|)$ in $\|U_{M, X}(h)\|$
     (saving $O(Q_0 H^2 / \log H)$ over the uniform bound).
3. **Direct Small-Range Verification up to $N \le 1024$ & Unconditional Dyadic Parity Major-Arc
   Positivity for All $X \ge 2048$**
   (`goldbachPartition_of_even_le_1024`, `oddProperPrimePowSum_le_psi_sqrt_add_odd_cbrt`,
   `arcMainTerm_parity_eq_sq_div`, `arcMainTerm_parity_dyadic_unconditional_margin`):
   * Verifies all even $2 < n \le 1024$ unconditionally in Lean 4 and proves **with zero unproved
     hypotheses** that for every $X \ge 2048$ and every even $N \in (X / 2, X]$, the parity
     major-arc main term exceeds $2 \cdot \operatorname{oddProperPrimePowSum}(N) \cdot \log(N - 9)$
     by at least $X / 12$.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds
open TruthMines.Core.NumberTheory.Sieve

/-! ## 1. Unconditional Small-Moduli ($q \in \{1, 2\}$) Formulas & Chebyshev Bounds -/

/-- `oddVonMangoldt n` vanishes on even integers and equals `Λ n` on odd integers. -/
theorem oddVonMangoldt_eq_ite_even (n : ℕ) :
    oddVonMangoldt n = if Even n then 0 else Λ n := by
  unfold oddVonMangoldt coprimeVonMangoldt
  have hiff : Nat.Coprime n 2 ↔ ¬ Even n := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, even_iff_two_dvd]
  by_cases hev : Even n
  · have hnc : ¬ Nat.Coprime n 2 := fun hc => (hiff.mp hc) hev
    simp [hev, hnc]
  · simp [hev]

/-- Exact identity `∑_{n = 1}^t Λ_odd(n) = ψ(t) - ⌊log₂ t⌋ · log 2` for every `t : ℕ`. -/
theorem sum_Icc_oddVonMangoldt_eq_psi_sub (t : ℕ) :
    ∑ n ∈ Icc 1 t, oddVonMangoldt n =
      Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 := by
  have hpsi : Chebyshev.psi (t : ℝ) = ∑ n ∈ Icc 1 t, Λ n := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have h0 : Icc 0 t = insert 0 (Icc 1 t) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h0, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hpsi, ← sum_even_vonMangoldt_eq_natLog_mul_log_two t]
  have hsplit : ∑ n ∈ Icc 1 t, Λ n =
      (∑ n ∈ (Icc 1 t).filter Even, Λ n) +
        ∑ n ∈ Icc 1 t, oddVonMangoldt n := by
    rw [sum_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [oddVonMangoldt_eq_ite_even]
    split_ifs <;> ring
  linarith

/-- Exact unconditional evaluation of `oddPrimeCountAP t 1 0`. -/
theorem oddPrimeCountAP_one_zero_eq_psi_sub (t : ℕ) :
    oddPrimeCountAP t 1 0 =
      Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 := by
  unfold oddPrimeCountAP
  have hfilt : (Icc 1 t).filter (fun n => n % 1 = 0) = Icc 1 t := by
    ext n; simp [Nat.mod_one]
  rw [hfilt]
  exact sum_Icc_oddVonMangoldt_eq_psi_sub t

/-- Exact unconditional evaluation of `oddPrimeCountAP t 2 1`: all odd prime powers satisfy
`n % 2 = 1`, so `oddPrimeCountAP t 2 1` coincides identically with `oddPrimeCountAP t 1 0`. -/
theorem oddPrimeCountAP_two_one_eq_psi_sub (t : ℕ) :
    oddPrimeCountAP t 2 1 =
      Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 := by
  have heq : oddPrimeCountAP t 2 1 = ∑ n ∈ Icc 1 t, oddVonMangoldt n := by
    unfold oddPrimeCountAP
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [oddVonMangoldt_eq_ite_even]
    by_cases h1 : n % 2 = 1
    · have hnev : ¬ Even n := by rw [Nat.even_iff]; omega
      simp [h1, hnev]
    · have hev : Even n := by rw [Nat.even_iff]; omega
      simp [h1, hev]
  rw [heq]
  exact sum_Icc_oddVonMangoldt_eq_psi_sub t

/-- Even progression `n ≡ 0 (mod 2)` carries zero `oddVonMangoldt` mass. -/
theorem oddPrimeCountAP_two_zero_eq_zero (t : ℕ) :
    oddPrimeCountAP t 2 0 = 0 := by
  unfold oddPrimeCountAP
  refine sum_eq_zero fun n hn => ?_
  have hev : Even n := Nat.even_iff.mpr (mem_filter.mp hn).2
  simp [oddVonMangoldt_eq_ite_even, hev]

/-- **Unconditional Explicit Chebyshev Two-Sided Bounds on `oddPrimeCountAP t 1 0`** (`t ≥ 30`). -/
theorem oddPrimeCountAP_one_zero_bounds {t : ℕ} (ht : 30 ≤ t) :
    chebyshevConst * (t : ℝ) - 5 * Real.log ((t : ℝ) + 1) - 1 -
        (Nat.log 2 t : ℝ) * Real.log 2 ≤
      oddPrimeCountAP t 1 0 ∧
    oddPrimeCountAP t 1 0 ≤
      (6 / 5 : ℝ) * chebyshevConst * (t : ℝ) +
        (5 / 2 : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2 -
        (Nat.log 2 t : ℝ) * Real.log 2 := by
  rw [oddPrimeCountAP_one_zero_eq_psi_sub]
  have ht30 : (30 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlo := chebyshev_psi_ge ht30
  have hhi := chebyshev_psi_le (Nat.cast_nonneg t)
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional Explicit Chebyshev Two-Sided Bounds on `oddPrimeCountAP t 2 1`** (`t ≥ 30`). -/
theorem oddPrimeCountAP_two_one_bounds {t : ℕ} (ht : 30 ≤ t) :
    chebyshevConst * (t : ℝ) - 5 * Real.log ((t : ℝ) + 1) - 1 -
        (Nat.log 2 t : ℝ) * Real.log 2 ≤
      oddPrimeCountAP t 2 1 ∧
    oddPrimeCountAP t 2 1 ≤
      (6 / 5 : ℝ) * chebyshevConst * (t : ℝ) +
        (5 / 2 : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2 -
        (Nat.log 2 t : ℝ) * Real.log 2 := by
  rw [oddPrimeCountAP_two_one_eq_psi_sub]
  have ht30 : (30 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlo := chebyshev_psi_ge ht30
  have hhi := chebyshev_psi_le (Nat.cast_nonneg t)
  exact ⟨by linarith, by linarith⟩

/-! ## 2. Odd-Only Ramification & $(q, h)$-Harmonic Major-Arc Error Summation -/

/-- **Odd-Only Ramification Bound for `oddVonMangoldt`**: because `oddVonMangoldt` vanishes on all
even integers, the prime `2` never contributes to non-coprime `oddVonMangoldt` mass. Thus for every
`q ≠ 0` and `X : ℕ`,
`∑_{1 ≤ n ≤ X - 1, ¬ q.Coprime n} Λ_odd(n) ≤ |(q.primeFactors).erase 2| · log(X - 1)`.
In particular, at both `q = 1` and `q = 2` the non-coprime error is **identically zero**. -/
theorem oddNonCoprimeSum_le_oddPrimeFactors_mul_log {q : ℕ} (hq : q ≠ 0) (X : ℕ) :
    ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n ≤
      ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) := by
  by_cases hX1 : X ≤ 1
  · have h0 : X - 1 = 0 := by omega
    rw [h0]; simp
  · have hX1_ne : X - 1 ≠ 0 := by omega
    classical
    let S_nz := (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n ∧ Nat.Coprime n 2 ∧ Λ n ≠ 0)
    have heq_nz :
        ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n =
          ∑ n ∈ S_nz, Λ n := by
      calc
        ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n
            = ∑ n ∈ S_nz, oddVonMangoldt n := by
              symm
              refine sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
              · rcases mem_filter.mp hn with ⟨hnI, hnc, _, _⟩
                exact mem_filter.mpr ⟨hnI, hnc⟩
              · rcases mem_filter.mp hn with ⟨hnI, hnc⟩
                by_cases hc2 : Nat.Coprime n 2
                · by_cases hΛ : Λ n = 0
                  · unfold oddVonMangoldt
                    rw [coprimeVonMangoldt_of_coprime hc2, hΛ]
                  · exact (hnot (mem_filter.mpr ⟨hnI, hnc, hc2, hΛ⟩)).elim
                · unfold oddVonMangoldt coprimeVonMangoldt
                  split_ifs; rfl
        _ = ∑ n ∈ S_nz, Λ n :=
              sum_congr rfl fun n hn =>
                coprimeVonMangoldt_of_coprime (mem_filter.mp hn).2.2.1
    rw [heq_nz]
    let P_odd := q.primeFactors.erase 2
    let fiber (p : ℕ) : Finset ℕ := (Icc 1 (Nat.log p (X - 1))).image (fun k => p ^ k)
    have hsub_biUnion : S_nz ⊆ P_odd.biUnion fiber := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hnc, hc2, hΛ⟩
      rcases mem_Icc.mp hnI with ⟨_, hnX⟩
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
      rcases hΛ with ⟨p, k, hp, hk1, hpk⟩
      have hp_ne2 : p ≠ 2 := by
        intro hp2; subst hp2
        have h2n : 2 ∣ n := hpk ▸ dvd_pow_self 2 (by omega)
        have h21 : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd h2n dvd_rfl
        rw [hc2.gcd_eq_one] at h21; norm_num at h21
      have hp_dvd_q : p ∣ q := by
        by_contra hndvd
        exact hnc (hpk ▸ ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right k)
      have hp_mem : p ∈ P_odd :=
        mem_erase.mpr ⟨hp_ne2, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, hq⟩⟩
      have hk_le_p : k ≤ Nat.log p (X - 1) :=
        (Nat.le_log_iff_pow_le hp.one_lt hX1_ne).mpr (hpk ▸ hnX)
      exact mem_biUnion.mpr ⟨p, hp_mem, mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, hk_le_p⟩, hpk⟩⟩
    calc
      ∑ n ∈ S_nz, Λ n
          ≤ ∑ n ∈ P_odd.biUnion fiber, Λ n :=
            sum_le_sum_of_subset_of_nonneg hsub_biUnion
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ p ∈ P_odd, ∑ n ∈ fiber p, Λ n := by
            rw [sum_biUnion]
            intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ n hn
            rcases mem_image.mp (hs₁ hn) with ⟨k₁, hk₁, heq₁⟩
            rcases mem_image.mp (hs₂ hn) with ⟨k₂, _, heq₂⟩
            have hpr₁ : Nat.Prime p₁ := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp₁)
            have hpr₂ : Nat.Prime p₂ := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp₂)
            have hk₁_pos : 1 ≤ k₁ := (mem_Icc.mp hk₁).1
            have hdvd : p₁ ∣ p₂ ^ k₂ := by
              rw [heq₂, ← heq₁]
              exact dvd_pow_self p₁ (by omega)
            have hdvd₂ : p₁ ∣ p₂ := hpr₁.dvd_of_dvd_pow hdvd
            exact (hne ((Nat.dvd_prime hpr₂).mp hdvd₂ |>.resolve_left hpr₁.ne_one)).elim
      _ ≤ ∑ _p ∈ P_odd, Real.log ((X - 1 : ℕ) : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
            calc
              ∑ n ∈ fiber p, Λ n
                  ≤ ∑ k ∈ Icc 1 (Nat.log p (X - 1)), Λ (p ^ k) :=
                    sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              _ = ∑ _k ∈ Icc 1 (Nat.log p (X - 1)), Real.log (p : ℝ) := by
                    refine sum_congr rfl fun k hk => ?_
                    have hk1 := (mem_Icc.mp hk).1
                    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                      ArithmeticFunction.vonMangoldt_apply_prime hpr]
              _ = (Nat.log p (X - 1) : ℝ) * Real.log (p : ℝ) := by
                    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
              _ = Real.log (((p ^ Nat.log p (X - 1) : ℕ) : ℝ)) := by
                    rw [Nat.cast_pow, Real.log_pow]
              _ ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
                    have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p (X - 1) : ℕ) : ℝ) := by
                      exact_mod_cast Nat.pow_pos hpr.pos
                    have hpow_le : ((p ^ Nat.log p (X - 1) : ℕ) : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by
                      exact_mod_cast Nat.pow_log_le_self p hX1_ne
                    exact Real.log_le_log hpow_pos hpow_le
      _ = ((P_odd).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) := by
            rw [sum_const, nsmul_eq_mul]

/-- **Sharpened Odd-Ramification Pointwise Major-Arc Error Bound**: improves
`norm_oddMajorArcPointError_le_primeCountAP` by replacing `ω(q)` with `ω_odd(q) = |(q.primeFactors).erase 2|`
(which vanishes at `q = 1` and `q = 2`). -/
theorem norm_oddMajorArcPointError_le_oddPrimeCountAP {M X q a : ℕ}
    (hM : 0 < M) (hq : 0 < q) (hdvd : q ∣ M) (hcop_a : q.Coprime a) (h : ℤ)
    {E_q : ℝ} (hE : 0 ≤ E_q)
    (hSW : ∀ b ∈ (range q).filter q.Coprime, ∀ t ∈ Icc 1 (X - 1),
      |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_q) :
    ‖oddMajorArcPointError M X q a h‖ ≤
      ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
        (q.totient : ℝ) * E_q *
          (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) := by
  classical
  let S_q := (range q).filter q.Coprime
  let L := X - 1
  have hMq : q * (M / q) = M := Nat.mul_div_cancel' hdvd
  have hexp_split :
      expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) =
        (∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))) +
        ∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L,
              ((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                eChar M (h * (n : ℤ)) := by
    unfold expSum
    change ∑ n ∈ Icc 1 L, _ = _
    rw [← sum_filter_add_sum_filter_not (Icc 1 L) (fun n => q.Coprime n), add_comm]
    congr 1
    have hbi : (Icc 1 L).filter (fun n => q.Coprime n) =
        S_q.biUnion (fun b => (Icc 1 L).filter (fun n => n % q = b)) := by
      ext n
      simp only [mem_filter, mem_biUnion, S_q, mem_range]
      constructor
      · rintro ⟨hnL, hcn⟩
        refine ⟨n % q, ⟨Nat.mod_lt n hq, ?_⟩, hnL, rfl⟩
        rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcn
      · rintro ⟨b, ⟨_, hcb⟩, hnL, rfl⟩
        refine ⟨hnL, ?_⟩
        rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime]
    rw [hbi, sum_biUnion]
    · refine sum_congr rfl fun b _ => ?_
      rw [sum_filter]
      refine (sum_congr rfl fun n _ => ?_).trans (mul_sum _ _ _).symm
      by_cases hnb : n % q = b
      · simp only [hnb, ↓reduceIte]
        unfold majorArcFreq
        dsimp only
        rw [eChar_modNat_mul hM]
        have hdiv_n : n = q * (n / q) + b := by rw [← hnb]; exact (Nat.div_add_mod n q).symm
        have harg : (((a * (M / q) : ℕ) : ℤ) + h) * (n : ℤ) =
            (((a * (M / q) : ℕ) : ℤ) * (b : ℤ) + h * (n : ℤ)) +
              ((a * (n / q) : ℕ) : ℤ) * (M : ℤ) := by
          have hnat : (a * (M / q)) * n = (a * (M / q)) * b + (a * (n / q)) * M := by
            calc
              (a * (M / q)) * n = (a * (M / q)) * (q * (n / q) + b) := by nth_rw 1 [hdiv_n]
              _ = (a * (M / q)) * b + (a * (n / q)) * (q * (M / q)) := by ring
              _ = (a * (M / q)) * b + (a * (n / q)) * M := by rw [hMq]
          have hint : ((a * (M / q) : ℕ) : ℤ) * (n : ℤ) =
              ((a * (M / q) : ℕ) : ℤ) * (b : ℤ) + ((a * (n / q) : ℕ) : ℤ) * (M : ℤ) := by
            exact_mod_cast hnat
          linarith
        rw [harg, eChar_add_int_mul M hM, eChar_add]
        ring
      · simp [hnb]
    · intro b₁ _ b₂ _ hne s hs₁ hs₂ n hn
      exact (hne ((mem_filter.mp (hs₁ hn)).2.symm.trans (mem_filter.mp (hs₂ hn)).2)).elim
  have hmodel_split :
      majorArcLocalModel M X q h =
        ∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * eChar M (h * (n : ℤ)) := by
    unfold majorArcLocalModel flatExpSum
    change ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ n ∈ Icc 1 L, _ = _
    simp_rw [← mul_sum]
    rw [← sum_mul]
    dsimp only [S_q]
    rw [sum_coprime_eChar_mul_eq_ramanujanSum_one hM hq hdvd hcop_a]
    push_cast; ring
  have herr_eq :
      oddMajorArcPointError M X q a h =
        (∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))) +
        ∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L,
              (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ)) := by
    unfold oddMajorArcPointError
    rw [hexp_split, hmodel_split, add_sub_assoc]
    congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by push_cast; ring
  rw [herr_eq]
  have hram_le :
      ‖∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
        (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖ ≤
      ((q.primeFactors.erase 2).card : ℝ) * Real.log ((L : ℕ) : ℝ) := by
    calc
      ‖∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖
          ≤ ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
              ‖(oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖ :=
            norm_sum_le _ _
      _ = ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n := by
            refine sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
            unfold oddVonMangoldt coprimeVonMangoldt
            split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
      _ ≤ ((q.primeFactors.erase 2).card : ℝ) * Real.log ((L : ℕ) : ℝ) :=
            oddNonCoprimeSum_le_oddPrimeFactors_mul_log hq.ne' X
  have hap_le :
      ‖∑ b ∈ S_q,
        eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
          ∑ n ∈ Icc 1 L,
            (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
              eChar M (h * (n : ℤ))‖ ≤
      (q.totient : ℝ) * E_q *
        (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((L : ℕ) : ℝ) / (M : ℝ)) := by
    calc
      ‖∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L,
              (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ))‖
          ≤ ∑ b ∈ S_q,
              ‖eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
                ∑ n ∈ Icc 1 L,
                  (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
                    eChar M (h * (n : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S_q, E_q * (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((L : ℕ) : ℝ) / (M : ℝ)) := by
            refine sum_le_sum fun b hb => ?_
            rw [norm_mul, norm_eChar, one_mul]
            refine norm_sum_Icc_mul_eChar_le hM _ L h hE fun t ht => ?_
            have hsum_eq :
                ∑ n ∈ Icc 1 t, ((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ)) =
                  oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ) := by
              rw [sum_sub_distrib, ← sum_filter]
              unfold oddPrimeCountAP
              rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
              ring
            rw [hsum_eq]
            exact hSW b hb t ht
      _ = (q.totient : ℝ) * E_q *
            (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((L : ℕ) : ℝ) / (M : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
            have hcard : S_q.card = q.totient := by
              dsimp [S_q]; exact (Nat.totient_eq_card_coprime q).symm
            rw [hcard]; ring
  exact (norm_add_le _ _).trans (add_le_add hram_le hap_le)

/-- Exact modulus of `majorArcLocalModel M X q h` for any nonzero squarefree `q`:
`‖majorArcLocalModel M X q h‖ = ‖flatExpSum M X h‖ / φ(q)`. -/
theorem norm_majorArcLocalModel_eq {M X q : ℕ} (hq_pos : 0 < q) (hsq : Squarefree q) (h : ℤ) :
    ‖majorArcLocalModel M X q h‖ = ‖flatExpSum M X h‖ / (q.totient : ℝ) := by
  unfold majorArcLocalModel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hc1_abs : |ramanujanSum q 1| = 1 := by
    have hsq1 := ramanujanSum_one_sq_of_squarefree hsq
    have habs_sq : |ramanujanSum q 1| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq1, one_pow]
    nlinarith [abs_nonneg (ramanujanSum q 1)]
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq_pos)
  rw [hc1_abs, abs_of_pos htot_pos]
  ring

private lemma Icc_neg_nat_eq_insert_union (H : ℕ) :
    Icc (-(H : ℤ)) (H : ℤ) =
      insert (0 : ℤ)
        (((Icc (1 : ℕ) H).image (fun u : ℕ => (u : ℤ))) ∪
          ((Icc (1 : ℕ) H).image (fun u : ℕ => -(u : ℤ)))) := by
  ext z
  simp only [mem_Icc, mem_insert, mem_union, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy z 0 with hneg | rfl | hpos
    · refine Or.inr (Or.inr ⟨(-z).toNat, ⟨?_, ?_⟩, ?_⟩) <;> omega
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨z.toNat, ⟨?_, ?_⟩, ?_⟩) <;> omega
  · rintro (rfl | ⟨u, ⟨hu1, huH⟩, rfl⟩ | ⟨u, ⟨hu1, huH⟩, rfl⟩) <;> omega

/-- **Harmonic Summation Bound for `‖flatExpSum M X h‖`** (`1 ≤ H`, `2 * H ≤ M`):
retaining geometric decay `‖U_{M, X}(h)‖ ≤ M / (2 |h|)` for `h ≠ 0` bounds
`∑_{|h| ≤ H} ‖U_{M, X}(h)‖ ≤ (X - 1) + M (1 + log H)` via `DivisorHarmonicBounds.sum_inv_le_log`
(saving `H / log H` over the uniform bound `(2H + 1) X`). -/
theorem sum_Icc_norm_flatExpSum_le_harmonic {M X H : ℕ}
    (hM : 0 < M) (hH : 1 ≤ H) (h2H : 2 * H ≤ M) :
    ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ ≤
      ((X - 1 : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (H : ℝ)) := by
  let posImg := (Icc (1 : ℕ) H).image (fun u : ℕ => (u : ℤ))
  let negImg := (Icc (1 : ℕ) H).image (fun u : ℕ => -(u : ℤ))
  have h0_not : (0 : ℤ) ∉ posImg ∪ negImg := by
    simp only [mem_union, mem_image, mem_Icc, posImg, negImg]
    rintro (⟨u, ⟨hu1, _⟩, hu0⟩ | ⟨u, ⟨hu1, _⟩, hu0⟩) <;> omega
  have hdisj : Disjoint posImg negImg := by
    rw [disjoint_left]
    intro z hzp hzn
    simp only [mem_image, mem_Icc, posImg, negImg] at hzp hzn
    rcases hzp with ⟨u₁, ⟨h1, _⟩, rfl⟩
    rcases hzn with ⟨u₂, ⟨h2, _⟩, heq⟩
    omega
  rw [Icc_neg_nat_eq_insert_union H, sum_insert h0_not, sum_union hdisj]
  have h0_le : ‖flatExpSum M X 0‖ ≤ ((X - 1 : ℕ) : ℝ) := by
    unfold flatExpSum
    calc
      ‖∑ n ∈ Icc 1 (X - 1), eChar M (0 * (n : ℤ))‖
          ≤ ∑ n ∈ Icc 1 (X - 1), ‖eChar M (0 * (n : ℤ))‖ := norm_sum_le _ _
      _ = ((X - 1 : ℕ) : ℝ) := by
            simp_rw [norm_eChar]
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
  have hinj_pos : Set.InjOn (fun u : ℕ => (u : ℤ)) (Icc 1 H : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj h
  have hinj_neg : Set.InjOn (fun u : ℕ => -(u : ℤ)) (Icc 1 H : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h)
  have hpos_le : ∑ h ∈ posImg, ‖flatExpSum M X h‖ ≤
      ((M : ℝ) / 2) * ∑ u ∈ Icc 1 H, (u : ℝ)⁻¹ := by
    dsimp [posImg]
    rw [sum_image hinj_pos]
    calc
      ∑ u ∈ Icc 1 H, ‖flatExpSum M X (u : ℤ)‖
          ≤ ∑ u ∈ Icc 1 H, ((M : ℝ) / 2) * (u : ℝ)⁻¹ := by
            refine sum_le_sum fun u hu => ?_
            rcases mem_Icc.mp hu with ⟨hu1, huH⟩
            have hk1 : (1 : ℤ) ≤ |(u : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
            have hkM : 2 * |(u : ℤ)| ≤ (M : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
            have hfl := norm_flatExpSum_le hM X hk1 hkM
            rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (u : ℤ))] at hfl
            push_cast at hfl
            exact hfl.trans_eq (by ring)
      _ = ((M : ℝ) / 2) * ∑ u ∈ Icc 1 H, (u : ℝ)⁻¹ := (mul_sum _ _ _).symm
  have hneg_le : ∑ h ∈ negImg, ‖flatExpSum M X h‖ ≤
      ((M : ℝ) / 2) * ∑ u ∈ Icc 1 H, (u : ℝ)⁻¹ := by
    dsimp [negImg]
    rw [sum_image hinj_neg]
    calc
      ∑ u ∈ Icc 1 H, ‖flatExpSum M X (-(u : ℤ))‖
          ≤ ∑ u ∈ Icc 1 H, ((M : ℝ) / 2) * (u : ℝ)⁻¹ := by
            refine sum_le_sum fun u hu => ?_
            rcases mem_Icc.mp hu with ⟨hu1, huH⟩
            have hk1 : (1 : ℤ) ≤ |-(u : ℤ)| := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
            have hkM : 2 * |-(u : ℤ)| ≤ (M : ℤ) := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
            have hfl := norm_flatExpSum_le hM X hk1 hkM
            rw [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ (u : ℤ))] at hfl
            push_cast at hfl
            exact hfl.trans_eq (by ring)
      _ = ((M : ℝ) / 2) * ∑ u ∈ Icc 1 H, (u : ℝ)⁻¹ := (mul_sum _ _ _).symm
  have hharm := sum_inv_le_log H hH
  have hMR_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith [mul_le_mul_of_nonneg_left hharm hMR_nn]

/-- **Exact `|h| · (1 / |h|)` Cancellation Bound for `|h| * ‖flatExpSum M X h‖`**
(`2 * H ≤ M`):
`∑_{|h| ≤ H} |h| * ‖U_{M, X}(h)‖ ≤ M * H` (saving a full factor of `H` over `(2H + 1) H X`). -/
theorem sum_Icc_abs_mul_norm_flatExpSum_le {M X H : ℕ}
    (hM : 0 < M) (h2H : 2 * H ≤ M) :
    ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖ ≤
      (M : ℝ) * (H : ℝ) := by
  let posImg := (Icc (1 : ℕ) H).image (fun u : ℕ => (u : ℤ))
  let negImg := (Icc (1 : ℕ) H).image (fun u : ℕ => -(u : ℤ))
  have h0_not : (0 : ℤ) ∉ posImg ∪ negImg := by
    simp only [mem_union, mem_image, mem_Icc, posImg, negImg]
    rintro (⟨u, ⟨hu1, _⟩, hu0⟩ | ⟨u, ⟨hu1, _⟩, hu0⟩) <;> omega
  have hdisj : Disjoint posImg negImg := by
    rw [disjoint_left]
    intro z hzp hzn
    simp only [mem_image, mem_Icc, posImg, negImg] at hzp hzn
    rcases hzp with ⟨u₁, ⟨h1, _⟩, rfl⟩
    rcases hzn with ⟨u₂, ⟨h2, _⟩, heq⟩
    omega
  rw [Icc_neg_nat_eq_insert_union H, sum_insert h0_not, sum_union hdisj]
  have h0_eq : ((|(0 : ℤ)| : ℤ) : ℝ) * ‖flatExpSum M X 0‖ = 0 := by simp
  rw [h0_eq, zero_add]
  have hinj_pos : Set.InjOn (fun u : ℕ => (u : ℤ)) (Icc 1 H : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj h
  have hinj_neg : Set.InjOn (fun u : ℕ => -(u : ℤ)) (Icc 1 H : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h)
  have hpos_le : ∑ h ∈ posImg, ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖ ≤
      (H : ℝ) * ((M : ℝ) / 2) := by
    dsimp [posImg]
    rw [sum_image hinj_pos]
    calc
      ∑ u ∈ Icc 1 H, ((|(u : ℤ)| : ℤ) : ℝ) * ‖flatExpSum M X (u : ℤ)‖
          ≤ ∑ _u ∈ Icc 1 H, ((M : ℝ) / 2) := by
            refine sum_le_sum fun u hu => ?_
            rcases mem_Icc.mp hu with ⟨hu1, huH⟩
            have hk1 : (1 : ℤ) ≤ |(u : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
            have hkM : 2 * |(u : ℤ)| ≤ (M : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
            have hfl := norm_flatExpSum_le hM X hk1 hkM
            rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (u : ℤ))] at hfl ⊢
            push_cast at hfl ⊢
            have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
            have hmul := mul_le_mul_of_nonneg_left hfl huR_pos.le
            have hsimp : (u : ℝ) * ((M : ℝ) / (2 * (u : ℝ))) = (M : ℝ) / 2 := by
              field_simp [huR_pos.ne']
            linarith
      _ = (H : ℝ) * ((M : ℝ) / 2) := by
            rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hneg_le : ∑ h ∈ negImg, ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖ ≤
      (H : ℝ) * ((M : ℝ) / 2) := by
    dsimp [negImg]
    rw [sum_image hinj_neg]
    calc
      ∑ u ∈ Icc 1 H, ((|-(u : ℤ)| : ℤ) : ℝ) * ‖flatExpSum M X (-(u : ℤ))‖
          ≤ ∑ _u ∈ Icc 1 H, ((M : ℝ) / 2) := by
            refine sum_le_sum fun u hu => ?_
            rcases mem_Icc.mp hu with ⟨hu1, huH⟩
            have hk1 : (1 : ℤ) ≤ |-(u : ℤ)| := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
            have hkM : 2 * |-(u : ℤ)| ≤ (M : ℤ) := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
            have hfl := norm_flatExpSum_le hM X hk1 hkM
            rw [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ (u : ℤ))] at hfl ⊢
            push_cast at hfl ⊢
            have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
            have hmul := mul_le_mul_of_nonneg_left hfl huR_pos.le
            have hsimp : (u : ℝ) * ((M : ℝ) / (2 * (u : ℝ))) = (M : ℝ) / 2 := by
              field_simp [huR_pos.ne']
            linarith
      _ = (H : ℝ) * ((M : ℝ) / 2) := by
            rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  linarith

/-- Per-modulus `(q, h)`-harmonic major-arc error contribution at denominator `q`:
with `A_q = ω_odd(q) log(X - 1) + φ(q) E(q)` and `B_q = 2π φ(q) E(q) (X - 1) / M`,
`(φ(q) (2H + 1) / M) (A_q + B_q H)^2 + 2 A_q ((X - 1) / M + 1 + log H) + 2 B_q H`. -/
def majorArcModulusHarmonicError (M X H : ℕ) (E : ℕ → ℝ) (q : ℕ) : ℝ :=
  let A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
    (q.totient : ℝ) * E q
  let B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E q * ((X - 1 : ℕ) : ℝ) / (M : ℝ)
  ((q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) / (M : ℝ)) * (A_q + B_q * (H : ℝ)) ^ 2 +
    2 * A_q * (((X - 1 : ℕ) : ℝ) / (M : ℝ) + 1 + Real.log (H : ℝ)) +
    2 * B_q * (H : ℝ)

/-- **`(q, h)`-Resolved Harmonic Major-Arc Approximation Theorem**:
retaining per-modulus AP errors `E q` (`0 ≤ E q`), odd-only ramification `ω_odd(q)`, and exact
`(q, h)`-decay `‖majorArcLocalModel M X q h‖ = ‖U_{M, X}(h)‖ / φ(q)` bounds the discrepancy
between `arcMainTerm M X oddVonMangoldt (concreteMajorArcs M Q₀ H) N` and
`𝔖_{Q₀}(N) · ℐ_arch(M, X, H, N)` by
`∑_{q ∣ Q₀, Squarefree q} majorArcModulusHarmonicError M X H E q`. -/
theorem abs_arcMainTerm_sub_singularSeries_mul_archimedean_le_harmonic {M X Q₀ H N : ℕ}
    (hQ : Q₀ ≠ 0) (hdvdM : Q₀ ∣ M) (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ M)
    {E : ℕ → ℝ}
    (hE_nn : ∀ q ∈ Q₀.divisors.filter Squarefree, 0 ≤ E q)
    (hSW : ∀ q ∈ Q₀.divisors.filter Squarefree, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E q) :
    |arcMainTerm M X oddVonMangoldt (concreteMajorArcs M Q₀ H) N -
        truncatedSingularSeries Q₀ N * archimedeanKernelIntegral M X H N| ≤
      ∑ q ∈ Q₀.divisors.filter Squarefree, majorArcModulusHarmonicError M X H E q := by
  have hQ_pos : 0 < Q₀ := Nat.pos_of_ne_zero hQ
  have h2H_le_M : 2 * H ≤ M := by
    have h1 : 1 * (2 * H + 1) ≤ Q₀ * (2 * H + 1) := Nat.mul_le_mul_right _ hQ_pos
    omega
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  rw [← majorArcModelMainTerm_eq_singularSeries_mul_archimedean hM_pos hQ hdvdM]
  unfold arcMainTerm arcComplexSum majorArcModelMainTerm
  rw [sum_concreteMajorArcs_eq hQ hdvdM hsep]
  have htriples_expand :
      ∑ t ∈ majorArcTriples Q₀ H,
        (majorArcLocalModel M X t.1 t.2.2) ^ 2 *
          eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) =
      ∑ q ∈ Q₀.divisors.filter Squarefree,
        ∑ a ∈ (range q).filter q.Coprime,
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (majorArcLocalModel M X q h) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) := by
    unfold majorArcTriples
    rw [sum_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [sum_biUnion]
      · refine sum_congr rfl fun a _ => ?_
        rw [sum_image]
        intro h₁ _ h₂ _ heq
        exact (Prod.mk.inj (Prod.mk.inj heq).2).2
      · intro a₁ _ a₂ _ hne s hs₁ hs₂ t ht
        rcases mem_image.mp (hs₁ ht) with ⟨h₁, _, heq₁⟩
        rcases mem_image.mp (hs₂ ht) with ⟨h₂, _, heq₂⟩
        rw [← heq₁] at heq₂
        exact (hne (Prod.mk.inj (Prod.mk.inj heq₂).2).1.symm).elim
    · intro q₁ _ q₂ _ hne s hs₁ hs₂ t ht
      have h1 := hs₁ ht
      have h2 := hs₂ ht
      simp only [mem_biUnion, mem_image] at h1 h2
      rcases h1 with ⟨a₁, _, h₁, _, rfl⟩
      rcases h2 with ⟨a₂, _, h₂, _, heq⟩
      exact (hne (Prod.mk.inj heq).1.symm).elim
  rw [htriples_expand, ← Complex.sub_re, ← mul_sub, ← sum_sub_distrib]
  calc
    |((1 / (M : ℂ)) * ∑ q ∈ Q₀.divisors.filter Squarefree,
        (∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) -
          ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (majorArcLocalModel M X q h) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))))).re|
        ≤ ‖(1 / (M : ℂ)) * ∑ q ∈ Q₀.divisors.filter Squarefree,
            (∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              ((expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                (majorArcLocalModel M X q h) ^ 2) *
                eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))))‖ := by
          have hrew :
              (∑ q ∈ Q₀.divisors.filter Squarefree,
                (∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                    (expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 *
                      eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) -
                  ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                    (majorArcLocalModel M X q h) ^ 2 *
                      eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))))) =
              ∑ q ∈ Q₀.divisors.filter Squarefree,
                (∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                  ((expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                    (majorArcLocalModel M X q h) ^ 2) *
                    eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ)))) := by
            refine sum_congr rfl fun q _ => ?_
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun a _ => ?_
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun h _ => (sub_mul _ _ _).symm
          rw [hrew]
          exact Complex.abs_re_le_norm _
    _ ≤ ∑ q ∈ Q₀.divisors.filter Squarefree, majorArcModulusHarmonicError M X H E q := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have h1 :
              (1 / (M : ℝ)) *
                ‖∑ q ∈ Q₀.divisors.filter Squarefree,
                  ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                    ((expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                      (majorArcLocalModel M X q h) ^ 2) *
                      eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ)))‖ ≤
              ∑ q ∈ Q₀.divisors.filter Squarefree,
                (1 / (M : ℝ)) *
                  ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                    ‖((expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                      (majorArcLocalModel M X q h) ^ 2)‖ := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
            refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
            refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
            rw [norm_mul, norm_eChar, mul_one]
          refine h1.trans (sum_le_sum fun q hq => ?_)
          rcases mem_filter.mp hq with ⟨hq_div, hsq⟩
          have hq_dvd_Q : q ∣ Q₀ := (Nat.mem_divisors.mp hq_div).1
          have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd_Q hQ_pos
          have hq_dvd_M : q ∣ M := dvd_trans hq_dvd_Q hdvdM
          have hEq_nn : 0 ≤ E q := hE_nn q hq
          set A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
            (q.totient : ℝ) * E q
          set B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E q * ((X - 1 : ℕ) : ℝ) / (M : ℝ)
          have hlog_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
            by_cases hX1 : X ≤ 1
            · have h0 : X - 1 = 0 := by omega
              rw [h0, Nat.cast_zero, Real.log_zero]
            · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X - 1))
          have hA_nn : 0 ≤ A_q := by dsimp [A_q]; positivity
          have hB_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
          have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
            exact_mod_cast (Nat.totient_pos.mpr hq_pos)
          have hpt : ∀ a ∈ (range q).filter q.Coprime, ∀ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                (majorArcLocalModel M X q h) ^ 2‖ ≤
              (A_q + B_q * (H : ℝ)) ^ 2 +
                (2 / (q.totient : ℝ)) *
                  (A_q * ‖flatExpSum M X h‖ +
                    B_q * (((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖)) := by
            intro a ha h hh
            have hcop_a : q.Coprime a := (mem_filter.mp ha).2
            set Err := oddMajorArcPointError M X q a h
            set Loc := majorArcLocalModel M X q h
            have hexp_eq : expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) = Loc + Err := by
              dsimp [Err, Loc, oddMajorArcPointError]; ring
            have hdiff_sq : (Loc + Err) ^ 2 - Loc ^ 2 = Err ^ 2 + 2 * Err * Loc := by ring
            rw [hexp_eq, hdiff_sq]
            have hErr_le : ‖Err‖ ≤ A_q + B_q * ((|h| : ℤ) : ℝ) := by
              have h0 := norm_oddMajorArcPointError_le_oddPrimeCountAP
                hM_pos hq_pos hq_dvd_M hcop_a h hEq_nn (hSW q hq)
              have hr : ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
                  (q.totient : ℝ) * E q *
                    (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) =
                  A_q + B_q * ((|h| : ℤ) : ℝ) := by
                dsimp [A_q, B_q]; ring
              exact h0.trans_eq hr
            have habs_h : ((|h| : ℤ) : ℝ) ≤ (H : ℝ) := by
              rcases mem_Icc.mp hh with ⟨h1, h2⟩
              exact_mod_cast (abs_le.mpr ⟨h1, h2⟩)
            have hErr_H : ‖Err‖ ≤ A_q + B_q * (H : ℝ) :=
              hErr_le.trans (by linarith [mul_le_mul_of_nonneg_left habs_h hB_nn])
            have hLoc_eq : ‖Loc‖ = ‖flatExpSum M X h‖ / (q.totient : ℝ) :=
              norm_majorArcLocalModel_eq hq_pos hsq h
            calc
              ‖Err ^ 2 + 2 * Err * Loc‖
                  ≤ ‖Err ^ 2‖ + ‖2 * Err * Loc‖ := norm_add_le _ _
              _ = ‖Err‖ ^ 2 + 2 * ‖Err‖ * ‖Loc‖ := by
                    rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat]
              _ ≤ (A_q + B_q * (H : ℝ)) ^ 2 +
                    2 * (A_q + B_q * ((|h| : ℤ) : ℝ)) * (‖flatExpSum M X h‖ / (q.totient : ℝ)) := by
                    have hsq_le : ‖Err‖ ^ 2 ≤ (A_q + B_q * (H : ℝ)) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) hErr_H 2
                    have hlin_le : 2 * ‖Err‖ * ‖Loc‖ ≤
                        2 * (A_q + B_q * ((|h| : ℤ) : ℝ)) *
                          (‖flatExpSum M X h‖ / (q.totient : ℝ)) := by
                      rw [← hLoc_eq]
                      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Loc)
                    linarith
              _ = (A_q + B_q * (H : ℝ)) ^ 2 +
                    (2 / (q.totient : ℝ)) *
                      (A_q * ‖flatExpSum M X h‖ +
                        B_q * (((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖)) := by ring
          have hcard_a : ((range q).filter q.Coprime).card = q.totient :=
            (Nat.totient_eq_card_coprime q).symm
          have hcard_h : ((Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) = ((2 * H + 1 : ℕ) : ℝ) := by
            rw [Int.card_Icc]
            have hz : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by omega
            rw [hz, Int.toNat_natCast]
          have hsum_a :
              ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                  (majorArcLocalModel M X q h) ^ 2‖ ≤
              (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                2 * A_q * (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖) +
                2 * B_q * (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                  ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖) := by
            calc
              ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                  ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                    (majorArcLocalModel M X q h) ^ 2‖
                  ≤ ∑ _a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                      ((A_q + B_q * (H : ℝ)) ^ 2 +
                        (2 / (q.totient : ℝ)) *
                          (A_q * ‖flatExpSum M X h‖ +
                            B_q * (((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖))) :=
                    sum_le_sum fun a ha => sum_le_sum fun h hh => hpt a ha h hh
              _ = (q.totient : ℝ) *
                    (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                      ((A_q + B_q * (H : ℝ)) ^ 2 +
                        (2 / (q.totient : ℝ)) *
                          (A_q * ‖flatExpSum M X h‖ +
                            B_q * (((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖)))) := by
                    rw [sum_const, hcard_a, nsmul_eq_mul]
              _ = (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                    2 * A_q * (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖) +
                    2 * B_q * (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                      ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖) := by
                    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard_h, ← mul_sum,
                      sum_add_distrib, ← mul_sum, ← mul_sum]
                    field_simp [htot_pos.ne']
                    ring
          have hfl1 := sum_Icc_norm_flatExpSum_le_harmonic (X := X) hM_pos hH h2H_le_M
          have hfl2 := sum_Icc_abs_mul_norm_flatExpSum_le (X := X) hM_pos h2H_le_M
          unfold majorArcModulusHarmonicError
          dsimp only
          have hcomb :
              (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                2 * A_q * (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖) +
                2 * B_q * (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                  ((|h| : ℤ) : ℝ) * ‖flatExpSum M X h‖) ≤
              (q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                2 * A_q * (((X - 1 : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (H : ℝ))) +
                2 * B_q * ((M : ℝ) * (H : ℝ)) := by
            nlinarith [mul_le_mul_of_nonneg_left hfl1 hA_nn, mul_le_mul_of_nonneg_left hfl2 hB_nn]
          calc
            (1 / (M : ℝ)) *
                ∑ a ∈ (range q).filter q.Coprime, ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                  ‖(expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))) ^ 2 -
                    (majorArcLocalModel M X q h) ^ 2‖
                ≤ (1 / (M : ℝ)) *
                    ((q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (A_q + B_q * (H : ℝ)) ^ 2 +
                      2 * A_q * (((X - 1 : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (H : ℝ))) +
                      2 * B_q * ((M : ℝ) * (H : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hsum_a.trans hcomb) (by positivity)
            _ = ((q.totient : ℝ) * ((2 * H + 1 : ℕ) : ℝ) / (M : ℝ)) * (A_q + B_q * (H : ℝ)) ^ 2 +
                  2 * A_q * (((X - 1 : ℕ) : ℝ) / (M : ℝ) + 1 + Real.log (H : ℝ)) +
                  2 * B_q * (H : ℝ) := by
                  field_simp [hMR_pos.ne']
                  ring

/-- Exact evaluation `𝔖_2(2m) = 2` for every `m : ℕ` (since `q = 1` and `q = 2` each contribute `+1`
at any even integer `2 * m`). -/
theorem truncatedSingularSeries_two_two_mul (m : ℕ) :
    truncatedSingularSeries 2 (2 * m) = 2 := by
  rw [truncatedSingularSeries_eq_euler_prod (by decide : (2 : ℕ) ≠ 0) (2 * m)]
  have hpf : (2 : ℕ).primeFactors = {2} := by
    rw [Nat.Prime.primeFactors Nat.prime_two]
  rw [hpf, prod_singleton, ramanujanSum_prime Nat.prime_two]
  have hdvd : 2 ∣ 2 * m := dvd_mul_right 2 m
  simp [hdvd]
  norm_num

/-- **Upgraded Per-Modulus `(q, h)`-Harmonic + Half-Spectrum Signed-Phase Goldbach Criterion**:
replaces the uniform-`ε` blowup in `goldbachPartition_of_primeCountAP_and_halfSpectrumPhase` with
`∑_{q ∣ Q₀, Squarefree q} majorArcModulusHarmonicError (2 * K) X H E q`. -/
theorem goldbachPartition_of_perModulusAP_and_halfSpectrumPhase {K X Q₀ H m : ℕ}
    (hX : 2 ≤ X) (hXK : X ≤ K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K)
    (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ 2 * K)
    (hm3 : 3 ≤ m) (hmI : 2 * m ∈ Icc 1 X)
    (harch_nn : ((2 * K : ℕ) : ℝ) / (2 * (H : ℝ)) ≤ ((2 * m - 1 : ℕ) : ℝ))
    {E : ℕ → ℝ}
    (hE_nn : ∀ q ∈ Q₀.divisors.filter Squarefree, 0 ≤ E q)
    (hSW : ∀ q ∈ Q₀.divisors.filter Squarefree, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E q)
    (hphase :
      (1 / (K : ℝ)) *
          (∑ r ∈ range K \ concreteMajorArcs (2 * K) Q₀ H,
            (ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2)) +
        (∑ q ∈ Q₀.divisors.filter Squarefree, majorArcModulusHarmonicError (2 * K) X H E q) +
        2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) <
      (5 / 4 : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - ((2 * K : ℕ) : ℝ) / (2 * (H : ℝ)))) :
    GoldbachPartition (2 * m) := by
  have hK_pos : 0 < K := by omega
  have h2K_pos : 0 < 2 * K := by omega
  have h2H1_le : 2 * H + 1 ≤ 2 * K := by
    have h1 : 1 * (2 * H + 1) ≤ Q₀ * (2 * H + 1) :=
      Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hQ)
    omega
  have harch := archimedeanKernelIntegral_ge (by omega : 1 ≤ X) (by omega : 2 * X ≤ 2 * K)
    hH h2H1_le hmI
  have hss := five_fourths_le_truncatedSingularSeries_two_mul hQ hQ_even m
  have hlow_nn : 0 ≤ ((2 * m - 1 : ℕ) : ℝ) - ((2 * K : ℕ) : ℝ) / (2 * (H : ℝ)) := by linarith
  have hprod_ge :
      (5 / 4 : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - ((2 * K : ℕ) : ℝ) / (2 * (H : ℝ))) ≤
        truncatedSingularSeries Q₀ (2 * m) * archimedeanKernelIntegral (2 * K) X H (2 * m) :=
    mul_le_mul hss harch hlow_nn (by linarith)
  have habs := abs_arcMainTerm_sub_singularSeries_mul_archimedean_le_harmonic
    (M := 2 * K) (N := 2 * m) hQ (dvd_trans hQK ⟨2, by ring⟩) hH hsep hE_nn hSW
  have hmaj_ge :
      (5 / 4 : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - ((2 * K : ℕ) : ℝ) / (2 * (H : ℝ))) -
        (∑ q ∈ Q₀.divisors.filter Squarefree, majorArcModulusHarmonicError (2 * K) X H E q) ≤
      arcMainTerm (2 * K) X oddVonMangoldt (concreteMajorArcs (2 * K) Q₀ H) (2 * m) := by
    linarith [(abs_le.mp habs).1]
  have hfold := signedMinorArcExcess_oddVonMangoldt_eq_half_spectrum
    hK_pos X m (concreteMajorArcs_half_periodic (H := H) hK_pos hQ hQ_even hQK)
  refine goldbachPartition_of_signedMinorArcExcess_lt
    (M := 2 * K) (by omega : 1 ≤ X) (by omega : 2 * X ≤ 2 * K)
    (concreteMajorArcs_subset_range (Q₀ := Q₀) (H := H) h2K_pos) hm3 hmI ?_
  rw [hfold]
  linarith

/-! ## 3. Small-Range Verification (`n ≤ 1024`) & Unconditional Dyadic Parity Major-Arc Positivity -/

private def goldbachWitnessW0 : List ℕ :=
  [0, 0, 2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3,
   3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11,
   13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5,
   7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3,
   5, 7, 11, 11, 3]

private def goldbachWitnessW1 : List ℕ :=
  [5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3,
   3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7,
   3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3,
   3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3,
   5, 7, 13, 3, 5, 3, 5, 7]

private def goldbachWitnessW2 : List ℕ :=
  [3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3,
   5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11,
   11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5,
   7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5,
   7, 13, 3, 5, 7, 3, 5, 3, 5]

private def goldbachWitnessW3 : List ℕ :=
  [7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11,
   3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3,
   5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7,
   19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5,
   7, 3, 5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3]

private def isPrimeLe1024 (n : ℕ) : Bool :=
  (2 ≤ n) && (n ≤ 1024) &&
    ((n ≤ 2 || n % 2 != 0) &&
     (n ≤ 3 || n % 3 != 0) &&
     (n ≤ 5 || n % 5 != 0) &&
     (n ≤ 7 || n % 7 != 0) &&
     (n ≤ 11 || n % 11 != 0) &&
     (n ≤ 13 || n % 13 != 0) &&
     (n ≤ 17 || n % 17 != 0) &&
     (n ≤ 19 || n % 19 != 0) &&
     (n ≤ 23 || n % 23 != 0) &&
     (n ≤ 29 || n % 29 != 0) &&
     (n ≤ 31 || n % 31 != 0))

private lemma prime_of_isPrimeLe1024 {n : ℕ} (h : isPrimeLe1024 n = true) : Nat.Prime n := by
  unfold isPrimeLe1024 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hn2, hn1024⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩, h31⟩⟩
  by_contra hnp
  have hp_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hp_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hp_ge2 : 2 ≤ n.minFac := hp_prime.two_le
  have hp_lt33 : n.minFac < 33 := by nlinarith
  have hmod0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
  set q := n.minFac
  have hq2 : 2 ≤ q := hp_ge2
  have hq33 : q < 33 := hp_lt33
  interval_cases q
  · rcases h2 with hle | hne <;> omega
  · rcases h3 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · rcases h5 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · rcases h7 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · rcases h11 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · rcases h13 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · rcases h17 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · rcases h19 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · rcases h23 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · rcases h29 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)
  · rcases h31 with hle | hne <;> omega
  · exact absurd hp_prime (by decide)

private def checkGoldbachList1024 : ℕ → List ℕ → Bool
  | _, [] => true
  | m, p :: ps =>
      ((m < 2) || ((p ≤ 2 * m) && isPrimeLe1024 p && isPrimeLe1024 (2 * m - p))) &&
        checkGoldbachList1024 (m + 1) ps

private lemma checkGoldbachList1024_mem :
    ∀ (l : List ℕ) (base idx : ℕ),
      idx < l.length →
      checkGoldbachList1024 base l = true →
      (base + idx < 2) ∨
        (let p := l.getD idx 0
         p ≤ 2 * (base + idx) ∧ isPrimeLe1024 p = true ∧
           isPrimeLe1024 (2 * (base + idx) - p) = true)
  | [], _, _, hlt, _ => by simp at hlt
  | p :: ps, base, 0, _, hchk => by
      unfold checkGoldbachList1024 at hchk
      simp only [Nat.add_zero, List.getD_cons_zero] at hchk ⊢
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, _⟩
      rcases Bool.or_eq_true_iff.mp hhead with hlt2 | hrest
      · exact Or.inl (of_decide_eq_true hlt2)
      · rcases Bool.and_eq_true_iff.mp hrest with ⟨h12, h3⟩
        rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
        exact Or.inr ⟨of_decide_eq_true h1, h2, h3⟩
  | p :: ps, base, idx + 1, hlt, hchk => by
      unfold checkGoldbachList1024 at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨_, htail⟩
      have hlt' : idx < ps.length := by simp at hlt; omega
      have ih := checkGoldbachList1024_mem ps (base + 1) idx hlt' htail
      have hadd : base + 1 + idx = base + (idx + 1) := by omega
      rw [hadd] at ih
      simpa [List.getD_cons_succ] using ih

private theorem goldbachWitnessW0_ok : checkGoldbachList1024 0 goldbachWitnessW0 = true := by
  decide

private theorem goldbachWitnessW1_ok : checkGoldbachList1024 128 goldbachWitnessW1 = true := by
  decide

private theorem goldbachWitnessW2_ok : checkGoldbachList1024 256 goldbachWitnessW2 = true := by
  decide

private theorem goldbachWitnessW3_ok : checkGoldbachList1024 384 goldbachWitnessW3 = true := by
  decide

/-- **Unconditional Small-Range Binary Goldbach Verification (`2 < n ≤ 1024`)**:
every even integer `2 < n ≤ 1024` is a sum of two primes. -/
theorem goldbachPartition_of_even_le_1024 {n : ℕ} (hn : n ≤ 1024) (hgt2 : 2 < n)
    (heven : Even n) : GoldbachPartition n := by
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by ring
  rw [h2m] at hn hgt2 ⊢
  have hblk :
      ∀ (l : List ℕ) (base : ℕ),
        base ≤ m → m - base < l.length →
        checkGoldbachList1024 base l = true →
        GoldbachPartition (2 * m) := by
    intro l base hbm hlt hchk
    have heq : base + (m - base) = m := by omega
    rcases checkGoldbachList1024_mem l base (m - base) hlt hchk with hlt2 | hok
    · omega
    · rw [heq] at hok
      rcases hok with ⟨_, hp, hqp⟩
      exact ⟨l.getD (m - base) 0, 2 * m - l.getD (m - base) 0,
        prime_of_isPrimeLe1024 hp, prime_of_isPrimeLe1024 hqp, by omega⟩
  by_cases h1 : m < 128
  · exact hblk goldbachWitnessW0 0 (by omega)
      (by have : goldbachWitnessW0.length = 128 := rfl; omega) goldbachWitnessW0_ok
  · by_cases h2 : m < 256
    · exact hblk goldbachWitnessW1 128 (by omega)
        (by have : goldbachWitnessW1.length = 128 := rfl; omega) goldbachWitnessW1_ok
    · by_cases h3 : m < 384
      · exact hblk goldbachWitnessW2 256 (by omega)
          (by have : goldbachWitnessW2.length = 128 := rfl; omega) goldbachWitnessW2_ok
      · exact hblk goldbachWitnessW3 384 (by omega)
          (by have : goldbachWitnessW3.length = 129 := rfl; omega) goldbachWitnessW3_ok

/-- **Refined Unconditional Odd Proper-Prime-Power Decomposition**:
separating even prime-power exponents `p^(2j) = (p^j)^2 ≤ N - 1` (all captured once inside
`ψ(⌊√(N - 1)⌋)`) from odd prime-power exponents `p^(2j + 1) ≤ N - 1` (`1 ≤ j ≤ (⌊log₃(N - 1)⌋ - 1) / 2`,
each with `p ≤ c` whenever `N - 1 < (c + 1)^3`) bounds
`oddProperPrimePowSum N ≤ ψ(⌊√(N - 1)⌋) + (((Nat.log 3 (N - 1) - 1) / 2 : ℕ) : ℝ) * ψ(c)`. -/
theorem oddProperPrimePowSum_le_psi_sqrt_add_odd_cbrt (N c : ℕ)
    (hc : N - 1 < (c + 1) ^ 3) :
    oddProperPrimePowSum N ≤
      Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) +
        (((Nat.log 3 (N - 1) - 1) / 2 : ℕ) : ℝ) * Chebyshev.psi (c : ℝ) := by
  by_cases hN1 : N ≤ 1
  · have h0 : N - 1 = 0 := by omega
    unfold oddProperPrimePowSum
    rw [h0]; simp
  · have hN1_ne : N - 1 ≠ 0 := by omega
    classical
    let S_nz := (Icc 1 (N - 1)).filter (fun a => Nat.Coprime a 2 ∧ ¬ Nat.Prime a ∧ Λ a ≠ 0)
    have heq_nz : oddProperPrimePowSum N = ∑ a ∈ S_nz, Λ a := by
      unfold oddProperPrimePowSum
      symm
      refine sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
      · rcases mem_filter.mp ha with ⟨haI, hc2, hnp, _⟩
        exact mem_filter.mpr ⟨haI, hc2, hnp⟩
      · rcases mem_filter.mp ha with ⟨haI, hc2, hnp⟩
        by_contra hne
        exact hnot (mem_filter.mpr ⟨haI, hc2, hnp, hne⟩)
    rw [heq_nz, ← sum_filter_add_sum_filter_not S_nz IsSquare]
    refine add_le_add ?_ ?_
    · -- Even-exponent prime powers (`IsSquare a`) inject via `Nat.sqrt` into `Icc 1 (Nat.sqrt (N - 1))`.
      let S_ev := S_nz.filter IsSquare
      have hsq_eq : ∀ a ∈ S_ev, Nat.sqrt a * Nat.sqrt a = a ∧ Λ (Nat.sqrt a) = Λ a := by
        intro a ha
        rcases mem_filter.mp ha with ⟨ha_nz, ⟨r, rfl⟩⟩
        have hsr : Nat.sqrt (r * r) = r := Nat.sqrt_eq r
        rw [hsr]
        refine ⟨rfl, ?_⟩
        rcases mem_filter.mp ha_nz with ⟨haI, _, _, hΛ⟩
        have hr2_ge1 : 1 ≤ r * r := (mem_Icc.mp haI).1
        rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
        rcases hΛ with ⟨p, k, hp, hk1, hpk⟩
        have hr_ne0 : r ≠ 0 := by
          intro hr0; subst hr0; omega
        have hr_gt1 : 1 < r := by
          by_contra hle1
          have hr1 : r = 1 := by omega
          subst hr1
          have h1lt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          omega
        -- `r ∣ p ^ k`, so `(Nat.dvd_prime_pow hp).mp` gives `r = p ^ j` (`j ≥ 1`).
        have hr_dvd : r ∣ p ^ k := ⟨r, hpk⟩
        rcases (Nat.dvd_prime_pow hp).mp hr_dvd with ⟨j, _, hrpj⟩
        have hj1 : 1 ≤ j := by
          by_contra hj0
          have h0 : j = 0 := by omega
          subst h0; simp at hrpj; omega
        rw [← hpk, hrpj, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_pow (by omega)]
      have hinj_sqrt : Set.InjOn Nat.sqrt (S_ev : Set ℕ) := by
        intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (hsq_eq a₁ ha₁).1
        have h2 := (hsq_eq a₂ ha₂).1
        rw [← h1, ← h2, heq]
      have himg_sub : S_ev.image Nat.sqrt ⊆ Icc 0 (Nat.sqrt (N - 1)) := by
        intro r hr
        rcases mem_image.mp hr with ⟨a, ha, rfl⟩
        have haN : a ≤ N - 1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
        exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.sqrt_le_sqrt haN⟩
      calc
        ∑ a ∈ S_ev, Λ a
            = ∑ a ∈ S_ev, Λ (Nat.sqrt a) :=
              sum_congr rfl fun a ha => (hsq_eq a ha).2.symm
        _ = ∑ r ∈ S_ev.image Nat.sqrt, Λ r := (sum_image hinj_sqrt).symm
        _ ≤ ∑ r ∈ Icc 0 (Nat.sqrt (N - 1)), Λ r :=
              sum_le_sum_of_subset_of_nonneg himg_sub
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
              rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    · -- Odd-exponent prime powers (`¬ IsSquare a`): `a = p ^ (2 * j + 1)` with `1 ≤ j ≤ (L3 - 1) / 2`, `p ≤ c`.
      let S_od := S_nz.filter (fun a => ¬ IsSquare a)
      let P_c := (Icc 1 c).filter Nat.Prime
      let J_set := Icc 1 ((Nat.log 3 (N - 1) - 1) / 2)
      have hsub_od : S_od ⊆ (P_c ×ˢ J_set).image (fun pj : ℕ × ℕ => pj.1 ^ (2 * pj.2 + 1)) := by
        intro a ha
        rcases mem_filter.mp ha with ⟨ha_nz, hnsq⟩
        rcases mem_filter.mp ha_nz with ⟨haI, hcop, hnp, hΛ⟩
        rcases mem_Icc.mp haI with ⟨_, haN⟩
        rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
        rcases hΛ with ⟨p, k, hp, hk1, hpk⟩
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk_eq : k = 1 := by omega
          subst hk_eq; rw [pow_one] at hpk; exact hnp (hpk ▸ hp)
        have hk_odd : k % 2 = 1 := by
          by_contra hmod
          have hev : k = 2 * (k / 2) := by omega
          apply hnsq
          refine ⟨p ^ (k / 2), ?_⟩
          rw [← hpk, ← pow_add, ← two_mul, ← hev]
        set j : ℕ := (k - 1) / 2
        have hkj : k = 2 * j + 1 := by omega
        have hj1 : 1 ≤ j := by omega
        have hp_ne2 : p ≠ 2 := by
          intro hp2; subst hp2
          have h2a : 2 ∣ a := hpk ▸ dvd_pow_self 2 (by omega)
          have h21 : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h2a dvd_rfl
          rw [hcop.gcd_eq_one] at h21; norm_num at h21
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hk_le_L3 : k ≤ Nat.log 3 (N - 1) := by
          refine (Nat.le_log_iff_pow_le (by decide) hN1_ne).mpr ?_
          calc
            3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp3 k
            _ = a := hpk
            _ ≤ N - 1 := haN
        have hj_le : j ≤ (Nat.log 3 (N - 1) - 1) / 2 := by omega
        have hp_le_c : p ≤ c := by
          have hp3_le : p ^ 3 < (c + 1) ^ 3 := by
            calc
              p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ k)
              _ = a := hpk
              _ ≤ N - 1 := haN
              _ < (c + 1) ^ 3 := hc
          by_contra hgt
          have hc1_le : c + 1 ≤ p := by omega
          have : (c + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hc1_le 3
          omega
        exact mem_image.mpr ⟨(p, j),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hp_le_c⟩, hp⟩,
            mem_Icc.mpr ⟨hj1, hj_le⟩⟩, by rw [← hkj, hpk]⟩
      calc
        ∑ a ∈ S_od, Λ a
            ≤ ∑ a ∈ (P_c ×ˢ J_set).image (fun pj : ℕ × ℕ => pj.1 ^ (2 * pj.2 + 1)), Λ a :=
              sum_le_sum_of_subset_of_nonneg hsub_od
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ ∑ pj ∈ P_c ×ˢ J_set, Λ (pj.1 ^ (2 * pj.2 + 1)) :=
              sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ = ∑ pj ∈ P_c ×ˢ J_set, Λ pj.1 :=
              sum_congr rfl fun pj _ => ArithmeticFunction.vonMangoldt_apply_pow (by omega)
        _ = (J_set.card : ℝ) * (∑ p ∈ P_c, Λ p) := by
              rw [sum_product]
              simp only [sum_const, nsmul_eq_mul]
              rw [← mul_sum]
        _ = (((Nat.log 3 (N - 1) - 1) / 2 : ℕ) : ℝ) * (∑ p ∈ P_c, Λ p) := by
              dsimp [J_set]
              rw [Nat.card_Icc, add_tsub_cancel_right]
        _ ≤ (((Nat.log 3 (N - 1) - 1) / 2 : ℕ) : ℝ) * Chebyshev.psi (c : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
              refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp (mem_filter.mp hp).1).2⟩

private def expLe255 (p n : ℕ) : ℕ :=
  if p ^ 7 ≤ n then 7
  else if p ^ 6 ≤ n then 6
  else if p ^ 5 ≤ n then 5
  else if p ^ 4 ≤ n then 4
  else if p ^ 3 ≤ n then 3
  else if p ^ 2 ≤ n then 2
  else 1

private lemma log_le_expLe255 {p n : ℕ} (hp : 2 ≤ p) (hn : n < 256) :
    p.log n ≤ expLe255 p n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [expLe255]
  · have hlt8 : p.log n < 8 := by
      refine (Nat.log_lt_iff_lt_pow (by omega) hn0).mpr ?_
      calc n < 256 := hn
        _ = 2 ^ 8 := by decide
        _ ≤ p ^ 8 := Nat.pow_le_pow_left hp 8
    have hpow : p ^ p.log n ≤ n := Nat.pow_log_le_self p hn0
    unfold expLe255
    have hk : p.log n ≤ 7 := by omega
    interval_cases p.log n <;> (split_ifs <;> omega)

private def primes256List : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private def fastPrimePowProd (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => (if p ≤ n then p ^ expLe255 p n else 1) * fastPrimePowProd n ps

private def checkFastPrimePowRange : ℕ → ℕ → Bool
  | _, 0 => true
  | base, k + 1 =>
      (fastPrimePowProd base primes256List ≤ 3 ^ base) &&
        checkFastPrimePowRange (base + 1) k

private lemma checkFastPrimePowRange_ok0 : checkFastPrimePowRange 0 32 = true := by decide
private lemma checkFastPrimePowRange_ok1 : checkFastPrimePowRange 32 32 = true := by decide
private lemma checkFastPrimePowRange_ok2 : checkFastPrimePowRange 64 32 = true := by decide
private lemma checkFastPrimePowRange_ok3 : checkFastPrimePowRange 96 32 = true := by decide
private lemma checkFastPrimePowRange_ok4 : checkFastPrimePowRange 128 32 = true := by decide
private lemma checkFastPrimePowRange_ok5 : checkFastPrimePowRange 160 32 = true := by decide
private lemma checkFastPrimePowRange_ok6 : checkFastPrimePowRange 192 32 = true := by decide
private lemma checkFastPrimePowRange_ok7 : checkFastPrimePowRange 224 32 = true := by decide

private lemma checkFastPrimePowRange_mem :
    ∀ (base k idx : ℕ),
      idx < k →
      checkFastPrimePowRange base k = true →
      fastPrimePowProd (base + idx) primes256List ≤ 3 ^ (base + idx)
  | _, 0, _, hlt, _ => by omega
  | base, _ + 1, 0, _, hchk => by
      unfold checkFastPrimePowRange at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, _⟩
      simpa using of_decide_eq_true hhead
  | base, k + 1, idx + 1, hlt, hchk => by
      unfold checkFastPrimePowRange at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨_, htail⟩
      have ih := checkFastPrimePowRange_mem (base + 1) k idx (by omega) htail
      have hadd : base + 1 + idx = base + (idx + 1) := by omega
      rwa [hadd] at ih

private lemma primes256List_nodup : primes256List.Nodup := by
  decide

private lemma isPrimeLe1024_of_prime_lt_256 {p : ℕ} (hp : p.Prime) (hlt : p < 256) :
    isPrimeLe1024 p = true := by
  have hnd : ∀ q : ℕ, q.Prime → (p ≤ q ∨ p % q ≠ 0) := by
    intro q hq
    by_cases hle : p ≤ q
    · exact Or.inl hle
    · refine Or.inr fun hmod => ?_
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
      · exact hq.ne_one h1
      · omega
  unfold isPrimeLe1024
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨hp.two_le, by omega⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · exact hnd 2 (by decide)
  · exact hnd 3 (by decide)
  · exact hnd 5 (by decide)
  · exact hnd 7 (by decide)
  · exact hnd 11 (by decide)
  · exact hnd 13 (by decide)
  · exact hnd 17 (by decide)
  · exact hnd 19 (by decide)
  · exact hnd 23 (by decide)
  · exact hnd 29 (by decide)
  · exact hnd 31 (by decide)

private lemma mem_primes256List_lo :
    ∀ n : Fin 64, isPrimeLe1024 n.1 = true → n.1 ∈ primes256List := by decide

private lemma mem_primes256List_m1 :
    ∀ n : Fin 64, isPrimeLe1024 (n.1 + 64) = true → n.1 + 64 ∈ primes256List := by decide

private lemma mem_primes256List_m2 :
    ∀ n : Fin 64, isPrimeLe1024 (n.1 + 128) = true → n.1 + 128 ∈ primes256List := by decide

private lemma mem_primes256List_hi :
    ∀ n : Fin 64, isPrimeLe1024 (n.1 + 192) = true → n.1 + 192 ∈ primes256List := by decide

private lemma mem_primes256List_of_isPrimeLe1024 {p : ℕ} (hp : p < 256)
    (h : isPrimeLe1024 p = true) : p ∈ primes256List := by
  by_cases h1 : p < 64
  · exact mem_primes256List_lo ⟨p, h1⟩ h
  · by_cases h2 : p < 128
    · have heq : (p - 64) + 64 = p := by omega
      exact heq ▸ mem_primes256List_m1 ⟨p - 64, by omega⟩ (heq.symm ▸ h)
    · by_cases h3 : p < 192
      · have heq : (p - 128) + 128 = p := by omega
        exact heq ▸ mem_primes256List_m2 ⟨p - 128, by omega⟩ (heq.symm ▸ h)
      · have heq : (p - 192) + 192 = p := by omega
        exact heq ▸ mem_primes256List_hi ⟨p - 192, by omega⟩ (heq.symm ▸ h)

private lemma fastPrimePowProd_eq_prod (n : ℕ) :
    ∀ l : List ℕ, l.Nodup →
      fastPrimePowProd n l = ∏ p ∈ l.toFinset, (if p ≤ n then p ^ expLe255 p n else 1)
  | [], _ => by simp [fastPrimePowProd]
  | p :: ps, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_ps⟩
      simp only [fastPrimePowProd, List.toFinset_cons]
      rw [prod_insert (by simpa using hnot), fastPrimePowProd_eq_prod n ps hnd_ps]

private lemma lcmUpto_lt_256_le {n : ℕ} (hn : n < 256) :
    Nat.lcmUpto n ≤ 3 ^ n := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  have hsub : Nat.primesLE n ⊆ primes256List.toFinset := by
    intro p hp
    rw [List.mem_toFinset]
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hple : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    exact mem_primes256List_of_isPrimeLe1024 (by omega)
      (isPrimeLe1024_of_prime_lt_256 hpr (by omega))
  have hprod_le :
      ∏ p ∈ Nat.primesLE n, p ^ p.log n ≤ fastPrimePowProd n primes256List := by
    rw [fastPrimePowProd_eq_prod n primes256List primes256List_nodup]
    calc
      ∏ p ∈ Nat.primesLE n, p ^ p.log n
          ≤ ∏ p ∈ Nat.primesLE n, (if p ≤ n then p ^ expLe255 p n else 1) := by
            refine prod_le_prod fun p hp => ?_
            have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
            have hple : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
            simp only [hple, ↓reduceIte]
            exact Nat.pow_le_pow_right hpr.pos (log_le_expLe255 hpr.two_le hn)
      _ ≤ ∏ p ∈ primes256List.toFinset, (if p ≤ n then p ^ expLe255 p n else 1) :=
            prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => by
              split_ifs with h
              · have hp_mem : p ∈ primes256List := by simpa using hp
                have hp_pos : 0 < p := by
                  by_contra h0
                  have : p = 0 := by omega
                  subst this
                  exact absurd hp_mem (by decide)
                exact Nat.one_le_pow _ _ hp_pos
              · exact le_rfl)
  refine hprod_le.trans ?_
  have hstep : ∀ (base : ℕ), base ≤ n → n < base + 32 →
      checkFastPrimePowRange base 32 = true →
      fastPrimePowProd n primes256List ≤ 3 ^ n := by
    intro base hb1 hb2 hchk
    have h := checkFastPrimePowRange_mem base 32 (n - base) (by omega) hchk
    have heq : base + (n - base) = n := by omega
    rwa [heq] at h
  by_cases h1 : n < 32
  · exact hstep 0 (by omega) (by omega) checkFastPrimePowRange_ok0
  · by_cases h2 : n < 64
    · exact hstep 32 (by omega) (by omega) checkFastPrimePowRange_ok1
    · by_cases h3 : n < 96
      · exact hstep 64 (by omega) (by omega) checkFastPrimePowRange_ok2
      · by_cases h4 : n < 128
        · exact hstep 96 (by omega) (by omega) checkFastPrimePowRange_ok3
        · by_cases h5 : n < 160
          · exact hstep 128 (by omega) (by omega) checkFastPrimePowRange_ok4
          · by_cases h6 : n < 192
            · exact hstep 160 (by omega) (by omega) checkFastPrimePowRange_ok5
            · by_cases h7 : n < 224
              · exact hstep 192 (by omega) (by omega) checkFastPrimePowRange_ok6
              · exact hstep 224 (by omega) (by omega) checkFastPrimePowRange_ok7

private lemma log_three_le_eleven_tenths : Real.log 3 ≤ 11 / 10 := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (3 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 11 := by
    calc
      (3 : ℝ) ^ 10 ≤ (2718 / 1000 : ℝ) ^ 11 := by norm_num
      _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) he 11
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma psi_nat_le_eleven_tenths {n : ℕ} (hn : n < 256) :
    Chebyshev.psi (n : ℝ) ≤ (11 / 10 : ℝ) * (n : ℝ) := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have hnat : ((Nat.lcmUpto n : ℝ)) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast lcmUpto_lt_256_le hn
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos n)) hnat
  rw [Real.log_pow] at hlog
  linarith [mul_le_mul_of_nonneg_left log_three_le_eleven_tenths (Nat.cast_nonneg (α := ℝ) n)]

private lemma chebyshevConst_le_1147 : chebyshevConst ≤ 1147 / 1000 := by
  have hth := chebyshev_theta_error_bounds (Q := 15500) le_rfl
  have h1 := hth.1 15500 (by norm_num) le_rfl
  have h2 := hth.2 15500 (by norm_num) le_rfl
  linarith

private lemma sub_one_le_quartic (v : ℝ) : v - 1 ≤ (27 / 256 : ℝ) * v ^ 4 := by
  have hid : (27 : ℝ) * v ^ 4 - 256 * (v - 1) =
      (3 * v - 4) ^ 2 * (3 * (v + 4 / 3) ^ 2 + 32 / 3) := by ring
  have hnn : 0 ≤ (3 * v - 4) ^ 2 * (3 * (v + 4 / 3) ^ 2 + 32 / 3) := by positivity
  linarith

/-- Uniform unconditional linear bound `ψ(n) ≤ (15 / 8) * n` valid for **every** `n : ℕ`. -/
theorem chebyshev_psi_nat_le_fifteen_eighths (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ (15 / 8 : ℝ) * (n : ℝ) := by
  by_cases hn256 : n < 256
  · have h1 := psi_nat_le_eleven_tenths hn256
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · have hn_ge : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 256 ≤ n)
    have hhi := chebyshev_psi_le (Nat.cast_nonneg n)
    have hc : (6 / 5 : ℝ) * chebyshevConst ≤ 6882 / 5000 := by linarith [chebyshevConst_le_1147]
    set y : ℝ := (n : ℝ) + 1
    have hy_ge : (257 : ℝ) ≤ y := by dsimp [y]; linarith
    set s1 := Real.sqrt y
    set s2 := Real.sqrt s1
    set s3 := Real.sqrt s2
    set w := Real.sqrt s3
    have hw_pos : 0 < w := by
      dsimp [w, s3, s2, s1]
      exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
        (Real.sqrt_pos.mpr (by linarith))))
    have hw2 : w ^ 2 = s3 := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hw4 : w ^ 4 = s2 := by
      calc w ^ 4 = (w ^ 2) ^ 2 := by ring
        _ = s3 ^ 2 := by rw [hw2]
        _ = s2 := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hw8 : w ^ 8 = s1 := by
      calc w ^ 8 = (w ^ 4) ^ 2 := by ring
        _ = s2 ^ 2 := by rw [hw4]
        _ = s1 := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hw16 : w ^ 16 = y := by
      calc w ^ 16 = (w ^ 8) ^ 2 := by ring
        _ = s1 ^ 2 := by rw [hw8]
        _ = y := Real.sq_sqrt (by linarith)
    have hlogy : Real.log y ≤ (27 / 16 : ℝ) * w ^ 4 := by
      have hl : Real.log y = 16 * Real.log w := by
        rw [← hw16, Real.log_pow]; ring
      have hlw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
      have hq := sub_one_le_quartic w
      linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hlog_sq : (Real.log y) ^ 2 ≤ (729 / 256 : ℝ) * w ^ 8 := by
      have hsq := pow_le_pow_left₀ hlog_nn hlogy 2
      have h42 : ((27 / 16 : ℝ) * w ^ 4) ^ 2 = (729 / 256 : ℝ) * w ^ 8 := by ring
      linarith
    have hs1_ge : (16 : ℝ) ≤ s1 := by
      have h1 : (16 : ℝ) ^ 2 ≤ y := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hw8_le : (16 : ℝ) * w ^ 8 ≤ y := by
      rw [hw8, ← hw16]
      have : s1 * s1 = y := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg y]
    have hlin : (6 / 5 : ℝ) * chebyshevConst * (n : ℝ) ≤ (6882 / 5000 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
    dsimp [y] at hw8_le hlog_sq
    linarith

/-- **Exact Parity Major-Arc Formula on `concreteMajorArcs (2 * X) 2 0`**:
for every `X > 0` and every `m : ℕ`,
`arcMainTerm (2 * X) X oddVonMangoldt (concreteMajorArcs (2 * X) 2 0) (2 * m) =
  (oddPrimeCountAP (X - 1) 1 0)^2 / X`. -/
theorem arcMainTerm_parity_eq_sq_div {X : ℕ} (hX : 0 < X) (m : ℕ) :
    arcMainTerm (2 * X) X oddVonMangoldt (concreteMajorArcs (2 * X) 2 0) (2 * m) =
      (oddPrimeCountAP (X - 1) 1 0) ^ 2 / (X : ℝ) := by
  have h2_ne : (2 : ℕ) ≠ 0 := by decide
  have hdvd : 2 ∣ 2 * X := dvd_mul_right 2 X
  have hsep : 2 * (2 * 0 + 1) ≤ 2 * X := by omega
  unfold arcMainTerm arcComplexSum
  rw [sum_concreteMajorArcs_eq h2_ne hdvd hsep]
  have hdiv2 : (2 : ℕ).divisors.filter Squarefree = {1, 2} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, _⟩
      have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd 2, by decide⟩, squarefree_one⟩
      · refine ⟨⟨dvd_rfl, by decide⟩, fun y hy => ?_⟩
        have hle : y * y ≤ 2 := Nat.le_of_dvd (by decide) hy
        have hpos : 0 < y := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hy) (by decide)
        have hy1 : y = 1 := by nlinarith
        subst hy1; exact isUnit_one
  have hcop1 : (range 1).filter (Nat.Coprime 1) = {0} := by decide
  have hcop2 : (range 2).filter (Nat.Coprime 2) = {1} := by decide
  have hIcc0 : Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by decide
  rw [hdiv2, sum_pair (by decide), hcop1, hcop2, sum_singleton, sum_singleton, hIcc0,
    sum_singleton, sum_singleton]
  have hf1 : majorArcFreq (2 * X) (1, 0, 0) = 0 := by
    unfold majorArcFreq modNat; simp
  have hf2 : majorArcFreq (2 * X) (2, 1, 0) = X := by
    unfold majorArcFreq modNat
    dsimp only
    rw [Nat.mul_div_right X (by decide : 0 < 2), one_mul, add_zero,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [hf1, hf2]
  have hexp0 : expSum (2 * X) X oddVonMangoldt 0 = ((oddPrimeCountAP (X - 1) 1 0 : ℝ) : ℂ) := by
    unfold expSum oddPrimeCountAP
    have hfilt : (Icc 1 (X - 1)).filter (fun n => n % 1 = 0) = Icc 1 (X - 1) := by
      ext n; simp [Nat.mod_one]
    rw [hfilt, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    simp [eChar_zero]
  have hexpX : expSum (2 * X) X oddVonMangoldt X = -expSum (2 * X) X oddVonMangoldt 0 := by
    have h := expSum_oddVonMangoldt_add_half hX X 0
    simpa using h
  have he0 : eChar (2 * X) (-(((0 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ))) = 1 := by simp [eChar_zero]
  have heX : eChar (2 * X) (-((X : ℤ) * ((2 * m : ℕ) : ℤ))) = 1 := by
    have harg : -((X : ℤ) * ((2 * m : ℕ) : ℤ)) = 0 + (-(m : ℤ)) * ((2 * X : ℕ) : ℤ) := by
      push_cast; ring
    rw [harg, eChar_add_int_mul (2 * X) (by omega), eChar_zero]
  rw [hexpX, hexp0, he0, heX]
  have hXR : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have hrew :
      (1 / ((2 * X : ℕ) : ℂ)) *
        ((((oddPrimeCountAP (X - 1) 1 0 : ℝ) : ℂ) ^ 2 * 1 +
          (-((oddPrimeCountAP (X - 1) 1 0 : ℝ) : ℂ)) ^ 2 * 1)) =
      (((oddPrimeCountAP (X - 1) 1 0 ^ 2 / (X : ℝ) : ℝ)) : ℂ) := by
    push_cast
    have hXC : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
    field_simp [hXC]
    ring
  rw [hrew, Complex.ofReal_re]

private lemma oddPrimeCountAP_one_zero_lb {X : ℕ} (hX : 31 ≤ X) :
    (921 / 1000 : ℝ) * ((X - 1 : ℕ) : ℝ) - 6 * Real.log (X : ℝ) - 1 ≤
      oddPrimeCountAP (X - 1) 1 0 := by
  have hlo := (oddPrimeCountAP_one_zero_bounds (t := X - 1) (by omega)).1
  have hc := mul_le_mul_of_nonneg_right chebyshevConst_ge (Nat.cast_nonneg (X - 1))
  have hX1_eq : ((X - 1 : ℕ) : ℝ) + 1 = (X : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ X)]; push_cast; ring
  rw [hX1_eq] at hlo
  have hpow2_le : ((2 ^ Nat.log 2 (X - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
    have h1 : 2 ^ Nat.log 2 (X - 1) ≤ X - 1 := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast (h1.trans (by omega : X - 1 ≤ X))
  have hlog2_le : (Nat.log 2 (X - 1) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have hpos : (0 : ℝ) < ((2 ^ Nat.log 2 (X - 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_pos (by decide : 0 < 2))
    have hl := Real.log_le_log hpos hpow2_le
    rwa [Nat.cast_pow, Real.log_pow] at hl
  linarith

private lemma cbrt_witness_of_ge_65537 {X : ℕ} (hX65 : 65537 ≤ X) :
    ∃ c : ℕ, X - 1 < (c + 1) ^ 3 ∧ c ^ 8 ≤ X ^ 3 := by
  let q1 : ℕ := Nat.sqrt X
  let q2 : ℕ := Nat.sqrt (X * q1)
  let c : ℕ := Nat.sqrt q2
  refine ⟨c, ?_, ?_⟩
  · have hq1_ge : 256 ≤ q1 := by
      dsimp [q1]; exact Nat.le_sqrt.mpr (by omega)
    have hq1_gt : X < (q1 + 1) ^ 2 := by
      dsimp [q1]
      have := Nat.lt_succ_sqrt X
      linarith [show (Nat.sqrt X + 1) * (Nat.sqrt X + 1) = (Nat.sqrt X + 1) ^ 2 by ring]
    have hq1_cube : X < q1 ^ 3 := by nlinarith
    have hc2_gt : q2 + 1 ≤ (c + 1) ^ 2 := by
      dsimp [c]; have := Nat.lt_succ_sqrt q2; nlinarith
    have hc4_gt : X * q1 < (c + 1) ^ 4 := by
      have hq2_gt : X * q1 < (q2 + 1) ^ 2 := by
        dsimp [q2]; have := Nat.lt_succ_sqrt (X * q1); nlinarith
      have hpow : (q2 + 1) ^ 2 ≤ ((c + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hc2_gt 2
      have hr : ((c + 1) ^ 2) ^ 2 = (c + 1) ^ 4 := by ring
      omega
    have hc12_gt : X ^ 4 < ((c + 1) ^ 3) ^ 4 := by
      have h1 : X ^ 4 < (X * q1) ^ 3 := by
        have hr1 : X ^ 4 = X ^ 3 * X := by ring
        have hr2 : (X * q1) ^ 3 = X ^ 3 * q1 ^ 3 := by ring
        rw [hr1, hr2]
        exact Nat.mul_lt_mul_of_pos_left hq1_cube (Nat.pow_pos (by omega))
      have h2 : (X * q1) ^ 3 < ((c + 1) ^ 4) ^ 3 := Nat.pow_lt_pow_left hc4_gt (by decide)
      have hr3 : ((c + 1) ^ 4) ^ 3 = ((c + 1) ^ 3) ^ 4 := by ring
      omega
    have hX_lt_c3 : X < (c + 1) ^ 3 := by
      by_contra hle
      have : ((c + 1) ^ 3) ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    omega
  · have hc2_le : c ^ 2 ≤ q2 := by
      dsimp [c]; have := Nat.sqrt_le q2; nlinarith
    have hq2_le : q2 ^ 2 ≤ X * q1 := by
      dsimp [q2]; have := Nat.sqrt_le (X * q1); nlinarith
    have hc4_nat : c ^ 4 ≤ X * q1 := by
      have hp : (c ^ 2) ^ 2 ≤ q2 ^ 2 := Nat.pow_le_pow_left hc2_le 2
      nlinarith [show (c ^ 2) ^ 2 = c ^ 4 by ring]
    have hq1_le_X : q1 ^ 2 ≤ X := by
      dsimp [q1]; have := Nat.sqrt_le X; nlinarith
    have hp : (c ^ 4) ^ 2 ≤ (X * q1) ^ 2 := Nat.pow_le_pow_left hc4_nat 2
    have hmul : X ^ 2 * q1 ^ 2 ≤ X ^ 2 * X := Nat.mul_le_mul_left (X ^ 2) hq1_le_X
    nlinarith [show (c ^ 4) ^ 2 = c ^ 8 by ring,
      show (X * q1) ^ 2 = X ^ 2 * q1 ^ 2 by ring,
      show X ^ 2 * X = X ^ 3 by ring]

private lemma odd_exp_count_le_half_log {X : ℕ} (hX : 2 ≤ X) :
    (((Nat.log 3 (X - 1) - 1) / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
  have h2mul : 2 * ((Nat.log 3 (X - 1) - 1) / 2) ≤ Nat.log 3 (X - 1) := by omega
  have hpow3_le : ((3 ^ Nat.log 3 (X - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
    have h1 : 3 ^ Nat.log 3 (X - 1) ≤ X - 1 := Nat.pow_log_le_self 3 (by omega)
    exact_mod_cast (h1.trans (by omega : X - 1 ≤ X))
  have hl3 := Real.log_le_log
    (by exact_mod_cast (Nat.pow_pos (by decide : 0 < 3))) hpow3_le
  rw [Nat.cast_pow, Real.log_pow] at hl3
  norm_num at hl3
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hL3_le : (Nat.log 3 (X - 1) : ℝ) ≤ Real.log (X : ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog3_ge1).trans hl3
  have h2c : (2 : ℝ) * (((Nat.log 3 (X - 1) - 1) / 2 : ℕ) : ℝ) ≤
      (Nat.log 3 (X - 1) : ℝ) := by exact_mod_cast h2mul
  linarith

private lemma parity_margin_of_ge_65537 {X : ℕ} (hX65 : 65537 ≤ X) :
    (1 / 12 : ℝ) * (X : ℝ) + 2 * oddProperPrimePowSum X * Real.log (X : ℝ) ≤
      (oddPrimeCountAP (X - 1) 1 0) ^ 2 / (X : ℝ) := by
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hpsi_odd_lb := oddPrimeCountAP_one_zero_lb (by omega : 31 ≤ X)
  have hX1_cast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X)]; push_cast; rfl
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, s1 = Real.sqrt (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = Real.sqrt s1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3 : ℝ, s3 = Real.sqrt s2 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ s4 : ℝ, s4 = Real.sqrt s3 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.sqrt s4 := ⟨_, rfl⟩
  have hs1_pos : 0 < s1 := hs1 ▸ Real.sqrt_pos.mpr hXR_pos
  have hs2_pos : 0 < s2 := hs2 ▸ Real.sqrt_pos.mpr hs1_pos
  have hs3_pos : 0 < s3 := hs3 ▸ Real.sqrt_pos.mpr hs2_pos
  have hs4_pos : 0 < s4 := hs4 ▸ Real.sqrt_pos.mpr hs3_pos
  have hv_pos : 0 < v := hv ▸ Real.sqrt_pos.mpr hs4_pos
  have hv2 : v ^ 2 = s4 := by rw [hv]; exact Real.sq_sqrt hs4_pos.le
  have hv4 : v ^ 4 = s3 := by
    calc v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = s4 ^ 2 := by rw [hv2]
      _ = s3 := by rw [hs4]; exact Real.sq_sqrt hs3_pos.le
  have hv8 : v ^ 8 = s2 := by
    calc v ^ 8 = (v ^ 4) ^ 2 := by ring
      _ = s3 ^ 2 := by rw [hv4]
      _ = s2 := by rw [hs3]; exact Real.sq_sqrt hs2_pos.le
  have hv16 : v ^ 16 = s1 := by
    calc v ^ 16 = (v ^ 8) ^ 2 := by ring
      _ = s2 ^ 2 := by rw [hv8]
      _ = s1 := by rw [hs2]; exact Real.sq_sqrt hs1_pos.le
  have hv32 : v ^ 32 = (X : ℝ) := by
    calc v ^ 32 = (v ^ 16) ^ 2 := by ring
      _ = s1 ^ 2 := by rw [hv16]
      _ = (X : ℝ) := by rw [hs1]; exact Real.sq_sqrt hXR_pos.le
  have hv_ge : (7 / 5 : ℝ) ≤ v := by
    by_contra hlt
    push Not at hlt
    have hsq2 : v ^ 2 < 2 := by
      have h1 : v ^ 2 < (7 / 5 : ℝ) ^ 2 := pow_lt_pow_left₀ hlt hv_pos.le (by decide)
      linarith
    have h32 : v ^ 32 < (2 : ℝ) ^ 16 := by
      have hr : v ^ 32 = (v ^ 2) ^ 16 := by ring
      rw [hr]
      exact pow_lt_pow_left₀ hsq2 (by positivity) (by decide)
    rw [hv32] at h32
    have hX_ge : (65537 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX65
    linarith [show (2 : ℝ) ^ 16 = 65536 by norm_num]
  have hv2_ge : (49 / 25 : ℝ) ≤ v ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num) hv_ge 2
    linarith
  have hv4_ge : (19 / 5 : ℝ) ≤ v ^ 4 := by
    have h : ((49 / 25 : ℝ)) ^ 2 ≤ (v ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hv2_ge 2
    have hr : (v ^ 2) ^ 2 = v ^ 4 := by ring
    linarith
  have hv8_ge : (14 : ℝ) ≤ v ^ 8 := by
    have h : ((19 / 5 : ℝ)) ^ 2 ≤ (v ^ 4) ^ 2 := pow_le_pow_left₀ (by norm_num) hv4_ge 2
    have hr : (v ^ 4) ^ 2 = v ^ 8 := by ring
    linarith
  have hv12_ge : (53 : ℝ) ≤ v ^ 12 := by
    have h : (14 : ℝ) * (19 / 5 : ℝ) ≤ v ^ 8 * v ^ 4 :=
      mul_le_mul hv8_ge hv4_ge (by norm_num) (by positivity)
    have hr : v ^ 8 * v ^ 4 = v ^ 12 := by ring
    linarith
  have hv16_ge : (196 : ℝ) ≤ v ^ 16 := by
    have h : (14 : ℝ) ^ 2 ≤ (v ^ 8) ^ 2 := pow_le_pow_left₀ (by norm_num) hv8_ge 2
    have hr : (v ^ 8) ^ 2 = v ^ 16 := by ring
    linarith
  have hv28_ge : (4000 : ℝ) ≤ v ^ 28 := by
    have h : (196 : ℝ) * (53 : ℝ) ≤ v ^ 16 * v ^ 12 :=
      mul_le_mul hv16_ge hv12_ge (by norm_num) (by positivity)
    have hr : v ^ 16 * v ^ 12 = v ^ 28 := by ring
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ (27 / 8 : ℝ) * v ^ 4 := by
    have hl : Real.log (X : ℝ) = 32 * Real.log v := by
      rw [← hv32, Real.log_pow]; norm_num
    have hlv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv_pos
    have hq := sub_one_le_quartic v
    linarith
  obtain ⟨c, hc_lt, hc8_nat⟩ := cbrt_witness_of_ge_65537 hX65
  have hpp1 := oddProperPrimePowSum_le_psi_sqrt_add_odd_cbrt X c hc_lt
  have hpsi_s2 := chebyshev_psi_nat_le_fifteen_eighths (Nat.sqrt (X - 1))
  have hpsi_c := chebyshev_psi_nat_le_fifteen_eighths c
  have hs2_le : ((Nat.sqrt (X - 1) : ℕ) : ℝ) ≤ v ^ 16 := by
    rw [hv16, hs1]
    have h1 : ((Nat.sqrt (X - 1) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) := by
      have hn : Nat.sqrt (X - 1) * Nat.sqrt (X - 1) ≤ X :=
        (Nat.sqrt_le (X - 1)).trans (by omega)
      have hc2 : ((Nat.sqrt (X - 1) * Nat.sqrt (X - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast hn
      simpa [sq] using hc2
    have hsr := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hsr
  have hc_le : (c : ℝ) ≤ v ^ 12 := by
    have hc8_R : (c : ℝ) ^ 8 ≤ (v ^ 12) ^ 8 := by
      have h1 : (c : ℝ) ^ 8 ≤ (X : ℝ) ^ 3 := by exact_mod_cast hc8_nat
      rw [← hv32] at h1
      have hr : (v ^ 32) ^ 3 = (v ^ 12) ^ 8 := by ring
      linarith
    by_contra hgt
    push Not at hgt
    have : (v ^ 12) ^ 8 < (c : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  have hodd_le := odd_exp_count_le_half_log (by omega : 2 ≤ X)
  have hpsi_c_nn : 0 ≤ Chebyshev.psi (c : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hpp_v16 : oddProperPrimePowSum X ≤ (21 / 4 : ℝ) * v ^ 16 := by
    have hm1 : (((Nat.log 3 (X - 1) - 1) / 2 : ℕ) : ℝ) * Chebyshev.psi (c : ℝ) ≤
        ((27 / 16 : ℝ) * v ^ 4) * ((15 / 8 : ℝ) * v ^ 12) := by
      have ho : (((Nat.log 3 (X - 1) - 1) / 2 : ℕ) : ℝ) ≤ (27 / 16 : ℝ) * v ^ 4 := by linarith
      have hpc : Chebyshev.psi (c : ℝ) ≤ (15 / 8 : ℝ) * v ^ 12 := by linarith
      exact mul_le_mul ho hpc hpsi_c_nn (by positivity)
    have hm2 : ((27 / 16 : ℝ) * v ^ 4) * ((15 / 8 : ℝ) * v ^ 12) =
        (405 / 128 : ℝ) * v ^ 16 := by ring
    have hv16_nn : 0 ≤ v ^ 16 := by positivity
    linarith
  have hthresh_v20 : 2 * oddProperPrimePowSum X * Real.log (X : ℝ) ≤ (36 : ℝ) * v ^ 20 := by
    have hm := mul_le_mul hpp_v16 hlogX_le hlogX_nn (by positivity)
    have hr : ((21 / 4 : ℝ) * v ^ 16) * ((27 / 8 : ℝ) * v ^ 4) = (567 / 32 : ℝ) * v ^ 20 := by
      ring
    have hv20_nn : 0 ≤ v ^ 20 := by positivity
    linarith
  have hv20_le : (53 : ℝ) * v ^ 20 ≤ (X : ℝ) := by
    rw [← hv32]
    have hr : v ^ 32 = v ^ 12 * v ^ 20 := by ring
    rw [hr]
    exact mul_le_mul_of_nonneg_right hv12_ge (by positivity)
  have hpsi_lb_X : (9 / 10 : ℝ) * (X : ℝ) ≤ oddPrimeCountAP (X - 1) 1 0 := by
    rw [hX1_cast] at hpsi_odd_lb
    have hv4_le : (4000 : ℝ) * v ^ 4 ≤ (X : ℝ) := by
      rw [← hv32]
      have hr : v ^ 32 = v ^ 28 * v ^ 4 := by ring
      rw [hr]
      exact mul_le_mul_of_nonneg_right hv28_ge (by positivity)
    have hX_ge : (65537 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX65
    linarith
  have hsq_lb : ((9 / 10 : ℝ) * (X : ℝ)) ^ 2 ≤ (oddPrimeCountAP (X - 1) 1 0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpsi_lb_X 2
  rw [le_div_iff₀ hXR_pos]
  nlinarith

/-- **100% Unconditional Dyadic Parity Major-Arc Margin (`X ≥ 2048`, Zero AP Hypotheses)**:
for every integer `X ≥ 2048` and every even target `N ∈ Ioc (X / 2) X`, the parity major-arc main
term on `concreteMajorArcs (2 * X) 2 0 = {0, X}` unconditionally exceeds the odd proper-prime-power
threshold by at least `X / 12`:
`(1 / 12) * X + 2 * oddProperPrimePowSum N * log(N - 9) ≤
  arcMainTerm (2 * X) X oddVonMangoldt (concreteMajorArcs (2 * X) 2 0) N`. -/
theorem arcMainTerm_parity_dyadic_unconditional_margin {X : ℕ} (hX : 2048 ≤ X) :
    ∀ N ∈ Ioc (X / 2) X, Even N →
      (1 / 12 : ℝ) * (X : ℝ) +
          2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm (2 * X) X oddVonMangoldt (concreteMajorArcs (2 * X) 2 0) N := by
  intro N hNIoc hEven
  rcases mem_Ioc.mp hNIoc with ⟨hgt_half, hleX⟩
  rcases hEven with ⟨m, hm_add⟩
  have hN2m : N = 2 * m := by omega
  have hX_pos : 0 < X := by omega
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  rw [hN2m, arcMainTerm_parity_eq_sq_div hX_pos m]
  -- Monotonically bound `oddProperPrimePowSum (2 * m) * log(2 * m - 9)` by its `X`-level envelope.
  have hpp_mono : oddProperPrimePowSum (2 * m) ≤ oddProperPrimePowSum X := by
    unfold oddProperPrimePowSum
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rcases mem_filter.mp ha with ⟨haI, hc2, hnp⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp haI).1, (mem_Icc.mp haI).2.trans (by omega)⟩,
      hc2, hnp⟩
  have hlog_mono : Real.log ((2 * m - 9 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ 2 * m - 9))
      (by exact_mod_cast (by omega : 2 * m - 9 ≤ X))
  have hpp_nn : 0 ≤ oddProperPrimePowSum (2 * m) := by
    unfold oddProperPrimePowSum
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hthresh_mono :
      2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) ≤
        2 * oddProperPrimePowSum X * Real.log (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_mono hpp_nn
    have h2 := mul_le_mul_of_nonneg_right hpp_mono hlogX_nn
    linarith
  -- Common Chebyshev lower bound on `oddPrimeCountAP (X - 1) 1 0`:
  -- `oddPrimeCountAP (X - 1) 1 0 ≥ (921 / 1000) * (X - 1) - 6 * log X - 1`.
  have hpsi_odd_lb :
      (921 / 1000 : ℝ) * ((X - 1 : ℕ) : ℝ) - 6 * Real.log (X : ℝ) - 1 ≤
        oddPrimeCountAP (X - 1) 1 0 := by
    have hlo := (oddPrimeCountAP_one_zero_bounds (t := X - 1) (by omega)).1
    have hc := mul_le_mul_of_nonneg_right chebyshevConst_ge (Nat.cast_nonneg (X - 1))
    have hX1_eq : ((X - 1 : ℕ) : ℝ) + 1 = (X : ℝ) := by
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      rw [Nat.cast_sub (by omega : 1 ≤ X)]; push_cast; ring
    rw [hX1_eq] at hlo
    have hpow2_le : ((2 ^ Nat.log 2 (X - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h1 : 2 ^ Nat.log 2 (X - 1) ≤ X - 1 := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast (h1.trans (by omega : X - 1 ≤ X))
    have hlog2_le : (Nat.log 2 (X - 1) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have hpos : (0 : ℝ) < ((2 ^ Nat.log 2 (X - 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pow_pos (by decide : 0 < 2))
      have hl := Real.log_le_log hpos hpow2_le
      rwa [Nat.cast_pow, Real.log_pow] at hl
    linarith
  suffices hmain :
      (1 / 12 : ℝ) * (X : ℝ) + 2 * oddProperPrimePowSum X * Real.log (X : ℝ) ≤
        (oddPrimeCountAP (X - 1) 1 0) ^ 2 / (X : ℝ) by linarith
  -- Helper for `2048 ≤ X ≤ 16384` boxes using `s2 < 128` (`ψ ≤ (11 / 10) * ·`) and AM-GM on `√X`.
  have hbox_check :
      ∀ (sq0 c odd_max : ℕ) (L_ub : ℝ),
        0 < sq0 →
        X - 1 < (c + 1) ^ 3 →
        c < 256 →
        Nat.sqrt (X - 1) < 256 →
        (Nat.log 3 (X - 1) - 1) / 2 ≤ odd_max →
        Real.log (X : ℝ) ≤ L_ub →
        0 ≤ L_ub →
        0 ≤ (921 / 1000 : ℝ) * ((X - 1 : ℕ) : ℝ) - 6 * L_ub - 1 →
        ((1 / 12 : ℝ) * (X : ℝ) +
          2 * ((11 / 10 : ℝ) * (((X : ℝ) / (sq0 : ℝ) + (sq0 : ℝ)) / 2) +
                (odd_max : ℝ) * ((11 / 10 : ℝ) * (c : ℝ))) * L_ub) * (X : ℝ) ≤
          ((921 / 1000 : ℝ) * ((X - 1 : ℕ) : ℝ) - 6 * L_ub - 1) ^ 2 →
        (1 / 12 : ℝ) * (X : ℝ) + 2 * oddProperPrimePowSum X * Real.log (X : ℝ) ≤
          (oddPrimeCountAP (X - 1) 1 0) ^ 2 / (X : ℝ) := by
    intro sq0 c odd_max L_ub hsq0 hc_lt hc128 hs128 hodd hL hL_nn hlb_nn hquad
    have hpp1 := oddProperPrimePowSum_le_psi_sqrt_add_odd_cbrt X c hc_lt
    have hpsi_s2 := psi_nat_le_eleven_tenths hs128
    have hpsi_c := psi_nat_le_eleven_tenths hc128
    have hs2_amgm : ((Nat.sqrt (X - 1) : ℕ) : ℝ) ≤ ((X : ℝ) / (sq0 : ℝ) + (sq0 : ℝ)) / 2 := by
      have hsq_le : ((Nat.sqrt (X - 1) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) := by
        have h1 : Nat.sqrt (X - 1) * Nat.sqrt (X - 1) ≤ X - 1 := Nat.sqrt_le (X - 1)
        have h2 : ((Nat.sqrt (X - 1) * Nat.sqrt (X - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast (h1.trans (by omega : X - 1 ≤ X))
        simpa [sq] using h2
      have hsq0_pos : (0 : ℝ) < (sq0 : ℝ) := by exact_mod_cast hsq0
      have ham : 2 * ((Nat.sqrt (X - 1) : ℕ) : ℝ) * (sq0 : ℝ) ≤
          ((Nat.sqrt (X - 1) : ℕ) : ℝ) ^ 2 + (sq0 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (((Nat.sqrt (X - 1) : ℕ) : ℝ) - (sq0 : ℝ))]
      have hle_num : 2 * ((Nat.sqrt (X - 1) : ℕ) : ℝ) * (sq0 : ℝ) ≤ (X : ℝ) + (sq0 : ℝ) ^ 2 := by
        linarith
      have hd := div_le_div_of_nonneg_right hle_num hsq0_pos.le
      have hl : 2 * ((Nat.sqrt (X - 1) : ℕ) : ℝ) * (sq0 : ℝ) / (sq0 : ℝ) =
          2 * ((Nat.sqrt (X - 1) : ℕ) : ℝ) := by field_simp [hsq0_pos.ne']
      have hr : ((X : ℝ) + (sq0 : ℝ) ^ 2) / (sq0 : ℝ) = (X : ℝ) / (sq0 : ℝ) + (sq0 : ℝ) := by
        field_simp [hsq0_pos.ne']
      linarith
    have hodd_cast : (((Nat.log 3 (X - 1) - 1) / 2 : ℕ) : ℝ) ≤ (odd_max : ℝ) := by
      exact_mod_cast hodd
    have hpsi_c_nn : 0 ≤ Chebyshev.psi (c : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hpp_ub :
        oddProperPrimePowSum X ≤
          (11 / 10 : ℝ) * (((X : ℝ) / (sq0 : ℝ) + (sq0 : ℝ)) / 2) +
            (odd_max : ℝ) * ((11 / 10 : ℝ) * (c : ℝ)) := by
      have hm1 : (((Nat.log 3 (X - 1) - 1) / 2 : ℕ) : ℝ) * Chebyshev.psi (c : ℝ) ≤
          (odd_max : ℝ) * ((11 / 10 : ℝ) * (c : ℝ)) :=
        mul_le_mul hodd_cast hpsi_c hpsi_c_nn (by positivity)
      linarith
    have hppX_nn : 0 ≤ oddProperPrimePowSum X := by
      unfold oddProperPrimePowSum
      exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hprod_le :
        oddProperPrimePowSum X * Real.log (X : ℝ) ≤
          ((11 / 10 : ℝ) * (((X : ℝ) / (sq0 : ℝ) + (sq0 : ℝ)) / 2) +
            (odd_max : ℝ) * ((11 / 10 : ℝ) * (c : ℝ))) * L_ub :=
      mul_le_mul hpp_ub hL hlogX_nn (by positivity)
    have hlb : (921 / 1000 : ℝ) * ((X - 1 : ℕ) : ℝ) - 6 * L_ub - 1 ≤
        oddPrimeCountAP (X - 1) 1 0 := by linarith
    have hsq_lb :
        ((921 / 1000 : ℝ) * ((X - 1 : ℕ) : ℝ) - 6 * L_ub - 1) ^ 2 ≤
          (oddPrimeCountAP (X - 1) 1 0) ^ 2 :=
      pow_le_pow_left₀ hlb_nn hlb 2
    rw [le_div_iff₀ hXR_pos]
    nlinarith
  have hX1_cast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X)]; push_cast; rfl
  -- Dispatch `[2048, 2187]`, `[2188, 2744]`, `[2745, 4096]`, `[4097, 8192]`, `[8193, 16384]`, and `X ≥ 16385`.
  by_cases h2187 : X ≤ 2187
  · refine hbox_check 46 12 2 (777 / 100) (by decide) (by omega) (by decide) ?_ ?_ ?_ (by norm_num) ?_ ?_
    · rw [Nat.sqrt_lt']; omega
    · have hL3 : Nat.log 3 (X - 1) ≤ 6 :=
        Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
      omega
    · have hle : (X : ℝ) ^ 5 ≤ (2 : ℝ) ^ 56 := by
        have hx : (X : ℝ) ≤ 2187 := by exact_mod_cast h2187
        calc (X : ℝ) ^ 5 ≤ (2187 : ℝ) ^ 5 := pow_le_pow_left₀ hXR_pos.le hx 5
          _ ≤ (2 : ℝ) ^ 56 := by norm_num
      have hl := Real.log_le_log (pow_pos hXR_pos 5) hle
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      linarith [Real.log_two_lt_d9]
    · rw [hX1_cast]
      have : (2048 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    · rw [hX1_cast]
      push_cast
      have hlo : (2048 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      nlinarith [sq_nonneg ((X : ℝ) - 2048)]
  · by_cases h2744 : X ≤ 2744
    · refine hbox_check 50 13 3 (798 / 100) (by decide) (by omega) (by decide) ?_ ?_ ?_ (by norm_num) ?_ ?_
      · rw [Nat.sqrt_lt']; omega
      · have hL3 : Nat.log 3 (X - 1) ≤ 7 :=
          Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
        omega
      · have hle : (X : ℝ) ^ 2 ≤ (2 : ℝ) ^ 23 := by
          have hx : (X : ℝ) ≤ 2744 := by exact_mod_cast h2744
          calc (X : ℝ) ^ 2 ≤ (2744 : ℝ) ^ 2 := pow_le_pow_left₀ hXR_pos.le hx 2
            _ ≤ (2 : ℝ) ^ 23 := by norm_num
        have hl := Real.log_le_log (pow_pos hXR_pos 2) hle
        rw [Real.log_pow, Real.log_pow] at hl
        push_cast at hl
        linarith [Real.log_two_lt_d9]
      · rw [hX1_cast]
        have : (2188 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2188 ≤ X)
        linarith
      · rw [hX1_cast]
        push_cast
        have hlo : (2188 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2188 ≤ X)
        nlinarith [sq_nonneg ((X : ℝ) - 2188)]
    · by_cases h4096 : X ≤ 4096
      · refine hbox_check 56 15 3 (832 / 100) (by decide) (by omega) (by decide) ?_ ?_ ?_ (by norm_num) ?_ ?_
        · rw [Nat.sqrt_lt']; omega
        · have hL3 : Nat.log 3 (X - 1) ≤ 7 :=
            Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
          omega
        · have hle : (X : ℝ) ≤ (2 : ℝ) ^ 12 := by
            have hx : (X : ℝ) ≤ 4096 := by exact_mod_cast h4096
            linarith [show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num]
          have hl := Real.log_le_log hXR_pos hle
          rw [Real.log_pow] at hl
          push_cast at hl
          linarith [Real.log_two_lt_d9]
        · rw [hX1_cast]
          have : (2745 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2745 ≤ X)
          linarith
        · rw [hX1_cast]
          push_cast
          have hlo : (2745 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2745 ≤ X)
          nlinarith [sq_nonneg ((X : ℝ) - 2745)]
      · by_cases h8192 : X ≤ 8192
        · refine hbox_check 64 20 3 (902 / 100) (by decide) (by omega) (by decide) ?_ ?_ ?_ (by norm_num) ?_ ?_
          · rw [Nat.sqrt_lt']; omega
          · have hL3 : Nat.log 3 (X - 1) ≤ 8 :=
              Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
            omega
          · have hle : (X : ℝ) ≤ (2 : ℝ) ^ 13 := by
              have hx : (X : ℝ) ≤ 8192 := by exact_mod_cast h8192
              linarith [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num]
            have hl := Real.log_le_log hXR_pos hle
            rw [Real.log_pow] at hl
            push_cast at hl
            linarith [Real.log_two_lt_d9]
          · rw [hX1_cast]
            have : (4097 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4097 ≤ X)
            linarith
          · rw [hX1_cast]
            push_cast
            have hlo : (4097 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4097 ≤ X)
            nlinarith [sq_nonneg ((X : ℝ) - 4097)]
        · by_cases h16384 : X ≤ 16384
          · refine hbox_check 90 25 3 (971 / 100) (by decide) (by omega) (by decide) ?_ ?_ ?_ (by norm_num) ?_ ?_
            · rw [Nat.sqrt_lt']; omega
            · have hL3 : Nat.log 3 (X - 1) ≤ 8 :=
                Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
              omega
            · have hle : (X : ℝ) ≤ (2 : ℝ) ^ 14 := by
                have hx : (X : ℝ) ≤ 16384 := by exact_mod_cast h16384
                linarith [show (16384 : ℝ) = (2 : ℝ) ^ 14 by norm_num]
              have hl := Real.log_le_log hXR_pos hle
              rw [Real.log_pow] at hl
              push_cast at hl
              linarith [Real.log_two_lt_d9]
            · rw [hX1_cast]
              have : (8193 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 8193 ≤ X)
              linarith
            · rw [hX1_cast]
              push_cast
              have hlo : (8193 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 8193 ≤ X)
              nlinarith [sq_nonneg ((X : ℝ) - 8193)]
          · by_cases h65536 : X ≤ 65536
            · refine hbox_check 128 40 4 (1110 / 100) (by decide) (by omega) (by decide) ?_ ?_ ?_ (by norm_num) ?_ ?_
              · rw [Nat.sqrt_lt']; omega
              · have hL3 : Nat.log 3 (X - 1) ≤ 10 :=
                  Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
                omega
              · have hle : (X : ℝ) ≤ (2 : ℝ) ^ 16 := by
                  have hx : (X : ℝ) ≤ 65536 := by exact_mod_cast h65536
                  linarith [show (65536 : ℝ) = (2 : ℝ) ^ 16 by norm_num]
                have hl := Real.log_le_log hXR_pos hle
                rw [Real.log_pow] at hl
                push_cast at hl
                linarith [Real.log_two_lt_d9]
              · rw [hX1_cast]
                have : (16385 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16385 ≤ X)
                linarith
              · rw [hX1_cast]
                push_cast
                have hlo : (16385 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16385 ≤ X)
                nlinarith [sq_nonneg ((X : ℝ) - 16385)]
            · exact parity_margin_of_ge_65537 (by omega)

/-- Calibrated dyadic scale `X_k = 1024 * 2^(k + 1)` (`X_0 = 2048`), covering `(1024, ∞)` seamlessly
above `goldbachPartition_of_even_le_1024` with unconditional positive major-arc margin at every
`k : ℕ`. -/
def calibratedGoldbachDyadicScale (k : ℕ) : ℕ :=
  1024 * 2 ^ (k + 1)

theorem two_thousand_forty_eight_le_calibratedGoldbachDyadicScale (k : ℕ) :
    2048 ≤ calibratedGoldbachDyadicScale k := by
  unfold calibratedGoldbachDyadicScale
  rw [pow_succ']
  have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

end TruthMines.GoldbachConjecture
