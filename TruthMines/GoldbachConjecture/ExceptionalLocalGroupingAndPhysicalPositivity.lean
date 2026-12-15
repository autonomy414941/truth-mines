/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.ExceptionalMarginAndErrorBudget
public import TruthMines.GoldbachConjecture.UnconditionalPolylogAPDiscrepancy

/-!
# Exact Local-Factor Grouping of the Three-Term Exceptional Major-Arc Formula, Physical-Space Diagonal Sign-Positivity, and Unconditional AP-Discharged Dyadic Failure Bounds

This twenty-fourth module of the `GoldbachConjecture` flagship campaign initiates Phase 15 by:
1. **Grouping Principal, Cross, and Diagonal Terms Under the Shared Factor
   `coprimeCutoffSingularSeries Q_* r N` (`Section 1`)**:
   - `ramanujanSum_of_dvd` & `truncatedSingularSeries_of_squarefree_of_dvd`:
     proves `ramanujanSum r N = φ(r)` whenever `r ∣ N` (`1 ≤ r`), and
     `truncatedSingularSeries r N = r / φ(r)` whenever `Squarefree r` and `r ∣ N`.
   - `cutoffSingularSeries_eq_grouped_add_rem` & `exceptionalThreeTerms_eq_grouped_local_add_rem`:
     establishes the exact coprime divisor-product decomposition of `cutoffSingularSeries Q_* N` into
     `truncatedSingularSeries r N * coprimeCutoffSingularSeries Q_* r N` plus the strictly high-modulus
     remainder `cutoffSingularSeriesRem Q_* r N` (supported on `Q_* / r < q / gcd(q, r)`), factoring
     the three-term major-arc formula under `coprimeCutoffSingularSeries Q_* r N` before taking lower
     bounds.
   - `grouped_local_bracket_of_dvd` & `cutoffSingularSeriesRem_seven_seven_two_mul_ge`:
     when `Squarefree r`, `1 < r`, and `r ∣ N` (such as `r = 7, Q_* = 7, 14 ∣ N`), `w_cross(N) = 0`
     and `w_diag(N) = (χ_exc(-1)).re * (r / φ(r))`, collapsing the grouped bracket to
     `(r / φ(r)) * (ℐ_arch(N) + (χ_exc(-1)).re * ℐ_twist(N))`, while at `Q_* = 7, r = 7` the
     remainder satisfies `cutoffSingularSeriesRem 7 7 (2 * m) ≥ 7 / 16 > 0` for every `m : ℕ`.
2. **Physical-Space Twisted Convolution, Exact Sign-Positivity When `r ∣ N`, and $O(\sqrt{X}\log^2 X)$
   Collapse at Candidate Goldbach Failures (`Section 2`)**:
   - `fullSpectrumTwistedConv` & `twistedArchimedeanKernel_eq_fullSpectrumTwistedConv_sub_tail`:
     expresses `twistedArchimedeanKernel M X H N χ_exc` as the exact physical-space twisted Goldbach
     convolution `∑_{n = 1}^{N - 1} Λ_odd(n) Λ_odd(N - n) χ_exc(n) χ_exc(N - n)` minus the
     high-frequency tail `|h| > H`.
   - `sign_mul_fullSpectrumTwistedConv_eq_of_dvd` &
     `diagLocalFactor_mul_fullSpectrumTwistedConv_nonneg_of_dvd`:
     proves that whenever `r ∣ N`, `χ_exc(n) χ_exc(N - n) = χ_exc(-1) * 1_{gcd(r, n) = 1}`, so
     `(χ_exc(-1)).re * fullSpectrumTwistedConv N χ_exc ≥ 0` and
     `0 ≤ exceptionalDiagLocalFactor χ_exc N * fullSpectrumTwistedConv N χ_exc` (i.e. even when
     `exceptionalDiagLocalFactor = -7/6 < 0`, the physical-space diagonal contribution is
     **nonnegative**, adding to rather than subtracting from the Goldbach count).
   - `abs_fullSpectrumTwistedConv_le_weightedGoldbachConv` &
     `abs_fullSpectrumTwistedConv_le_at_dyadicFailure`:
     proves `|fullSpectrumTwistedConv N χ_exc| ≤ weightedGoldbachConv oddVonMangoldt N` for all `N`,
     collapsing to `≤ 8 √X (1 + log X)^2` at every candidate failure `N ∈ dyadicGoldbachFailures X`.
3. **Unconditional AP-Hypothesis-Free Grouped Dyadic Failure Theorem (`Section 3`)**:
   - `unconditional_card_dyadicGoldbachFailures_of_groupedThreeTerms`:
     couples Phase 14's unconditional `abs_oddPrimeCountAP_one_sub_le_polylog` and
     `exists_exceptionalCharacter_cesaro_and_pointwise_polylog` directly with the grouped three-term
     major-arc model restricted strictly to candidate failures `N ∈ dyadicGoldbachFailures X`,
     discharging both `hPNT₁` and `hAP_ne` unconditionally without dropping the principal term
     prematurely to `X / 4`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped Classical BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. Exact Local-Factor Grouping of Principal, Cross, and Diagonal Singular Series -/

/-- Whenever `r ≥ 1` divides `N`, `ramanujanSum r N = φ(r)`. -/
theorem ramanujanSum_of_dvd {r N : ℕ} (hr : 1 ≤ r) (hdvd : r ∣ N) :
    ramanujanSum r N = (r.totient : ℝ) := by
  rcases hdvd with ⟨t, rfl⟩
  unfold ramanujanSum
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos : ∀ a ∈ (range r).filter r.Coprime,
      Real.cos (2 * Real.pi * (a : ℝ) * ((r * t : ℕ) : ℝ) / (r : ℝ)) = 1 := by
    intro a _
    have harg : 2 * Real.pi * (a : ℝ) * ((r * t : ℕ) : ℝ) / (r : ℝ) =
        (((a * t : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hrR]
    rw [harg, Real.cos_int_mul_two_pi]
  rw [sum_congr rfl hcos, sum_const, nsmul_eq_mul, mul_one, Nat.totient_eq_card_coprime]

/-- Whenever `Squarefree r` (`1 ≤ r`) and `r ∣ N`, `truncatedSingularSeries r N = r / φ(r)`. -/
theorem truncatedSingularSeries_of_squarefree_of_dvd {r N : ℕ} (hr : 1 ≤ r)
    (hsq : Squarefree r) (hdvd : r ∣ N) :
    truncatedSingularSeries r N = (r : ℝ) / (r.totient : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  rw [truncatedSingularSeries_eq_euler_prod hr0 N]
  have hprod_p : (∏ p ∈ r.primeFactors, (p : ℝ)) = (r : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hprod_tot : (∏ p ∈ r.primeFactors, ((p - 1 : ℕ) : ℝ)) = (r.totient : ℝ) := by
    have hnat : (∏ p ∈ r.primeFactors, (p - 1)) = r.totient := by
      have h1 := Nat.totient_eq_div_primeFactors_mul r
      have hpr := Nat.prod_primeFactors_of_squarefree hsq
      rw [hpr, Nat.div_self (by omega : 0 < r), one_mul] at h1
      exact h1.symm
    rw [← Nat.cast_prod, hnat]
  have hterm : ∀ p ∈ r.primeFactors,
      1 + ramanujanSum p N / ((p - 1 : ℕ) : ℝ) ^ 2 = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_r : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_r hdvd
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpr.one_lt)
    rw [ramanujanSum_prime hpr N]
    simp only [hp_dvd_N, ↓reduceIte]
    rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one] at hpm1_pos ⊢
    field_simp [hpm1_pos.ne']; ring
  rw [prod_congr rfl hterm, prod_div_distrib, hprod_p, hprod_tot]

/-- High-modulus remainder between `cutoffSingularSeries Q_* N` and the `r`-factored product
`truncatedSingularSeries r N * coprimeCutoffSingularSeries Q_* r N`. -/
def cutoffSingularSeriesRem (Q_star r N : ℕ) : ℝ :=
  cutoffSingularSeries Q_star N -
    truncatedSingularSeries r N * coprimeCutoffSingularSeries Q_star r N

/-- Exact Finset characterization of `cutoffSingularSeriesRem Q_* r N` for `1 ≤ r`:
`truncatedSingularSeries r N * coprimeCutoffSingularSeries Q_* r N` sums precisely those squarefree
`q ∈ Icc 1 Q_*` whose `r`-free quotient `q / gcd(q, r)` satisfies `q / gcd(q, r) ≤ Q_* / r`, so
`cutoffSingularSeriesRem Q_* r N` sums strictly over `Q_* / r < q / gcd(q, r)` (in particular
`Q_* / r < q ≤ Q_*`). -/
theorem cutoffSingularSeriesRem_eq_sum_high_quotient {Q_star r N : ℕ} (hr : 1 ≤ r) :
    cutoffSingularSeriesRem Q_star r N =
      ∑ q ∈ ((Icc 1 Q_star).filter Squarefree).filter (fun q => Q_star / r < q / Nat.gcd q r),
        ramanujanSum q N / (q.totient : ℝ) ^ 2 := by
  have hr_pos : 0 < r := hr
  let S_all := (Icc 1 Q_star).filter Squarefree
  let P_low : ℕ → Prop := fun q => q / Nat.gcd q r ≤ Q_star / r
  let S_d := r.divisors.filter Squarefree
  let S_k := ((Icc 1 (Q_star / r)).filter Squarefree).filter r.Coprime
  have hprod_eq :
      truncatedSingularSeries r N * coprimeCutoffSingularSeries Q_star r N =
        ∑ q ∈ S_all.filter P_low, ramanujanSum q N / (q.totient : ℝ) ^ 2 := by
    unfold truncatedSingularSeries coprimeCutoffSingularSeries
    rw [sum_mul_sum, ← sum_product']
    refine sum_bij (fun dk _ => dk.1 * dk.2) ?_ ?_ ?_ ?_
    · intro ⟨d, k⟩ hdk
      rcases mem_product.mp hdk with ⟨hd, hk⟩
      rcases mem_filter.mp hd with ⟨hd_div, hd_sq⟩
      have hd_dvd_r : d ∣ r := Nat.dvd_of_mem_divisors hd_div
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_r hr_pos
      have hd_le_r : d ≤ r := Nat.le_of_dvd hr_pos hd_dvd_r
      rcases mem_filter.mp hk with ⟨hk_sq_f, hcop_rk⟩
      rcases mem_filter.mp hk_sq_f with ⟨hkI, hk_sq⟩
      rcases mem_Icc.mp hkI with ⟨hk1, hkQ⟩
      have hcop_dk : d.Coprime k := hcop_rk.coprime_dvd_left hd_dvd_r
      have hsq_dk : Squarefree (d * k) := Nat.squarefree_mul_iff.mpr ⟨hcop_dk, hd_sq, hk_sq⟩
      have hdk_le : d * k ≤ Q_star :=
        (Nat.mul_le_mul hd_le_r hkQ).trans (Nat.mul_div_le Q_star r)
      have hgcd : Nat.gcd (d * k) r = d := by
        rcases hd_dvd_r with ⟨r', hr'⟩
        have hcop_r'k : r'.Coprime k :=
          hcop_rk.coprime_dvd_left ⟨d, by rw [hr', mul_comm]⟩
        calc
          Nat.gcd (d * k) r = Nat.gcd (d * k) (d * r') := by rw [hr']
          _ = d * Nat.gcd k r' := Nat.gcd_mul_left d k r'
          _ = d := by rw [hcop_r'k.symm.gcd_eq_one, mul_one]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd_pos hk1, hdk_le⟩, hsq_dk⟩, ?_⟩
      dsimp [P_low]
      rw [hgcd, Nat.mul_div_right k hd_pos]
      exact hkQ
    · intro ⟨d₁, k₁⟩ hdk₁ ⟨d₂, k₂⟩ hdk₂ heq
      dsimp only at heq
      have hgcd_of : ∀ d k, d ∈ S_d → k ∈ S_k → Nat.gcd (d * k) r = d ∧ (d * k) / d = k := by
        intro d k hd hk
        have hd_dvd_r : d ∣ r := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_r hr_pos
        have hcop_rk : r.Coprime k := (mem_filter.mp hk).2
        rcases hd_dvd_r with ⟨r', hr'⟩
        have hcop_r'k : r'.Coprime k := hcop_rk.coprime_dvd_left ⟨d, by rw [hr', mul_comm]⟩
        refine ⟨?_, Nat.mul_div_right k hd_pos⟩
        rw [hr', Nat.gcd_mul_left, hcop_r'k.symm.gcd_eq_one, mul_one]
      rcases mem_product.mp hdk₁ with ⟨hd₁, hk₁⟩
      rcases mem_product.mp hdk₂ with ⟨hd₂, hk₂⟩
      obtain ⟨hg₁, hq₁⟩ := hgcd_of d₁ k₁ hd₁ hk₁
      obtain ⟨hg₂, hq₂⟩ := hgcd_of d₂ k₂ hd₂ hk₂
      have hd_eq : d₁ = d₂ := by rw [← hg₁, ← hg₂, heq]
      have hk_eq : k₁ = k₂ := by rw [← hq₁, ← hq₂, heq, hd_eq]
      exact Prod.ext hd_eq hk_eq
    · intro q hq
      rcases mem_filter.mp hq with ⟨hq_all, hq_low⟩
      rcases mem_filter.mp hq_all with ⟨hqI, hq_sq⟩
      rcases mem_Icc.mp hqI with ⟨hq1, _⟩
      set d : ℕ := Nat.gcd q r
      set k : ℕ := q / d
      have hd_dvd_q : d ∣ q := Nat.gcd_dvd_left q r
      have hd_dvd_r : d ∣ r := Nat.gcd_dvd_right q r
      have hdk_eq : d * k = q := Nat.mul_div_cancel' hd_dvd_q
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_r hr_pos
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
        rw [hk0, mul_zero] at hdk_eq; omega
      have hd_sq : Squarefree d := hq_sq.squarefree_of_dvd hd_dvd_q
      have hk_sq : Squarefree k := hq_sq.squarefree_of_dvd ⟨d, by rw [← hdk_eq, mul_comm]⟩
      have hcop_rk : r.Coprime k := by
        by_contra hnc
        obtain ⟨p, hp, hp_r, hp_k⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hp_q : p ∣ q := dvd_trans hp_k ⟨d, by rw [← hdk_eq, mul_comm]⟩
        have hp_d : p ∣ d := Nat.dvd_gcd hp_q hp_r
        have hpp_q : p * p ∣ q := by
          rw [← hdk_eq]; exact mul_dvd_mul hp_d hp_k
        exact hp.not_isUnit (hq_sq p hpp_q)
      refine ⟨(d, k), mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_r, by omega⟩, hd_sq⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hk_pos, hq_low⟩, hk_sq⟩, hcop_rk⟩⟩, hdk_eq⟩
    · intro ⟨d, k⟩ hdk
      rcases mem_product.mp hdk with ⟨hd, hk⟩
      have hd_dvd_r : d ∣ r := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
      have hcop_dk : d.Coprime k := (mem_filter.mp hk).2.coprime_dvd_left hd_dvd_r
      dsimp only
      rw [ramanujanSum_mul_of_coprime hcop_dk N, Nat.totient_mul hcop_dk, Nat.cast_mul]
      ring
  unfold cutoffSingularSeriesRem cutoffSingularSeries
  rw [hprod_eq]
  have hsplit := sum_filter_add_sum_filter_not S_all P_low
    (fun q => ramanujanSum q N / (q.totient : ℝ) ^ 2)
  have hnot : S_all.filter (fun q => ¬ P_low q) =
      S_all.filter (fun q => Q_star / r < q / Nat.gcd q r) := by
    refine filter_congr fun q _ => ?_
    dsimp [P_low]; exact not_le
  rw [hnot] at hsplit
  linarith

/-- **Exact Local-Factor Grouping of the Three-Term Exceptional Major-Arc Formula**:
groups the `r`-local part of `cutoffSingularSeries Q_* N` with `exceptionalCrossLocalFactor` and
`exceptionalDiagLocalFactor` under the shared factor `coprimeCutoffSingularSeries Q_* r N` before
taking lower bounds. -/
theorem exceptionalThreeTerms_eq_grouped_local_add_rem (Q_star r N : ℕ)
    (I_arch I_cross I_twist : ℝ) (χ_exc : DirichletCharacter ℂ r) :
    cutoffSingularSeries Q_star N * I_arch +
      2 * exceptionalCrossLocalFactor χ_exc N *
        coprimeCutoffSingularSeries Q_star r N * I_cross +
      exceptionalDiagLocalFactor χ_exc N *
        coprimeCutoffSingularSeries Q_star r N * I_twist =
    coprimeCutoffSingularSeries Q_star r N *
      (truncatedSingularSeries r N * I_arch +
        2 * exceptionalCrossLocalFactor χ_exc N * I_cross +
        exceptionalDiagLocalFactor χ_exc N * I_twist) +
      cutoffSingularSeriesRem Q_star r N * I_arch := by
  unfold cutoffSingularSeriesRem
  ring

/-- **Grouped Local Bracket When `r ∣ N` (`Squarefree r`, `r > 1`)**:
whenever a nontrivial conductor `r > 1` (`Squarefree r`) divides `N` (e.g. `r = 7, 14 ∣ N`),
`exceptionalCrossLocalFactor χ_exc N = 0`, `truncatedSingularSeries r N = r / φ(r)`, and
`exceptionalDiagLocalFactor χ_exc N = (χ_exc(-1)).re * (r / φ(r))`, collapsing the grouped bracket
to `(r / φ(r)) * (I_arch + (χ_exc(-1)).re * I_twist)`. -/
theorem grouped_local_bracket_of_dvd {r N : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hsq : Squarefree r) (hdvd : r ∣ N)
    (χ_exc : DirichletCharacter ℂ r) (I_arch I_cross I_twist : ℝ) :
    truncatedSingularSeries r N * I_arch +
      2 * exceptionalCrossLocalFactor χ_exc N * I_cross +
      exceptionalDiagLocalFactor χ_exc N * I_twist =
    ((r : ℝ) / (r.totient : ℝ)) *
      (I_arch + (χ_exc (-1 : ZMod r)).re * I_twist) := by
  have hr1 : 1 ≤ r := by omega
  have hnc : ¬ r.Coprime N := fun hc => by
    have hg := hc.gcd_eq_one
    rw [Nat.gcd_eq_left hdvd] at hg
    omega
  rw [exceptionalCrossLocalFactor_eq_zero_of_not_squarefree_or_not_coprime χ_exc (Or.inr hnc),
    truncatedSingularSeries_of_squarefree_of_dvd hr1 hsq hdvd]
  unfold exceptionalDiagLocalFactor
  rw [ramanujanSum_of_dvd hr1 hdvd]
  have htot_ne : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  field_simp [htot_ne]
  ring

/-- At the concrete review benchmark `Q_* = 7, r = 7`, `coprimeCutoffSingularSeries 7 7 (2 * m) = 1`
and `7 / 16 ≤ cutoffSingularSeriesRem 7 7 (2 * m)` for **every** `m : ℕ`. -/
theorem cutoffSingularSeriesRem_seven_seven_two_mul_ge (m : ℕ) :
    coprimeCutoffSingularSeries 7 7 (2 * m) = 1 ∧
      (7 / 16 : ℝ) ≤ cutoffSingularSeriesRem 7 7 (2 * m) := by
  have hsq2 : Squarefree 2 := (Nat.prime_iff.mp Nat.prime_two).irreducible.squarefree
  have hsq3 : Squarefree 3 := (Nat.prime_iff.mp (by decide : Nat.Prime 3)).irreducible.squarefree
  have hsq5 : Squarefree 5 := (Nat.prime_iff.mp (by decide : Nat.Prime 5)).irreducible.squarefree
  have hsq6 : Squarefree 6 := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, hsq2, hsq3⟩
  have hnsq4 : ¬ Squarefree 4 := fun h4 =>
    Nat.prime_two.not_isUnit (h4 2 (by decide : 2 * 2 ∣ 4))
  constructor
  · unfold coprimeCutoffSingularSeries
    have hf : (((Icc 1 (7 / 7)).filter Squarefree).filter (Nat.Coprime 7)) = {1} := by
      ext q
      simp only [mem_filter, mem_Icc, mem_singleton, show 7 / 7 = 1 by decide]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, _⟩; omega
      · rintro rfl; exact ⟨⟨⟨le_rfl, le_rfl⟩, squarefree_one⟩, by decide⟩
    rw [hf, sum_singleton, ramanujanSum_one]; norm_num
  · rw [cutoffSingularSeriesRem_eq_sum_high_quotient (by decide : 1 ≤ 7)]
    have hf : (((Icc 1 7).filter Squarefree).filter (fun q => 7 / 7 < q / Nat.gcd q 7)) =
        {2, 3, 5, 6} := by
      ext q
      simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨⟨hq1, hq7⟩, hq_sq⟩, hquot⟩
        interval_cases q
        · exact absurd hquot (by decide)
        · left; rfl
        · right; left; rfl
        · exact False.elim (hnsq4 hq_sq)
        · right; right; left; rfl
        · right; right; right; rfl
        · exact absurd hquot (by decide)
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨⟨⟨by decide, by decide⟩, hsq2⟩, by decide⟩
        · exact ⟨⟨⟨by decide, by decide⟩, hsq3⟩, by decide⟩
        · exact ⟨⟨⟨by decide, by decide⟩, hsq5⟩, by decide⟩
        · exact ⟨⟨⟨by decide, by decide⟩, hsq6⟩, by decide⟩
    rw [hf]
    simp only [mem_insert, mem_singleton, or_self, not_false_eq_true,
      sum_insert, sum_singleton, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 5 by decide,
      show (2 : ℕ) ≠ 6 by decide, show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 6 by decide,
      show (5 : ℕ) ≠ 6 by decide]
    have hc2 : ramanujanSum 2 (2 * m) = 1 := by
      rw [ramanujanSum_prime Nat.prime_two (2 * m)]
      simp only [dvd_mul_right 2 m, ↓reduceIte]; norm_num
    have hc6 : ramanujanSum 6 (2 * m) = ramanujanSum 3 (2 * m) := by
      have h6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [h6, ramanujanSum_mul_of_coprime (by decide) (2 * m), hc2, one_mul]
    have htot2 : (Nat.totient 2 : ℝ) = 1 := by
      have : Nat.totient 2 = 1 := by decide
      rw [this, Nat.cast_one]
    have htot3 : (Nat.totient 3 : ℝ) = 2 := by
      have : Nat.totient 3 = 2 := by decide
      rw [this]; norm_num
    have htot5 : (Nat.totient 5 : ℝ) = 4 := by
      have : Nat.totient 5 = 4 := by decide
      rw [this]; norm_num
    have htot6 : (Nat.totient 6 : ℝ) = 2 := by
      have : Nat.totient 6 = 2 := by decide
      rw [this]; norm_num
    rw [hc2, hc6, htot2, htot3, htot5, htot6]
    have hc3_ge : (-1 : ℝ) ≤ ramanujanSum 3 (2 * m) := by
      rw [ramanujanSum_prime (by decide : Nat.Prime 3) (2 * m)]
      split_ifs <;> norm_num
    have hc5_ge : (-1 : ℝ) ≤ ramanujanSum 5 (2 * m) := by
      rw [ramanujanSum_prime (by decide : Nat.Prime 5) (2 * m)]
      split_ifs <;> norm_num
    linarith
/-! ## 2. Physical-Space Twisted Convolution, Sign-Positivity When `r ∣ N`, and Collapse at Failures -/

/-- Exact full-spectrum physical-space twisted Goldbach convolution
`∑_{1 ≤ n ≤ N - 1} Λ_odd(n) Λ_odd(N - n) Re(χ_exc(n)) Re(χ_exc(N - n))`. -/
def fullSpectrumTwistedConv (N : ℕ) {r : ℕ} (χ_exc : DirichletCharacter ℂ r) : ℝ :=
  ∑ n ∈ Icc 1 (N - 1),
    oddVonMangoldt n * oddVonMangoldt (N - n) *
      (χ_exc (n : ZMod r)).re * (χ_exc ((N - n : ℕ) : ZMod r)).re

/-- High-frequency (`|h| > H`) complement of `twistedArchimedeanKernel` on `range M`. -/
def twistedArchimedeanTail (M X H N : ℕ) {r : ℕ} (χ_exc : DirichletCharacter ℂ r) : ℝ :=
  ((1 / (M : ℂ)) *
    ∑ freq ∈ range M \ (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M),
      (expSum M X (fun n => oddVonMangoldt n * (χ_exc (n : ZMod r)).re) freq) ^ 2 *
        eChar M (-((freq : ℤ) * (N : ℤ)))).re

/-- **Exact Physical-Space Decomposition of `twistedArchimedeanKernel`**:
for every `1 ≤ X`, `2 * X ≤ M`, `2 * H + 1 ≤ M`, `N ∈ Icc 1 X`, and quadratic `χ_exc`
(`χ_exc ^ 2 = 1`),
`twistedArchimedeanKernel M X H N χ_exc =
  fullSpectrumTwistedConv N χ_exc - twistedArchimedeanTail M X H N χ_exc`. -/
theorem twistedArchimedeanKernel_eq_fullSpectrumTwistedConv_sub_tail {M X H N : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (hHM : 2 * H + 1 ≤ M) (hN : N ∈ Icc 1 X)
    {r : ℕ} {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) :
    twistedArchimedeanKernel M X H N χ_exc =
      fullSpectrumTwistedConv N χ_exc - twistedArchimedeanTail M X H N χ_exc := by
  have hM_pos : 0 < M := by omega
  let w_χ : ℕ → ℝ := fun n => oddVonMangoldt n * (χ_exc (n : ZMod r)).re
  let 𝒜_H : Finset ℕ := (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M)
  have h𝒜_sub : 𝒜_H ⊆ range M := by
    intro freq hfreq
    rcases mem_image.mp hfreq with ⟨h, _, rfl⟩
    exact modNat_mem_range hM_pos h
  have hinj : Set.InjOn (modNat M) (Icc (-(H : ℤ)) (H : ℤ) : Set ℤ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    rcases mem_Icc.mp hh₁ with ⟨h1l, h1u⟩
    rcases mem_Icc.mp hh₂ with ⟨h2l, h2u⟩
    have hc := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [cast_modNat hM_pos, cast_modNat hM_pos] at hc
    have hdvd : (M : ℤ) ∣ (h₁ - h₂) :=
      ⟨h₁ / (M : ℤ) - h₂ / (M : ℤ),
        by linarith [Int.emod_add_mul_ediv h₁ (M : ℤ), Int.emod_add_mul_ediv h₂ (M : ℤ)]⟩
    rcases hdvd with ⟨c, hc_mul⟩
    have hc0 : c = 0 := by
      by_contra hne
      have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
      have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
      have hge : (M : ℤ) ≤ |h₁ - h₂| := by
        rw [hc_mul, abs_mul, abs_of_pos hMZ_pos]; nlinarith
      have hlt : |h₁ - h₂| < (M : ℤ) := by rw [abs_lt]; omega
      omega
    rw [hc0, mul_zero] at hc_mul; omega
  have htw_eq : ∀ h : ℤ,
      twistedExpSum M X χ_exc h = expSum M X w_χ (modNat M h) := by
    intro h; unfold twistedExpSum expSum
    refine sum_congr rfl fun n _ => ?_
    have hre := (ofReal_re_apply_of_quadratic hquad (n : ZMod r)).1
    dsimp [w_χ]; rw [Complex.ofReal_mul, hre, eChar_modNat_mul hM_pos h (n : ℤ)]
  have hkern_img :
      twistedArchimedeanKernel M X H N χ_exc =
        ((1 / (M : ℂ)) *
          ∑ freq ∈ 𝒜_H,
            (expSum M X w_χ freq) ^ 2 * eChar M (-((freq : ℤ) * (N : ℤ)))).re := by
    unfold twistedArchimedeanKernel
    congr 2
    dsimp only [𝒜_H]
    rw [sum_image hinj]
    refine sum_congr rfl fun h _ => ?_
    rw [htw_eq h, eChar_neg_modNat_mul hM_pos h (N : ℤ)]
  have hfull := simultaneous_weightedGoldbachConv_eq_arcMainTerm hX hMX w_χ hN
  unfold arcMainTerm arcComplexSum at hfull
  have hconv_eq : weightedGoldbachConv w_χ N = fullSpectrumTwistedConv N χ_exc := by
    unfold weightedGoldbachConv fullSpectrumTwistedConv
    refine sum_congr rfl fun n _ => ?_
    dsimp [w_χ]; ring
  rw [hconv_eq] at hfull
  have hpart :
      ∑ freq ∈ range M, (expSum M X w_χ freq) ^ 2 * eChar M (-((freq : ℤ) * (N : ℤ))) =
        (∑ freq ∈ 𝒜_H, (expSum M X w_χ freq) ^ 2 * eChar M (-((freq : ℤ) * (N : ℤ)))) +
          ∑ freq ∈ range M \ 𝒜_H,
            (expSum M X w_χ freq) ^ 2 * eChar M (-((freq : ℤ) * (N : ℤ))) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h𝒜_sub]
  rw [hkern_img, hfull]
  unfold twistedArchimedeanTail
  rw [hpart, mul_add, Complex.add_re]
  dsimp only [𝒜_H, w_χ]
  ring

/-- **Exact Sign-Positivity of `(χ_exc(-1)).re * fullSpectrumTwistedConv N χ_exc` When `r ∣ N`**:
whenever `r ∣ N` (`[NeZero r]`, `χ_exc ^ 2 = 1`),
`(χ_exc(-1)).re * fullSpectrumTwistedConv N χ_exc =
  ∑_{1 ≤ n ≤ N - 1, gcd(r, n) = 1} Λ_odd(n) Λ_odd(N - n) ≥ 0`. -/
theorem sign_mul_fullSpectrumTwistedConv_eq_of_dvd {r N : ℕ} [NeZero r]
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) (hdvd : r ∣ N) :
    (χ_exc (-1 : ZMod r)).re * fullSpectrumTwistedConv N χ_exc =
      ∑ n ∈ (Icc 1 (N - 1)).filter r.Coprime,
        oddVonMangoldt n * oddVonMangoldt (N - n) := by
  unfold fullSpectrumTwistedConv
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ N := by have := (mem_Icc.mp hn).2; omega
  have hN_zero : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff N r).mpr hdvd
  have hsub_zmod : ((N - n : ℕ) : ZMod r) = (-1 : ZMod r) * (n : ZMod r) := by
    have hadd : ((N - n : ℕ) : ZMod r) + (n : ZMod r) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hn_le, hN_zero]
    rw [add_eq_zero_iff_eq_neg.mp hadd]; ring
  have hprod_char :
      (χ_exc (-1 : ZMod r)).re *
        ((χ_exc (n : ZMod r)).re * (χ_exc ((N - n : ℕ) : ZMod r)).re) =
        if r.Coprime n then 1 else 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_mul,
      (ofReal_re_apply_of_quadratic hquad (-1 : ZMod r)).1,
      (ofReal_re_apply_of_quadratic hquad (n : ZMod r)).1,
      (ofReal_re_apply_of_quadratic hquad ((N - n : ℕ) : ZMod r)).1,
      hsub_zmod, map_mul]
    have hcalc :
        χ_exc (-1 : ZMod r) * (χ_exc (n : ZMod r) * (χ_exc (-1 : ZMod r) * χ_exc (n : ZMod r))) =
          (χ_exc ^ 2) (-1 : ZMod r) * (χ_exc ^ 2) (n : ZMod r) := by
      simp only [sq, MulChar.mul_apply]; ring
    rw [hcalc, hquad, MulChar.one_apply (isUnit_one.neg), one_mul]
    split_ifs with hcop
    · rw [Complex.ofReal_one]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n r).mpr hcop.symm)
    · rw [Complex.ofReal_zero]
      exact MulChar.map_nonunit 1 fun hu => hcop ((ZMod.isUnit_iff_coprime n r).mp hu).symm
  calc
    (χ_exc (-1 : ZMod r)).re *
        (oddVonMangoldt n * oddVonMangoldt (N - n) *
          (χ_exc (n : ZMod r)).re * (χ_exc ((N - n : ℕ) : ZMod r)).re)
        = (oddVonMangoldt n * oddVonMangoldt (N - n)) *
            ((χ_exc (-1 : ZMod r)).re *
              ((χ_exc (n : ZMod r)).re * (χ_exc ((N - n : ℕ) : ZMod r)).re)) := by ring
    _ = if r.Coprime n then oddVonMangoldt n * oddVonMangoldt (N - n) else 0 := by
          rw [hprod_char]; split_ifs <;> ring

/-- **Nonnegativity of `exceptionalDiagLocalFactor χ_exc N * fullSpectrumTwistedConv N χ_exc` When
`r ∣ N`**: even when `exceptionalDiagLocalFactor χ_exc N < 0` (such as `-7/6` for `r = 7, 14 ∣ N`),
its product with the physical-space twisted Goldbach convolution is **always `≥ 0`**. -/
theorem diagLocalFactor_mul_fullSpectrumTwistedConv_nonneg_of_dvd {r N : ℕ} [NeZero r]
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) (hdvd : r ∣ N) :
    0 ≤ exceptionalDiagLocalFactor χ_exc N * fullSpectrumTwistedConv N χ_exc := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have htot_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  unfold exceptionalDiagLocalFactor
  rw [ramanujanSum_of_dvd hr1 hdvd]
  have hrew :
      (χ_exc (-1 : ZMod r)).re * ((r : ℝ) * (r.totient : ℝ) / (r.totient : ℝ) ^ 2) *
          fullSpectrumTwistedConv N χ_exc =
        ((r : ℝ) / (r.totient : ℝ)) *
          ((χ_exc (-1 : ZMod r)).re * fullSpectrumTwistedConv N χ_exc) := by
    field_simp [htot_pos.ne']
  rw [hrew, sign_mul_fullSpectrumTwistedConv_eq_of_dvd hquad hdvd]
  refine mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg ?_ ?_)
  · unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  · unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]

/-- Pointwise dominance `|fullSpectrumTwistedConv N χ_exc| ≤ weightedGoldbachConv oddVonMangoldt N`
for every `N : ℕ` (divisible by `r` or not). -/
theorem abs_fullSpectrumTwistedConv_le_weightedGoldbachConv (N : ℕ)
    {r : ℕ} {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) :
    |fullSpectrumTwistedConv N χ_exc| ≤ weightedGoldbachConv oddVonMangoldt N := by
  have hΛ_nn : ∀ m : ℕ, 0 ≤ oddVonMangoldt m := fun m => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  unfold fullSpectrumTwistedConv weightedGoldbachConv
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hΛ_nn n), abs_of_nonneg (hΛ_nn (N - n))]
  have hc1 : |(χ_exc (n : ZMod r)).re| ≤ 1 := (ofReal_re_apply_of_quadratic hquad _).2
  have hc2 : |(χ_exc ((N - n : ℕ) : ZMod r)).re| ≤ 1 := (ofReal_re_apply_of_quadratic hquad _).2
  have hprod1 : |(χ_exc (n : ZMod r)).re| * |(χ_exc ((N - n : ℕ) : ZMod r)).re| ≤ 1 := by
    nlinarith [abs_nonneg (χ_exc (n : ZMod r)).re, abs_nonneg (χ_exc ((N - n : ℕ) : ZMod r)).re]
  calc
    oddVonMangoldt n * oddVonMangoldt (N - n) *
        |(χ_exc (n : ZMod r)).re| * |(χ_exc ((N - n : ℕ) : ZMod r)).re|
        = (oddVonMangoldt n * oddVonMangoldt (N - n)) *
            (|(χ_exc (n : ZMod r)).re| * |(χ_exc ((N - n : ℕ) : ZMod r)).re|) := by ring
    _ ≤ (oddVonMangoldt n * oddVonMangoldt (N - n)) * 1 :=
          mul_le_mul_of_nonneg_left hprod1 (mul_nonneg (hΛ_nn n) (hΛ_nn (N - n)))
    _ = oddVonMangoldt n * oddVonMangoldt (N - n) := mul_one _

/-- **$O(\sqrt{X} \log^2 X)$ Collapse of `fullSpectrumTwistedConv` at Every Candidate Failure**:
at every candidate failure `N ∈ dyadicGoldbachFailures X` (`X ≥ 10`), `¬ GoldbachPartition N` forces
`weightedGoldbachConv oddVonMangoldt N ≤ 2 * oddProperPrimePowSum N * log(N - 9)`, so
`|fullSpectrumTwistedConv N χ_exc| ≤ 8 * √X * (1 + log X)^2`. -/
theorem abs_fullSpectrumTwistedConv_le_at_dyadicFailure {X N : ℕ} (hX : 10 ≤ X)
    (hN : N ∈ dyadicGoldbachFailures X)
    {r : ℕ} {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) :
    |fullSpectrumTwistedConv N χ_exc| ≤
      8 * Real.sqrt (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 := by
  have hXR_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have h1 := abs_fullSpectrumTwistedConv_le_weightedGoldbachConv N hquad
  unfold dyadicGoldbachFailures at hN
  rcases mem_filter.mp hN with ⟨hNIoc, hgt2, hEven, hnot_gb⟩
  rcases mem_Ioc.mp hNIoc with ⟨_, hN_le_X⟩
  rcases hEven with ⟨m, hN_mm⟩
  have hN_eq : N = 2 * m := by omega
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by omega
    rw [hm2] at hN_eq
    exact hnot_gb (hN_eq ▸ ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩)
  have hconv_le :
      weightedGoldbachConv oddVonMangoldt N ≤
        2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) := by
    rw [hN_eq]
    by_contra hgt; push Not at hgt
    exact hnot_gb (hN_eq ▸ goldbachPartition_of_oddGoldbachConv_gt hm3 hgt)
  -- Bound `2 * oddProperPrimePowSum N * log(N - 9) ≤ 8 * √X * ℒ^2`.
  have hpp_bound := oddProperPrimePowSum_le_natLog_three_mul_psi_sqrt N
  have hlog3 : (Nat.log 3 (N - 1) : ℝ) ≤ 2 * ℒ := by
    have hl2 : Nat.log 3 (N - 1) ≤ Nat.log 2 X := by
      by_cases hN1 : N - 1 = 0
      · rw [hN1]; simp
      · refine (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr ?_
        calc
          2 ^ Nat.log 3 (N - 1) ≤ 3 ^ Nat.log 3 (N - 1) := Nat.pow_le_pow_left (by decide) _
          _ ≤ N - 1 := Nat.pow_log_le_self 3 hN1
          _ ≤ X := by omega
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    have hpow2 : ((2 ^ Nat.log 2 X : ℕ) : ℝ) ≤ (X : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
    have hlog_pow := Real.log_le_log (by positivity) hpow2
    rw [Nat.cast_pow, Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    have hk_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (Nat.log 2 X : ℝ) from Nat.cast_nonneg _]
    have hc : (Nat.log 3 (N - 1) : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_le.mpr hl2
    dsimp [ℒ]; linarith
  have hpsi_sqrt :
      Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (15 / 8 : ℝ) * Real.sqrt (X : ℝ) := by
    have hs_le : (Nat.sqrt (N - 1) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have hn : Nat.sqrt (N - 1) * Nat.sqrt (N - 1) ≤ X :=
        (Nat.sqrt_le (N - 1)).trans (by omega)
      have hc : (Nat.sqrt (N - 1) : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hXR_pos.le]
        simpa [sq, Nat.cast_mul] using (Nat.cast_le.mpr hn : ((Nat.sqrt (N - 1) * Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (X : ℝ))
      nlinarith [Real.sqrt_nonneg (X : ℝ), show (0 : ℝ) ≤ (Nat.sqrt (N - 1) : ℝ) by positivity]
    exact (chebyshev_psi_nat_le_fifteen_eighths _).trans
      (mul_le_mul_of_nonneg_left hs_le (by positivity))
  have hlogN9 : Real.log ((N - 9 : ℕ) : ℝ) ≤ ℒ := by
    by_cases hN9 : N - 9 = 0
    · rw [hN9]; simp; dsimp [ℒ]
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
    · have hl := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN9))
        (Nat.cast_le.mpr (by omega : N - 9 ≤ X))
      dsimp [ℒ]; linarith
  have hpp_nn : 0 ≤ oddProperPrimePowSum N :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hpp_prod : oddProperPrimePowSum N ≤ (15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ :=
    (hpp_bound.trans (mul_le_mul hlog3 hpsi_sqrt hpsi_nn (by positivity))).trans_eq (by ring)
  have h2 : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
      ((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ := by
    by_cases hlog_nn : 0 ≤ Real.log ((N - 9 : ℕ) : ℝ)
    · exact mul_le_mul hpp_prod hlogN9 hlog_nn (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos hpp_nn (le_of_not_ge hlog_nn)).trans (by positivity)
  have h3 : 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) ≤
      8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
    have : 0 ≤ Real.sqrt (X : ℝ) * ℒ ^ 2 := by positivity
    linarith [show 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) =
      (15 / 2 : ℝ) * (Real.sqrt (X : ℝ) * ℒ ^ 2) by ring]
  linarith

/-! ## 3. Unconditional AP-Hypothesis-Free Grouped Dyadic Failure Theorem Coupling Phase 14 -/

/-- **Unconditional AP-Hypothesis-Free Grouped Three-Term Dyadic Failure Theorem**:
combines Phase 14's unconditional `abs_oddPrimeCountAP_one_sub_le_polylog` and
`exists_exceptionalCharacter_cesaro_and_pointwise_polylog` with the complete grouped three-term
major-arc model restricted strictly to candidate failures `N ∈ dyadicGoldbachFailures X`:
- **zero** `hPNT₁` or `hAP_ne` hypotheses remain (both are discharged unconditionally for every
  `B, A ∈ ℕ` with `(Q_* : ℝ) ≤ (1 + log X)^B`), and
- **no** premature drop of `cutoffSingularSeries * archimedeanKernelIntegral` to `X / 4` is made:
  it suffices that for candidate failures `N ∈ dyadicGoldbachFailures X` against the Page witness
  `(r, χ_exc)`, the grouped three-term major-arc model is at least `μ_model`, where
  `μ_net + 8 √X ℒ^2 + 400 Q_*^5 (ℒ + (C_1(A) + C_2(B, A)) X / ℒ^A) ≤ μ_model`. -/
theorem unconditional_card_dyadicGoldbachFailures_of_groupedThreeTerms
    (B A : ℕ) {X Q_star : ℕ} (hX : 2048 ≤ X) (hQs : 2 ≤ Q_star)
    (hQs_cube : 5 * Q_star ^ 3 ≤ X)
    (hQs_poly : (Q_star : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B)
    {μ_model μ_net : ℝ} (hμ_pos : 0 < μ_net)
    (hmodel_on_failures :
      ∀ (r : ℕ) [NeZero r] (χ_exc : DirichletCharacter ℂ r),
        5 ≤ r → χ_exc.IsPrimitive → χ_exc ^ 2 = 1 →
        let Q₀ : ℕ := Nat.factorial Q_star
        let M : ℕ := 2 * Q₀ * X
        let H : ℕ := 4 * Q_star * Q₀
        ∀ N ∈ dyadicGoldbachFailures X,
          μ_model ≤
            coprimeCutoffSingularSeries Q_star r N *
              (truncatedSingularSeries r N * archimedeanKernelIntegral M X H N +
                2 * exceptionalCrossLocalFactor χ_exc N * crossArchimedeanKernel M X H N χ_exc +
                exceptionalDiagLocalFactor χ_exc N * twistedArchimedeanKernel M X H N χ_exc) +
            cutoffSingularSeriesRem Q_star r N * archimedeanKernelIntegral M X H N)
    (hbudget :
      let ℒ : ℝ := 1 + Real.log (X : ℝ)
      let E₁ : ℝ := oddPNTPolylogConst A * (X : ℝ) / ℒ ^ A
      let E_ne : ℝ := pointwiseNonExceptionalPolylogConst B A * (X : ℝ) / ℒ ^ A
      μ_net + 8 * Real.sqrt (X : ℝ) * ℒ ^ 2 +
        400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) ≤ μ_model) :
    ((dyadicGoldbachFailures X).card : ℝ) / (X : ℝ) ≤
      90100 * ((X : ℝ) / μ_net) ^ 2 * (1 + Real.log (X : ℝ)) ^ 9 *
        (1 / (Q_star : ℝ) + 1 / (eighthRootReal (X : ℝ)) ^ 2) := by
  obtain ⟨r, hnz_r, χ_exc, hr5, hprim_exc, hsq_exc, _, hAP_ne_raw⟩ :=
    exists_exceptionalCharacter_cesaro_and_pointwise_polylog B A (by omega : 2 ≤ X) hQs hQs_poly
  let _ : NeZero r := hnz_r
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hXR_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQsR_pos : (0 : ℝ) < (Q_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℒ_pos : 0 < ℒ := by
    dsimp [ℒ]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ X))]
  set E₁ : ℝ := oddPNTPolylogConst A * (X : ℝ) / ℒ ^ A
  set E_ne : ℝ := pointwiseNonExceptionalPolylogConst B A * (X : ℝ) / ℒ ^ A
  have hE₁_nn : 0 ≤ E₁ := by
    dsimp [E₁]; have := oddPNTPolylogConst_pos A; positivity
  have hE_ne_nn : 0 ≤ E_ne := by
    dsimp [E_ne]; have := pointwiseNonExceptionalPolylogConst_pos B A; positivity
  have hPNT₁ : ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t 1 0 - (t : ℝ)| ≤ E₁ := by
    intro t ht
    exact abs_oddPrimeCountAP_one_sub_le_polylog A (by omega : 2 ≤ X) t
      (mem_Icc.mpr ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans (Nat.sub_le X 1)⟩)
  have hAP_ne : ∀ q ∈ Icc 1 Q_star, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤ E_ne := by
    intro q hq b hb t ht
    have : NeZero q := ⟨(lt_of_lt_of_le zero_lt_one (mem_Icc.mp hq).1).ne'⟩
    rcases mem_filter.mp hb with ⟨hb_r, hcop_b⟩
    exact hAP_ne_raw q hq b (mem_range.mp hb_r) hcop_b t ht
  set Q₀ : ℕ := Nat.factorial Q_star
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  have hQ₀_pos : 0 < Q₀ := Nat.factorial_pos Q_star
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have h2X_le_M : 2 * X ≤ M := by dsimp [M]; nlinarith
  have hQs_sq : Q_star ^ 2 ≤ X := by nlinarith
  have hcover : M ≤ (H + 1) * (X / Q_star) := by
    have hX_div : X ≤ Q_star * (X / Q_star) + Q_star := by
      have hmod := Nat.div_add_mod X Q_star
      have hlt : X % Q_star < Q_star := Nat.mod_lt X (by omega)
      omega
    have h1_le_div : 1 ≤ X / Q_star := Nat.div_pos (by nlinarith) (by omega)
    have h2X : 2 * X ≤ 4 * Q_star * (X / Q_star) := by nlinarith
    calc
      M = Q₀ * (2 * X) := by dsimp [M]; ring
      _ ≤ Q₀ * (4 * Q_star * (X / Q_star)) := Nat.mul_le_mul_left Q₀ h2X
      _ = H * (X / Q_star) := by dsimp [H]; ring
      _ ≤ (H + 1) * (X / Q_star) := Nat.mul_le_mul_right _ (Nat.le_succ H)
  have hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hq_le⟩
    exact dvd_trans (Nat.dvd_factorial hq1 hq_le)
      (dvd_trans (dvd_mul_left Q₀ 2) (dvd_mul_right (2 * Q₀) X))
  -- Show `dyadicGoldbachFailures X ⊆ oddGoldbachExceptions M X (fareyMajorArcs M Q_star H) μ_net`.
  have hsub_exc :
      dyadicGoldbachFailures X ⊆
        oddGoldbachExceptions M X (fareyMajorArcs M Q_star H) μ_net := by
    intro N hN
    have hN_fail := hN
    unfold dyadicGoldbachFailures at hN
    rcases mem_filter.mp hN with ⟨hNIoc, hgt2, hEven, hnot_gb⟩
    rcases mem_Ioc.mp hNIoc with ⟨_, hN_le_X⟩
    have h6 : 6 ≤ N := by
      rcases hEven with ⟨m, rfl⟩
      by_contra hlt
      have hm2 : m = 2 := by omega
      subst hm2
      exact hnot_gb ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
    have hmodel_N := hmodel_on_failures r χ_exc hr5 hprim_exc hsq_exc N hN_fail
    rw [← exceptionalThreeTerms_eq_grouped_local_add_rem] at hmodel_N
    have herr := (abs_le.mp (abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_factorial_le
      (N := N) (by omega : 10 ≤ X) hQs hQs_cube hprim_exc hsq_exc hE₁_nn hE_ne_nn hPNT₁ hAP_ne)).1
    -- Bound `2 * oddProperPrimePowSum N * log(N - 9) ≤ 8 * √X * ℒ^2`.
    have hpp_le : 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
      have h1 := oddProperPrimePowSum_le_natLog_three_mul_psi_sqrt N
      have hlog3 : (Nat.log 3 (N - 1) : ℝ) ≤ 2 * ℒ := by
        have hl2 : Nat.log 3 (N - 1) ≤ Nat.log 2 X := by
          by_cases hN1 : N - 1 = 0
          · rw [hN1]; simp
          · refine (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr ?_
            calc
              2 ^ Nat.log 3 (N - 1) ≤ 3 ^ Nat.log 3 (N - 1) := Nat.pow_le_pow_left (by decide) _
              _ ≤ N - 1 := Nat.pow_log_le_self 3 hN1
              _ ≤ X := by omega
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9.le]
          rw [← Real.log_exp (1 / 2 : ℝ)]
          exact Real.log_le_log (Real.exp_pos _) hexp
        have hpow2 : ((2 ^ Nat.log 2 X : ℕ) : ℝ) ≤ (X : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
        have hlog_pow := Real.log_le_log (by positivity) hpow2
        rw [Nat.cast_pow, Real.log_pow] at hlog_pow; norm_num at hlog_pow
        have hk_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (Nat.log 2 X : ℝ) from Nat.cast_nonneg _]
        have hc : (Nat.log 3 (N - 1) : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_le.mpr hl2
        dsimp [ℒ]; linarith
      have hpsi_sqrt :
          Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (15 / 8 : ℝ) * Real.sqrt (X : ℝ) := by
        have hs_le : (Nat.sqrt (N - 1) : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have hn : Nat.sqrt (N - 1) * Nat.sqrt (N - 1) ≤ X := (Nat.sqrt_le (N - 1)).trans (by omega)
          have hc : (Nat.sqrt (N - 1) : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hXR_pos.le]
            simpa [sq, Nat.cast_mul] using (Nat.cast_le.mpr hn : ((Nat.sqrt (N - 1) * Nat.sqrt (N - 1) : ℕ) : ℝ) ≤ (X : ℝ))
          nlinarith [Real.sqrt_nonneg (X : ℝ), show (0 : ℝ) ≤ (Nat.sqrt (N - 1) : ℝ) by positivity]
        exact (chebyshev_psi_nat_le_fifteen_eighths _).trans
          (mul_le_mul_of_nonneg_left hs_le (by positivity))
      have hlogN9 : Real.log ((N - 9 : ℕ) : ℝ) ≤ ℒ := by
        by_cases hN9 : N - 9 = 0
        · rw [hN9]; simp; exact hℒ_pos.le
        · have hl := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN9))
            (Nat.cast_le.mpr (by omega : N - 9 ≤ X))
          dsimp [ℒ]; linarith
      have hpp_nn : 0 ≤ oddProperPrimePowSum N := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hpsi_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hpp_prod : oddProperPrimePowSum N ≤ (15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ :=
        (h1.trans (mul_le_mul hlog3 hpsi_sqrt hpsi_nn (by positivity))).trans_eq (by ring)
      have h2 : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
          ((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ := by
        by_cases hlog_nn : 0 ≤ Real.log ((N - 9 : ℕ) : ℝ)
        · exact mul_le_mul hpp_prod hlogN9 hlog_nn (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos hpp_nn (le_of_not_ge hlog_nn)).trans (by positivity)
      have h3 : 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) ≤ 8 * Real.sqrt (X : ℝ) * ℒ ^ 2 := by
        have : 0 ≤ Real.sqrt (X : ℝ) * ℒ ^ 2 := by positivity
        linarith [show 2 * (((15 / 4 : ℝ) * Real.sqrt (X : ℝ) * ℒ) * ℒ) =
          (15 / 2 : ℝ) * (Real.sqrt (X : ℝ) * ℒ ^ 2) by ring]
      linarith
    have hmaj_N : μ_net + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N := by
      change -(400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne)) ≤
        arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N -
          (cutoffSingularSeries Q_star N * archimedeanKernelIntegral M X H N +
            2 * exceptionalCrossLocalFactor χ_exc N *
              coprimeCutoffSingularSeries Q_star r N *
                crossArchimedeanKernel M X H N χ_exc +
            exceptionalDiagLocalFactor χ_exc N *
              coprimeCutoffSingularSeries Q_star r N *
                twistedArchimedeanKernel M X H N χ_exc) at herr
      change μ_net + 8 * Real.sqrt (X : ℝ) * ℒ ^ 2 +
        400 * ((Q_star : ℝ) ^ 5) * (ℒ + E₁ + E_ne) ≤ μ_model at hbudget
      linarith
    unfold oddGoldbachExceptions
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h6, hN_le_X⟩, hEven, hnot_gb, hmaj_N⟩
  -- Apply `card_oddGoldbachExceptions_mul_sq_le_minorArc_l4` + Vinogradov minor-arc sup bound.
  have hcard_le : ((dyadicGoldbachFailures X).card : ℝ) ≤
      ((oddGoldbachExceptions M X (fareyMajorArcs M Q_star H) μ_net).card : ℝ) := by
    exact_mod_cast card_le_card hsub_exc
  have hfail := (mul_le_mul_of_nonneg_right hcard_le (sq_nonneg μ_net)).trans
    (card_oddGoldbachExceptions_mul_sq_le_minorArc_l4 (by omega : 1 ≤ X) h2X_le_M
      (fareyMajorArcs_subset_range hM_pos) hμ_pos.le)
  set B_sup : ℝ := 155 * (X : ℝ) * ℒ ^ 4 *
    (1 / Real.sqrt (Q_star : ℝ) + 1 / eighthRootReal (X : ℝ))
  have hsup_sq : ∀ freq ∈ range M \ fareyMajorArcs M Q_star H,
      ‖expSum M X oddVonMangoldt freq‖ ^ 2 ≤ B_sup ^ 2 := by
    intro freq hfreq
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_expSum_oddVonMangoldt_le_on_fareyMinorArcs hM_pos (by omega : 2 ≤ X)
        (by omega : 1 ≤ Q_star) hQs_sq hcover hdvdM hfreq) 2
  have hl4 := minorArc_l4_le_sup_mul_sum_sq hM_pos (by omega : X ≤ M)
    oddVonMangoldt (fareyMajorArcs M Q_star H) (sq_nonneg B_sup) hsup_sq
  have hl2 := (sum_Icc_oddVonMangoldt_sq_le X).trans
    (mul_le_mul_of_nonneg_left (by dsimp [ℒ]; linarith : Real.log (X : ℝ) ≤ ℒ) (by positivity))
  set y : ℝ := eighthRootReal (X : ℝ)
  have hy_pos : 0 < y :=
    lt_of_lt_of_le zero_lt_one (one_le_eighthRootReal (Nat.one_le_cast.mpr (by omega)))
  have hB_sq_le :
      B_sup ^ 2 ≤ 48050 * (X : ℝ) ^ 2 * ℒ ^ 8 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    have hcs2 : (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 ≤ 2 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
      have hsq1 : (1 / Real.sqrt (Q_star : ℝ)) ^ 2 = 1 / (Q_star : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hQsR_pos.le]
      have hsq2 : (1 / y) ^ 2 = 1 / y ^ 2 := by rw [div_pow, one_pow]
      linarith [sq_nonneg (1 / Real.sqrt (Q_star : ℝ) - 1 / y),
        show (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 +
            (1 / Real.sqrt (Q_star : ℝ) - 1 / y) ^ 2 =
          2 * ((1 / Real.sqrt (Q_star : ℝ)) ^ 2 + (1 / y) ^ 2) by ring]
    have hB_exp : B_sup ^ 2 = (155 ^ 2 : ℝ) * (X : ℝ) ^ 2 * ℒ ^ 8 *
        (1 / Real.sqrt (Q_star : ℝ) + 1 / y) ^ 2 := by dsimp [B_sup]; ring
    rw [hB_exp]
    exact (mul_le_mul_of_nonneg_left hcs2 (by positivity)).trans_eq (by ring)
  have h90100 :
      ((dyadicGoldbachFailures X).card : ℝ) * μ_net ^ 2 ≤
        90100 * (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2) := by
    have hm1 := mul_le_mul_of_nonneg_left hl2 (sq_nonneg B_sup)
    have hm2 : ((dyadicGoldbachFailures X).card : ℝ) * μ_net ^ 2 ≤
        ((15 / 8 : ℝ) * B_sup ^ 2) * ((X : ℝ) * ℒ) := by linarith
    have hm3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB_sq_le (by positivity : (0 : ℝ) ≤ 15 / 8))
      (by positivity : (0 : ℝ) ≤ (X : ℝ) * ℒ)
    have hcoef : (15 / 8 : ℝ) * 48050 ≤ 90100 := by norm_num
    have hm4 := mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ (X : ℝ) ^ 3 * ℒ ^ 9 * (1 / (Q_star : ℝ) + 1 / y ^ 2))
    exact hm2.trans (hm3.trans ((le_of_eq (by ring)).trans (hm4.trans_eq (by ring))))
  rw [div_le_iff₀ hXR_pos]
  have hdiv_μ := (le_div_iff₀ (sq_pos_of_pos hμ_pos)).mpr h90100
  exact hdiv_μ.trans_eq (by field_simp [hμ_pos.ne'])

end TruthMines.GoldbachConjecture

end
