/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Log
public import TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective
public import TruthMines.GoldbachConjecture.Foundations

/-!
# Exact Parity Major-Arc Doubling and All-Range Coprime Von Mangoldt Positivity

Resolves the finite-scale parity major-arc evaluation ($r = m$) and eliminates small-number
proper-prime-power contamination ($2^k$ and non-coprime $p^k$) in the binary Goldbach von Mangoldt
convolution:

1. **Exact $r = m$ Parity Major-Arc Evaluation & $(q = 1, q = 2)$ Energy Doubling**
   (`sum_even_vonMangoldt_eq_natLog_mul_log_two`, `midpointCosSum_self`,
   `principal_add_parity_majorArc_energy`, `principal_add_parity_majorArc_ge_chebyshev`):
   proves $(-1)^{m+1} C_m(m) = \psi(2m - 1) - 2 \lfloor \log_2(2m - 1) \rfloor \log 2$ and couples
   $C_m(0)^2 + C_m(m)^2$ with `chebyshev_psi_ge` to obtain an explicit quadratic lower bound on the
   combined $(q = 1, q = 2)$ major-arc energy.
2. **Coprime-Sifted Binary Von Mangoldt Positivity & Effective $\sqrt{N}$ Chebyshev Bound**
   (`coprimeGoldbachConv_sub_primeLogSum_le`, `goldbachPartition_of_coprimeGoldbachConv_gt`,
   `coprimeGoldbachCriterion_twelve`, `coprimeProperPrimePowSum_le_natLog_mul_psi_sqrt`):
   restricting $\Lambda$ to integers coprime to $2m$ preserves 100% of genuine Goldbach prime pairs
   for every composite $m \ge 4$ while eliminating all powers of $2$ and all prime powers sharing a
   factor with $m$ (in particular curing the $N = 12$ counterexample to the raw threshold with zero
   contamination), and bounds the surviving odd proper-prime-power sum explicitly via
   $\lfloor \log_2(N - 1) \rfloor \psi(\sqrt{N - 1})$ and `chebyshev_psi_le`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds

/-! ## 1. Exact Evaluation of the Parity Major Arc $C_m(m)$ and $(q = 1, 2)$ Energy Doubling -/

/-- An even positive integer `a` has `Λ(a) ≠ 0` if and only if `a = 2 ^ k` for some `k ≥ 1`. -/
theorem even_and_vonMangoldt_ne_zero_iff {a : ℕ} (ha : 1 ≤ a) :
    (Even a ∧ Λ a ≠ 0) ↔ ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k = a := by
  constructor
  · rintro ⟨heven, hΛ⟩
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    rcases hΛ with ⟨p, k, hp, hk, hpk⟩
    have h2a : 2 ∣ a := even_iff_two_dvd.mp heven
    have h2pk : 2 ∣ p ^ k := hpk.symm ▸ h2a
    have h2p : 2 ∣ p := Nat.prime_two.prime.dvd_of_dvd_pow h2pk
    have hp2 : p = 2 := (((Nat.dvd_prime hp).mp h2p).resolve_left (by decide)).symm
    exact ⟨k, hk, hp2 ▸ hpk⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨2 ^ (k - 1), by
      have hk1 : k = (k - 1) + 1 := by omega
      nth_rw 1 [hk1]
      ring⟩, ?_⟩
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff]
    exact ⟨2, k, Nat.prime_two, hk, rfl⟩

/-- Exact evaluation of the even-index von Mangoldt sum:
`∑_{1 ≤ a ≤ M, Even a} Λ(a) = ⌊log₂ M⌋ · log 2`. -/
theorem sum_even_vonMangoldt_eq_natLog_mul_log_two (M : ℕ) :
    ∑ a ∈ (Icc 1 M).filter Even, Λ a = (Nat.log 2 M : ℝ) * Real.log 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  · classical
    let S_nz := (Icc 1 M).filter (fun a => Even a ∧ Λ a ≠ 0)
    have hfilter_eq : ∑ a ∈ (Icc 1 M).filter Even, Λ a = ∑ a ∈ S_nz, Λ a := by
      symm
      refine sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
      · rcases mem_filter.mp ha with ⟨haI, hev, _⟩
        exact mem_filter.mpr ⟨haI, hev⟩
      · rcases mem_filter.mp ha with ⟨haI, hev⟩
        by_contra hne
        exact hnot (mem_filter.mpr ⟨haI, hev, hne⟩)
    rw [hfilter_eq]
    have hbij : ∑ a ∈ S_nz, Λ a = ∑ k ∈ Icc 1 (Nat.log 2 M), Real.log 2 := by
      symm
      refine sum_bij (fun k _ => 2 ^ k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases mem_Icc.mp hk with ⟨hk1, hkL⟩
        have hpow_le : 2 ^ k ≤ M := (Nat.le_log_iff_pow_le (by decide) hM).mp hkL
        have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpow_pos, hpow_le⟩,
          (even_and_vonMangoldt_ne_zero_iff hpow_pos).mpr ⟨k, hk1, rfl⟩⟩
      · intro k1 _ k2 _ heq
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) heq
      · intro a ha
        rcases mem_filter.mp ha with ⟨haI, hev, hΛ⟩
        rcases mem_Icc.mp haI with ⟨ha1, haM⟩
        rcases (even_and_vonMangoldt_ne_zero_iff ha1).mp ⟨hev, hΛ⟩ with ⟨k, hk1, hpk⟩
        have hkL : k ≤ Nat.log 2 M :=
          (Nat.le_log_iff_pow_le (by decide) hM).mpr (hpk.trans_le haM)
        exact ⟨k, mem_Icc.mpr ⟨hk1, hkL⟩, hpk⟩
      · intro k hk
        have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        norm_num
    rw [hbij, sum_const, Nat.card_Icc]
    have hsimp : Nat.log 2 M + 1 - 1 = Nat.log 2 M := by omega
    rw [hsimp, nsmul_eq_mul]

/-- **Exact Parity Major-Arc Formula (`r = m`)**:
`(-1)^(m + 1) * C_m(m) = ψ(2m - 1) - 2 * ⌊log₂(2m - 1)⌋ * log 2` for every `m ≥ 1`. -/
theorem midpointCosSum_self {m : ℕ} (hm : 0 < m) :
    (-1 : ℝ) ^ (m + 1) * midpointCosSum m m =
      Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) -
        2 * (Nat.log 2 (2 * m - 1) : ℝ) * Real.log 2 := by
  unfold midpointCosSum
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcos : ∀ a : ℕ,
      (-1 : ℝ) ^ (m + 1) * (Λ a * Real.cos (Real.pi * (m : ℝ) * ((a : ℝ) - (m : ℝ)) / (m : ℝ))) =
        if Even a then -Λ a else Λ a := by
    intro a
    have hang : Real.pi * (m : ℝ) * ((a : ℝ) - (m : ℝ)) / (m : ℝ) =
        (((a : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast
      field_simp [hmR]
    rw [hang, Real.cos_int_mul_pi]
    have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ ((a : ℤ) - (m : ℤ)) =
        (-1 : ℝ) ^ ((a : ℤ) + 1) := by
      rw [← zpow_natCast (-1 : ℝ) (m + 1), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      congr 1
      push_cast
      omega
    have hmul : (-1 : ℝ) ^ (m + 1) * (Λ a * (-1 : ℝ) ^ ((a : ℤ) - (m : ℤ))) =
        ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ ((a : ℤ) - (m : ℤ))) * Λ a := by ring
    rw [hmul, hpow]
    have hz : ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hz, zpow_natCast]
    by_cases hev : Even a
    · simp only [hev, ↓reduceIte]
      rcases hev with ⟨t, rfl⟩
      have hodd : Odd (t + t + 1) := ⟨t, by ring⟩
      rw [hodd.neg_one_pow]
      ring
    · simp only [hev, ↓reduceIte]
      have hodd_a : Odd a := Nat.not_even_iff_odd.mp hev
      rcases hodd_a with ⟨t, rfl⟩
      have hev1 : Even (2 * t + 1 + 1) := ⟨t + 1, by ring⟩
      rw [hev1.neg_one_pow, one_mul]
  rw [mul_sum, sum_congr rfl (fun a _ => hcos a)]
  classical
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 (2 * m - 1)) Even
    (fun a => if Even a then -Λ a else Λ a)
  have hev_sum : ∑ a ∈ (Icc 1 (2 * m - 1)).filter Even, (if Even a then -Λ a else Λ a) =
      -(∑ a ∈ (Icc 1 (2 * m - 1)).filter Even, Λ a) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a ha => ?_
    simp [(mem_filter.mp ha).2]
  have hodd_sum : ∑ a ∈ (Icc 1 (2 * m - 1)).filter (fun a => ¬ Even a),
      (if Even a then -Λ a else Λ a) =
      ∑ a ∈ (Icc 1 (2 * m - 1)).filter (fun a => ¬ Even a), Λ a := by
    refine sum_congr rfl fun a ha => ?_
    simp [(mem_filter.mp ha).2]
  have hpsi_eq : Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) =
      (∑ a ∈ (Icc 1 (2 * m - 1)).filter Even, Λ a) +
        ∑ a ∈ (Icc 1 (2 * m - 1)).filter (fun a => ¬ Even a), Λ a := by
    rw [sum_filter_add_sum_filter_not, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have h0 : Icc 0 (2 * m - 1) = insert 0 (Icc 1 (2 * m - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h0, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have halg : ∑ a ∈ Icc 1 (2 * m - 1), (if Even a then -Λ a else Λ a) =
      Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) -
        2 * (∑ a ∈ (Icc 1 (2 * m - 1)).filter Even, Λ a) := by
    linarith [hsplit, hev_sum, hodd_sum, hpsi_eq]
  rw [halg, sum_even_vonMangoldt_eq_natLog_mul_log_two]
  ring

/-- **Combined $(q = 1, q = 2)$ Major-Arc Energy Doubling Identity**: for every `m ≥ 1`,
`C_m(0)^2 + C_m(m)^2 = ψ(2m - 1)^2 + (ψ(2m - 1) - 2 ⌊log₂(2m - 1)⌋ log 2)^2`. -/
theorem principal_add_parity_majorArc_energy {m : ℕ} (hm : 0 < m) :
    midpointCosSum m 0 ^ 2 + midpointCosSum m m ^ 2 =
      Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) ^ 2 +
        (Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) -
          2 * (Nat.log 2 (2 * m - 1) : ℝ) * Real.log 2) ^ 2 := by
  rw [midpointCosSum_zero]
  have hsq : midpointCosSum m m ^ 2 = ((-1 : ℝ) ^ (m + 1) * midpointCosSum m m) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    have hev : Even ((m + 1) * 2) := ⟨m + 1, by ring⟩
    rw [hev.neg_one_pow, one_mul]
  rw [hsq, midpointCosSum_self hm]

/-- Effective quadratic Chebyshev lower bound on the combined $(q = 1, q = 2)$ major-arc energy
for every `m ≥ 16` (`2m - 1 ≥ 31 ≥ 30`). -/
theorem principal_add_parity_majorArc_ge_chebyshev {m : ℕ} (hm : 16 ≤ m)
    (hpos : 0 ≤ chebyshevConst * ((2 * m - 1 : ℕ) : ℝ) -
      5 * Real.log (((2 * m - 1 : ℕ) : ℝ) + 1) - 1 -
      2 * (Nat.log 2 (2 * m - 1) : ℝ) * Real.log 2) :
    (chebyshevConst * ((2 * m - 1 : ℕ) : ℝ) -
        5 * Real.log (((2 * m - 1 : ℕ) : ℝ) + 1) - 1) ^ 2 +
      (chebyshevConst * ((2 * m - 1 : ℕ) : ℝ) -
        5 * Real.log (((2 * m - 1 : ℕ) : ℝ) + 1) - 1 -
        2 * (Nat.log 2 (2 * m - 1) : ℝ) * Real.log 2) ^ 2 ≤
      midpointCosSum m 0 ^ 2 + midpointCosSum m m ^ 2 := by
  rw [principal_add_parity_majorArc_energy (by omega)]
  have h30 : (30 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 30 ≤ 2 * m - 1)
  have hpsi := chebyshev_psi_ge h30
  have h2log_nn : 0 ≤ 2 * (Nat.log 2 (2 * m - 1) : ℝ) * Real.log 2 := by
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hlow_nn : 0 ≤ chebyshevConst * ((2 * m - 1 : ℕ) : ℝ) -
      5 * Real.log (((2 * m - 1 : ℕ) : ℝ) + 1) - 1 := by linarith
  have hsq1 : (chebyshevConst * ((2 * m - 1 : ℕ) : ℝ) -
      5 * Real.log (((2 * m - 1 : ℕ) : ℝ) + 1) - 1) ^ 2 ≤
      Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlow_nn hpsi 2
  have hsq2 : (chebyshevConst * ((2 * m - 1 : ℕ) : ℝ) -
      5 * Real.log (((2 * m - 1 : ℕ) : ℝ) + 1) - 1 -
      2 * (Nat.log 2 (2 * m - 1) : ℝ) * Real.log 2) ^ 2 ≤
      (Chebyshev.psi ((2 * m - 1 : ℕ) : ℝ) -
        2 * (Nat.log 2 (2 * m - 1) : ℝ) * Real.log 2) ^ 2 :=
    pow_le_pow_left₀ hpos (by linarith) 2
  linarith

/-! ## 2. All-Range Coprime-Sifted Von Mangoldt Positivity & $\sqrt{N}$ Chebyshev Bound -/

/-- The von Mangoldt weight sifted to integers coprime to `M`:
`Λ_M(a) = if Coprime a M then Λ(a) else 0`. -/
def coprimeVonMangoldt (M a : ℕ) : ℝ :=
  if Nat.Coprime a M then Λ a else 0

theorem coprimeVonMangoldt_of_coprime {M a : ℕ} (h : Nat.Coprime a M) :
    coprimeVonMangoldt M a = Λ a := by
  unfold coprimeVonMangoldt
  split_ifs
  rfl

/-- The coprime-sifted binary von Mangoldt Goldbach convolution at `N`:
`∑_{a = 1}^{N - 1} Λ_N(a) Λ_N(N - a)`. -/
def coprimeGoldbachConv (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (N - 1), coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a)

/-- Sum of `Λ(a)` over proper prime powers `1 ≤ a ≤ N - 1` coprime to `N`. -/
def coprimeProperPrimePowSum (N : ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => Nat.Coprime a N ∧ ¬ Nat.Prime a), Λ a

/-- Every non-prime integer `a` coprime to an even number `2 * m` (`m ≥ 1`) with `Λ(a) ≠ 0` is an
odd proper prime power `p ^ k` (`p ≥ 3`, `k ≥ 2`), hence satisfies `9 ≤ a`. -/
theorem nine_le_of_coprime_even_not_prime_vonMangoldt_ne_zero {N a : ℕ}
    (hNeven : Even N) (hNpos : 0 < N) (hcop : Nat.Coprime a N) (hnp : ¬ Nat.Prime a)
    (hΛ : Λ a ≠ 0) : 9 ≤ a := by
  rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
  rcases hΛ with ⟨p, k, hp, hk_pos, hpk⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [pow_one] at hpk
    exact hnp (hpk ▸ hp)
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    subst hp2
    rcases hNeven with ⟨m, rfl⟩
    have h2a : 2 ∣ a := hpk ▸ dvd_pow_self 2 (by omega : k ≠ 0)
    have h2N : 2 ∣ m + m := ⟨m, by ring⟩
    have h21 : 2 ∣ Nat.gcd a (m + m) := Nat.dvd_gcd h2a h2N
    rw [hcop.gcd_eq_one] at h21
    norm_num at h21
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  calc
    9 = 3 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
    _ = a := hpk

/-- For any composite midpoint `m ≥ 4`, every prime pair `a + (2m - a) = 2m` automatically has
`Coprime a (2m)` and `Coprime (2m - a) (2m)`. -/
theorem prime_pair_coprime_two_mul_of_composite {m a : ℕ} (hm4 : 4 ≤ m) (hcomp : ¬ Nat.Prime m)
    (ha : a ∈ Icc 1 (2 * m - 1)) (hpa : Nat.Prime a) (hpNa : Nat.Prime (2 * m - a)) :
    Nat.Coprime a (2 * m) ∧ Nat.Coprime (2 * m - a) (2 * m) := by
  have haM := (mem_Icc.mp ha).2
  have ha_ne_two : a ≠ 2 := by
    intro ha2
    have h2m2 : 2 * m - a = 2 * (m - 1) := by omega
    rw [h2m2] at hpNa
    rcases (Nat.dvd_prime hpNa).mp ⟨m - 1, rfl⟩ with h1 | heq
    · norm_num at h1
    · omega
  have hNa_ne_two : 2 * m - a ≠ 2 := by
    intro h2
    have ha_eq : a = 2 * (m - 1) := by omega
    rw [ha_eq] at hpa
    rcases (Nat.dvd_prime hpa).mp ⟨m - 1, rfl⟩ with h1 | heq
    · norm_num at h1
    · omega
  have hcop_a : Nat.Coprime a (2 * m) := by
    refine hpa.coprime_iff_not_dvd.mpr fun hdvd => ?_
    rcases hpa.prime.dvd_mul.mp hdvd with h2 | hm_dvd
    · exact ha_ne_two (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hpa.ne_one)
    · have ha_dvd_sub : a ∣ 2 * m - a := Nat.dvd_sub hdvd dvd_rfl
      rcases (Nat.dvd_prime hpNa).mp ha_dvd_sub with h1 | heq
      · exact hpa.ne_one h1
      · have ham : a = m := by omega
        exact hcomp (ham ▸ hpa)
  have hcop_Na : Nat.Coprime (2 * m - a) (2 * m) := by
    refine hpNa.coprime_iff_not_dvd.mpr fun hdvd => ?_
    rcases hpNa.prime.dvd_mul.mp hdvd with h2 | hm_dvd
    · exact hNa_ne_two (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hpNa.ne_one)
    · have hsub_eq : 2 * m - (2 * m - a) = a := by omega
      have h_dvd_a : 2 * m - a ∣ a := by
        have hd := Nat.dvd_sub hdvd dvd_rfl
        rwa [hsub_eq] at hd
      rcases (Nat.dvd_prime hpa).mp h_dvd_a with h1 | heq
      · exact hpNa.ne_one h1
      · have ham : a = m := by omega
        exact hcomp (ham ▸ hpa)
  exact ⟨hcop_a, hcop_Na⟩

/-- **All-Range Coprime Contamination Bound**: for every composite `m ≥ 4`,
`coprimeGoldbachConv (2m) - goldbachPrimeLogSum (2m) ≤ 2 * coprimeProperPrimePowSum (2m) * log(2m - 9)`.
At `m = 4, 6` (`2m = 8, 12`), the right-hand side is identically `0`. -/
theorem coprimeGoldbachConv_sub_primeLogSum_le {m : ℕ} (hm4 : 4 ≤ m) (hcomp : ¬ Nat.Prime m) :
    coprimeGoldbachConv (2 * m) - goldbachPrimeLogSum (2 * m) ≤
      2 * coprimeProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) := by
  let N := 2 * m
  let P2 : ℕ → Prop := fun a => Nat.Prime a ∧ Nat.Prime (N - a)
  classical
  have hprime_eq :
      ∑ a ∈ (Icc 1 (N - 1)).filter P2, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) =
        goldbachPrimeLogSum N := by
    unfold goldbachPrimeLogSum
    refine sum_congr rfl fun a ha => ?_
    rcases mem_filter.mp ha with ⟨haI, hpa, hpNa⟩
    rcases prime_pair_coprime_two_mul_of_composite hm4 hcomp haI hpa hpNa with ⟨hc1, hc2⟩
    have hp2m : Nat.Prime (2 * m - a) := hpNa
    dsimp [N]
    rw [coprimeVonMangoldt_of_coprime hc1, coprimeVonMangoldt_of_coprime hc2,
      ArithmeticFunction.vonMangoldt_apply_prime hpa,
      ArithmeticFunction.vonMangoldt_apply_prime hp2m]
  have hdecomp : coprimeGoldbachConv N - goldbachPrimeLogSum N =
      ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a),
        coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) := by
    unfold coprimeGoldbachConv
    rw [← hprime_eq,
      ← sum_filter_add_sum_filter_not (Icc 1 (N - 1)) P2
        (fun a => coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a))]
    ring
  rw [hdecomp]
  have hcv_nn : ∀ b : ℕ, 0 ≤ coprimeVonMangoldt N b := by
    intro b; unfold coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  let S1 := (Icc 1 (N - 1)).filter (fun a => Nat.Coprime a N ∧ ¬ Nat.Prime a)
  let S2 := (Icc 1 (N - 1)).filter (fun a => Nat.Coprime (N - a) N ∧ ¬ Nat.Prime (N - a))
  have hle_split :
      ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a),
        coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) ≤
      (∑ a ∈ S1, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a)) +
        ∑ a ∈ S2, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) := by
    let Snz := (Icc 1 (N - 1)).filter
      (fun a => ¬ P2 a ∧ Nat.Coprime a N ∧ Nat.Coprime (N - a) N)
    have hzero_out :
        ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a),
          coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) =
        ∑ a ∈ Snz, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) := by
      symm
      refine sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
      · rcases mem_filter.mp ha with ⟨haI, hnp, _, _⟩
        exact mem_filter.mpr ⟨haI, hnp⟩
      · rcases mem_filter.mp ha with ⟨haI, hnp⟩
        by_cases hca : Nat.Coprime a N
        · by_cases hcNa : Nat.Coprime (N - a) N
          · exact (hnot (mem_filter.mpr ⟨haI, hnp, hca, hcNa⟩)).elim
          · simp [coprimeVonMangoldt, hcNa]
        · simp [coprimeVonMangoldt, hca]
    have hcov : Snz ⊆ S1 ∪ S2 := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haI, hnp, hca, hcNa⟩
      rw [mem_union]
      by_cases hpa : Nat.Prime a
      · exact Or.inr (mem_filter.mpr ⟨haI, hcNa, fun hpNa => hnp ⟨hpa, hpNa⟩⟩)
      · exact Or.inl (mem_filter.mpr ⟨haI, hca, hpa⟩)
    rw [hzero_out]
    calc
      ∑ a ∈ Snz, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a)
          ≤ ∑ a ∈ S1 ∪ S2, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) :=
            sum_le_sum_of_subset_of_nonneg hcov (fun a _ _ => mul_nonneg (hcv_nn a) (hcv_nn _))
      _ ≤ (∑ a ∈ S1, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a)) +
            ∑ a ∈ S2, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) := by
            have hui := sum_union_inter (s₁ := S1) (s₂ := S2)
              (f := fun a => coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a))
            have hnn : 0 ≤ ∑ a ∈ S1 ∩ S2,
                coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) :=
              sum_nonneg fun a _ => mul_nonneg (hcv_nn a) (hcv_nn _)
            linarith
  have hS2_eq : ∑ a ∈ S2, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) =
      ∑ b ∈ S1, coprimeVonMangoldt N b * coprimeVonMangoldt N (N - b) := by
    refine sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
    · intro a ha
      rcases mem_filter.mp ha with ⟨haI, hc, hnp⟩
      rcases mem_Icc.mp haI with ⟨ha1, haN⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hc, hnp⟩
    · intro a1 ha1 a2 ha2 heq
      have h1 := (mem_Icc.mp (mem_filter.mp ha1).1).2
      have h2 := (mem_Icc.mp (mem_filter.mp ha2).1).2
      omega
    · intro b hb
      rcases mem_filter.mp hb with ⟨hbI, hc, hnp⟩
      rcases mem_Icc.mp hbI with ⟨hb1, hbN⟩
      refine ⟨N - b, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩, by omega⟩
      · have hsub : N - (N - b) = b := by omega
        rwa [hsub]
      · have hsub : N - (N - b) = b := by omega
        rwa [hsub]
    · intro a ha
      have haN := (mem_Icc.mp (mem_filter.mp ha).1).2
      have hsub : N - (N - a) = a := by omega
      rw [hsub, mul_comm]
  have hS1_le : ∑ a ∈ S1, coprimeVonMangoldt N a * coprimeVonMangoldt N (N - a) ≤
      coprimeProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) := by
    unfold coprimeProperPrimePowSum
    rw [sum_mul]
    refine sum_le_sum fun a ha => ?_
    rcases mem_filter.mp ha with ⟨haI, hca, hnp⟩
    rcases mem_Icc.mp haI with ⟨ha1, haN⟩
    have hcv_a : coprimeVonMangoldt N a = Λ a := by simp [coprimeVonMangoldt, hca]
    rw [hcv_a]
    by_cases hΛ0 : Λ a = 0
    · rw [hΛ0, zero_mul, zero_mul]
    · have ha9 : 9 ≤ a :=
        nine_le_of_coprime_even_not_prime_vonMangoldt_ne_zero ⟨m, by dsimp [N]; ring⟩
          (by dsimp [N]; omega) hca hnp hΛ0
      have hNa_le : N - a ≤ N - 9 := by omega
      have hNa_pos : 1 ≤ N - a := by omega
      have hcv_le : coprimeVonMangoldt N (N - a) ≤ Real.log ((N - 9 : ℕ) : ℝ) := by
        unfold coprimeVonMangoldt
        split_ifs
        · refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          exact Real.log_le_log (by exact_mod_cast hNa_pos) (by exact_mod_cast hNa_le)
        · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - 9))
      exact mul_le_mul_of_nonneg_left hcv_le ArithmeticFunction.vonMangoldt_nonneg
  rw [hS2_eq] at hle_split
  dsimp [N] at hle_split hS1_le
  linarith

/-- **All-Range Coprime Von Mangoldt Goldbach Positivity Criterion**: for every composite `m ≥ 4`,
if `coprimeGoldbachConv (2m) > 2 * coprimeProperPrimePowSum (2m) * log(2m - 9)`, then `2m` is the
sum of two primes. -/
theorem goldbachPartition_of_coprimeGoldbachConv_gt {m : ℕ} (hm4 : 4 ≤ m) (hcomp : ¬ Nat.Prime m)
    (hgt : 2 * coprimeProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) <
      coprimeGoldbachConv (2 * m)) :
    GoldbachPartition (2 * m) := by
  have hpos : 0 < goldbachPrimeLogSum (2 * m) := by
    linarith [coprimeGoldbachConv_sub_primeLogSum_le hm4 hcomp]
  have hne :
      ((Icc 1 (2 * m - 1)).filter (fun a => Nat.Prime a ∧ Nat.Prime (2 * m - a))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    unfold goldbachPrimeLogSum at hpos
    rw [hemp, sum_empty] at hpos
    exact lt_irrefl 0 hpos
  rcases hne with ⟨a, ha⟩
  rcases mem_filter.mp ha with ⟨haI, hpa, hpNa⟩
  have haN := (mem_Icc.mp haI).2
  exact ⟨a, 2 * m - a, hpa, hpNa, by omega⟩

/-- Witness verifying that at `N = 12` (`m = 6`, where the raw `Foundations` threshold had a
counterexample due to `4, 8, 9`), the coprime proper-prime-power contamination is identically `0`
and the coprime positivity inequality holds strictly. -/
theorem coprimeProperPrimePowSum_twelve_eq_zero :
    coprimeProperPrimePowSum 12 = 0 := by
  unfold coprimeProperPrimePowSum
  refine sum_eq_zero fun a ha => ?_
  rcases mem_filter.mp ha with ⟨haI, hcop, hnp⟩
  rcases mem_Icc.mp haI with ⟨ha1, ha11⟩
  by_contra hΛ
  have ha9 : 9 ≤ a :=
    nine_le_of_coprime_even_not_prime_vonMangoldt_ne_zero ⟨6, rfl⟩ (by decide) hcop hnp hΛ
  interval_cases a
  · norm_num at hcop
  · norm_num at hcop
  · exact hnp (by decide)

theorem coprimeGoldbachCriterion_twelve :
    2 * coprimeProperPrimePowSum 12 * Real.log ((12 - 9 : ℕ) : ℝ) < coprimeGoldbachConv 12 := by
  rw [coprimeProperPrimePowSum_twelve_eq_zero, mul_zero, zero_mul]
  unfold coprimeGoldbachConv
  have h5_mem : (5 : ℕ) ∈ Icc 1 (12 - 1) := by decide
  have h5_pos : 0 < coprimeVonMangoldt 12 5 * coprimeVonMangoldt 12 (12 - 5) := by
    have hp5 : Nat.Prime 5 := by decide
    have hp7 : Nat.Prime 7 := by decide
    have h1 : coprimeVonMangoldt 12 5 = Real.log (5 : ℝ) := by
      rw [coprimeVonMangoldt_of_coprime (by decide),
        ArithmeticFunction.vonMangoldt_apply_prime hp5]
      norm_num
    have h2 : coprimeVonMangoldt 12 (12 - 5) = Real.log (7 : ℝ) := by
      change coprimeVonMangoldt 12 7 = Real.log (7 : ℝ)
      rw [coprimeVonMangoldt_of_coprime (by decide),
        ArithmeticFunction.vonMangoldt_apply_prime hp7]
      norm_num
    rw [h1, h2]
    exact mul_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hle : coprimeVonMangoldt 12 5 * coprimeVonMangoldt 12 (12 - 5) ≤
      ∑ a ∈ Icc 1 (12 - 1), coprimeVonMangoldt 12 a * coprimeVonMangoldt 12 (12 - a) := by
    refine single_le_sum (f := fun a => coprimeVonMangoldt 12 a * coprimeVonMangoldt 12 (12 - a))
      (fun a _ => ?_) h5_mem
    have hnn : ∀ b : ℕ, 0 ≤ coprimeVonMangoldt 12 b := by
      intro b; unfold coprimeVonMangoldt
      split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
    exact mul_nonneg (hnn a) (hnn (12 - a))
  exact lt_of_lt_of_le h5_pos hle

/-- Explicit `O(√N log N)` bound on `coprimeProperPrimePowSum N`: every proper prime power `p^k`
(`k ≥ 2`) in `[1, N - 1]` satisfies `p ≤ Nat.sqrt (N - 1)` and `2 ≤ k ≤ Nat.log 2 (N - 1)`, so
`coprimeProperPrimePowSum N ≤ (Nat.log 2 (N - 1)) * ψ(Nat.sqrt (N - 1))` (which pairs directly
with `chebyshev_psi_le`). -/
theorem coprimeProperPrimePowSum_le_natLog_mul_psi_sqrt (N : ℕ) :
    coprimeProperPrimePowSum N ≤
      (Nat.log 2 (N - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
  by_cases hN1 : N ≤ 1
  · have h0 : N - 1 = 0 := by omega
    unfold coprimeProperPrimePowSum
    rw [h0]
    simp
  · have hN1_ne : N - 1 ≠ 0 := by omega
    classical
    let S_nz := (Icc 1 (N - 1)).filter (fun a => Nat.Coprime a N ∧ ¬ Nat.Prime a ∧ Λ a ≠ 0)
    have heq_nz : coprimeProperPrimePowSum N = ∑ a ∈ S_nz, Λ a := by
      unfold coprimeProperPrimePowSum
      symm
      refine sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
      · rcases mem_filter.mp ha with ⟨haI, hc, hnp, _⟩
        exact mem_filter.mpr ⟨haI, hc, hnp⟩
      · rcases mem_filter.mp ha with ⟨haI, hc, hnp⟩
        by_contra hne
        exact hnot (mem_filter.mpr ⟨haI, hc, hnp, hne⟩)
    rw [heq_nz]
    let P_sq := (Icc 1 (Nat.sqrt (N - 1))).filter Nat.Prime
    let K_set := Icc 2 (Nat.log 2 (N - 1))
    have hmap_le : ∑ a ∈ S_nz, Λ a ≤ ∑ pk ∈ P_sq ×ˢ K_set, Λ pk.1 := by
      have hinj_sub : S_nz ⊆ (P_sq ×ˢ K_set).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
        intro a ha
        rcases mem_filter.mp ha with ⟨haI, _, hnp, hΛ⟩
        rcases mem_Icc.mp haI with ⟨_, haM⟩
        rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
        rcases hΛ with ⟨p, k, hp, hk1, hpk⟩
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk_eq : k = 1 := by omega
          subst hk_eq; rw [pow_one] at hpk
          exact hnp (hpk ▸ hp)
        have hp_sq : p * p ≤ N - 1 := by
          calc
            p * p = p ^ 2 := by ring
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
            _ = a := hpk
            _ ≤ N - 1 := haM
        have hp_le_sqrt : p ≤ Nat.sqrt (N - 1) := Nat.le_sqrt.mpr hp_sq
        have hk_le_log : k ≤ Nat.log 2 (N - 1) := by
          refine (Nat.le_log_iff_pow_le (by decide) hN1_ne).mpr ?_
          calc
            2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            _ = a := hpk
            _ ≤ N - 1 := haM
        exact mem_image.mpr ⟨(p, k),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hp_le_sqrt⟩, hp⟩,
            mem_Icc.mpr ⟨hk2, hk_le_log⟩⟩, hpk⟩
      calc
        ∑ a ∈ S_nz, Λ a
            ≤ ∑ a ∈ (P_sq ×ˢ K_set).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2), Λ a :=
              sum_le_sum_of_subset_of_nonneg hinj_sub
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ ∑ pk ∈ P_sq ×ˢ K_set, Λ (pk.1 ^ pk.2) :=
              sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ = ∑ pk ∈ P_sq ×ˢ K_set, Λ pk.1 := by
              refine sum_congr rfl fun pk hpk => ?_
              have hk2 : 2 ≤ pk.2 := (mem_Icc.mp (mem_product.mp hpk).2).1
              exact ArithmeticFunction.vonMangoldt_apply_pow (by omega)
    have hprod_sum : ∑ pk ∈ P_sq ×ˢ K_set, Λ pk.1 =
        (K_set.card : ℝ) * (∑ p ∈ P_sq, Λ p) := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul]
      rw [← mul_sum]
    have hcard_le : (K_set.card : ℝ) ≤ (Nat.log 2 (N - 1) : ℝ) := by
      dsimp [K_set]
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : Nat.log 2 (N - 1) + 1 - 2 ≤ Nat.log 2 (N - 1))
    have hPsq_le_psi : ∑ p ∈ P_sq, Λ p ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      rcases mem_Icc.mp (mem_filter.mp hp).1 with ⟨_, h2⟩
      exact mem_Icc.mpr ⟨Nat.zero_le _, h2⟩
    have hsum_nn : 0 ≤ ∑ p ∈ P_sq, Λ p :=
      sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hpsi_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) :=
      hsum_nn.trans hPsq_le_psi
    calc
      ∑ a ∈ S_nz, Λ a ≤ (K_set.card : ℝ) * (∑ p ∈ P_sq, Λ p) := hmap_le.trans_eq hprod_sum
      _ ≤ (Nat.log 2 (N - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) :=
        mul_le_mul hcard_le hPsq_le_psi hsum_nn (by positivity)

end TruthMines.GoldbachConjecture
