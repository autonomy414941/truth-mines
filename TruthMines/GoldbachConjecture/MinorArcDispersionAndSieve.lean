/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms
public import TruthMines.GoldbachConjecture.CoprimeAndParityMajorArc

/-!
# Ambient $\mathbb{Z}/M\mathbb{Z}$ $L^2 \to L^4$ Minor-Arc Dispersion, Cauchy–Schwarz Barrier, and Selberg Sieve Upper Bounds

Embeds all binary Goldbach targets $N \in [1, X]$ simultaneously into a wrap-around-free ambient
modulus $M \ge 2 X$ to establish Bessel's sub-spectrum $L^2 \to L^4$ exceptional-set dispersion
inequality, prove the Cauchy–Schwarz barrier showing why $L^4 < \mu^2$ alone cannot bypass the
Parseval absolute-value barrier for zero exceptions, introduce the target-independent odd von
Mangoldt weight $\Lambda_{\text{odd}}$, and connect Selberg's $\Lambda^2$ two-linear-form sieve:

1. **Simultaneous Ambient $\mathbb{Z}/M\mathbb{Z}$ Circle-Method Identity & Sub-Spectrum Bessel/Parseval**
   (`sum_range_eChar`, `simultaneous_weightedGoldbachConv_eq_arcMainTerm`,
   `parseval_expSum_norm_sq`, `parseval_sub_spectrum_l2`):
   proves exact discrete character orthogonality on $\mathbb{Z}/M\mathbb{Z}$, simultaneous exact
   representation $\sum_{a=1}^{N-1} w(a) w(N - a) = \operatorname{arcMainTerm} M X w (\operatorname{range} M) N$
   for every $N \in [1, X]$ whenever $2 X \le M$, and exact factor-$1$ Parseval energy equality on
   arbitrary spectral subsets $S \subseteq \operatorname{range} M$.
2. **$L^2 \to L^4$ Exceptional-Set Dispersion & Cauchy–Schwarz Zero-Exception Barrier**
   (`sum_sq_weightedGoldbachConv_sub_majorArc_le_minorArc_l4`,
   `minorArc_l4_le_sup_mul_sum_sq`,
   `minorArc_l2_sq_le_card_div_mul_l4`, `minorArc_l2_lt_of_l4_lt_sq`,
   `dyadicGoldbachFailures`, `card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4`,
   `goldbachPartition_of_oddGoldbachConv_gt`, `oddGoldbachCriterion_twelve`):
   bounds $\sum_{N=1}^X (R_2(N) - \operatorname{Re}\mathcal{M}_{\mathfrak{M}}(N))^2$ by the
   minor-arc $L^4$ mean $A_4 = \frac{1}{M} \sum_{r \in \mathfrak{m}} \|S_{M,X}(r)\|^4$ (controlling
   the unfiltered dyadic failure count $|\operatorname{dyadicGoldbachFailures}(X)| \cdot \mu^2 \le A_4$),
   while proving by Cauchy–Schwarz that $A_2^2 \le \frac{|\mathfrak{m}|}{M} A_4 \le A_4$ so
   $A_4 < \mu^2 \implies A_2 < \mu$ (meaning zero-exception proofs must exploit signed phase
   cancellation rather than $A_4 < \mu^2$). Also proves explicit positivity of the odd-weight
   criterion at $N = 6, 8, 10, 12$ and $O(\sqrt{N}\log N)$ odd proper-prime-power control.
3. **Unconditional Selberg $\Lambda^2$ Singular-Series Upper Bound on Binary Goldbach Offsets**
   (`goldbachOffsetPrimeCount_le_selberg`):
   specializes `twoLinearFormsPrimeCount_le` to $L_0(k) = m - k$, $L_1(k) = m + k$ ($E = 2m$) to
   bound Goldbach prime pairs in any midpoint window $1 \le k \le H$ (`H ≤ m - 1`) unconditionally
   by $(2m / \varphi(2m))^2 H / (\log(\lfloor\sqrt{z}\rfloor_+ + 1))^2 + 2 z + z^2 (1 + \log z)^4$.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt
open TruthMines.Core.NumberTheory.Sieve

/-! ## 1. Ambient $\mathbb{Z}/M\mathbb{Z}$ Characters, Orthogonality, and Sub-Spectrum Parseval -/

/-- Additive complex character `e_M(k) = exp(2π i k / M)` on `ℤ` with period `M`. -/
def eChar (M : ℕ) (k : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) * Complex.I)

theorem eChar_zero (M : ℕ) : eChar M 0 = 1 := by
  unfold eChar; simp

theorem eChar_add (M : ℕ) (k₁ k₂ : ℤ) :
    eChar M (k₁ + k₂) = eChar M k₁ * eChar M k₂ := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_eChar (M : ℕ) (k : ℤ) :
    (starRingEnd ℂ) (eChar M k) = eChar M (-k) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem eChar_nat_mul (M r : ℕ) (k : ℤ) :
    eChar M ((r : ℤ) * k) = (eChar M k) ^ r := by
  unfold eChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Exact discrete character orthogonality on `Finset.range M` for `|k| < M`:
`∑_{r = 0}^{M - 1} e_M(r * k) = M` if `k = 0`, and `0` if `0 < |k| < M`. -/
theorem sum_range_eChar {M : ℕ} (hM : 0 < M) {k : ℤ} (hk : |k| < (M : ℤ)) :
    ∑ r ∈ range M, eChar M ((r : ℤ) * k) = if k = 0 then (M : ℂ) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [eChar_zero]
  · simp only [hk0, ↓reduceIte]
    set z : ℂ := eChar M k
    have hpow : ∀ r : ℕ, eChar M ((r : ℤ) * k) = z ^ r := fun r => eChar_nat_mul M r k
    simp_rw [hpow]
    have htele : (z - 1) * (∑ r ∈ range M, z ^ r) = z ^ M - 1 := by
      rw [mul_sum]
      have hterm : ∀ r : ℕ, (z - 1) * z ^ r = z ^ (r + 1) - z ^ r := fun r => by ring
      simp_rw [hterm]
      rw [sum_range_sub (fun r : ℕ => z ^ r) M, pow_zero]
    have hzM : z ^ M = 1 := by
      rw [← eChar_nat_mul M M k]
      unfold eChar
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hre : ((2 * Real.pi * (((M : ℤ) * k : ℤ) : ℝ) / (M : ℝ) : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ)) := by
        have hr : 2 * Real.pi * (((M : ℤ) * k : ℤ) : ℝ) / (M : ℝ) = (k : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp [hMR]
        rw [hr]; push_cast; ring
      rw [hre]; ring
    rw [hzM, sub_self] at htele
    have hzne1 : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      unfold eChar at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨n, hn⟩
      have him := congr_arg Complex.im hn
      simp only [Complex.mul_I_im, Complex.ofReal_re] at him
      have h2pi_im : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        have hrew : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.mul_I_im, Complex.ofReal_re]
      rw [h2pi_im] at him
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
      have hk_eq : (k : ℝ) = (n : ℝ) * (M : ℝ) := by
        have h1 : (k : ℝ) / (M : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
          rw [← him]; ring
        have h2 : (k : ℝ) / (M : ℝ) = (n : ℝ) := mul_right_cancel₀ h2pi_ne h1
        exact (div_eq_iff hMR.ne').mp h2
      have hk_int : k = n * (M : ℤ) := by exact_mod_cast hk_eq
      have hM_pos_Z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        have habs : (M : ℤ) ≤ |k| := by
          rw [hk_int, abs_mul, abs_of_pos hM_pos_Z]
          nlinarith
        omega
      rw [hn0, zero_mul] at hk_int
      exact hk0 hk_int
    exact (mul_eq_zero.mp htele).resolve_left (sub_ne_zero.mpr hzne1)

/-- **Exact Sub-Spectrum Bessel / Parseval Identity on `ℤ / Mℤ`**: for any `M > 0`, any spectral
subset `S ⊆ range M`, and any complex coefficients `c : ℕ → ℂ`,
`∑_{N = 0}^{M - 1} ‖(1 / M) ∑_{r ∈ S} c(r) e_M(-r N)‖^2 = (1 / M) ∑_{r ∈ S} ‖c(r)‖^2`. -/
theorem parseval_sub_spectrum_l2 {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ range M)
    (c : ℕ → ℂ) :
    ∑ N ∈ range M, ‖(1 / (M : ℂ)) * ∑ r ∈ S, c r * eChar M (-((r : ℤ) * (N : ℤ)))‖ ^ 2 =
      (1 / (M : ℝ)) * ∑ r ∈ S, ‖c r‖ ^ 2 := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMR_ne : (M : ℝ) ≠ 0 := hMR_pos.ne'
  have hMC_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  -- Express `‖z‖^2` as `(z * conj z).re` to compute the double sum cleanly in `ℂ` and take `.re`.
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
    intro z
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hlhs_eq :
      ∑ N ∈ range M, ‖(1 / (M : ℂ)) * ∑ r ∈ S, c r * eChar M (-((r : ℤ) * (N : ℤ)))‖ ^ 2 =
        ((1 / ((M : ℝ) ^ 2 : ℝ) : ℂ) *
          ∑ r ∈ S, ∑ s ∈ S,
            c r * (starRingEnd ℂ) (c s) *
              (∑ N ∈ range M, eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ))))).re := by
    simp_rw [hnorm_re]
    have hpt : ∀ N : ℕ,
        (((1 / (M : ℂ)) * ∑ r ∈ S, c r * eChar M (-((r : ℤ) * (N : ℤ)))) *
          (starRingEnd ℂ) ((1 / (M : ℂ)) * ∑ s ∈ S, c s * eChar M (-((s : ℤ) * (N : ℤ))))) =
        (1 / ((M : ℝ) ^ 2 : ℝ) : ℂ) *
          ∑ r ∈ S, ∑ s ∈ S,
            c r * (starRingEnd ℂ) (c s) * eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ))) := by
      intro N
      have hconj_M : (starRingEnd ℂ) (1 / (M : ℂ)) = 1 / (M : ℂ) := by
        have hM_real : (M : ℂ) = ((M : ℝ) : ℂ) := by norm_cast
        rw [hM_real, map_div₀, map_one, Complex.conj_ofReal]
      rw [map_mul, hconj_M, map_sum]
      have hM_sq : (1 / (M : ℂ)) * (1 / (M : ℂ)) = (1 / ((M : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp [hMC_ne]
      have hprod :
          (∑ r ∈ S, c r * eChar M (-((r : ℤ) * (N : ℤ)))) *
            (∑ s ∈ S, (starRingEnd ℂ) (c s * eChar M (-((s : ℤ) * (N : ℤ))))) =
          ∑ r ∈ S, ∑ s ∈ S,
            c r * (starRingEnd ℂ) (c s) * eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ))) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
        rw [map_mul, conj_eChar, neg_neg]
        have he : eChar M (-((r : ℤ) * (N : ℤ))) * eChar M ((s : ℤ) * (N : ℤ)) =
            eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ))) := by
          rw [← eChar_add]
          congr 1; ring
        calc
          (c r * eChar M (-((r : ℤ) * (N : ℤ)))) *
              ((starRingEnd ℂ) (c s) * eChar M ((s : ℤ) * (N : ℤ)))
              = c r * (starRingEnd ℂ) (c s) *
                  (eChar M (-((r : ℤ) * (N : ℤ))) * eChar M ((s : ℤ) * (N : ℤ))) := by ring
          _ = c r * (starRingEnd ℂ) (c s) * eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ))) := by rw [he]
      calc
        ((1 / (M : ℂ)) * ∑ r ∈ S, c r * eChar M (-((r : ℤ) * (N : ℤ)))) *
            ((1 / (M : ℂ)) * ∑ s ∈ S, (starRingEnd ℂ) (c s * eChar M (-((s : ℤ) * (N : ℤ)))))
            = ((1 / (M : ℂ)) * (1 / (M : ℂ))) *
                ((∑ r ∈ S, c r * eChar M (-((r : ℤ) * (N : ℤ)))) *
                  (∑ s ∈ S, (starRingEnd ℂ) (c s * eChar M (-((s : ℤ) * (N : ℤ)))))) := by ring
        _ = _ := by rw [hM_sq, hprod]
    have hre_sum :
        (∑ N ∈ range M,
          (((1 / (M : ℂ)) * ∑ r ∈ S, c r * eChar M (-((r : ℤ) * (N : ℤ)))) *
            (starRingEnd ℂ) ((1 / (M : ℂ)) * ∑ s ∈ S, c s * eChar M (-((s : ℤ) * (N : ℤ))))).re) =
        (∑ N ∈ range M,
          ((1 / ((M : ℝ) ^ 2 : ℝ) : ℂ) *
            ∑ r ∈ S, ∑ s ∈ S,
              c r * (starRingEnd ℂ) (c s) * eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ))))).re := by
      rw [← Complex.re_sum]
      congr 1
      exact sum_congr rfl fun N _ => hpt N
    rw [hre_sum, ← mul_sum]
    congr 2
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum]
  rw [hlhs_eq]
  have hdiag :
      ∑ r ∈ S, ∑ s ∈ S,
        c r * (starRingEnd ℂ) (c s) *
          (∑ N ∈ range M, eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ)))) =
      ∑ r ∈ S, ((‖c r‖ ^ 2 * (M : ℝ) : ℝ) : ℂ) := by
    refine sum_congr rfl fun r hr => ?_
    have hr_lt : r < M := mem_range.mp (hS hr)
    have hinner :
        ∑ s ∈ S,
          c r * (starRingEnd ℂ) (c s) *
            (∑ N ∈ range M, eChar M ((N : ℤ) * ((s : ℤ) - (r : ℤ)))) =
        ∑ s ∈ S, if s = r then c r * (starRingEnd ℂ) (c r) * (M : ℂ) else 0 := by
      refine sum_congr rfl fun s hs => ?_
      have hs_lt : s < M := mem_range.mp (hS hs)
      have habs : |(s : ℤ) - (r : ℤ)| < (M : ℤ) := by
        rw [abs_lt]; omega
      rw [sum_range_eChar hM habs]
      have hiff : (s : ℤ) - (r : ℤ) = 0 ↔ s = r := by omega
      by_cases hsr : s = r
      · subst hsr
        simp
      · have h0 : (s : ℤ) - (r : ℤ) ≠ 0 := mt hiff.mp hsr
        simp only [h0, hsr, ↓reduceIte, mul_zero]
    rw [hinner, sum_ite_eq' S r]
    simp only [hr, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have h1div : (1 / ((M : ℝ) ^ 2 : ℝ) : ℂ) = (((1 / (M : ℝ) ^ 2 : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hdiag, ← Complex.ofReal_sum, h1div, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← sum_mul]
  field_simp [hMR_ne]

/-! ## 2. Simultaneous Goldbach Convolution, $L^2 \to L^4$ Minor-Arc Dispersion & Exceptional Set -/

/-- Weighted binary Goldbach convolution `∑_{a = 1}^{N - 1} w(a) w(N - a)`. -/
def weightedGoldbachConv (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (N - 1), w a * w (N - a)

theorem weightedGoldbachConv_vonMangoldt (N : ℕ) :
    weightedGoldbachConv (fun a => Λ a) N = vonMangoldtGoldbachConv N := rfl

/-- Complex exponential sum `S_{M, X, w}(r) = ∑_{a = 1}^{X - 1} w(a) e_M(r a)` on `ℤ / Mℤ`. -/
def expSum (M X : ℕ) (w : ℕ → ℝ) (r : ℕ) : ℂ :=
  ∑ a ∈ Icc 1 (X - 1), (w a : ℂ) * eChar M ((r : ℤ) * (a : ℤ))

/-- Complex spectral sum `(1 / M) ∑_{r ∈ 𝒜} S_{M, X, w}(r)^2 e_M(-r N)` over an arc set `𝒜`. -/
def arcComplexSum (M X : ℕ) (w : ℕ → ℝ) (𝒜 : Finset ℕ) (N : ℕ) : ℂ :=
  (1 / (M : ℂ)) * ∑ r ∈ 𝒜, (expSum M X w r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))

/-- Real part of the arc spectral sum over `𝒜`. -/
def arcMainTerm (M X : ℕ) (w : ℕ → ℝ) (𝒜 : Finset ℕ) (N : ℕ) : ℝ :=
  (arcComplexSum M X w 𝒜 N).re

/-- **Simultaneous Wrap-Around-Free Circle-Method Identity**: whenever `2 * X ≤ M` and `1 ≤ X`,
for **every** `N ∈ Icc 1 X`, the full spectral sum over `range M` equals `weightedGoldbachConv w N`
(with zero imaginary part). -/
theorem simultaneous_weightedGoldbachConv_eq_arcComplexSum {M X N : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (w : ℕ → ℝ) (hN : N ∈ Icc 1 X) :
    (weightedGoldbachConv w N : ℂ) = arcComplexSum M X w (range M) N := by
  have hM_pos : 0 < M := by omega
  have hMC_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  rcases mem_Icc.mp hN with ⟨hN1, hNX⟩
  unfold arcComplexSum expSum
  have hexp :
      ∑ r ∈ range M,
        (∑ a ∈ Icc 1 (X - 1), (w a : ℂ) * eChar M ((r : ℤ) * (a : ℤ))) ^ 2 *
          eChar M (-((r : ℤ) * (N : ℤ))) =
      ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
        (w a : ℂ) * (w b : ℂ) *
          (∑ r ∈ range M, eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) := by
    have hpt : ∀ r : ℕ,
        (∑ a ∈ Icc 1 (X - 1), (w a : ℂ) * eChar M ((r : ℤ) * (a : ℤ))) ^ 2 *
          eChar M (-((r : ℤ) * (N : ℤ))) =
        ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
          (w a : ℂ) * (w b : ℂ) * eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) := by
      intro r
      rw [sq, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      have he : eChar M ((r : ℤ) * (a : ℤ)) * eChar M ((r : ℤ) * (b : ℤ)) *
          eChar M (-((r : ℤ) * (N : ℤ))) =
          eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) := by
        rw [← eChar_add, ← eChar_add]
        congr 1; ring
      calc
        ((w a : ℂ) * eChar M ((r : ℤ) * (a : ℤ))) *
            ((w b : ℂ) * eChar M ((r : ℤ) * (b : ℤ))) *
            eChar M (-((r : ℤ) * (N : ℤ)))
            = (w a : ℂ) * (w b : ℂ) *
                (eChar M ((r : ℤ) * (a : ℤ)) * eChar M ((r : ℤ) * (b : ℤ)) *
                  eChar M (-((r : ℤ) * (N : ℤ)))) := by ring
        _ = _ := by rw [he]
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => by rw [← mul_sum]
  rw [hexp]
  have horth :
      ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
        (w a : ℂ) * (w b : ℂ) *
          (∑ r ∈ range M, eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) =
      (M : ℂ) * (weightedGoldbachConv w N : ℂ) := by
    have hsplit_a :
        ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
          (w a : ℂ) * (w b : ℂ) *
            (∑ r ∈ range M, eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) =
        ∑ a ∈ Icc 1 (X - 1),
          if a ≤ N - 1 then (w a : ℂ) * (w (N - a) : ℂ) * (M : ℂ) else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rcases mem_Icc.mp ha with ⟨ha1, haX⟩
      have hinner :
          ∑ b ∈ Icc 1 (X - 1),
            (w a : ℂ) * (w b : ℂ) *
              (∑ r ∈ range M, eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) =
          ∑ b ∈ Icc 1 (X - 1),
            if a + b = N then (w a : ℂ) * (w b : ℂ) * (M : ℂ) else 0 := by
        refine sum_congr rfl fun b hb => ?_
        rcases mem_Icc.mp hb with ⟨hb1, hbX⟩
        have habs : |(a : ℤ) + (b : ℤ) - (N : ℤ)| < (M : ℤ) := by
          rw [abs_lt]; omega
        rw [sum_range_eChar hM_pos habs]
        have hiff : (a : ℤ) + (b : ℤ) - (N : ℤ) = 0 ↔ a + b = N := by omega
        by_cases hab : a + b = N
        · have h0 : (a : ℤ) + (b : ℤ) - (N : ℤ) = 0 := hiff.mpr hab
          simp only [h0, hab, ↓reduceIte]
        · have h0 : (a : ℤ) + (b : ℤ) - (N : ℤ) ≠ 0 := mt hiff.mp hab
          simp only [h0, hab, ↓reduceIte, mul_zero]
      rw [hinner]
      by_cases haN : a ≤ N - 1
      · simp only [haN, ↓reduceIte]
        have hmem_b : N - a ∈ Icc 1 (X - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        have heq_b :
            (∑ b ∈ Icc 1 (X - 1), if a + b = N then (w a : ℂ) * (w b : ℂ) * (M : ℂ) else 0) =
            ∑ b ∈ Icc 1 (X - 1), if b = N - a then (w a : ℂ) * (w b : ℂ) * (M : ℂ) else 0 := by
          refine sum_congr rfl fun b _ => ?_
          have hb_iff : (a + b = N) ↔ (b = N - a) := by omega
          by_cases h : b = N - a
          · subst h
            have ha_add : a + (N - a) = N := by omega
            simp only [ha_add, ↓reduceIte]
          · simp only [mt hb_iff.mp h, h, ↓reduceIte]
        rw [heq_b, sum_ite_eq' (Icc 1 (X - 1)) (N - a)]
        simp only [hmem_b, ↓reduceIte]
      · simp only [haN, ↓reduceIte]
        refine sum_eq_zero fun b hb => ?_
        have hb1 := (mem_Icc.mp hb).1
        have hne : a + b ≠ N := by omega
        simp only [hne, ↓reduceIte]
    rw [hsplit_a]
    unfold weightedGoldbachConv
    push_cast
    rw [mul_sum]
    have hsub : Icc 1 (N - 1) ⊆ Icc 1 (X - 1) :=
      Icc_subset_Icc_right (by omega)
    symm
    refine sum_subset_zero_on_sdiff hsub (fun a ha => ?_) (fun a ha => ?_)
    · rcases mem_sdiff.mp ha with ⟨_, hnot⟩
      have hgt : ¬ (a ≤ N - 1) := fun hle =>
        hnot (mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp ha).1).1, hle⟩)
      simp only [hgt, ↓reduceIte]
    · have haN : a ≤ N - 1 := (mem_Icc.mp ha).2
      simp only [haN, ↓reduceIte]
      ring
  rw [horth]
  field_simp [hMC_ne]

theorem simultaneous_weightedGoldbachConv_eq_arcMainTerm {M X N : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (w : ℕ → ℝ) (hN : N ∈ Icc 1 X) :
    weightedGoldbachConv w N = arcMainTerm M X w (range M) N := by
  unfold arcMainTerm
  rw [← simultaneous_weightedGoldbachConv_eq_arcComplexSum hX hMX w hN, Complex.ofReal_re]

/-- Parseval identity for the linear exponential sum `expSum M X w` when `X ≤ M` (`M > 0`):
`(1 / M) ∑_{r = 0}^{M - 1} ‖S_{M, X, w}(r)‖^2 = ∑_{a = 1}^{X - 1} w(a)^2`. -/
theorem parseval_expSum_norm_sq {M X : ℕ} (hM : 0 < M) (hXM : X ≤ M) (w : ℕ → ℝ) :
    (1 / (M : ℝ)) * ∑ r ∈ range M, ‖expSum M X w r‖ ^ 2 =
      ∑ a ∈ Icc 1 (X - 1), w a ^ 2 := by
  -- Realize `expSum M X w r` via `parseval_sub_spectrum_l2` with `S = Icc 1 (X - 1) ⊆ range M`
  -- by conjugating `e_M(r a) = conj(e_M(-a r))`!
  have hS_sub : Icc 1 (X - 1) ⊆ range M := by
    intro a ha
    exact mem_range.mpr (by have := (mem_Icc.mp ha).2; omega)
  have hnorm_conj : ∀ r : ℕ,
      ‖expSum M X w r‖ ^ 2 =
        (M : ℝ) ^ 2 *
          ‖(1 / (M : ℂ)) * ∑ a ∈ Icc 1 (X - 1), (w a : ℂ) * eChar M (-((a : ℤ) * (r : ℤ)))‖ ^ 2 := by
    intro r
    have hconj_eq : (starRingEnd ℂ) (expSum M X w r) =
        ∑ a ∈ Icc 1 (X - 1), (w a : ℂ) * eChar M (-((a : ℤ) * (r : ℤ))) := by
      unfold expSum
      rw [map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_eChar]
      congr 2; ring
    have hnorm_star : ‖(starRingEnd ℂ) (expSum M X w r)‖ = ‖expSum M X w r‖ :=
      Complex.norm_conj (expSum M X w r)
    rw [← hnorm_star, hconj_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hMR_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp [hMR_ne]
  simp_rw [hnorm_conj]
  rw [← mul_sum]
  have hsub_l2 := parseval_sub_spectrum_l2 hM hS_sub (fun a => (w a : ℂ))
  rw [hsub_l2]
  have hMR_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hnorm_w : ∑ r ∈ Icc 1 (X - 1), ‖(w r : ℂ)‖ ^ 2 = ∑ a ∈ Icc 1 (X - 1), w a ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_w]
  field_simp [hMR_ne]

/-- **Exact $L^2 \to L^4$ Minor-Arc Dispersion Bound (Exceptional-Set Mean-Square Inequality)**:
for every `1 ≤ X`, `2 * X ≤ M`, weight `w`, and major-arc subset `𝓜 ⊆ range M`, Bessel's
sub-spectrum Parseval identity bounds the simultaneous mean-square deviation of
`weightedGoldbachConv w N` from `arcMainTerm M X w 𝓜 N` across `N ∈ Icc 1 X` by the minor-arc
$L^4$ mean:
`∑_{N = 1}^X (weightedGoldbachConv w N - arcMainTerm M X w 𝓜 N)^2 ≤ (1 / M) ∑_{r ∈ range M \ 𝓜} ‖S_{M,X,w}(r)‖^4`. -/
theorem sum_sq_weightedGoldbachConv_sub_majorArc_le_minorArc_l4 {M X : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (w : ℕ → ℝ) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M) :
    ∑ N ∈ Icc 1 X, (weightedGoldbachConv w N - arcMainTerm M X w 𝓜 N) ^ 2 ≤
      (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 4 := by
  have hM_pos : 0 < M := by omega
  let 𝔪 := range M \ 𝓜
  have h𝔪_sub : 𝔪 ⊆ range M := sdiff_subset
  have hpt : ∀ N ∈ Icc 1 X,
      (weightedGoldbachConv w N - arcMainTerm M X w 𝓜 N) ^ 2 ≤
        ‖arcComplexSum M X w 𝔪 N‖ ^ 2 := by
    intro N hN
    have hfull := simultaneous_weightedGoldbachConv_eq_arcMainTerm hX hMX w hN
    have hsplit : arcComplexSum M X w (range M) N =
        arcComplexSum M X w 𝓜 N + arcComplexSum M X w 𝔪 N := by
      unfold arcComplexSum
      rw [← mul_add, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h𝓜]
    have hre : weightedGoldbachConv w N - arcMainTerm M X w 𝓜 N =
        (arcComplexSum M X w 𝔪 N).re := by
      rw [hfull]
      unfold arcMainTerm
      rw [hsplit, Complex.add_re]
      ring
    rw [hre]
    have habs : |(arcComplexSum M X w 𝔪 N).re| ≤ ‖arcComplexSum M X w 𝔪 N‖ :=
      Complex.abs_re_le_norm _
    calc
      (arcComplexSum M X w 𝔪 N).re ^ 2 = |(arcComplexSum M X w 𝔪 N).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖arcComplexSum M X w 𝔪 N‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hIcc_sub : Icc 1 X ⊆ range M := by
    intro N hN
    exact mem_range.mpr (by have := (mem_Icc.mp hN).2; omega)
  calc
    ∑ N ∈ Icc 1 X, (weightedGoldbachConv w N - arcMainTerm M X w 𝓜 N) ^ 2
        ≤ ∑ N ∈ Icc 1 X, ‖arcComplexSum M X w 𝔪 N‖ ^ 2 :=
          sum_le_sum hpt
    _ ≤ ∑ N ∈ range M, ‖arcComplexSum M X w 𝔪 N‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hIcc_sub
            (fun N _ _ => sq_nonneg ‖arcComplexSum M X w 𝔪 N‖)
    _ = (1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖(expSum M X w r) ^ 2‖ ^ 2 := by
          unfold arcComplexSum
          exact parseval_sub_spectrum_l2 hM_pos h𝔪_sub (fun r => (expSum M X w r) ^ 2)
    _ = (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 4 := by
          congr 1
          refine sum_congr rfl fun r _ => ?_
          rw [norm_pow, ← pow_mul]

/-- Minor-arc $L^4 \le L^\infty \cdot L^2$ reduction: if `‖expSum M X w r‖^2 ≤ B` on `range M \ 𝓜`
(`B ≥ 0`), then `(1 / M) ∑_{r ∈ range M \ 𝓜} ‖expSum M X w r‖^4 ≤ B * ∑_{a = 1}^{X - 1} w(a)^2`. -/
theorem minorArc_l4_le_sup_mul_sum_sq {M X : ℕ} (hM : 0 < M) (hXM : X ≤ M)
    (w : ℕ → ℝ) (𝓜 : Finset ℕ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hsup : ∀ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 2 ≤ B) :
    (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 4 ≤
      B * ∑ a ∈ Icc 1 (X - 1), w a ^ 2 := by
  have h1 : ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 4 ≤
      B * ∑ r ∈ range M, ‖expSum M X w r‖ ^ 2 := by
    calc
      ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 4
          ≤ ∑ r ∈ range M \ 𝓜, B * ‖expSum M X w r‖ ^ 2 := by
            refine sum_le_sum fun r hr => ?_
            have h4 : ‖expSum M X w r‖ ^ 4 = (‖expSum M X w r‖ ^ 2) * (‖expSum M X w r‖ ^ 2) := by
              ring
            rw [h4]
            exact mul_le_mul_of_nonneg_right (hsup r hr) (sq_nonneg _)
      _ = B * ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 2 := by rw [← mul_sum]
      _ ≤ B * ∑ r ∈ range M, ‖expSum M X w r‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (sdiff_subset : range M \ 𝓜 ⊆ range M)
                (fun r _ _ => sq_nonneg ‖expSum M X w r‖)) hB_nn
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc
    (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 4
        ≤ (1 / (M : ℝ)) * (B * ∑ r ∈ range M, ‖expSum M X w r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B * ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖expSum M X w r‖ ^ 2) := by ring
    _ = B * ∑ a ∈ Icc 1 (X - 1), w a ^ 2 := by rw [parseval_expSum_norm_sq hM hXM w]

private lemma sq_sum_le_card_mul_sum_sq {S : Finset ℕ} (u : ℕ → ℝ) :
    (∑ r ∈ S, u r) ^ 2 ≤ (S.card : ℝ) * ∑ r ∈ S, u r ^ 2 := by
  have hnn : 0 ≤ ∑ r ∈ S, ∑ s ∈ S, (u r - u s) ^ 2 :=
    sum_nonneg fun r _ => sum_nonneg fun s _ => sq_nonneg (u r - u s)
  have hexp : ∑ r ∈ S, ∑ s ∈ S, (u r - u s) ^ 2 =
      2 * (S.card : ℝ) * (∑ r ∈ S, u r ^ 2) - 2 * (∑ r ∈ S, u r) ^ 2 := by
    have hinner : ∀ r : ℕ, ∑ s ∈ S, (u r - u s) ^ 2 =
        (S.card : ℝ) * u r ^ 2 + (∑ s ∈ S, u s ^ 2) - 2 * u r * (∑ s ∈ S, u s) := by
      intro r
      have hpt : ∀ s : ℕ, (u r - u s) ^ 2 = u r ^ 2 + u s ^ 2 - 2 * u r * u s :=
        fun s => by ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    simp_rw [hinner, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hmul : ∑ x ∈ S, 2 * u x * (∑ s ∈ S, u s) = 2 * (∑ r ∈ S, u r) ^ 2 := by
      have h1 : ∀ x : ℕ, 2 * u x * (∑ s ∈ S, u s) = u x * (2 * ∑ s ∈ S, u s) :=
        fun x => by ring
      simp_rw [h1, ← sum_mul]
      ring
    rw [hmul]
    ring
  linarith

/-- **Cauchy–Schwarz Barrier Between Minor-Arc $L^2$ and $L^4$ Means**:
for any `M > 0`, weight `w`, and minor-arc set `𝔪`,
`((1 / M) ∑_{r ∈ 𝔪} ‖S_{M,X,w}(r)‖^2)^2 ≤ (|𝔪| / M) * ((1 / M) ∑_{r ∈ 𝔪} ‖S_{M,X,w}(r)‖^4)`. -/
theorem minorArc_l2_sq_le_card_div_mul_l4 {M : ℕ} (hM : 0 < M) (X : ℕ) (w : ℕ → ℝ)
    (𝔪 : Finset ℕ) :
    ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 2) ^ 2 ≤
      ((𝔪.card : ℝ) / (M : ℝ)) *
        ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 4) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMR_ne : (M : ℝ) ≠ 0 := hMR_pos.ne'
  have hcs := sq_sum_le_card_mul_sum_sq (S := 𝔪) (fun r => ‖expSum M X w r‖ ^ 2)
  have h4 : ∑ r ∈ 𝔪, (‖expSum M X w r‖ ^ 2) ^ 2 = ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 4 := by
    refine sum_congr rfl fun r _ => by ring
  rw [h4] at hcs
  have hdiv : ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 2) ^ 2 =
      ((∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 2) ^ 2) / ((M : ℝ) ^ 2) := by ring
  have hrhs : ((𝔪.card : ℝ) / (M : ℝ)) * ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 4) =
      ((𝔪.card : ℝ) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 4) / ((M : ℝ) ^ 2) := by
    field_simp [hMR_ne]
  rw [hdiv, hrhs]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-- **Cauchy–Schwarz Obstruction to Zero-Exception $L^4$ Bounds**:
whenever `(1 / M) ∑_{r ∈ range M \ 𝓜} ‖S_{M,X,w}(r)‖^4 < μ^2` with `μ ≥ 0`, Cauchy–Schwarz forces
`(1 / M) ∑_{r ∈ range M \ 𝓜} ‖S_{M,X,w}(r)‖^2 < μ`, i.e., a zero-exception $L^4 < \mu^2$ hypothesis
is strictly stronger than the pointwise triangle-inequality $L^2 < \mu$ bound. Consequently,
$L^2 \to L^4$ dispersion bounds exceptional-set cardinality, while zero-exception proofs must use
signed phase cancellation. -/
theorem minorArc_l2_lt_of_l4_lt_sq {M X : ℕ} (hM : 0 < M) (w : ℕ → ℝ) (𝓜 : Finset ℕ)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hlt : (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 4 < μ ^ 2) :
    (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X w r‖ ^ 2 < μ := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let 𝔪 := range M \ 𝓜
  have hcard_le : (𝔪.card : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMR_pos]
    have hle : 𝔪.card ≤ (range M).card := card_le_card sdiff_subset
    rw [card_range] at hle
    exact_mod_cast hle
  have hl4_nn : 0 ≤ (1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 4 := by positivity
  have hl2_nn : 0 ≤ (1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 2 := by positivity
  have hcs := minorArc_l2_sq_le_card_div_mul_l4 hM X w 𝔪
  have hsq_lt : ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 2) ^ 2 < μ ^ 2 := by
    calc
      ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 2) ^ 2
          ≤ ((𝔪.card : ℝ) / (M : ℝ)) * ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 4) := hcs
      _ ≤ 1 * ((1 / (M : ℝ)) * ∑ r ∈ 𝔪, ‖expSum M X w r‖ ^ 4) :=
            mul_le_mul_of_nonneg_right hcard_le hl4_nn
      _ < μ ^ 2 := by simpa [𝔪] using hlt
  nlinarith

/-- Set of Goldbach exceptions in `[1, X]` whose major-arc main term exceeds the prime-power
contamination threshold by at least `μ`. -/
def goldbachExceptions (M X : ℕ) (𝓜 : Finset ℕ) (μ : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun N =>
    ¬ GoldbachPartition N ∧
      μ + 2 * (Chebyshev.psi ((N - 1 : ℕ) : ℝ) - Chebyshev.theta ((N - 1 : ℕ) : ℝ)) *
        Real.log ((N - 1 : ℕ) : ℝ) ≤ arcMainTerm M X (fun a => Λ a) 𝓜 N

/-- **Unconditional Binary Goldbach Exceptional-Set Bound**: for any `1 ≤ X`, `2 * X ≤ M`,
major-arc set `𝓜 ⊆ range M`, and margin `μ > 0`,
`|E_{𝓜, μ}(X)| · μ^2 ≤ (1 / M) ∑_{r ∈ range M \ 𝓜} ‖S_{M, X, Λ}(r)‖^4`. -/
theorem card_goldbachExceptions_mul_sq_le_minorArc_l4 {M X : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ((goldbachExceptions M X 𝓜 μ).card : ℝ) * μ ^ 2 ≤
      (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X (fun a => Λ a) r‖ ^ 4 := by
  classical
  have hsub : goldbachExceptions M X 𝓜 μ ⊆ Icc 1 X := by
    unfold goldbachExceptions
    exact filter_subset _ _
  have hpt : ∀ N ∈ goldbachExceptions M X 𝓜 μ,
      μ ^ 2 ≤ (weightedGoldbachConv (fun a => Λ a) N - arcMainTerm M X (fun a => Λ a) 𝓜 N) ^ 2 := by
    intro N hN
    unfold goldbachExceptions at hN
    rcases mem_filter.mp hN with ⟨_, hnot_gb, hmaj⟩
    have hconv_le : vonMangoldtGoldbachConv N ≤
        2 * (Chebyshev.psi ((N - 1 : ℕ) : ℝ) - Chebyshev.theta ((N - 1 : ℕ) : ℝ)) *
          Real.log ((N - 1 : ℕ) : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact hnot_gb (goldbachPartition_of_vonMangoldtGoldbachConv_gt hgt)
    rw [weightedGoldbachConv_vonMangoldt]
    have hdiff : μ ≤ arcMainTerm M X (fun a => Λ a) 𝓜 N - vonMangoldtGoldbachConv N := by
      linarith
    have hsq : μ ^ 2 ≤ (arcMainTerm M X (fun a => Λ a) 𝓜 N - vonMangoldtGoldbachConv N) ^ 2 :=
      pow_le_pow_left₀ hμ hdiff 2
    have hsym : (arcMainTerm M X (fun a => Λ a) 𝓜 N - vonMangoldtGoldbachConv N) ^ 2 =
        (vonMangoldtGoldbachConv N - arcMainTerm M X (fun a => Λ a) 𝓜 N) ^ 2 := by ring
    exact hsq.trans_eq hsym
  calc
    ((goldbachExceptions M X 𝓜 μ).card : ℝ) * μ ^ 2
        = ∑ _N ∈ goldbachExceptions M X 𝓜 μ, μ ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ N ∈ goldbachExceptions M X 𝓜 μ,
          (weightedGoldbachConv (fun a => Λ a) N - arcMainTerm M X (fun a => Λ a) 𝓜 N) ^ 2 :=
          sum_le_sum hpt
    _ ≤ ∑ N ∈ Icc 1 X,
          (weightedGoldbachConv (fun a => Λ a) N - arcMainTerm M X (fun a => Λ a) 𝓜 N) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X (fun a => Λ a) r‖ ^ 4 :=
          sum_sq_weightedGoldbachConv_sub_majorArc_le_minorArc_l4 hX hMX (fun a => Λ a) h𝓜

/-- **Zero-Exception Criterion**: if `(1 / M) ∑_{r ∈ range M \ 𝓜} ‖S_{M, X, Λ}(r)‖^4 < μ^2` with
`μ ≥ 0`, then `goldbachExceptions M X 𝓜 μ = ∅` (every target in `[1, X]` achieving major-arc
margin `μ` above the prime-power threshold admits a binary Goldbach prime partition). -/
theorem goldbachExceptions_eq_empty_of_minorArc_l4_lt_sq {M X : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hlt : (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X (fun a => Λ a) r‖ ^ 4 < μ ^ 2) :
    goldbachExceptions M X 𝓜 μ = ∅ := by
  by_contra hne
  have hne' : (goldbachExceptions M X 𝓜 μ).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hcard1 : (1 : ℝ) ≤ ((goldbachExceptions M X 𝓜 μ).card : ℝ) := by
    exact_mod_cast hne'.card_pos
  have hμ_sq_pos : 0 < μ ^ 2 := by
    have hnn : 0 ≤ (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X (fun a => Λ a) r‖ ^ 4 := by
      have : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    exact lt_of_le_of_lt hnn hlt
  have hmul : 1 * μ ^ 2 ≤ ((goldbachExceptions M X 𝓜 μ).card : ℝ) * μ ^ 2 :=
    mul_le_mul_of_nonneg_right hcard1 hμ_sq_pos.le
  have hbound := card_goldbachExceptions_mul_sq_le_minorArc_l4 hX hMX h𝓜 hμ
  linarith

/-! ## 2b. Target-Independent Odd Von Mangoldt Weight & All-Range Zero-Exception Reduction -/

/-- Target-independent odd von Mangoldt weight (`Λ(a)` for odd `a`, `0` for even `a`), eliminating
all powers of `2` simultaneously across every target `N` with a single exponential sum. -/
abbrev oddVonMangoldt : ℕ → ℝ := coprimeVonMangoldt 2

/-- Sum of `Λ(a)` over odd proper prime powers `a ∈ [1, N - 1]` (each satisfying `a ≥ 9`). -/
def oddProperPrimePowSum (N : ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => Nat.Coprime a 2 ∧ ¬ Nat.Prime a), Λ a

/-- Every binary Goldbach prime pair `a + (2m - a) = 2m` for `m ≥ 3` (prime or composite) consists
exclusively of odd primes. -/
theorem odd_prime_pair_of_three_le {m a : ℕ} (hm3 : 3 ≤ m)
    (ha : a ∈ Icc 1 (2 * m - 1)) (hpa : Nat.Prime a) (hpNa : Nat.Prime (2 * m - a)) :
    Nat.Coprime a 2 ∧ Nat.Coprime (2 * m - a) 2 := by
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
  refine ⟨hpa.coprime_iff_not_dvd.mpr fun hdvd =>
      ha_ne_two (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hpa.ne_one),
    hpNa.coprime_iff_not_dvd.mpr fun hdvd =>
      hNa_ne_two (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hpNa.ne_one)⟩

/-- **All-Range Odd Von Mangoldt Contamination Bound**: for every `m ≥ 3` (both prime and composite
midpoints),
`weightedGoldbachConv oddVonMangoldt (2m) - goldbachPrimeLogSum (2m) ≤
  2 * oddProperPrimePowSum (2m) * log(2m - 9)`. -/
theorem oddGoldbachConv_sub_primeLogSum_le {m : ℕ} (hm3 : 3 ≤ m) :
    weightedGoldbachConv oddVonMangoldt (2 * m) - goldbachPrimeLogSum (2 * m) ≤
      2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) := by
  let N := 2 * m
  let P2 : ℕ → Prop := fun a => Nat.Prime a ∧ Nat.Prime (N - a)
  classical
  have hprime_eq :
      ∑ a ∈ (Icc 1 (N - 1)).filter P2, oddVonMangoldt a * oddVonMangoldt (N - a) =
        goldbachPrimeLogSum N := by
    unfold goldbachPrimeLogSum
    refine sum_congr rfl fun a ha => ?_
    rcases mem_filter.mp ha with ⟨haI, hpa, hpNa⟩
    rcases odd_prime_pair_of_three_le hm3 haI hpa hpNa with ⟨hc1, hc2⟩
    have hp2m : Nat.Prime (2 * m - a) := hpNa
    dsimp [N, oddVonMangoldt]
    rw [coprimeVonMangoldt_of_coprime hc1, coprimeVonMangoldt_of_coprime hc2,
      ArithmeticFunction.vonMangoldt_apply_prime hpa,
      ArithmeticFunction.vonMangoldt_apply_prime hp2m]
  have hdecomp : weightedGoldbachConv oddVonMangoldt N - goldbachPrimeLogSum N =
      ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a),
        oddVonMangoldt a * oddVonMangoldt (N - a) := by
    unfold weightedGoldbachConv
    rw [← hprime_eq,
      ← sum_filter_add_sum_filter_not (Icc 1 (N - 1)) P2
        (fun a => oddVonMangoldt a * oddVonMangoldt (N - a))]
    ring
  rw [hdecomp]
  have hcv_nn : ∀ b : ℕ, 0 ≤ oddVonMangoldt b := by
    intro b; unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  let S1 := (Icc 1 (N - 1)).filter (fun a => Nat.Coprime a 2 ∧ ¬ Nat.Prime a)
  let S2 := (Icc 1 (N - 1)).filter (fun a => Nat.Coprime (N - a) 2 ∧ ¬ Nat.Prime (N - a))
  have hle_split :
      ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a),
        oddVonMangoldt a * oddVonMangoldt (N - a) ≤
      (∑ a ∈ S1, oddVonMangoldt a * oddVonMangoldt (N - a)) +
        ∑ a ∈ S2, oddVonMangoldt a * oddVonMangoldt (N - a) := by
    let Snz := (Icc 1 (N - 1)).filter
      (fun a => ¬ P2 a ∧ Nat.Coprime a 2 ∧ Nat.Coprime (N - a) 2)
    have hzero_out :
        ∑ a ∈ (Icc 1 (N - 1)).filter (fun a => ¬ P2 a),
          oddVonMangoldt a * oddVonMangoldt (N - a) =
        ∑ a ∈ Snz, oddVonMangoldt a * oddVonMangoldt (N - a) := by
      symm
      refine sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
      · rcases mem_filter.mp ha with ⟨haI, hnp, _, _⟩
        exact mem_filter.mpr ⟨haI, hnp⟩
      · rcases mem_filter.mp ha with ⟨haI, hnp⟩
        by_cases hca : Nat.Coprime a 2
        · by_cases hcNa : Nat.Coprime (N - a) 2
          · exact (hnot (mem_filter.mpr ⟨haI, hnp, hca, hcNa⟩)).elim
          · have h0 : oddVonMangoldt (N - a) = 0 := by
              unfold oddVonMangoldt coprimeVonMangoldt
              split_ifs; rfl
            rw [h0, mul_zero]
        · have h0 : oddVonMangoldt a = 0 := by
            unfold oddVonMangoldt coprimeVonMangoldt
            split_ifs; rfl
          rw [h0, zero_mul]
    have hcov : Snz ⊆ S1 ∪ S2 := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haI, hnp, hca, hcNa⟩
      rw [mem_union]
      by_cases hpa : Nat.Prime a
      · exact Or.inr (mem_filter.mpr ⟨haI, hcNa, fun hpNa => hnp ⟨hpa, hpNa⟩⟩)
      · exact Or.inl (mem_filter.mpr ⟨haI, hca, hpa⟩)
    rw [hzero_out]
    calc
      ∑ a ∈ Snz, oddVonMangoldt a * oddVonMangoldt (N - a)
          ≤ ∑ a ∈ S1 ∪ S2, oddVonMangoldt a * oddVonMangoldt (N - a) :=
            sum_le_sum_of_subset_of_nonneg hcov (fun a _ _ => mul_nonneg (hcv_nn a) (hcv_nn _))
      _ ≤ (∑ a ∈ S1, oddVonMangoldt a * oddVonMangoldt (N - a)) +
            ∑ a ∈ S2, oddVonMangoldt a * oddVonMangoldt (N - a) := by
            have hui := sum_union_inter (s₁ := S1) (s₂ := S2)
              (f := fun a => oddVonMangoldt a * oddVonMangoldt (N - a))
            have hnn : 0 ≤ ∑ a ∈ S1 ∩ S2, oddVonMangoldt a * oddVonMangoldt (N - a) :=
              sum_nonneg fun a _ => mul_nonneg (hcv_nn a) (hcv_nn _)
            linarith
  have hS2_eq : ∑ a ∈ S2, oddVonMangoldt a * oddVonMangoldt (N - a) =
      ∑ b ∈ S1, oddVonMangoldt b * oddVonMangoldt (N - b) := by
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
  have hS1_le : ∑ a ∈ S1, oddVonMangoldt a * oddVonMangoldt (N - a) ≤
      oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) := by
    unfold oddProperPrimePowSum
    rw [sum_mul]
    refine sum_le_sum fun a ha => ?_
    rcases mem_filter.mp ha with ⟨haI, hca, hnp⟩
    rcases mem_Icc.mp haI with ⟨ha1, haN⟩
    have hcv_a : oddVonMangoldt a = Λ a := coprimeVonMangoldt_of_coprime hca
    rw [hcv_a]
    by_cases hΛ0 : Λ a = 0
    · rw [hΛ0, zero_mul, zero_mul]
    · have ha9 : 9 ≤ a :=
        nine_le_of_coprime_even_not_prime_vonMangoldt_ne_zero ⟨1, rfl⟩ (by decide) hca hnp hΛ0
      have hNa_le : N - a ≤ N - 9 := by omega
      have hNa_pos : 1 ≤ N - a := by omega
      have hN9_pos : 1 ≤ N - 9 := by omega
      have hcv_le : oddVonMangoldt (N - a) ≤ Real.log ((N - 9 : ℕ) : ℝ) := by
        unfold oddVonMangoldt coprimeVonMangoldt
        split_ifs
        · refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          exact Real.log_le_log (by exact_mod_cast hNa_pos) (by exact_mod_cast hNa_le)
        · exact Real.log_nonneg (by exact_mod_cast hN9_pos)
      exact mul_le_mul_of_nonneg_left hcv_le ArithmeticFunction.vonMangoldt_nonneg
  rw [hS2_eq] at hle_split
  dsimp [N] at hle_split hS1_le
  linarith

/-- **Odd Von Mangoldt Positivity Criterion**: for every `m ≥ 3`,
if `weightedGoldbachConv oddVonMangoldt (2m) > 2 * oddProperPrimePowSum (2m) * log(2m - 9)`, then
`2m` is a sum of two primes. -/
theorem goldbachPartition_of_oddGoldbachConv_gt {m : ℕ} (hm3 : 3 ≤ m)
    (hgt : 2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) <
      weightedGoldbachConv oddVonMangoldt (2 * m)) :
    GoldbachPartition (2 * m) := by
  have hpos : 0 < goldbachPrimeLogSum (2 * m) := by
    linarith [oddGoldbachConv_sub_primeLogSum_le hm3]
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

/-- At `N = 12` (`m = 6`), the only odd non-prime with nonzero von Mangoldt weight in `[1, 11]` is
`9 = 3^2`, so `oddProperPrimePowSum 12 = log 3` and the odd-weight convolution strictly exceeds the
contamination threshold by at least `2 * log 5 * log 7 > 0` (curing the `N = 12` counterexample of
the raw `Foundations` threshold with a target-independent weight). -/
theorem oddProperPrimePowSum_twelve_eq_log_three :
    oddProperPrimePowSum 12 = Real.log (3 : ℝ) := by
  unfold oddProperPrimePowSum
  let S := (Icc 1 (12 - 1)).filter (fun a => Nat.Coprime a 2 ∧ ¬ Nat.Prime a)
  have h9_mem : (9 : ℕ) ∈ S := by decide
  have hzero_rest : ∀ a ∈ S, a ≠ 9 → Λ a = 0 := by
    intro a ha hne9
    rcases mem_filter.mp ha with ⟨haI, hcop, hnp⟩
    rcases mem_Icc.mp haI with ⟨_, ha11⟩
    by_contra hΛ
    have ha9 : 9 ≤ a :=
      nine_le_of_coprime_even_not_prime_vonMangoldt_ne_zero ⟨1, rfl⟩ (by decide) hcop hnp hΛ
    interval_cases a
    · exact hne9 rfl
    · norm_num at hcop
    · exact hnp (by decide)
  rw [← sum_erase_add S (fun a => Λ a) h9_mem]
  have herase : ∑ a ∈ S.erase 9, Λ a = 0 :=
    sum_eq_zero fun a ha => hzero_rest a (mem_of_mem_erase ha) (ne_of_mem_erase ha)
  have hΛ9 : Λ 9 = Real.log (3 : ℝ) := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
    norm_num
  rw [herase, zero_add, hΛ9]

theorem oddGoldbachCriterion_twelve :
    2 * oddProperPrimePowSum 12 * Real.log ((12 - 9 : ℕ) : ℝ) <
      weightedGoldbachConv oddVonMangoldt 12 := by
  rw [oddProperPrimePowSum_twelve_eq_log_three]
  have h12_9 : ((12 - 9 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h12_9]
  unfold weightedGoldbachConv
  let f : ℕ → ℝ := fun a => oddVonMangoldt a * oddVonMangoldt (12 - a)
  have hf_nn : ∀ a : ℕ, 0 ≤ f a := by
    intro a; dsimp [f]; unfold oddVonMangoldt coprimeVonMangoldt
    refine mul_nonneg ?_ ?_ <;>
      (split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])
  let T : Finset ℕ := {3, 5, 7, 9}
  have hT_sub : T ⊆ Icc 1 (12 - 1) := by decide
  have hle : ∑ a ∈ T, f a ≤ ∑ a ∈ Icc 1 (12 - 1), f a :=
    sum_le_sum_of_subset_of_nonneg hT_sub (fun a _ _ => hf_nn a)
  have hsumT : ∑ a ∈ T, f a = f 3 + f 5 + f 7 + f 9 := by
    dsimp [T]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    ring
  have hv3 : oddVonMangoldt 3 = Real.log (3 : ℝ) := by
    unfold oddVonMangoldt
    rw [coprimeVonMangoldt_of_coprime (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
    norm_num
  have hv5 : oddVonMangoldt 5 = Real.log (5 : ℝ) := by
    unfold oddVonMangoldt
    rw [coprimeVonMangoldt_of_coprime (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5)]
    norm_num
  have hv7 : oddVonMangoldt 7 = Real.log (7 : ℝ) := by
    unfold oddVonMangoldt
    rw [coprimeVonMangoldt_of_coprime (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 7)]
    norm_num
  have hv9 : oddVonMangoldt 9 = Real.log (3 : ℝ) := by
    unfold oddVonMangoldt
    rw [coprimeVonMangoldt_of_coprime (by decide)]
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
    norm_num
  have hf3 : f 3 = Real.log (3 : ℝ) * Real.log (3 : ℝ) := by
    change oddVonMangoldt 3 * oddVonMangoldt 9 = _; rw [hv3, hv9]
  have hf9 : f 9 = Real.log (3 : ℝ) * Real.log (3 : ℝ) := by
    change oddVonMangoldt 9 * oddVonMangoldt 3 = _; rw [hv9, hv3]
  have hf5 : f 5 = Real.log (5 : ℝ) * Real.log (7 : ℝ) := by
    change oddVonMangoldt 5 * oddVonMangoldt 7 = _; rw [hv5, hv7]
  have hf7 : f 7 = Real.log (7 : ℝ) * Real.log (5 : ℝ) := by
    change oddVonMangoldt 7 * oddVonMangoldt 5 = _; rw [hv7, hv5]
  have hpos57 : 0 < Real.log (5 : ℝ) * Real.log (7 : ℝ) :=
    mul_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  linarith

/-- Explicit `O(√N log N)` bound on `oddProperPrimePowSum N`: every odd proper prime power `p^k`
(`p ≥ 3`, `k ≥ 2`) in `[1, N - 1]` satisfies `p ≤ Nat.sqrt (N - 1)` and `2 ≤ k ≤ Nat.log 3 (N - 1)`,
so `oddProperPrimePowSum N ≤ (Nat.log 3 (N - 1)) * ψ(Nat.sqrt (N - 1))`. -/
theorem oddProperPrimePowSum_le_natLog_three_mul_psi_sqrt (N : ℕ) :
    oddProperPrimePowSum N ≤
      (Nat.log 3 (N - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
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
      · rcases mem_filter.mp ha with ⟨haI, hc, hnp, _⟩
        exact mem_filter.mpr ⟨haI, hc, hnp⟩
      · rcases mem_filter.mp ha with ⟨haI, hc, hnp⟩
        by_contra hne
        exact hnot (mem_filter.mpr ⟨haI, hc, hnp, hne⟩)
    rw [heq_nz]
    let P_sq := (Icc 1 (Nat.sqrt (N - 1))).filter Nat.Prime
    let K_set := Icc 2 (Nat.log 3 (N - 1))
    have hmap_le : ∑ a ∈ S_nz, Λ a ≤ ∑ pk ∈ P_sq ×ˢ K_set, Λ pk.1 := by
      have hinj_sub : S_nz ⊆ (P_sq ×ˢ K_set).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
        intro a ha
        rcases mem_filter.mp ha with ⟨haI, hcop, hnp, hΛ⟩
        rcases mem_Icc.mp haI with ⟨_, haM⟩
        rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
        rcases hΛ with ⟨p, k, hp, hk1, hpk⟩
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk_eq : k = 1 := by omega
          subst hk_eq; rw [pow_one] at hpk
          exact hnp (hpk ▸ hp)
        have hp_ne_two : p ≠ 2 := by
          intro hp2; subst hp2
          have h2a : 2 ∣ a := hpk ▸ dvd_pow_self 2 (by omega : k ≠ 0)
          have h21 : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h2a dvd_rfl
          rw [hcop.gcd_eq_one] at h21
          norm_num at h21
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hp_sq : p * p ≤ N - 1 := by
          calc
            p * p = p ^ 2 := by ring
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
            _ = a := hpk
            _ ≤ N - 1 := haM
        have hp_le_sqrt : p ≤ Nat.sqrt (N - 1) := Nat.le_sqrt.mpr hp_sq
        have hk_le_log : k ≤ Nat.log 3 (N - 1) := by
          refine (Nat.le_log_iff_pow_le (by decide) hN1_ne).mpr ?_
          calc
            3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp3 k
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
    have hcard_le : (K_set.card : ℝ) ≤ (Nat.log 3 (N - 1) : ℝ) := by
      dsimp [K_set]
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : Nat.log 3 (N - 1) + 1 - 2 ≤ Nat.log 3 (N - 1))
    have hPsq_le_psi : ∑ p ∈ P_sq, Λ p ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      rcases mem_Icc.mp (mem_filter.mp hp).1 with ⟨_, h2⟩
      exact mem_Icc.mpr ⟨Nat.zero_le _, h2⟩
    have hsum_nn : 0 ≤ ∑ p ∈ P_sq, Λ p :=
      sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    calc
      ∑ a ∈ S_nz, Λ a ≤ (K_set.card : ℝ) * (∑ p ∈ P_sq, Λ p) := hmap_le.trans_eq hprod_sum
      _ ≤ (Nat.log 3 (N - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) :=
        mul_le_mul hcard_le hPsq_le_psi hsum_nn (by positivity)

/-- Major-arc-filtered even Goldbach exceptions in `[6, X]` for `oddVonMangoldt`. (Note: this set
counts only failures where the major-arc lower bound holds; see `dyadicGoldbachFailures` below for
the unfiltered counterexample set in `(X / 2, X]`.) -/
def oddGoldbachExceptions (M X : ℕ) (𝓜 : Finset ℕ) (μ : ℝ) : Finset ℕ := by
  classical
  exact (Icc 6 X).filter fun N =>
    Even N ∧ ¬ GoldbachPartition N ∧
      μ + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt 𝓜 N

/-- **Odd-Weight Exceptional-Set Dispersion Bound**: for every `1 ≤ X`, `2 * X ≤ M`,
`𝓜 ⊆ range M`, and `μ ≥ 0`,
`|oddGoldbachExceptions M X 𝓜 μ| · μ^2 ≤ (1 / M) ∑_{r ∈ range M \ 𝓜} ‖S_{M, X, Λ_odd}(r)‖^4`. -/
theorem card_oddGoldbachExceptions_mul_sq_le_minorArc_l4 {M X : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ((oddGoldbachExceptions M X 𝓜 μ).card : ℝ) * μ ^ 2 ≤
      (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X oddVonMangoldt r‖ ^ 4 := by
  classical
  have hsub : oddGoldbachExceptions M X 𝓜 μ ⊆ Icc 1 X := by
    intro N hN
    unfold oddGoldbachExceptions at hN
    rcases mem_Icc.mp (mem_filter.mp hN).1 with ⟨h6, hNX⟩
    exact mem_Icc.mpr ⟨by omega, hNX⟩
  have hpt : ∀ N ∈ oddGoldbachExceptions M X 𝓜 μ,
      μ ^ 2 ≤ (weightedGoldbachConv oddVonMangoldt N - arcMainTerm M X oddVonMangoldt 𝓜 N) ^ 2 := by
    intro N hN
    unfold oddGoldbachExceptions at hN
    rcases mem_filter.mp hN with ⟨hNI, hEven, hnot_gb, hmaj⟩
    have h6 : 6 ≤ N := (mem_Icc.mp hNI).1
    rcases hEven with ⟨m, hm⟩
    have hN2m : N = 2 * m := by omega
    have hm3 : 3 ≤ m := by omega
    have hconv_le : weightedGoldbachConv oddVonMangoldt N ≤
        2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) := by
      by_contra hgt
      push Not at hgt
      rw [hN2m] at hgt hnot_gb
      exact hnot_gb (goldbachPartition_of_oddGoldbachConv_gt hm3 hgt)
    have hdiff : μ ≤ arcMainTerm M X oddVonMangoldt 𝓜 N - weightedGoldbachConv oddVonMangoldt N := by
      linarith
    have hsq : μ ^ 2 ≤
        (arcMainTerm M X oddVonMangoldt 𝓜 N - weightedGoldbachConv oddVonMangoldt N) ^ 2 :=
      pow_le_pow_left₀ hμ hdiff 2
    have hsym :
        (arcMainTerm M X oddVonMangoldt 𝓜 N - weightedGoldbachConv oddVonMangoldt N) ^ 2 =
        (weightedGoldbachConv oddVonMangoldt N - arcMainTerm M X oddVonMangoldt 𝓜 N) ^ 2 := by ring
    exact hsq.trans_eq hsym
  calc
    ((oddGoldbachExceptions M X 𝓜 μ).card : ℝ) * μ ^ 2
        = ∑ _N ∈ oddGoldbachExceptions M X 𝓜 μ, μ ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ N ∈ oddGoldbachExceptions M X 𝓜 μ,
          (weightedGoldbachConv oddVonMangoldt N - arcMainTerm M X oddVonMangoldt 𝓜 N) ^ 2 :=
          sum_le_sum hpt
    _ ≤ ∑ N ∈ Icc 1 X,
          (weightedGoldbachConv oddVonMangoldt N - arcMainTerm M X oddVonMangoldt 𝓜 N) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X oddVonMangoldt r‖ ^ 4 :=
          sum_sq_weightedGoldbachConv_sub_majorArc_le_minorArc_l4 hX hMX oddVonMangoldt h𝓜

/-- **Unfiltered Dyadic Binary Goldbach Failure Set**: the genuine set of even integers
`N ∈ (X / 2, X]` (`N > 2`) lacking a binary Goldbach partition, defined purely arithmetically
without any major-arc or margin filter. -/
def dyadicGoldbachFailures (X : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (X / 2) X).filter (fun N => 2 < N ∧ Even N ∧ ¬ GoldbachPartition N)

/-- **Unfiltered Dyadic Exceptional-Set Bound**: whenever every even `N ∈ (X / 2, X]` (`N ≥ 6`)
achieves major-arc margin `μ ≥ 0` above the odd proper-prime-power threshold, the unfiltered dyadic
counterexample count satisfies
`|dyadicGoldbachFailures X| · μ^2 ≤ (1 / M) ∑_{r ∈ range M \ 𝓜} ‖S_{M, X, Λ_odd}(r)‖^4`. -/
theorem card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4 {M X : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hmaj : ∀ N ∈ Ioc (X / 2) X, 6 ≤ N → Even N →
      μ + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt 𝓜 N) :
    ((dyadicGoldbachFailures X).card : ℝ) * μ ^ 2 ≤
      (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X oddVonMangoldt r‖ ^ 4 := by
  classical
  have hsub_exc : dyadicGoldbachFailures X ⊆ oddGoldbachExceptions M X 𝓜 μ := by
    intro N hN
    unfold dyadicGoldbachFailures at hN
    rcases mem_filter.mp hN with ⟨hNIoc, hgt2, hEven, hnot_gb⟩
    rcases mem_Ioc.mp hNIoc with ⟨_, hleX⟩
    rcases hEven with ⟨m, rfl⟩
    have hm_ne2 : m ≠ 2 := by
      intro hm2; subst hm2
      exact hnot_gb ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
    have h6 : 6 ≤ m + m := by omega
    unfold oddGoldbachExceptions
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h6, hleX⟩, ⟨m, rfl⟩, hnot_gb,
      hmaj (m + m) hNIoc h6 ⟨m, rfl⟩⟩
  have hcard : ((dyadicGoldbachFailures X).card : ℝ) ≤
      ((oddGoldbachExceptions M X 𝓜 μ).card : ℝ) := by
    exact_mod_cast card_le_card hsub_exc
  exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg μ)).trans
    (card_oddGoldbachExceptions_mul_sq_le_minorArc_l4 hX hMX h𝓜 hμ)

/-- Conditional zero-exception consequence of `card_oddGoldbachExceptions_mul_sq_le_minorArc_l4`
when `A_4 < μ^2` (note that by `minorArc_l2_lt_of_l4_lt_sq`, `A_4 < μ^2` already implies `A_2 < μ`,
so signed phase cancellation rather than $L^4$ alone is needed for unconditional zero-exception
bounds). -/
theorem goldbach_up_to_of_oddMinorArc_l4_lt_sq {M X : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hmaj : ∀ N ∈ Icc 6 X, Even N →
      μ + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt 𝓜 N)
    (hlt : (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X oddVonMangoldt r‖ ^ 4 < μ ^ 2) :
    ∀ n ≤ X, 2 < n → Even n → GoldbachPartition n := by
  intro n hnX hn2 hEven
  rcases hEven with ⟨m, rfl⟩
  by_cases hm2 : m = 2
  · subst hm2
    exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
  · have h6 : 6 ≤ m + m := by omega
    have hmemI : m + m ∈ Icc 6 X := mem_Icc.mpr ⟨h6, hnX⟩
    by_contra hnot_gb
    classical
    have hmem_exc : m + m ∈ oddGoldbachExceptions M X 𝓜 μ := by
      unfold oddGoldbachExceptions
      exact mem_filter.mpr ⟨hmemI, ⟨m, rfl⟩, hnot_gb, hmaj (m + m) hmemI ⟨m, rfl⟩⟩
    have hcard1 : (1 : ℝ) ≤ ((oddGoldbachExceptions M X 𝓜 μ).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨m + m, hmem_exc⟩
    have hμ_sq_pos : 0 < μ ^ 2 := by
      have hnn : 0 ≤ (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ‖expSum M X oddVonMangoldt r‖ ^ 4 := by
        have : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        positivity
      exact lt_of_le_of_lt hnn hlt
    have hmul : 1 * μ ^ 2 ≤ ((oddGoldbachExceptions M X 𝓜 μ).card : ℝ) * μ ^ 2 :=
      mul_le_mul_of_nonneg_right hcard1 hμ_sq_pos.le
    have hbound := card_oddGoldbachExceptions_mul_sq_le_minorArc_l4 hX hMX h𝓜 hμ
    linarith

/-! ## 3. Unconditional Selberg $\Lambda^2$ Singular-Series Upper Bound on Goldbach Offsets -/

/-- Number of midpoint offsets `1 ≤ k ≤ H` such that `m - k` and `m + k` are simultaneously prime. -/
def goldbachOffsetPrimeCount (m H : ℕ) : ℕ :=
  ((Icc 1 H).filter (fun k => Nat.Prime (m - k) ∧ Nat.Prime (m + k))).card

/-- **Unconditional Selberg $\Lambda^2$ Singular-Series Upper Bound on Binary Goldbach Offsets**:
for every midpoint `m ≥ 1`, window `H ≤ m - 1`, and sieve cutoff `z ≥ 1`,
`goldbachOffsetPrimeCount m H ≤ (2m / φ(2m))^2 * (H / (log(⌊√z⌋₊ + 1))^2) + 2 z + z^2 (1 + log z)^4`. -/
theorem goldbachOffsetPrimeCount_le_selberg {m H z : ℕ}
    (hm : 1 ≤ m) (hHm : H ≤ m - 1) (hz : 1 ≤ z) :
    (goldbachOffsetPrimeCount m H : ℝ) ≤
      (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2 *
        ((H : ℝ) / (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2) +
      2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  have hsub :
      (Icc 1 H).filter (fun k => Nat.Prime (m - k) ∧ Nat.Prime (m + k)) ⊆
        linearFormsPrimeFinset 2 ![-1, 1] ![(m : ℤ), (m : ℤ)] (H : ℝ) := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hkI, hp_sub, hp_add⟩
    rcases mem_Icc.mp hkI with ⟨hk1, hkH⟩
    rw [mem_linearFormsPrimeFinset_iff, Nat.floor_natCast]
    refine ⟨⟨hk1, hkH⟩, ?_⟩
    intro i
    fin_cases i
    · refine ⟨m - k, hp_sub, ?_⟩
      dsimp
      omega
    · refine ⟨m + k, hp_add, ?_⟩
      dsimp
      omega
  have hcard_le : (goldbachOffsetPrimeCount m H : ℝ) ≤
      (linearFormsPrimeCount 2 ![-1, 1] ![(m : ℤ), (m : ℤ)] (H : ℝ) : ℝ) := by
    exact_mod_cast card_le_card hsub
  have ha0 : (-1 : ℤ) ≠ 0 := by decide
  have ha1 : (1 : ℤ) ≠ 0 := by decide
  have hE_pos : 1 ≤ 2 * m := by omega
  have hE_even : 2 ∣ 2 * m := dvd_mul_right 2 m
  have hE_a0 : (-1 : ℤ).natAbs ∣ 2 * m := one_dvd _
  have hE_a1 : (1 : ℤ).natAbs ∣ 2 * m := one_dvd _
  have hE_det : ((-1 : ℤ) * (m : ℤ) - (1 : ℤ) * (m : ℤ)).natAbs ∣ 2 * m := by
    have hdet : ((-1 : ℤ) * (m : ℤ) - (1 : ℤ) * (m : ℤ)).natAbs = 2 * m := by omega
    rw [hdet]
  exact hcard_le.trans (twoLinearFormsPrimeCount_le ha0 ha1 hE_pos hE_even hE_a0 hE_a1 hE_det
    (Nat.cast_nonneg H) hz)

end TruthMines.GoldbachConjecture
