/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.QuarterSpectrumMidpointCancellation
public import TruthMines.GoldbachConjecture.SiegelZeroRepulsionAndUnconditionalMargin

/-!
# Nonnegative Fejér Triangular Midpoint Window Cancellation, $Q_0$-Free Factorial-Grid Short-Interval Bounds, and Point-to-Window Deviation Analysis

This twenty-sixth module of the `GoldbachConjecture` flagship campaign completes Phase 15 by
resolving the quarter-spectrum midpoint window and point-to-window deviation structure:

1. **Nonnegative Shifted Fejér Triangular Midpoint Average & Quarter-Spectrum Farey Frequency
   Floor (`Section 1`)**:
   - `fejerMidpointAvg`: defines the nonnegative probability-normalized double-boxcar (Fejér
     triangular) midpoint average
     `fejerMidpointAvg L f m = (1 / L^2) ∑_{j₁ < L} ∑_{j₂ < L} f(m + j₁ + j₂)`
     supported on `2 * m, 2 * (m + 1), …, 2 * (m + 2 * (L - 1))` and centered at `m + (L - 1)`,
     preserving positivity (`fejerMidpointAvg_nonneg`), constants (`fejerMidpointAvg_const`), and
     pigeonhole witness extraction (`exists_lt_of_fejerMidpointAvg_lt`).
   - `succ_H_le_of_not_mem_fareyMajorArcs_quarter` &
     `succ_H_le_of_sub_not_mem_fareyMajorArcs_quarter`:
     proves that **both** quarter-spectrum minor-arc branches `r ∉ 𝓜` (via Farey triple
     `(1, 0, r)`) and `K - r ∉ 𝓜` (via Farey triple `(2, 1, -r)`) on
     `𝓜 = fareyMajorArcs (2 * K) Q_* H` (`2 ≤ Q_*`) force `H + 1 ≤ r`.

2. **Quadratic $1 / (r^2 L^2)$ Quarter-Spectrum Fejér Cancellation & $Q_0$-Free Factorial-Grid
   Collapse (`Section 2`)**:
   - `norm_fejer_sum_eChar_quarterSpectrum_le` &
     `abs_fejerMidpointAvg_sin_sq_sub_cos_sq_quarterSpectrum_le`:
     upgrades the Dirichlet boxcar $O(K / (r L))$ bound to the quadratic Fejér decay
     `|fejerMidpointAvg L (S_{2K}(·, r)^2 - C_{2K}(·, r)^2) m| ≤ (K^2 / (4 r^2 L^2)) ‖S_{2K}(r)‖^2`.
   - `fejerMidpointAvg_signedMinorArcExcess_le_quarterSpectrum` &
     `fejerMidpointAvg_signedMinorArcExcess_factorial_le`:
     combines `H + 1 ≤ r` on both quarter-spectrum branches with Parseval on `M = 2 Q₀ X`,
     `K = Q₀ X`, `H = 4 Q_* Q₀` (`Q₀ = Q_*!`) to cancel `Q₀^2` identically and prove the
     **100% unconditional $Q_0$-free Fejér minor-arc bound**:
     `fejerMidpointAvg L (signedMinorArcExcess (2 * Q₀ * X) X oddVonMangoldt 𝓜) m ≤
       (15 / 128) * X^3 * (1 + log X) / (Q_*^2 * L^2)`.
   - `exists_goldbachPartition_in_fejerMidpointWindow`:
     certifies a Goldbach partition `GoldbachPartition (2 * (m + j₁ + j₂))` inside every short
     interval `[2 * m, 2 * (m + 2 * (L - 1))]` whenever the Fejér-averaged major-arc margin
     exceeds `(15 / 128) * X^3 * (1 + log X) / (Q_*^2 * L^2)`.

3. **Exact Point-to-Window Deviation Identity, Frequency-Split Lipschitz + High-Frequency Bound,
   and Pointwise Goldbach Criterion (`Section 3`)**:
   - `fejerMidpointDev` & `eq_fejerMidpointAvg_add_dev`:
     decomposes the center midpoint value `f (m + (L - 1))` into its Fejér window average
     `fejerMidpointAvg L f m` plus the exact point-to-window deviation `fejerMidpointDev L f m`.
   - `norm_eChar_sub_one_le` & `abs_fejerMidpointDev_signedMinorArcExcess_le_split`:
     splits `fejerMidpointDev` on the quarter spectrum at an arbitrary frequency cutoff `R_cut`
     into a low-frequency (`H + 1 ≤ r ≤ R_cut`) Lipschitz variation
     `≤ (4 π (L - 1) / K^2) * ∑_{r ≤ R_cut} r ‖S_{2K}(r)‖^2` and a high-frequency (`r > R_cut`)
     spectral tail `≤ (2 / K) * ∑_{r > R_cut} ‖S_{2K}(r)‖^2`.
   - `goldbachPartition_of_fejerMidpointAvg_and_dev`:
     bridges the $Q_0$-free Fejér window bound + point-to-window deviation control directly to
     pointwise `GoldbachPartition (2 * (m + (L - 1)))`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped Classical BigOperators

/-! ## 1. Nonnegative Shifted Fejér Triangular Midpoint Average & Quarter-Spectrum Floor -/

/-- Nonnegative probability-normalized double-boxcar (Fejér triangular) midpoint average
`(1 / L^2) ∑_{j₁ < L} ∑_{j₂ < L} f(m + j₁ + j₂)`, supported on `[m, m + 2 * (L - 1)]` and centered
at `m + (L - 1)`. -/
def fejerMidpointAvg (L : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 / ((L : ℝ) ^ 2)) * ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, f (m + j₁ + j₂)

/-- Point-to-window deviation of the center midpoint `m + (L - 1)` from its symmetric Fejér
triangular window average `fejerMidpointAvg L f m`. -/
def fejerMidpointDev (L : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  f (m + (L - 1)) - fejerMidpointAvg L f m

/-- Exact center-point decomposition `f (m + (L - 1)) = fejerMidpointAvg L f m + fejerMidpointDev L f m`. -/
theorem eq_fejerMidpointAvg_add_dev (L : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    f (m + (L - 1)) = fejerMidpointAvg L f m + fejerMidpointDev L f m := by
  unfold fejerMidpointDev; ring

theorem fejerMidpointAvg_const {L : ℕ} (hL : 1 ≤ L) (c : ℝ) (m : ℕ) :
    fejerMidpointAvg L (fun _ => c) m = c := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold fejerMidpointAvg
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp [hLR]

theorem fejerMidpointAvg_add (L : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    fejerMidpointAvg L (fun u => f u + g u) m =
      fejerMidpointAvg L f m + fejerMidpointAvg L g m := by
  unfold fejerMidpointAvg
  simp only [sum_add_distrib, mul_add]

theorem fejerMidpointAvg_nonneg (L : ℕ) {f : ℕ → ℝ} (m : ℕ)
    (hf : ∀ j₁ ∈ range L, ∀ j₂ ∈ range L, 0 ≤ f (m + j₁ + j₂)) :
    0 ≤ fejerMidpointAvg L f m := by
  unfold fejerMidpointAvg
  exact mul_nonneg (by positivity) (sum_nonneg fun j₁ hj₁ => sum_nonneg fun j₂ hj₂ => hf j₁ hj₁ j₂ hj₂)

theorem fejerMidpointAvg_mono (L : ℕ) {f g : ℕ → ℝ} (m : ℕ)
    (hfg : ∀ j₁ ∈ range L, ∀ j₂ ∈ range L, f (m + j₁ + j₂) ≤ g (m + j₁ + j₂)) :
    fejerMidpointAvg L f m ≤ fejerMidpointAvg L g m := by
  unfold fejerMidpointAvg
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun j₁ hj₁ => sum_le_sum fun j₂ hj₂ => hfg j₁ hj₁ j₂ hj₂) (by positivity)

/-- Pigeonhole witness extraction for the nonnegative Fejér triangular kernel: if
`fejerMidpointAvg L f m < fejerMidpointAvg L g m`, there exist `j₁, j₂ ∈ range L` such that
`f (m + j₁ + j₂) < g (m + j₁ + j₂)`. -/
theorem exists_lt_of_fejerMidpointAvg_lt {L : ℕ} {f g : ℕ → ℝ} {m : ℕ}
    (hlt : fejerMidpointAvg L f m < fejerMidpointAvg L g m) :
    ∃ j₁ ∈ range L, ∃ j₂ ∈ range L, f (m + j₁ + j₂) < g (m + j₁ + j₂) := by
  by_contra hno
  push Not at hno
  exact not_le_of_gt hlt (fejerMidpointAvg_mono L m hno)

/-- **Quarter-Spectrum Minor-Arc Frequency Floor (Direct Branch `r ∉ 𝓜`)**:
for every `0 < K`, `1 ≤ Q_star`, and `r ∈ Icc 1 ((K - 1) / 2)`, if
`r ∉ fareyMajorArcs (2 * K) Q_star H`, then `H + 1 ≤ r`. -/
theorem succ_H_le_of_not_mem_fareyMajorArcs_quarter {K Q_star H r : ℕ}
    (hK : 0 < K) (hQ : 1 ≤ Q_star) (hr : r ∈ Icc 1 ((K - 1) / 2))
    (hnot : r ∉ fareyMajorArcs (2 * K) Q_star H) :
    H + 1 ≤ r := by
  rcases mem_Icc.mp hr with ⟨hr1, hr_hi⟩
  by_contra hlt
  push Not at hlt
  have hr_le_H : r ≤ H := by omega
  apply hnot
  unfold fareyMajorArcs
  refine mem_image.mpr ⟨(1, (0, (r : ℤ))), ?_, ?_⟩
  · rw [mem_fareyMajorArcTriples]
    dsimp only
    refine ⟨mem_Icc.mpr ⟨le_rfl, hQ⟩,
      mem_filter.mpr ⟨mem_range.mpr zero_lt_one, Nat.coprime_one_left 0⟩,
      mem_Icc.mpr ⟨by omega, by exact_mod_cast hr_le_H⟩⟩
  · unfold majorArcFreq modNat
    simp only [zero_mul, Nat.cast_zero, zero_add]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- **Quarter-Spectrum Minor-Arc Frequency Floor (Folded Branch `K - r ∉ 𝓜`)**:
for every `0 < K`, `2 ≤ Q_star`, and `r ∈ Icc 1 ((K - 1) / 2)`, if
`K - r ∉ fareyMajorArcs (2 * K) Q_star H`, then `H + 1 ≤ r` (via Farey triple `(2, 1, -r)`). -/
theorem succ_H_le_of_sub_not_mem_fareyMajorArcs_quarter {K Q_star H r : ℕ}
    (hK : 0 < K) (hQ : 2 ≤ Q_star) (hr : r ∈ Icc 1 ((K - 1) / 2))
    (hnot : K - r ∉ fareyMajorArcs (2 * K) Q_star H) :
    H + 1 ≤ r := by
  rcases mem_Icc.mp hr with ⟨hr1, hr_hi⟩
  by_contra hlt
  push Not at hlt
  have hr_le_H : r ≤ H := by omega
  apply hnot
  unfold fareyMajorArcs
  refine mem_image.mpr ⟨(2, (1, -(r : ℤ))), ?_, ?_⟩
  · rw [mem_fareyMajorArcTriples]
    dsimp only
    refine ⟨mem_Icc.mpr ⟨by decide, hQ⟩,
      mem_filter.mpr ⟨mem_range.mpr (by decide), by decide⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · unfold majorArcFreq modNat
    have hdiv : (2 * K) / 2 = K := Nat.mul_div_right K (by decide : 0 < 2)
    simp only [hdiv, one_mul]
    have hsub : (K : ℤ) + -(r : ℤ) = ((K - r : ℕ) : ℤ) := by omega
    rw [hsub, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-! ## 2. Quadratic $1 / (r^2 L^2)$ Quarter-Spectrum Fejér Cancellation & $Q_0$-Free Collapse -/

/-- **Quadratic Quarter-Spectrum Fejér Exponential Sum Bound**:
for every `0 < K`, quarter-spectrum frequency `r ∈ Icc 1 ((K - 1) / 2)`, starting midpoint `m`,
and window parameter `L : ℕ`,
`‖∑_{j₁ < L} ∑_{j₂ < L} e_K(-r (m + j₁ + j₂))‖ ≤ K^2 / (4 r^2)`. -/
theorem norm_fejer_sum_eChar_quarterSpectrum_le {K r : ℕ}
    (hK : 0 < K) (hr : r ∈ Icc 1 ((K - 1) / 2)) (m L : ℕ) :
    ‖∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
        eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ)))‖ ≤
      (K : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) := by
  have hfac :
      (∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
        eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ)))) =
      eChar K (-((r : ℤ) * (m : ℤ))) *
        (∑ j ∈ range L, eChar K (-((r : ℤ) * ((0 + j : ℕ) : ℤ)))) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j₂ _ => ?_
    simp only [zero_add]
    have harg : -((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ)) =
        -((r : ℤ) * (m : ℤ)) + (-((r : ℤ) * (j₁ : ℤ)) + -((r : ℤ) * (j₂ : ℤ))) := by
      push_cast; ring
    rw [harg, eChar_add, eChar_add]
  rw [hfac, norm_mul, norm_eChar, one_mul, norm_pow]
  have h1 := norm_sum_range_eChar_quarterSpectrum_le hK hr 0 L
  calc
    ‖∑ j ∈ range L, eChar K (-((r : ℤ) * ((0 + j : ℕ) : ℤ)))‖ ^ 2
        ≤ ((K : ℝ) / (2 * (r : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (K : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2) := by ring

/-- **Single-Frequency Quadratic Fejér Midpoint Cancellation**:
for every `0 < K`, `1 ≤ L`, real weight `w`, starting midpoint `m`, and quarter-spectrum frequency
`r ∈ Icc 1 ((K - 1) / 2)`,
`|fejerMidpointAvg L (fun u => S_{2K}(u, r)^2 - C_{2K}(u, r)^2) m| ≤
  (K^2 / (4 r^2 L^2)) ‖S_{2K, X, w}(r)‖^2`. -/
theorem abs_fejerMidpointAvg_sin_sq_sub_cos_sq_quarterSpectrum_le {K r L : ℕ}
    (hK : 0 < K) (hr : r ∈ Icc 1 ((K - 1) / 2)) (hL : 1 ≤ L)
    (X : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    |fejerMidpointAvg L
        (fun u =>
          ambientMidpointSin (2 * K) X w u r ^ 2 -
            ambientMidpointCos (2 * K) X w u r ^ 2) m| ≤
      ((K : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2 * (L : ℝ) ^ 2)) * ‖expSum (2 * K) X w r‖ ^ 2 := by
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  have hrR_pos : (0 : ℝ) < (r : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (mem_Icc.mp hr).1)
  unfold fejerMidpointAvg
  have hrew :
      (∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
        (ambientMidpointSin (2 * K) X w (m + j₁ + j₂) r ^ 2 -
          ambientMidpointCos (2 * K) X w (m + j₁ + j₂) r ^ 2)) =
      ((-(expSum (2 * K) X w r) ^ 2) *
        ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
          eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ)))).re := by
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun j₁ _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun j₂ _ =>
      sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X w (m + j₁ + j₂) r
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ) ^ 2)]
  calc
    (1 / (L : ℝ) ^ 2) *
        |((-(expSum (2 * K) X w r) ^ 2) *
          ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
            eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ)))).re|
        ≤ (1 / (L : ℝ) ^ 2) *
            ‖(-(expSum (2 * K) X w r) ^ 2) *
              ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
                eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ)))‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ = (1 / (L : ℝ) ^ 2) *
          (‖expSum (2 * K) X w r‖ ^ 2 *
            ‖∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
              eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ)))‖) := by
          rw [norm_mul, norm_neg, norm_pow]
    _ ≤ (1 / (L : ℝ) ^ 2) *
          (‖expSum (2 * K) X w r‖ ^ 2 * ((K : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_fejer_sum_eChar_quarterSpectrum_le hK hr m L)
              (sq_nonneg _))
            (by positivity)
    _ = ((K : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2 * (L : ℝ) ^ 2)) * ‖expSum (2 * K) X w r‖ ^ 2 := by
          field_simp [hLR_pos.ne', hrR_pos.ne']

private lemma fejerMidpointAvg_const_mul_sum (L : ℕ) (c : ℝ) (S : Finset ℕ)
    (F : ℕ → ℕ → ℝ) (m : ℕ) :
    fejerMidpointAvg L (fun u => c * ∑ r ∈ S, F r u) m =
      c * ∑ r ∈ S, fejerMidpointAvg L (fun u => F r u) m := by
  unfold fejerMidpointAvg
  have h1 :
      ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, c * ∑ r ∈ S, F r (m + j₁ + j₂) =
        c * ∑ r ∈ S, ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, F r (m + j₁ + j₂) := by
    simp_rw [← mul_sum]
    congr 1
    calc
      ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, ∑ r ∈ S, F r (m + j₁ + j₂)
          = ∑ j₁ ∈ range L, ∑ r ∈ S, ∑ j₂ ∈ range L, F r (m + j₁ + j₂) :=
            sum_congr rfl fun _ _ => sum_comm
      _ = ∑ r ∈ S, ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, F r (m + j₁ + j₂) := sum_comm
  rw [h1, ← mul_assoc, mul_comm (1 / ((L : ℝ) ^ 2)) c, mul_assoc, mul_sum]

private lemma fejerMidpointDev_const_mul_sum (L : ℕ) (c : ℝ) (S : Finset ℕ)
    (F : ℕ → ℕ → ℝ) (m : ℕ) :
    fejerMidpointDev L (fun u => c * ∑ r ∈ S, F r u) m =
      c * ∑ r ∈ S, fejerMidpointDev L (fun u => F r u) m := by
  unfold fejerMidpointDev
  dsimp only
  rw [fejerMidpointAvg_const_mul_sum, ← mul_sub, ← sum_sub_distrib]

/-- **Quarter-Spectrum Fejér Midpoint-Window Bound on `signedMinorArcExcess`**:
for every `0 < K`, `2 ∣ K`, `4 ≤ Q_star`, `(∀ q ∈ Icc 1 Q_star, q ∣ 2 * K)`, `1 ≤ L`, and `X, m : ℕ`,
`fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m ≤
  (K / (4 * L^2)) *
    (∑_{r ∈ Icc 1 ((K - 1) / 2), r ∉ 𝓜} ‖S_{2K}(r)‖^2 / r^2 +
     ∑_{r ∈ Icc 1 ((K - 1) / 2), K - r ∉ 𝓜} ‖S_{2K}(r)‖^2 / r^2)`. -/
theorem fejerMidpointAvg_signedMinorArcExcess_le_quarterSpectrum {K Q_star H L : ℕ}
    (hK : 0 < K) (hKeven : 2 ∣ K) (hQ : 4 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K) (hL : 1 ≤ L) (X m : ℕ) :
    let 𝓜 := fareyMajorArcs (2 * K) Q_star H
    fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m ≤
      ((K : ℝ) / (4 * (L : ℝ) ^ 2)) *
        ((∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2) +
          (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2)) := by
  intro 𝓜
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  have hpt : ∀ u : ℕ,
      signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 u =
        (1 / (K : ℝ)) *
          (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) +
        (1 / (K : ℝ)) *
          (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) :=
    fun u => signedMinorArcExcess_fareyMajorArcs_eq_quarterSpectrum hK hKeven hQ hdvdM X u
  have hsub_bound : ∀ S : Finset ℕ, S ⊆ Icc 1 ((K - 1) / 2) →
      fejerMidpointAvg L
        (fun u => (1 / (K : ℝ)) * ∑ r ∈ S,
          (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m ≤
      ((K : ℝ) / (4 * (L : ℝ) ^ 2)) *
        ∑ r ∈ S, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2 := by
    intro S hS
    have hswap :
        fejerMidpointAvg L
          (fun u => (1 / (K : ℝ)) * ∑ r ∈ S,
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m =
        (1 / (K : ℝ)) * ∑ r ∈ S,
          fejerMidpointAvg L
            (fun u =>
              ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m :=
      fejerMidpointAvg_const_mul_sum L (1 / (K : ℝ)) S
        (fun r u =>
          ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m
    rw [hswap]
    calc
      (1 / (K : ℝ)) * ∑ r ∈ S,
          fejerMidpointAvg L
            (fun u =>
              ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m
          ≤ (1 / (K : ℝ)) * ∑ r ∈ S,
              (((K : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
                ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by positivity)
            exact (le_abs_self _).trans
              (abs_fejerMidpointAvg_sin_sq_sub_cos_sq_quarterSpectrum_le hK (hS hr) hL
                X oddVonMangoldt m)
      _ = ((K : ℝ) / (4 * (L : ℝ) ^ 2)) *
            ∑ r ∈ S, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2 := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun r hr => ?_
            have hrR_pos : (0 : ℝ) < (r : ℝ) :=
              Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (mem_Icc.mp (hS hr)).1)
            field_simp [hKR_pos.ne', hLR_pos.ne', hrR_pos.ne']
  have hrew_avg :
      fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m =
        fejerMidpointAvg L
          (fun u => (1 / (K : ℝ)) * ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m +
        fejerMidpointAvg L
          (fun u => (1 / (K : ℝ)) * ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m := by
    rw [← fejerMidpointAvg_add]
    unfold fejerMidpointAvg
    congr 1
    refine sum_congr rfl fun j₁ _ => sum_congr rfl fun j₂ _ => hpt _
  rw [hrew_avg, mul_add]
  exact add_le_add (hsub_bound _ (filter_subset _ _)) (hsub_bound _ (filter_subset _ _))

/-- **$Q_0$-Free Unconditional Factorial-Grid Fejér Midpoint-Window Minor-Arc Bound**:
on the complete Farey factorial grid `Q₀ = Q_*!`, `K = Q₀ * X` (`M = 2 * Q₀ * X`),
`H = 4 * Q_* * Q₀` (`4 ≤ Q_*`, `1 ≤ X`, `1 ≤ L`), `Q₀^2 = (Q_*!)^2` cancels identically between
the grid numerator and `1 / H^2`, yielding the unconditional short-interval bound
`fejerMidpointAvg L (signedMinorArcExcess (2 * Q₀ * X) X oddVonMangoldt 𝓜) m ≤
  (15 / 128) * X^3 * (1 + log X) / (Q_*^2 * L^2)`. -/
theorem fejerMidpointAvg_signedMinorArcExcess_factorial_le {X Q_star L : ℕ}
    (hX : 1 ≤ X) (hQ : 4 ≤ Q_star) (hL : 1 ≤ L) (m : ℕ) :
    let Q₀ : ℕ := Nat.factorial Q_star
    let K : ℕ := Q₀ * X
    let H : ℕ := 4 * Q_star * Q₀
    let 𝓜 : Finset ℕ := fareyMajorArcs (2 * K) Q_star H
    fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m ≤
      (15 / 128 : ℝ) * (X : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) /
        ((Q_star : ℝ) ^ 2 * (L : ℝ) ^ 2) := by
  intro Q₀ K H 𝓜
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hK_pos : 0 < K := Nat.mul_pos hQ₀_pos hX
  have hKeven : 2 ∣ K :=
    dvd_trans (Nat.dvd_factorial (by decide) (by omega)) (dvd_mul_right Q₀ X)
  have hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K := by
    intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hq_le⟩
    exact dvd_trans (Nat.dvd_factorial hq1 hq_le)
      (dvd_trans (dvd_mul_right Q₀ X) (dvd_mul_left K 2))
  have hbase := fejerMidpointAvg_signedMinorArcExcess_le_quarterSpectrum
    (H := H) hK_pos hKeven hQ hdvdM hL X m
  have hH_pos : 1 ≤ H := by dsimp [H]; nlinarith
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hℒ_pos : 0 < ℒ := by
    dsimp [ℒ]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hX)]
  -- Parseval energy bound `∑_{r ∈ Icc 1 ((K - 1) / 2)} ‖S_{2K}(r)‖^2 ≤ (15 / 8) * (2 * K) * X * ℒ`.
  have hparseval_qtr :
      ∑ r ∈ Icc 1 ((K - 1) / 2), ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 ≤
        (15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ := by
    have hsub_range : Icc 1 ((K - 1) / 2) ⊆ range (2 * K) := by
      intro r hr; rw [mem_range]; have := (mem_Icc.mp hr).2; omega
    have h2K_pos : 0 < 2 * K := by omega
    have hX_le_2K : X ≤ 2 * K := by dsimp [K]; nlinarith
    have hp := parseval_expSum_norm_sq h2K_pos hX_le_2K oddVonMangoldt
    have h2KR_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := Nat.cast_pos.mpr h2K_pos
    have hfull :
        ∑ r ∈ range (2 * K), ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 =
          ((2 * K : ℕ) : ℝ) * ∑ a ∈ Icc 1 (X - 1), oddVonMangoldt a ^ 2 := by
      field_simp [h2KR_pos.ne'] at hp; linarith
    have hl2 : ∑ a ∈ Icc 1 (X - 1), oddVonMangoldt a ^ 2 ≤ (15 / 8 : ℝ) * (X : ℝ) * ℒ :=
      (sum_Icc_oddVonMangoldt_sq_le X).trans
        (mul_le_mul_of_nonneg_left (by dsimp [ℒ]; linarith) (by positivity))
    calc
      ∑ r ∈ Icc 1 ((K - 1) / 2), ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2
          ≤ ∑ r ∈ range (2 * K), ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ => sq_nonneg _
      _ = ((2 * K : ℕ) : ℝ) * ∑ a ∈ Icc 1 (X - 1), oddVonMangoldt a ^ 2 := hfull
      _ ≤ ((2 * K : ℕ) : ℝ) * ((15 / 8 : ℝ) * (X : ℝ) * ℒ) :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ := by ring
  have hbranch1 :
      ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2 ≤
        ((15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ) / (H : ℝ) ^ 2 := by
    calc
      ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2
          ≤ ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
              ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (H : ℝ) ^ 2 := by
            refine sum_le_sum fun r hr => ?_
            rcases mem_filter.mp hr with ⟨hrI, hr_not⟩
            have hHr : H + 1 ≤ r :=
              succ_H_le_of_not_mem_fareyMajorArcs_quarter hK_pos (by omega) hrI hr_not
            have hH_le_r : (H : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
            exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hHR_pos)
              (pow_le_pow_left₀ hHR_pos.le hH_le_r 2)
      _ = (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) / (H : ℝ) ^ 2 := (sum_div _ _ _).symm
      _ ≤ ((15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ) / (H : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans
                hparseval_qtr)
              (sq_nonneg _)
  have hbranch2 :
      ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2 ≤
        ((15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ) / (H : ℝ) ^ 2 := by
    calc
      ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) ^ 2
          ≤ ∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
              ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (H : ℝ) ^ 2 := by
            refine sum_le_sum fun r hr => ?_
            rcases mem_filter.mp hr with ⟨hrI, hr_not⟩
            have hHr : H + 1 ≤ r :=
              succ_H_le_of_sub_not_mem_fareyMajorArcs_quarter hK_pos (by omega) hrI hr_not
            have hH_le_r : (H : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
            exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hHR_pos)
              (pow_le_pow_left₀ hHR_pos.le hH_le_r 2)
      _ = (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) / (H : ℝ) ^ 2 := (sum_div _ _ _).symm
      _ ≤ ((15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ) / (H : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans
                hparseval_qtr)
              (sq_nonneg _)
  have hQ₀R_ne : (Q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQsR_ne : (Q_star : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLR_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m
        ≤ ((K : ℝ) / (4 * (L : ℝ) ^ 2)) *
            ((((15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ) / (H : ℝ) ^ 2) +
              (((15 / 8 : ℝ) * ((2 * K : ℕ) : ℝ) * (X : ℝ) * ℒ) / (H : ℝ) ^ 2)) :=
          hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hbranch1 hbranch2) (by positivity))
    _ = (15 / 128 : ℝ) * (X : ℝ) ^ 3 * ℒ / ((Q_star : ℝ) ^ 2 * (L : ℝ) ^ 2) := by
          dsimp [K, H]; push_cast; field_simp [hQ₀R_ne, hQsR_ne, hLR_ne]; ring

/-- **Short-Interval Goldbach Partition Existence via $Q_0$-Free Fejér Midpoint Cancellation**:
whenever `[2 * m, 2 * (m + 2 * (L - 1))] ⊆ [6, X]` (`3 ≤ m`, `4 ≤ Q_*`, `1 ≤ L`) and the
Fejér-averaged major-arc minus prime-power margin strictly exceeds
`(15 / 128) * X^3 * (1 + log X) / (Q_*^2 * L^2)`, there exist `j₁, j₂ ∈ range L` such that
`GoldbachPartition (2 * (m + j₁ + j₂))` holds. -/
theorem exists_goldbachPartition_in_fejerMidpointWindow {X Q_star L m : ℕ}
    (hX : 1 ≤ X) (hQ : 4 ≤ Q_star) (hL : 1 ≤ L) (hm3 : 3 ≤ m)
    (hwin_le : 2 * (m + 2 * (L - 1)) ≤ X)
    (hmargin :
      let Q₀ : ℕ := Nat.factorial Q_star
      let M : ℕ := 2 * Q₀ * X
      let H : ℕ := 4 * Q_star * Q₀
      let 𝓜 : Finset ℕ := fareyMajorArcs M Q_star H
      (15 / 128 : ℝ) * (X : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) /
          ((Q_star : ℝ) ^ 2 * (L : ℝ) ^ 2) <
        fejerMidpointAvg L
          (fun u =>
            arcMainTerm M X oddVonMangoldt 𝓜 (2 * u) -
              2 * oddProperPrimePowSum (2 * u) * Real.log ((2 * u - 9 : ℕ) : ℝ)) m) :
    ∃ j₁ ∈ range L, ∃ j₂ ∈ range L, GoldbachPartition (2 * (m + j₁ + j₂)) := by
  set Q₀ : ℕ := Nat.factorial Q_star
  set K : ℕ := Q₀ * X
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  set 𝓜 : Finset ℕ := fareyMajorArcs M Q_star H
  have hMK : M = 2 * K := by dsimp [M, K]; ring
  have hfej := fejerMidpointAvg_signedMinorArcExcess_factorial_le hX hQ hL m
  change fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt
    (fareyMajorArcs (2 * K) Q_star H)) m ≤ _ at hfej
  rw [← hMK] at hfej
  have hlt :
      fejerMidpointAvg L (signedMinorArcExcess M X oddVonMangoldt 𝓜) m <
        fejerMidpointAvg L
          (fun u =>
            arcMainTerm M X oddVonMangoldt 𝓜 (2 * u) -
              2 * oddProperPrimePowSum (2 * u) * Real.log ((2 * u - 9 : ℕ) : ℝ)) m :=
    lt_of_le_of_lt hfej hmargin
  obtain ⟨j₁, hj₁, j₂, hj₂, hpt⟩ := exists_lt_of_fejerMidpointAvg_lt hlt
  have hj₁_lt : j₁ < L := mem_range.mp hj₁
  have hj₂_lt : j₂ < L := mem_range.mp hj₂
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hM_pos : 0 < M := by dsimp [M]; nlinarith
  have h2X_le_M : 2 * X ≤ M := by dsimp [M]; nlinarith
  refine ⟨j₁, hj₁, j₂, hj₂,
    goldbachPartition_of_signedMinorArcExcess_lt hX h2X_le_M
      (fareyMajorArcs_subset_range (Q_star := Q_star) (H := H) hM_pos) (by omega : 3 ≤ m + j₁ + j₂)
      (mem_Icc.mpr ⟨by omega, by omega⟩) (by linarith)⟩

/-! ## 3. Point-to-Window Deviation Analysis & Pointwise Goldbach Criterion -/

/-- Single-frequency Lipschitz bound on `fejerMidpointDev`:
for every `0 < K`, `1 ≤ L`, real weight `w`, starting midpoint `m`, and frequency `r : ℕ`,
`|fejerMidpointDev L (fun u => S_{2K}(u, r)^2 - C_{2K}(u, r)^2) m| ≤
  (2 * π * (L - 1) * r / K) * ‖S_{2K, X, w}(r)‖^2`. -/
theorem abs_fejerMidpointDev_sin_sq_sub_cos_sq_le_lipschitz {K L : ℕ}
    (hK : 0 < K) (hL : 1 ≤ L) (X : ℕ) (w : ℕ → ℝ) (m r : ℕ) :
    |fejerMidpointDev L
        (fun u =>
          ambientMidpointSin (2 * K) X w u r ^ 2 -
            ambientMidpointCos (2 * K) X w u r ^ 2) m| ≤
      (2 * Real.pi * ((L - 1 : ℕ) : ℝ) * (r : ℝ) / (K : ℝ)) *
        ‖expSum (2 * K) X w r‖ ^ 2 := by
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  let g : ℕ → ℝ := fun u =>
    ambientMidpointSin (2 * K) X w u r ^ 2 - ambientMidpointCos (2 * K) X w u r ^ 2
  have hdev_eq :
      fejerMidpointDev L g m =
        (1 / ((L : ℝ) ^ 2)) *
          ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, (g (m + (L - 1)) - g (m + j₁ + j₂)) := by
    unfold fejerMidpointDev fejerMidpointAvg
    have hconst :
        (1 / ((L : ℝ) ^ 2)) * ∑ _j₁ ∈ range L, ∑ _j₂ ∈ range L, g (m + (L - 1)) =
          g (m + (L - 1)) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp [hLR_pos.ne']
    conv_lhs => arg 1; rw [← hconst]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1; refine sum_congr rfl fun _ _ => (sum_sub_distrib _ _).symm
  change |fejerMidpointDev L g m| ≤ _
  rw [hdev_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ) ^ 2)]
  have hpair : ∀ j₁ ∈ range L, ∀ j₂ ∈ range L,
      |g (m + (L - 1)) - g (m + j₁ + j₂)| ≤
        (2 * Real.pi * ((L - 1 : ℕ) : ℝ) * (r : ℝ) / (K : ℝ)) *
          ‖expSum (2 * K) X w r‖ ^ 2 := by
    intro j₁ hj₁ j₂ hj₂
    have hj₁_lt : j₁ < L := mem_range.mp hj₁
    have hj₂_lt : j₂ < L := mem_range.mp hj₂
    have h1 := sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X w (m + (L - 1)) r
    have h2 := sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X w (m + j₁ + j₂) r
    dsimp [g]
    rw [h1, h2, ← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, norm_pow]
    set Δ : ℤ := (r : ℤ) * (((j₁ + j₂ : ℕ) : ℤ) - ((L - 1 : ℕ) : ℤ))
    have hfactor_e :
        eChar K (-((r : ℤ) * ((m + (L - 1) : ℕ) : ℤ))) -
            eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ))) =
          eChar K (-((r : ℤ) * ((m + j₁ + j₂ : ℕ) : ℤ))) * (eChar K Δ - 1) := by
      rw [mul_sub, mul_one, ← eChar_add]
      congr 2
      dsimp [Δ]; ring
    rw [hfactor_e, norm_mul, norm_eChar, one_mul]
    have habs_Δ : ((|Δ| : ℤ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (r : ℝ) := by
      have hdiff_le : |((j₁ + j₂ : ℕ) : ℤ) - ((L - 1 : ℕ) : ℤ)| ≤ ((L - 1 : ℕ) : ℤ) :=
        abs_le.mpr ⟨by omega, by omega⟩
      have hΔ_abs : |Δ| ≤ (r : ℤ) * ((L - 1 : ℕ) : ℤ) := by
        dsimp [Δ]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        exact Int.mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg r)
      have hc : ((|Δ| : ℤ) : ℝ) ≤ (((r : ℤ) * ((L - 1 : ℕ) : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hΔ_abs
      exact hc.trans_eq (by push_cast; ring)
    have hlip := (norm_eChar_sub_one_le hK Δ).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs_Δ (by positivity : 0 ≤ 2 * Real.pi)) hKR_pos.le)
    calc
      ‖expSum (2 * K) X w r‖ ^ 2 * ‖eChar K Δ - 1‖
          ≤ ‖expSum (2 * K) X w r‖ ^ 2 *
              (2 * Real.pi * (((L - 1 : ℕ) : ℝ) * (r : ℝ)) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hlip (sq_nonneg _)
      _ = (2 * Real.pi * ((L - 1 : ℕ) : ℝ) * (r : ℝ) / (K : ℝ)) *
            ‖expSum (2 * K) X w r‖ ^ 2 := by ring
  calc
    (1 / (L : ℝ) ^ 2) * |∑ j₁ ∈ range L, ∑ j₂ ∈ range L, (g (m + (L - 1)) - g (m + j₁ + j₂))|
        ≤ (1 / (L : ℝ) ^ 2) *
            ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, |g (m + (L - 1)) - g (m + j₁ + j₂)| :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
            (by positivity)
    _ ≤ (1 / (L : ℝ) ^ 2) *
          ∑ _j₁ ∈ range L, ∑ _j₂ ∈ range L,
            ((2 * Real.pi * ((L - 1 : ℕ) : ℝ) * (r : ℝ) / (K : ℝ)) *
              ‖expSum (2 * K) X w r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun j₁ hj₁ => sum_le_sum fun j₂ hj₂ => hpair j₁ hj₁ j₂ hj₂)
            (by positivity)
    _ = (2 * Real.pi * ((L - 1 : ℕ) : ℝ) * (r : ℝ) / (K : ℝ)) *
          ‖expSum (2 * K) X w r‖ ^ 2 := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          field_simp [hLR_pos.ne']

/-- Single-frequency uniform `2 * ‖expSum‖^2` bound on `fejerMidpointDev` (for high frequencies
`r > R_cut`). -/
theorem abs_fejerMidpointDev_sin_sq_sub_cos_sq_le_two_mul_sq {K L : ℕ}
    (hK : 0 < K) (hL : 1 ≤ L) (X : ℕ) (w : ℕ → ℝ) (m r : ℕ) :
    |fejerMidpointDev L
        (fun u =>
          ambientMidpointSin (2 * K) X w u r ^ 2 -
            ambientMidpointCos (2 * K) X w u r ^ 2) m| ≤
      2 * ‖expSum (2 * K) X w r‖ ^ 2 := by
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  have hpt : ∀ u : ℕ,
      |ambientMidpointSin (2 * K) X w u r ^ 2 - ambientMidpointCos (2 * K) X w u r ^ 2| ≤
        ‖expSum (2 * K) X w r‖ ^ 2 := by
    intro u
    rw [sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X w u r]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, norm_pow, norm_eChar, mul_one]
  unfold fejerMidpointDev fejerMidpointAvg
  calc
    |(ambientMidpointSin (2 * K) X w (m + (L - 1)) r ^ 2 -
        ambientMidpointCos (2 * K) X w (m + (L - 1)) r ^ 2) -
      (1 / (L : ℝ) ^ 2) * ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
        (ambientMidpointSin (2 * K) X w (m + j₁ + j₂) r ^ 2 -
          ambientMidpointCos (2 * K) X w (m + j₁ + j₂) r ^ 2)|
        ≤ |ambientMidpointSin (2 * K) X w (m + (L - 1)) r ^ 2 -
            ambientMidpointCos (2 * K) X w (m + (L - 1)) r ^ 2| +
          |(1 / (L : ℝ) ^ 2) * ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
            (ambientMidpointSin (2 * K) X w (m + j₁ + j₂) r ^ 2 -
              ambientMidpointCos (2 * K) X w (m + j₁ + j₂) r ^ 2)| := abs_sub _ _
    _ ≤ ‖expSum (2 * K) X w r‖ ^ 2 + ‖expSum (2 * K) X w r‖ ^ 2 := by
          refine add_le_add (hpt _) ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ) ^ 2)]
          calc
            (1 / (L : ℝ) ^ 2) * |∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
                (ambientMidpointSin (2 * K) X w (m + j₁ + j₂) r ^ 2 -
                  ambientMidpointCos (2 * K) X w (m + j₁ + j₂) r ^ 2)|
                ≤ (1 / (L : ℝ) ^ 2) * ∑ _j₁ ∈ range L, ∑ _j₂ ∈ range L,
                    ‖expSum (2 * K) X w r‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    ((Finset.abs_sum_le_sum_abs _ _).trans
                      (sum_le_sum fun _ _ =>
                        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hpt _)))
                    (by positivity)
            _ = ‖expSum (2 * K) X w r‖ ^ 2 := by
                  simp only [sum_const, card_range, nsmul_eq_mul]
                  field_simp [hLR_pos.ne']
    _ = 2 * ‖expSum (2 * K) X w r‖ ^ 2 := (two_mul _).symm

/-- **Quarter-Spectrum Frequency-Split Point-to-Window Deviation Bound**:
for any frequency cutoff `R_cut : ℕ` (`0 < K`, `2 ∣ K`, `4 ≤ Q_star`,
`∀ q ∈ Icc 1 Q_star, q ∣ 2 * K`, `1 ≤ L`), `|fejerMidpointDev L (signedMinorArcExcess ...) m|`
is bounded by the low-frequency (`r ≤ R_cut`) Lipschitz variation
`(2 * π * (L - 1) / K^2) * ∑_{r ≤ R_cut} r ‖S_{2K}(r)‖^2` plus the high-frequency (`r > R_cut`)
energy `(2 / K) * ∑_{r > R_cut} ‖S_{2K}(r)‖^2` across both quarter-spectrum minor-arc branches. -/
theorem abs_fejerMidpointDev_signedMinorArcExcess_le_split {K Q_star H L : ℕ}
    (hK : 0 < K) (hKeven : 2 ∣ K) (hQ : 4 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K) (hL : 1 ≤ L) (X m R_cut : ℕ) :
    let 𝓜 := fareyMajorArcs (2 * K) Q_star H
    let Q₁ := (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜)
    let Q₂ := (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜)
    |fejerMidpointDev L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m| ≤
      (2 * Real.pi * ((L - 1 : ℕ) : ℝ) / (K : ℝ) ^ 2) *
        ((∑ r ∈ Q₁.filter (fun r => r ≤ R_cut),
            (r : ℝ) * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) +
          (∑ r ∈ Q₂.filter (fun r => r ≤ R_cut),
            (r : ℝ) * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2)) +
      (2 / (K : ℝ)) *
        ((∑ r ∈ Q₁.filter (fun r => ¬ r ≤ R_cut),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) +
          (∑ r ∈ Q₂.filter (fun r => ¬ r ≤ R_cut),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2)) := by
  intro 𝓜 Q₁ Q₂
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpt : ∀ u : ℕ,
      signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 u =
        (1 / (K : ℝ)) *
          ∑ r ∈ Q₁,
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) +
        (1 / (K : ℝ)) *
          ∑ r ∈ Q₂,
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) :=
    fun u => signedMinorArcExcess_fareyMajorArcs_eq_quarterSpectrum hK hKeven hQ hdvdM X u
  have hbranch : ∀ S : Finset ℕ,
      |fejerMidpointDev L
        (fun u => (1 / (K : ℝ)) * ∑ r ∈ S,
          (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m| ≤
      (2 * Real.pi * ((L - 1 : ℕ) : ℝ) / (K : ℝ) ^ 2) *
        (∑ r ∈ S.filter (fun r => r ≤ R_cut),
          (r : ℝ) * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) +
      (2 / (K : ℝ)) *
        (∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut),
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) := by
    intro S
    have hlin :
        fejerMidpointDev L
          (fun u => (1 / (K : ℝ)) * ∑ r ∈ S,
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m =
        (1 / (K : ℝ)) * ∑ r ∈ S,
          fejerMidpointDev L
            (fun u =>
              ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m :=
      fejerMidpointDev_const_mul_sum L (1 / (K : ℝ)) S
        (fun r u =>
          ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m
    rw [hlin, abs_mul, abs_of_pos (one_div_pos.mpr hKR_pos)]
    have hpart := (sum_filter_add_sum_filter_not S (fun r => r ≤ R_cut)
      (fun r => fejerMidpointDev L
        (fun u =>
          ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m)).symm
    rw [hpart]
    have hlow :
        |∑ r ∈ S.filter (fun r => r ≤ R_cut),
          fejerMidpointDev L
            (fun u =>
              ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m| ≤
        (2 * Real.pi * ((L - 1 : ℕ) : ℝ) / (K : ℝ)) *
          ∑ r ∈ S.filter (fun r => r ≤ R_cut),
            (r : ℝ) * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 := by
      calc
        _ ≤ ∑ r ∈ S.filter (fun r => r ≤ R_cut),
              ((2 * Real.pi * ((L - 1 : ℕ) : ℝ) * (r : ℝ) / (K : ℝ)) *
                ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun r _ =>
                abs_fejerMidpointDev_sin_sq_sub_cos_sq_le_lipschitz hK hL X oddVonMangoldt m r)
        _ = (2 * Real.pi * ((L - 1 : ℕ) : ℝ) / (K : ℝ)) *
              ∑ r ∈ S.filter (fun r => r ≤ R_cut),
                (r : ℝ) * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    have hhigh :
        |∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut),
          fejerMidpointDev L
            (fun u =>
              ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2) m| ≤
        2 * ∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut),
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 := by
      calc
        _ ≤ ∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut),
              (2 * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun r _ =>
                abs_fejerMidpointDev_sin_sq_sub_cos_sq_le_two_mul_sq hK hL X oddVonMangoldt m r)
        _ = 2 * ∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut),
              ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 := (mul_sum _ _ _).symm
    calc
      (1 / (K : ℝ)) *
          |(∑ r ∈ S.filter (fun r => r ≤ R_cut), _) +
            (∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut), _)|
          ≤ (1 / (K : ℝ)) *
              (|∑ r ∈ S.filter (fun r => r ≤ R_cut), _| +
                |∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut), _|):=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (1 / (K : ℝ)) *
            ((2 * Real.pi * ((L - 1 : ℕ) : ℝ) / (K : ℝ)) *
                (∑ r ∈ S.filter (fun r => r ≤ R_cut),
                  (r : ℝ) * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) +
              2 * (∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut),
                ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hlow hhigh) (by positivity)
      _ = (2 * Real.pi * ((L - 1 : ℕ) : ℝ) / (K : ℝ) ^ 2) *
            (∑ r ∈ S.filter (fun r => r ≤ R_cut),
              (r : ℝ) * ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) +
          (2 / (K : ℝ)) *
            (∑ r ∈ S.filter (fun r => ¬ r ≤ R_cut),
              ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) := by
            field_simp [hKR_pos.ne']
  have hdev_add :
      fejerMidpointDev L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m =
        fejerMidpointDev L
          (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₁,
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m +
        fejerMidpointDev L
          (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₂,
            (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m := by
    unfold fejerMidpointDev
    rw [hpt (m + (L - 1))]
    have havg :
        fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜) m =
          fejerMidpointAvg L
            (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₁,
              (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m +
          fejerMidpointAvg L
            (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₂,
              (ambientMidpointSin (2 * K) X oddVonMangoldt u r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt u r ^ 2)) m := by
      rw [← fejerMidpointAvg_add]
      unfold fejerMidpointAvg
      congr 1; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hpt _
    rw [havg]; ring
  rw [hdev_add]
  calc
    |fejerMidpointDev L (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₁, _) m +
        fejerMidpointDev L (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₂, _) m|
        ≤ |fejerMidpointDev L (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₁, _) m| +
            |fejerMidpointDev L (fun u => (1 / (K : ℝ)) * ∑ r ∈ Q₂, _) m| := abs_add_le _ _
    _ ≤ _ := by
          have hb1 := hbranch Q₁
          have hb2 := hbranch Q₂
          linarith

/-- **Pointwise Goldbach Criterion via $Q_0$-Free Fejér Window Bound + Point-to-Window Deviation**:
at the center midpoint `m₀ = m + (L - 1)` (`3 ≤ m₀`, `2 * m₀ ∈ Icc 1 X`, `4 ≤ Q_*`, `1 ≤ L`),
combining the unconditional $Q_0$-free Fejér window bound
`(15 / 128) * X^3 * (1 + log X) / (Q_*^2 * L^2)` with control of `|fejerMidpointDev|` within the
major-arc margin certifies `GoldbachPartition (2 * (m + (L - 1)))` unconditionally. -/
theorem goldbachPartition_of_fejerMidpointAvg_and_dev {X Q_star L m : ℕ}
    (hX : 1 ≤ X) (hQ : 4 ≤ Q_star) (hL : 1 ≤ L)
    (hm3 : 3 ≤ m + (L - 1)) (hmI : 2 * (m + (L - 1)) ∈ Icc 1 X)
    (hdev_margin :
      let Q₀ : ℕ := Nat.factorial Q_star
      let M : ℕ := 2 * Q₀ * X
      let H : ℕ := 4 * Q_star * Q₀
      let 𝓜 : Finset ℕ := fareyMajorArcs M Q_star H
      (15 / 128 : ℝ) * (X : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) /
          ((Q_star : ℝ) ^ 2 * (L : ℝ) ^ 2) +
        |fejerMidpointDev L (signedMinorArcExcess M X oddVonMangoldt 𝓜) m| +
        2 * oddProperPrimePowSum (2 * (m + (L - 1))) *
          Real.log ((2 * (m + (L - 1)) - 9 : ℕ) : ℝ) <
      arcMainTerm M X oddVonMangoldt 𝓜 (2 * (m + (L - 1)))) :
    GoldbachPartition (2 * (m + (L - 1))) := by
  set Q₀ : ℕ := Nat.factorial Q_star
  set K : ℕ := Q₀ * X
  set M : ℕ := 2 * Q₀ * X
  set H : ℕ := 4 * Q_star * Q₀
  set 𝓜 : Finset ℕ := fareyMajorArcs M Q_star H
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hM_pos : 0 < M := by dsimp [M]; nlinarith
  have h2X_le_M : 2 * X ≤ M := by dsimp [M]; nlinarith
  have hMK : M = 2 * K := by dsimp [M, K]; ring
  have hfej := fejerMidpointAvg_signedMinorArcExcess_factorial_le hX hQ hL m
  change fejerMidpointAvg L (signedMinorArcExcess (2 * K) X oddVonMangoldt
    (fareyMajorArcs (2 * K) Q_star H)) m ≤ _ at hfej
  rw [← hMK] at hfej
  have hdecomp := eq_fejerMidpointAvg_add_dev L (signedMinorArcExcess M X oddVonMangoldt 𝓜) m
  have hdev_le :
      fejerMidpointDev L (signedMinorArcExcess M X oddVonMangoldt 𝓜) m ≤
        |fejerMidpointDev L (signedMinorArcExcess M X oddVonMangoldt 𝓜) m| := le_abs_self _
  refine goldbachPartition_of_signedMinorArcExcess_lt hX h2X_le_M
    (fareyMajorArcs_subset_range (Q_star := Q_star) (H := H) hM_pos) hm3 hmI ?_
  change (15 / 128 : ℝ) * (X : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) /
      ((Q_star : ℝ) ^ 2 * (L : ℝ) ^ 2) +
    |fejerMidpointDev L (signedMinorArcExcess M X oddVonMangoldt 𝓜) m| +
    2 * oddProperPrimePowSum (2 * (m + (L - 1))) *
      Real.log ((2 * (m + (L - 1)) - 9 : ℕ) : ℝ) <
    arcMainTerm M X oddVonMangoldt 𝓜 (2 * (m + (L - 1))) at hdev_margin
  linarith

end TruthMines.GoldbachConjecture

end
