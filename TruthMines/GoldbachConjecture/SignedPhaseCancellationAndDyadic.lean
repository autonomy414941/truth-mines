/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.MajorArcSingularSeriesApprox

/-!
# Signed Minor-Arc Phase Cancellation, Small-Range Discharge, and Dyadic Reduction of Strong Goldbach

Pivots zero-exception analysis away from modulus-only $L^2$/$L^4$ bounds (which face the
Cauchy–Schwarz / Parseval $\log X$ barrier `minorArc_l2_lt_of_l4_lt_sq`) toward **one-sided signed
phase cancellation** retaining `e_M(-2m r)` on dyadic scales $X_k = 256 \cdot 2^{k+1}$:

1. **Ambient Midpoint Cosine/Sine Phase Decomposition & Exact Even-Lattice Zero-Mean Cancellation**
   (`expSum_mul_eChar_neg_midpoint`, `norm_sq_expSum_eq_cos_sq_add_sin_sq`,
   `arcMainTerm_two_mul_eq_cos_sq_sub_sin_sq`,
   `weightedGoldbachConv_two_mul_eq_majorArc_sub_signedExcess`,
   `sum_even_lattice_signedMinorArcExcess_eq_zero`,
   `concreteMajorArcs_zero_and_half_mem`):
   * Factors out the midpoint phase $e_M(r m)$ at any ambient modulus $M > 0$ so that
     $\|S_{M, X, w}(r)\|^2 = C_{M,X,w}(m,r)^2 + S_{M,X,w}(m,r)^2$ while
     $$\operatorname{arcMainTerm} M X w \mathcal{A} (2m) =
       \frac{1}{M} \sum_{r \in \mathcal{A}} \bigl(C_{M,X,w}(m,r)^2 - S_{M,X,w}(m,r)^2\bigr).$$
   * Consequently $+C_{M,X,w}(m,r)^2 \ge 0$ always aids Goldbach positivity, and only the signed
     sine-minus-cosine excess
     $$\operatorname{signedMinorArcExcess}(M, X, w, \mathfrak{M}, m) =
       \frac{1}{M} \sum_{r \in \operatorname{range} M \setminus \mathfrak{M}}
         \bigl(S_{M,X,w}(m,r)^2 - C_{M,X,w}(m,r)^2\bigr)$$
     must be bounded from above.
   * Unlike the positive $L^2$ mean $A_2 \asymp X \log X$, whenever $M = 2 K$ and
     $\{0, K\} \subseteq \mathfrak{M}$ (which holds unconditionally for
     `concreteMajorArcs (2 * K) Q₀ H` whenever `2 ∣ Q₀` and `0 < K`), the signed minor-arc
     excess sums to **identically zero** across all $m \in \operatorname{range} K$.
2. **Unconditional Finite Verification up to $N = 256$ & Dyadic Signed-Phase Reduction of
   `GoldbachStatement`**
   (`goldbachPartition_of_even_le_256`,
   `goldbachPartition_of_concreteMajorArcs_signedPhase`,
   `goldbachStatement_of_dyadic_signedPhase`):
   * Discharges all even integers $2 < n \le 256$ unconditionally in Lean 4.
   * Partitions all $n > 256$ into countable dyadic blocks $(X_k / 2, X_k]$ with
     $X_k = 256 \cdot 2^{k+1}$ and target-dependent major-arc margins, connecting directly to the
     $5/4$ concrete singular-series lower bound from `MajorArcSingularSeriesApprox.lean`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. Ambient Midpoint Cosine/Sine Decomposition & Even-Lattice Zero-Mean Cancellation -/

/-- Ambient midpoint cosine exponential sum
`C_{M, X, w}(m, r) = ∑_{a = 1}^{X - 1} w(a) cos(2π r (a - m) / M)`. -/
def ambientMidpointCos (M X : ℕ) (w : ℕ → ℝ) (m r : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (X - 1),
    w a * Real.cos (2 * Real.pi * (r : ℝ) * ((a : ℝ) - (m : ℝ)) / (M : ℝ))

/-- Ambient midpoint sine exponential sum
`S_{M, X, w}(m, r) = ∑_{a = 1}^{X - 1} w(a) sin(2π r (a - m) / M)`. -/
def ambientMidpointSin (M X : ℕ) (w : ℕ → ℝ) (m r : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (X - 1),
    w a * Real.sin (2 * Real.pi * (r : ℝ) * ((a : ℝ) - (m : ℝ)) / (M : ℝ))

/-- Factoring out the midpoint phase `e_M(-r m)` turns `expSum M X w r` into
`C_{M, X, w}(m, r) + i S_{M, X, w}(m, r)`. -/
theorem expSum_mul_eChar_neg_midpoint (M X : ℕ) (w : ℕ → ℝ) (m r : ℕ) :
    expSum M X w r * eChar M (-((r : ℤ) * (m : ℤ))) =
      (ambientMidpointCos M X w m r : ℂ) +
        (ambientMidpointSin M X w m r : ℂ) * Complex.I := by
  unfold expSum ambientMidpointCos ambientMidpointSin
  rw [sum_mul, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hmul : ((w a : ℂ) * eChar M ((r : ℤ) * (a : ℤ))) * eChar M (-((r : ℤ) * (m : ℤ))) =
      (w a : ℂ) * (eChar M ((r : ℤ) * (a : ℤ)) * eChar M (-((r : ℤ) * (m : ℤ)))) := by ring
  rw [hmul, ← eChar_add]
  have harg : (r : ℤ) * (a : ℤ) + -((r : ℤ) * (m : ℤ)) = (r : ℤ) * ((a : ℤ) - (m : ℤ)) := by ring
  rw [harg]
  unfold eChar
  have hcast : ((2 * Real.pi * (((r : ℤ) * ((a : ℤ) - (m : ℤ)) : ℤ) : ℝ) / (M : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * (r : ℝ) * ((a : ℝ) - (m : ℝ)) / (M : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.exp_ofReal_mul_I]
  push_cast; ring

/-- The squared modulus `‖S_{M, X, w}(r)‖^2` equals the positive sum
`C_{M, X, w}(m, r)^2 + S_{M, X, w}(m, r)^2` for every midpoint `m`. -/
theorem norm_sq_expSum_eq_cos_sq_add_sin_sq (M X : ℕ) (w : ℕ → ℝ) (m r : ℕ) :
    ‖expSum M X w r‖ ^ 2 =
      ambientMidpointCos M X w m r ^ 2 + ambientMidpointSin M X w m r ^ 2 := by
  have h1 : ‖expSum M X w r * eChar M (-((r : ℤ) * (m : ℤ)))‖ = ‖expSum M X w r‖ := by
    rw [norm_mul, norm_eChar, mul_one]
  rw [← h1, expSum_mul_eChar_neg_midpoint, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

/-- **Exact Ambient Real-Spectrum Identity at Even Targets `2 * m`**: for any `M : ℕ`, cutoff `X`,
weight `w`, arc set `𝒜`, and midpoint `m`,
`arcMainTerm M X w 𝒜 (2 * m) = (1 / M) ∑_{r ∈ 𝒜} (C_{M, X, w}(m, r)^2 - S_{M, X, w}(m, r)^2)`. -/
theorem arcMainTerm_two_mul_eq_cos_sq_sub_sin_sq (M X : ℕ) (w : ℕ → ℝ)
    (𝒜 : Finset ℕ) (m : ℕ) :
    arcMainTerm M X w 𝒜 (2 * m) =
      (1 / (M : ℝ)) *
        ∑ r ∈ 𝒜, (ambientMidpointCos M X w m r ^ 2 - ambientMidpointSin M X w m r ^ 2) := by
  by_cases hM0 : M = 0
  · subst hM0
    unfold arcMainTerm arcComplexSum
    simp
  · unfold arcMainTerm arcComplexSum
    have hMC : (1 / (M : ℂ)) = (((1 / (M : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hMC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    have hphase : (expSum M X w r) ^ 2 * eChar M (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) =
        (expSum M X w r * eChar M (-((r : ℤ) * (m : ℤ)))) ^ 2 := by
      rw [mul_pow]
      congr 1
      rw [sq, ← eChar_add]
      congr 1
      push_cast; ring
    rw [hphase, expSum_mul_eChar_neg_midpoint]
    set c := ambientMidpointCos M X w m r
    set s := ambientMidpointSin M X w m r
    have hsq : ((c : ℂ) + (s : ℂ) * Complex.I) ^ 2 =
        ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * c * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      calc
        ((c : ℂ) + (s : ℂ) * Complex.I) ^ 2
            = (c : ℂ) ^ 2 + 2 * (c : ℂ) * (s : ℂ) * Complex.I +
                (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (c : ℂ) ^ 2 - (s : ℂ) ^ 2 + 2 * (c : ℂ) * (s : ℂ) * Complex.I := by
              rw [Complex.I_sq]; ring
    rw [hsq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring

/-- Signed minor-arc sine-minus-cosine phase excess at midpoint `m`:
`𝒟_{𝔪}(M, X, w, m) = (1 / M) ∑_{r ∈ range M \ 𝓜} (S_{M, X, w}(m, r)^2 - C_{M, X, w}(m, r)^2)`.
Note that `+C^2 ≥ 0` enters with a favorable minus sign, so `𝒟_{𝔪} ≤ (1 / M) ∑_{r ∈ 𝔪} S^2` and
cancels when cosine and sine phases equidistribute. -/
def signedMinorArcExcess (M X : ℕ) (w : ℕ → ℝ) (𝓜 : Finset ℕ) (m : ℕ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ r ∈ range M \ 𝓜,
      (ambientMidpointSin M X w m r ^ 2 - ambientMidpointCos M X w m r ^ 2)

theorem signedMinorArcExcess_eq_neg_arcMainTerm (M X : ℕ) (w : ℕ → ℝ) (𝓜 : Finset ℕ) (m : ℕ) :
    signedMinorArcExcess M X w 𝓜 m = -arcMainTerm M X w (range M \ 𝓜) (2 * m) := by
  rw [arcMainTerm_two_mul_eq_cos_sq_sub_sin_sq]
  unfold signedMinorArcExcess
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- One-sided cosine-positivity bound: discarding `+C_{M, X, w}(m, r)^2 ≥ 0` shows that the signed
minor-arc excess never exceeds the sine-only minor-arc energy. -/
theorem signedMinorArcExcess_le_sin_energy (M X : ℕ) (w : ℕ → ℝ) (𝓜 : Finset ℕ) (m : ℕ) :
    signedMinorArcExcess M X w 𝓜 m ≤
      (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝓜, ambientMidpointSin M X w m r ^ 2 := by
  unfold signedMinorArcExcess
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by positivity)
  linarith [sq_nonneg (ambientMidpointCos M X w m r)]

/-- **Exact Major-Arc Minus Signed-Minor-Arc Decomposition**: for `1 ≤ X`, `2 * X ≤ M`,
`𝓜 ⊆ range M`, and `2 * m ∈ Icc 1 X`,
`weightedGoldbachConv w (2 * m) = arcMainTerm M X w 𝓜 (2 * m) - signedMinorArcExcess M X w 𝓜 m`. -/
theorem weightedGoldbachConv_two_mul_eq_majorArc_sub_signedExcess {M X m : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (w : ℕ → ℝ) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M)
    (hm : 2 * m ∈ Icc 1 X) :
    weightedGoldbachConv w (2 * m) =
      arcMainTerm M X w 𝓜 (2 * m) - signedMinorArcExcess M X w 𝓜 m := by
  rw [simultaneous_weightedGoldbachConv_eq_arcMainTerm hX hMX w hm,
    signedMinorArcExcess_eq_neg_arcMainTerm, sub_neg_eq_add]
  unfold arcMainTerm arcComplexSum
  rw [← Complex.add_re, ← mul_add,
    ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h𝓜]

/-- **Exact Even-Lattice Zero-Mean Cancellation of `signedMinorArcExcess`**:
when `M = 2 * K` (`0 < K`) and both principal/parity frequencies `0` and `K` lie in `𝓜`, the signed
minor-arc excess sums to **identically zero** across `m ∈ range K` (in contrast to the positive $L^2$
bound `A_2`, which stays `≍ X log X` at every `m`). -/
theorem sum_even_lattice_signedMinorArcExcess_eq_zero {K : ℕ} (hK : 0 < K) (X : ℕ) (w : ℕ → ℝ)
    {𝓜 : Finset ℕ} (h0 : 0 ∈ 𝓜) (hhalf : K ∈ 𝓜) :
    ∑ m ∈ range K, signedMinorArcExcess (2 * K) X w 𝓜 m = 0 := by
  simp_rw [signedMinorArcExcess_eq_neg_arcMainTerm]
  rw [sum_neg_distrib, neg_eq_zero]
  unfold arcMainTerm arcComplexSum
  rw [← Complex.re_sum, ← mul_sum]
  suffices hzero :
      ∑ m ∈ range K, ∑ r ∈ range (2 * K) \ 𝓜,
        (expSum (2 * K) X w r) ^ 2 * eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) = 0 by
    rw [hzero, mul_zero, Complex.zero_re]
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  rw [← mul_sum]
  rcases mem_sdiff.mp hr with ⟨hr_range, hr_not⟩
  rw [mem_range] at hr_range
  have hr_ne0 : r ≠ 0 := fun h => hr_not (h ▸ h0)
  have hr_neK : r ≠ K := fun h => hr_not (h ▸ hhalf)
  set r_mod : ℕ := r % K
  have hrmod_pos : 0 < r_mod := by
    dsimp [r_mod]
    by_contra h0_mod
    have hdvd : K ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hdvd with ⟨c, rfl⟩
    have hc_lt : c < 2 := Nat.lt_of_mul_lt_mul_left (by omega : K * c < K * 2)
    interval_cases c
    · exact hr_ne0 (mul_zero K)
    · exact hr_neK (mul_one K)
  have hrmod_lt : r_mod < K := Nat.mod_lt r hK
  have hpt : ∀ m : ℕ,
      eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) =
        eChar K ((m : ℤ) * (-(r_mod : ℤ))) := by
    intro m
    have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have h1 : eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) =
        eChar K (-((r : ℤ) * (m : ℤ))) := by
      unfold eChar
      congr 2
      push_cast
      field_simp [hKR]
    rw [h1]
    have hdiv : -((r : ℤ) * (m : ℤ)) =
        (m : ℤ) * (-(r_mod : ℤ)) + (-(m : ℤ) * ((r / K : ℕ) : ℤ)) * (K : ℤ) := by
      have hdr : (r : ℤ) = (K : ℤ) * ((r / K : ℕ) : ℤ) + (r_mod : ℤ) := by
        dsimp [r_mod]
        exact_mod_cast (Nat.div_add_mod r K).symm
      rw [hdr]; ring
    rw [hdiv, eChar_add_int_mul K hK]
  simp_rw [hpt]
  have habs : |-(r_mod : ℤ)| < (K : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast hrmod_lt
  rw [sum_range_eChar hK habs]
  have hne : -(r_mod : ℤ) ≠ 0 := by omega
  simp [hne]

/-- Both `0` and `K` automatically belong to `concreteMajorArcs (2 * K) Q₀ H` whenever `0 < K`,
`Q₀ ≠ 0`, and `2 ∣ Q₀`. -/
theorem concreteMajorArcs_zero_and_half_mem {K Q₀ H : ℕ}
    (hK : 0 < K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) :
    0 ∈ concreteMajorArcs (2 * K) Q₀ H ∧ K ∈ concreteMajorArcs (2 * K) Q₀ H := by
  have h0_mem_H : (0 : ℤ) ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hsq1 : Squarefree (1 : ℕ) := by
    intro y hy
    have hy1 : y = 1 := Nat.eq_one_of_dvd_one (dvd_of_mul_left_dvd hy)
    subst hy1; exact isUnit_one
  have hsq2 : Squarefree (2 : ℕ) := by
    intro y hy
    have hle : y * y ≤ 2 := Nat.le_of_dvd (by decide) hy
    have hpos : 0 < y := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hy) (by decide)
    have hy1 : y = 1 := by nlinarith
    subst hy1; exact isUnit_one
  constructor
  · unfold concreteMajorArcs
    refine mem_image.mpr ⟨(1, 0, 0), ?_, ?_⟩
    · rw [mem_majorArcTriples]
      dsimp only
      refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd Q₀, hQ⟩, hsq1⟩,
        ?_, h0_mem_H⟩
      simp
    · unfold majorArcFreq modNat
      simp
  · unfold concreteMajorArcs
    refine mem_image.mpr ⟨(2, 1, 0), ?_, ?_⟩
    · rw [mem_majorArcTriples]
      dsimp only
      refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hQ_even, hQ⟩, hsq2⟩,
        ?_, h0_mem_H⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by decide), by decide⟩
    · unfold majorArcFreq modNat
      dsimp only
      have hdiv2 : (2 * K) / 2 = K := Nat.mul_div_right K (by decide : 0 < 2)
      rw [hdiv2, one_mul, add_zero,
        Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-! ## 2. Signed Phase-Cancellation Goldbach Criterion & Small-Range Discharge (`n ≤ 256`) -/

/-- **Pointwise Signed Phase-Cancellation Goldbach Criterion**: for any `m ≥ 3` with
`2 * m ∈ Icc 1 X` (`1 ≤ X`, `2 * X ≤ M`, `𝓜 ⊆ range M`), if the signed minor-arc phase excess
is strictly smaller than the target's major-arc margin above the odd proper-prime-power threshold,
then `2 * m` is a sum of two primes. -/
theorem goldbachPartition_of_signedMinorArcExcess_lt {M X m : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range M)
    (hm3 : 3 ≤ m) (hmI : 2 * m ∈ Icc 1 X)
    (hphase : signedMinorArcExcess M X oddVonMangoldt 𝓜 m <
      arcMainTerm M X oddVonMangoldt 𝓜 (2 * m) -
        2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ)) :
    GoldbachPartition (2 * m) := by
  apply goldbachPartition_of_oddGoldbachConv_gt hm3
  have hdecomp := weightedGoldbachConv_two_mul_eq_majorArc_sub_signedExcess
    hX hMX oddVonMangoldt h𝓜 hmI
  linarith

/-- **Concrete $5/4$ Singular-Series + Signed Minor-Arc Phase Criterion**: combines
`arcMainTerm_concreteMajorArcs_two_mul_ge` (`5 / 4 ≤ 𝔖_{Q₀}(2m)`) directly with
`goldbachPartition_of_signedMinorArcExcess_lt` at each individual midpoint `m ≥ 3` (allowing a
target-dependent margin without forcing one uniform `μ` across small and large `N`). -/
theorem goldbachPartition_of_concreteMajorArcs_signedPhase {M X Q₀ H m : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀)
    (hdvdM : Q₀ ∣ M) (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ M)
    (hm3 : 3 ≤ m) (hmI : 2 * m ∈ Icc 1 X)
    (harch_nn : (M : ℝ) / (2 * (H : ℝ)) ≤ ((2 * m - 1 : ℕ) : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ t ∈ majorArcTriples Q₀ H, ‖oddMajorArcPointError M X t.1 t.2.1 t.2.2‖ ≤ ε)
    (hphase : signedMinorArcExcess M X oddVonMangoldt (concreteMajorArcs M Q₀ H) m +
        ((majorArcTriples Q₀ H).card : ℝ) / (M : ℝ) * (ε * (ε + 2 * (X : ℝ))) +
        2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) <
      (5 / 4 : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - (M : ℝ) / (2 * (H : ℝ)))) :
    GoldbachPartition (2 * m) := by
  have hM_pos : 0 < M := by omega
  have hmaj := arcMainTerm_concreteMajorArcs_two_mul_ge
    hX hMX hQ hQ_even hdvdM hH hsep hmI harch_nn hε herr
  refine goldbachPartition_of_signedMinorArcExcess_lt hX hMX
    (concreteMajorArcs_subset_range (Q₀ := Q₀) (H := H) hM_pos) hm3 hmI ?_
  linarith

private def goldbachWitnessList : List ℕ :=
  [0, 0, 2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5]

private def isPrimeLe256 (n : ℕ) : Bool :=
  (2 ≤ n) && (n ≤ 256) &&
    ((n ≤ 2 || n % 2 != 0) &&
     (n ≤ 3 || n % 3 != 0) &&
     (n ≤ 5 || n % 5 != 0) &&
     (n ≤ 7 || n % 7 != 0) &&
     (n ≤ 11 || n % 11 != 0) &&
     (n ≤ 13 || n % 13 != 0))

private lemma prime_of_isPrimeLe256 {n : ℕ} (h : isPrimeLe256 n = true) : Nat.Prime n := by
  unfold isPrimeLe256 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hn2, hn256⟩, ⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩⟩
  by_contra hnp
  have hp_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hp_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hp_ge2 : 2 ≤ n.minFac := hp_prime.two_le
  have hp_lt17 : n.minFac < 17 := by nlinarith
  have hp_lt_n : n.minFac < n := by
    have hle : n.minFac ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hnp
      exact (hnp hp_prime).elim
    · exact hlt
  have hmod0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
  set q := n.minFac
  have hq2 : 2 ≤ q := hp_ge2
  have hq17 : q < 17 := hp_lt17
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

private def checkGoldbachList : ℕ → List ℕ → Bool
  | _, [] => true
  | m, p :: ps =>
      ((m < 2) || ((p ≤ 2 * m) && isPrimeLe256 p && isPrimeLe256 (2 * m - p))) &&
        checkGoldbachList (m + 1) ps

private lemma checkGoldbachList_mem :
    ∀ (l : List ℕ) (base idx : ℕ),
      idx < l.length →
      checkGoldbachList base l = true →
      (base + idx < 2) ∨
        (let p := l.getD idx 0
         p ≤ 2 * (base + idx) ∧ isPrimeLe256 p = true ∧
           isPrimeLe256 (2 * (base + idx) - p) = true)
  | [], _, _, hlt, _ => by simp at hlt
  | p :: ps, base, 0, _, hchk => by
      unfold checkGoldbachList at hchk
      simp only [Nat.add_zero, List.getD_cons_zero] at hchk ⊢
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, _⟩
      rcases Bool.or_eq_true_iff.mp hhead with hlt2 | hrest
      · exact Or.inl (of_decide_eq_true hlt2)
      · rcases Bool.and_eq_true_iff.mp hrest with ⟨h12, h3⟩
        rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
        exact Or.inr ⟨of_decide_eq_true h1, h2, h3⟩
  | p :: ps, base, idx + 1, hlt, hchk => by
      unfold checkGoldbachList at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨_, htail⟩
      have hlt' : idx < ps.length := by simp at hlt; omega
      have ih := checkGoldbachList_mem ps (base + 1) idx hlt' htail
      have hadd : base + 1 + idx = base + (idx + 1) := by omega
      rw [hadd] at ih
      simpa [List.getD_cons_succ] using ih

private theorem goldbachWitnessList_ok : checkGoldbachList 0 goldbachWitnessList = true := by
  decide

/-- **Unconditional Small-Range Binary Goldbach Verification (`2 < n ≤ 256`)**:
every even integer `2 < n ≤ 256` is a sum of two primes. -/
theorem goldbachPartition_of_even_le_256 {n : ℕ} (hn : n ≤ 256) (hgt2 : 2 < n) (heven : Even n) :
    GoldbachPartition n := by
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by ring
  rw [h2m] at hn hgt2 ⊢
  have hm2 : 2 ≤ m := by omega
  have hlen : goldbachWitnessList.length = 129 := rfl
  have hm_lt : m < goldbachWitnessList.length := by rw [hlen]; omega
  rcases checkGoldbachList_mem goldbachWitnessList 0 m hm_lt goldbachWitnessList_ok with hlt2 | hok
  · omega
  · simp only [Nat.zero_add] at hok
    rcases hok with ⟨hple, hp, hqp⟩
    exact ⟨goldbachWitnessList.getD m 0, 2 * m - goldbachWitnessList.getD m 0,
      prime_of_isPrimeLe256 hp, prime_of_isPrimeLe256 hqp, by omega⟩

/-! ## 3. Countable Dyadic Signed-Phase Reduction of `GoldbachStatement` -/

/-- Dyadic scale `X_k = 256 * 2^(k + 1)` covering `(256, ∞)` via disjoint intervals
`(X_k / 2, X_k] = (256 * 2^k, 256 * 2^(k + 1)]`. -/
def goldbachDyadicScale (k : ℕ) : ℕ :=
  256 * 2 ^ (k + 1)

/-- Every integer `n > 256` belongs to `Ioc (goldbachDyadicScale k / 2) (goldbachDyadicScale k)` for
`k = Nat.log 2 ((n - 1) / 256)`. -/
theorem mem_goldbachDyadicScale_Ioc {n : ℕ} (hn : 256 < n) :
    ∃ k : ℕ, n ∈ Ioc (goldbachDyadicScale k / 2) (goldbachDyadicScale k) := by
  set q : ℕ := (n - 1) / 256
  have hq_ne : q ≠ 0 := by dsimp [q]; omega
  set k : ℕ := Nat.log 2 q
  refine ⟨k, mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · unfold goldbachDyadicScale
    have hpow_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hq_ne
    have hhalf : (256 * 2 ^ (k + 1)) / 2 = 256 * 2 ^ k := by
      rw [pow_succ]
      omega
    rw [hhalf]
    have hmul : 256 * q ≤ n - 1 := Nat.mul_div_le (n - 1) 256
    have h1 : 256 * 2 ^ k ≤ 256 * q := Nat.mul_le_mul_left 256 hpow_le
    omega
  · unfold goldbachDyadicScale
    have hlt_pow : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    have hq1 : q + 1 ≤ 2 ^ (k + 1) := by omega
    have hdiv_lt : n - 1 < 256 * (q + 1) := by
      dsimp [q]
      omega
    have h2 : 256 * (q + 1) ≤ 256 * 2 ^ (k + 1) := Nat.mul_le_mul_left 256 hq1
    omega

/-- **Countable Dyadic Signed-Phase Reduction of Strong Binary Goldbach (`GoldbachStatement`)**:
discharging `2 < n ≤ 256` unconditionally via `goldbachPartition_of_even_le_256`, the full 1742
binary strong Goldbach conjecture follows if for each dyadic scale `X_k = 256 * 2^(k + 1)` (`k : ℕ`)
there exist `M ≥ 2 * X_k` and `𝓜 ⊆ range M` such that every midpoint `m` with
`2 * m ∈ (X_k / 2, X_k]` satisfies the signed minor-arc phase inequality
`signedMinorArcExcess M X_k oddVonMangoldt 𝓜 m <
  arcMainTerm M X_k oddVonMangoldt 𝓜 (2 * m) -
    2 * oddProperPrimePowSum (2 * m) * log(2 * m - 9)`. -/
theorem goldbachStatement_of_dyadic_signedPhase
    (hdyadic : ∀ k : ℕ, ∃ (M : ℕ) (𝓜 : Finset ℕ),
      2 * goldbachDyadicScale k ≤ M ∧ 𝓜 ⊆ range M ∧
      ∀ m : ℕ, 2 * m ∈ Ioc (goldbachDyadicScale k / 2) (goldbachDyadicScale k) →
        signedMinorArcExcess M (goldbachDyadicScale k) oddVonMangoldt 𝓜 m <
          arcMainTerm M (goldbachDyadicScale k) oddVonMangoldt 𝓜 (2 * m) -
            2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ)) :
    GoldbachStatement := by
  intro n hgt2 heven
  by_cases hle256 : n ≤ 256
  · exact goldbachPartition_of_even_le_256 hle256 hgt2 heven
  · have hgt256 : 256 < n := by omega
    rcases mem_goldbachDyadicScale_Ioc hgt256 with ⟨k, hmemIoc⟩
    rcases hdyadic k with ⟨M, 𝓜, hMX, h𝓜, hphase⟩
    rcases heven with ⟨m, rfl⟩
    have h2m : m + m = 2 * m := by ring
    rw [h2m] at hmemIoc hgt256 ⊢
    have hm3 : 3 ≤ m := by omega
    have hXk_pos : 1 ≤ goldbachDyadicScale k := by
      unfold goldbachDyadicScale
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hmIcc : 2 * m ∈ Icc 1 (goldbachDyadicScale k) :=
      mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hmemIoc).2⟩
    exact goldbachPartition_of_signedMinorArcExcess_lt hXk_pos hMX h𝓜 hm3 hmIcc (hphase m hmemIoc)

end TruthMines.GoldbachConjecture
