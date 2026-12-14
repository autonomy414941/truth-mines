module

public import TruthMines.GoldbachConjecture.UnconditionalSmallModuliMajorArc
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Half-Spectrum Sine-Minus-Cosine Variance, 4th-Order Correlation & Selberg Sieve-Majorant Coupling

This ninth module of the `GoldbachConjecture` flagship campaign proves unconditional variance,
fourth-order physical-space correlation, and Selberg $\Lambda^2$ sieve-majorant bounds on the
half-folded minor-arc sine-minus-cosine phase excess
$$\mathcal{D}_{\mathfrak{m}}(2K, X, \Lambda_{\mathrm{odd}}, m)
  = \frac{1}{K} \sum_{r \in \operatorname{range} K \setminus \mathfrak{M}}
      \bigl(S_{2K}(m, r)^2 - C_{2K}(m, r)^2\bigr).$$

## Main unconditional results
1. **Half-Spectrum Fourier Representation & Exact Mean-Square Variance Identity**:
   - `signedMinorArcExcess_oddVonMangoldt_eq_half_fourier_re`:
     expresses $\mathcal{D}_{\mathfrak{m}}(2K, X, \Lambda_{\mathrm{odd}}, m)$ directly as the real
     part of the modulus-$K$ Fourier transform of $-S_{2K, X, \Lambda_{\mathrm{odd}}}(r)^2$ over
     $\operatorname{range} K \setminus \mathfrak{M}$.
   - `sum_range_sq_signedMinorArcExcess_le_halfSpectrum_l4`:
     unconditional Bessel / Parseval variance bound across midpoints $m \in \operatorname{range} K$:
     $$\sum_{m \in \operatorname{range} K}
         \bigl(\mathcal{D}_{\mathfrak{m}}(2K, X, \Lambda_{\mathrm{odd}}, m)\bigr)^2
       \le \frac{1}{K} \sum_{r \in \operatorname{range} K \setminus \mathfrak{M}}
             \|S_{2K, X, \Lambda_{\mathrm{odd}}}(r)\|^4.$$
   - `expSum_oddVonMangoldt_sub_from_half` & `sum_range_sq_signedMinorArcExcess_eq_halfSpectrum_l4`:
     because $S_{2K, X, \Lambda_{\mathrm{odd}}}(K - r) = -\overline{S_{2K, X, \Lambda_{\mathrm{odd}}}(r)}$
     for $1 \le r \le K - 1$, whenever $\mathfrak{M}$ is symmetric under $r \mapsto K - r$ on
     $[1, K - 1]$ (which holds unconditionally for `concreteMajorArcs (2 * K) Q₀ H` whenever
     $2 \mid Q_0 \mid K$, `concreteMajorArcs_sub_from_half_iff`), the modulus-$K$ Fourier sum is
     purely real and the half-spectrum variance inequality holds with **exact equality (`=`)**!
2. **Exact Physical-Space 4th-Order Correlation / Additive-Energy Identity**:
   - `halfSpectrum_l4_eq_sum_even_truncatedConv_sq`:
     for $1 \le X \le K$,
     $$\frac{1}{K} \sum_{r \in \operatorname{range} K}
         \|S_{2K, X, \Lambda_{\mathrm{odd}}}(r)\|^4
       = \sum_{m \in \operatorname{Icc} 1 (X - 1)}
           \bigl(\operatorname{truncatedGoldbachConv}_X(\Lambda_{\mathrm{odd}}, 2m)\bigr)^2.$$
   - `sum_range_sq_signedMinorArcExcess_le_sum_weightedGoldbachConv_sq_sub_majorArc_l4`:
     explicit physical-space convolution-square minus major-arc fourth-moment dispersion bound.
3. **Selberg $\Lambda^2$ Sieve-Majorant Coupling & Unconditional Scale-Invariant $O(X^3)$ Bounds**:
   - `weightedGoldbachConv_oddVonMangoldt_two_mul_le_offsetPrimeCount` &
     `weightedGoldbachConv_oddVonMangoldt_two_mul_le_selberg_linear`:
     couples each even convolution $\operatorname{weightedGoldbachConv}(\Lambda_{\mathrm{odd}}, 2m)$
     to Selberg's $\Lambda^2$ upper-bound sieve `goldbachOffsetPrimeCount_le_selberg` at uniform
     sieve cutoff $z = \lfloor X^{1/8} \rfloor$, cancelling $(\log(2m))^2$ unconditionally.
   - `sum_two_mul_div_totient_pow_four_le`:
     unconditional linear fourth-moment singular-series bound
     $\sum_{m = 1}^N (2m / \varphi(2m))^4 \le \frac{452}{3} N$.
   - `halfSpectrum_minorArc_l4_le_cubic`, `sum_range_sq_signedMinorArcExcess_le_cubic`, &
     `card_dyadicGoldbachFailures_unconditional_linear_bound`:
     eliminates the $\log X$ factor of Parseval to achieve unconditional scale-invariant $O(X^3)$
     bounds on the half-spectrum minor-arc fourth moment and sine-minus-cosine variance, and an
     unconditional $O(X)$ bound on `(dyadicGoldbachFailures X).card` for all $X \ge 2048$.
-/

@[expose] public section

namespace TruthMines.GoldbachConjecture

open Finset

/-! ## 1. Half-Spectrum Fourier Representation, Conjugation Symmetry & Exact Variance -/

/-- Halving invariance of additive characters: `e_{2K}(2 z) = e_K(z)` for every `K > 0` and
`z : ℤ`. -/
theorem eChar_two_mul {K : ℕ} (hK : 0 < K) (z : ℤ) :
    eChar (2 * K) (2 * z) = eChar K z := by
  unfold eChar
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  congr 1
  have hr : 2 * Real.pi * ((2 * z : ℤ) : ℝ) / ((2 * K : ℕ) : ℝ) =
      2 * Real.pi * (z : ℝ) / (K : ℝ) := by
    push_cast
    field_simp [hKR]
  rw [hr]

/-- Pointwise Fourier identity linking `S_{2K}(m, r)^2 - C_{2K}(m, r)^2` to the real part of the
modulus-`K` character term `-(S_{2K, X, w}(r)^2) * e_K(-r m)`. -/
theorem sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar {K : ℕ} (hK : 0 < K)
    (X : ℕ) (w : ℕ → ℝ) (m r : ℕ) :
    ambientMidpointSin (2 * K) X w m r ^ 2 - ambientMidpointCos (2 * K) X w m r ^ 2 =
      ((-(expSum (2 * K) X w r) ^ 2) * eChar K (-((r : ℤ) * (m : ℤ)))).re := by
  have hchar : (-(expSum (2 * K) X w r) ^ 2) * eChar K (-((r : ℤ) * (m : ℤ))) =
      -((expSum (2 * K) X w r * eChar (2 * K) (-((r : ℤ) * (m : ℤ)))) ^ 2) := by
    rw [mul_pow, sq (eChar (2 * K) _), ← eChar_add]
    have h2 : -((r : ℤ) * (m : ℤ)) + -((r : ℤ) * (m : ℤ)) = 2 * (-((r : ℤ) * (m : ℤ))) := by ring
    rw [h2, eChar_two_mul hK]
    ring
  rw [hchar, expSum_mul_eChar_neg_midpoint]
  set c := ambientMidpointCos (2 * K) X w m r
  set s := ambientMidpointSin (2 * K) X w m r
  have hsq : -(((c : ℂ) + (s : ℂ) * Complex.I) ^ 2) =
      ((s ^ 2 - c ^ 2 : ℝ) : ℂ) - ((2 * c * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    calc
      -(((c : ℂ) + (s : ℂ) * Complex.I) ^ 2)
          = -((c : ℂ) ^ 2 + 2 * (c : ℂ) * (s : ℂ) * Complex.I +
              (s : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = (s : ℂ) ^ 2 - (c : ℂ) ^ 2 - 2 * (c : ℂ) * (s : ℂ) * Complex.I := by
            rw [Complex.I_sq]; ring
  rw [hsq, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
  ring

/-- **Half-Spectrum Modulus-`K` Fourier Representation of `signedMinorArcExcess`**:
for any `K > 0` and any half-period-invariant `𝓜` (`∀ r < K, r ∈ 𝓜 ↔ r + K ∈ 𝓜`),
`signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m` is the real part of the modulus-`K` Fourier
series `(1 / K) ∑_{r ∈ range K \ 𝓜} (-(S_{2K}(r)^2)) e_K(-r m)`. -/
theorem signedMinorArcExcess_oddVonMangoldt_eq_half_fourier_re {K : ℕ} (hK : 0 < K)
    (X m : ℕ) {𝓜 : Finset ℕ} (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜)) :
    signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m =
      ((1 / (K : ℂ)) *
        ∑ r ∈ range K \ 𝓜,
          (-(expSum (2 * K) X oddVonMangoldt r) ^ 2) *
            eChar K (-((r : ℤ) * (m : ℤ)))).re := by
  rw [signedMinorArcExcess_oddVonMangoldt_eq_half_spectrum hK X m hper]
  have hKC : (1 / (K : ℂ)) = (((1 / (K : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
  rw [hKC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  refine sum_congr rfl fun r _ => sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X oddVonMangoldt m r

/-- **Unconditional Half-Spectrum Mean-Square Variance Upper Bound**:
for any `K > 0` and any half-period-invariant `𝓜` (`∀ r < K, r ∈ 𝓜 ↔ r + K ∈ 𝓜`), the midpoint
mean-square variance of `signedMinorArcExcess` across `m ∈ range K` satisfies
`∑_{m ∈ range K} (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m)^2 ≤
  (1 / K) ∑_{r ∈ range K \ 𝓜} ‖expSum (2 * K) X oddVonMangoldt r‖^4`. -/
theorem sum_range_sq_signedMinorArcExcess_le_halfSpectrum_l4 {K : ℕ} (hK : 0 < K)
    (X : ℕ) {𝓜 : Finset ℕ} (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜)) :
    ∑ m ∈ range K, (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2 ≤
      (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  let c : ℕ → ℂ := fun r => -(expSum (2 * K) X oddVonMangoldt r) ^ 2
  have hpt : ∀ m ∈ range K,
      (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2 ≤
        ‖(1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ)))‖ ^ 2 := by
    intro m _
    rw [signedMinorArcExcess_oddVonMangoldt_eq_half_fourier_re hK X m hper]
    set z : ℂ := (1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ)))
    have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    calc
      z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
      _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc
    ∑ m ∈ range K, (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2
        ≤ ∑ m ∈ range K,
            ‖(1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ)))‖ ^ 2 :=
          sum_le_sum hpt
    _ = (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖c r‖ ^ 2 :=
          parseval_sub_spectrum_l2 hK sdiff_subset c
    _ = (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
          congr 1
          refine sum_congr rfl fun r _ => ?_
          dsimp [c]
          rw [norm_neg, norm_pow]
          ring

/-- **Half-Period Reflection / Conjugation Symmetry of `oddVonMangoldt` Exponential Sums**:
for every `K > 0` and `r ≤ K`,
`expSum (2 * K) X oddVonMangoldt (K - r) = -conj(expSum (2 * K) X oddVonMangoldt r)`. -/
theorem expSum_oddVonMangoldt_sub_from_half {K : ℕ} (hK : 0 < K) (X : ℕ) {r : ℕ}
    (hr : r ≤ K) :
    expSum (2 * K) X oddVonMangoldt (K - r) =
      -(starRingEnd ℂ) (expSum (2 * K) X oddVonMangoldt r) := by
  unfold expSum
  rw [map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eChar]
  by_cases hca : Nat.Coprime a 2
  · have hodd : a % 2 = 1 := by
      have hg := hca.gcd_eq_one
      have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hm with h0 | h1
      · have hd2 : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
        rw [hg] at hd2; norm_num at hd2
      · exact h1
    set j : ℕ := a / 2
    have haj : a = 2 * j + 1 := by dsimp [j]; omega
    have hsplit : (((K - r : ℕ) : ℤ) * (a : ℤ)) =
        (-((r : ℤ) * (a : ℤ)) + (K : ℤ)) + (j : ℤ) * ((2 * K : ℕ) : ℤ) := by
      have hKr : ((K - r : ℕ) : ℤ) = (K : ℤ) - (r : ℤ) := Nat.cast_sub hr
      rw [hKr, haj]
      push_cast
      ring
    rw [hsplit, eChar_add_int_mul (2 * K) (by omega), eChar_add]
    have heK : eChar (2 * K) (K : ℤ) = -1 := by
      unfold eChar
      have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hpi : ((2 * Real.pi * ((K : ℤ) : ℝ) / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) := by
        have hr2 : 2 * Real.pi * ((K : ℤ) : ℝ) / ((2 * K : ℕ) : ℝ) = Real.pi := by
          push_cast; field_simp [hKR]
        rw [hr2]
      rw [hpi, Complex.exp_pi_mul_I]
    rw [heK]
    ring
  · have h0 : oddVonMangoldt a = 0 := by
      unfold oddVonMangoldt coprimeVonMangoldt
      simp [hca]
    simp [h0]

/-- **Exact Half-Spectrum Mean-Square Variance Equality**:
whenever `0 < K`, `𝓜` is half-period-invariant (`∀ r < K, r ∈ 𝓜 ↔ r + K ∈ 𝓜`), and `𝓜` is
symmetric under `r ↦ K - r` on `Icc 1 (K - 1)` (`∀ r ∈ Icc 1 (K - 1), r ∈ 𝓜 ↔ K - r ∈ 𝓜`), the
modulus-`K` Fourier sum of `-(S_{2K}(r)^2)` over `range K \ 𝓜` is purely real at every midpoint `m`,
so the midpoint variance across `m ∈ range K` equals the half-spectrum minor-arc fourth moment
with **zero factor loss**:
`∑_{m ∈ range K} (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m)^2 =
  (1 / K) ∑_{r ∈ range K \ 𝓜} ‖expSum (2 * K) X oddVonMangoldt r‖^4`. -/
theorem sum_range_sq_signedMinorArcExcess_eq_halfSpectrum_l4 {K : ℕ} (hK : 0 < K)
    (X : ℕ) {𝓜 : Finset ℕ}
    (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜))
    (hsym : ∀ r ∈ Icc 1 (K - 1), (r ∈ 𝓜 ↔ K - r ∈ 𝓜)) :
    ∑ m ∈ range K, (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2 =
      (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  let c : ℕ → ℂ := fun r => -(expSum (2 * K) X oddVonMangoldt r) ^ 2
  -- Show the modulus-`K` Fourier sum is fixed under complex conjugation for every `m`.
  have hreal : ∀ m : ℕ,
      (starRingEnd ℂ)
        ((1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ)))) =
        (1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ))) := by
    intro m
    have hconj_K : (starRingEnd ℂ) (1 / (K : ℂ)) = 1 / (K : ℂ) := by
      have hK_real : (K : ℂ) = ((K : ℝ) : ℂ) := by norm_cast
      rw [hK_real, map_div₀, map_one, Complex.conj_ofReal]
    rw [map_mul, hconj_K, map_sum]
    congr 1
    let g : ℕ → ℂ := fun r => c r * eChar K (-((r : ℤ) * (m : ℤ)))
    change ∑ r ∈ range K \ 𝓜, (starRingEnd ℂ) (g r) = ∑ r ∈ range K \ 𝓜, g r
    -- Biject `range K \ 𝓜` to itself via `r ↦ if r = 0 then 0 else K - r`.
    refine sum_bij (fun r _ => if r = 0 then 0 else K - r) ?_ ?_ ?_ ?_
    · intro r hr
      rcases mem_sdiff.mp hr with ⟨hr_range, hr_not⟩
      have hrK : r < K := mem_range.mp hr_range
      by_cases hr0 : r = 0
      · subst hr0; simpa using hr
      · simp only [hr0, ↓reduceIte, mem_sdiff, mem_range]
        refine ⟨by omega, ?_⟩
        intro hmem
        exact hr_not ((hsym r (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr hmem)
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < K := mem_range.mp (mem_sdiff.mp hr₁).1
      have h2 : r₂ < K := mem_range.mp (mem_sdiff.mp hr₂).1
      split_ifs at heq with hz1 hz2 hz2
      · omega
      · omega
      · omega
      · omega
    · intro r hr
      rcases mem_sdiff.mp hr with ⟨hr_range, hr_not⟩
      have hrK : r < K := mem_range.mp hr_range
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨0, hr, by simp⟩
      · refine ⟨K - r, ?_, ?_⟩
        · rw [mem_sdiff, mem_range]
          refine ⟨by omega, ?_⟩
          intro hmem
          have hI : K - r ∈ Icc 1 (K - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
          have hback : K - (K - r) = r := by omega
          have := (hsym (K - r) hI).mp hmem
          rw [hback] at this
          exact hr_not this
        · have hne : K - r ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          omega
    · intro r hr
      have hrK : r < K := mem_range.mp (mem_sdiff.mp hr).1
      by_cases hr0 : r = 0
      · subst hr0
        simp only [↓reduceIte]
        dsimp [g, c]
        simp only [zero_mul, neg_zero, eChar_zero, mul_one,
          map_neg, map_pow]
        have hexp0 : (starRingEnd ℂ) (expSum (2 * K) X oddVonMangoldt 0) =
            expSum (2 * K) X oddVonMangoldt 0 := by
          unfold expSum
          rw [map_sum]
          refine sum_congr rfl fun a _ => ?_
          simp [eChar_zero]
        rw [hexp0]
      · simp only [hr0, ↓reduceIte]
        dsimp [g, c]
        rw [map_mul, map_neg, map_pow, conj_eChar, neg_neg,
          expSum_oddVonMangoldt_sub_from_half hK X (by omega : r ≤ K)]
        have hsq : (-(starRingEnd ℂ) (expSum (2 * K) X oddVonMangoldt r)) ^ 2 =
            ((starRingEnd ℂ) (expSum (2 * K) X oddVonMangoldt r)) ^ 2 := neg_sq _
        rw [hsq]
        congr 1
        have hchar : -((((K - r : ℕ) : ℤ) * (m : ℤ))) =
            (r : ℤ) * (m : ℤ) + (- (m : ℤ)) * (K : ℤ) := by
          rw [Nat.cast_sub (by omega : r ≤ K)]
          ring
        rw [hchar, eChar_add_int_mul K hK]
  have hpt : ∀ m ∈ range K,
      (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2 =
        ‖(1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ)))‖ ^ 2 := by
    intro m _
    rw [signedMinorArcExcess_oddVonMangoldt_eq_half_fourier_re hK X m hper]
    set z : ℂ := (1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ)))
    have hconj : (starRingEnd ℂ) z = z := hreal m
    have him0 : z.im = 0 := Complex.conj_eq_iff_im.mp hconj
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him0]
    ring
  calc
    ∑ m ∈ range K, (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2
        = ∑ m ∈ range K,
            ‖(1 / (K : ℂ)) * ∑ r ∈ range K \ 𝓜, c r * eChar K (-((r : ℤ) * (m : ℤ)))‖ ^ 2 :=
          sum_congr rfl hpt
    _ = (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖c r‖ ^ 2 :=
          parseval_sub_spectrum_l2 hK sdiff_subset c
    _ = (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
          congr 1
          refine sum_congr rfl fun r _ => ?_
          dsimp [c]
          rw [norm_neg, norm_pow]
          ring

/-- Negation symmetry `(M - r) % M ∈ concreteMajorArcs M Q₀ H` whenever `0 < M`, `Q₀ ≠ 0`, and
`Q₀ ∣ M`. -/
theorem concreteMajorArcs_neg_mod_mem {M Q₀ H : ℕ}
    (hM : 0 < M) (hQ : Q₀ ≠ 0) (hdvdM : Q₀ ∣ M) :
    ∀ r ∈ concreteMajorArcs M Q₀ H, (M - r) % M ∈ concreteMajorArcs M Q₀ H := by
  intro r hr
  unfold concreteMajorArcs at hr ⊢
  rcases mem_image.mp hr with ⟨⟨q, a, h⟩, ht, rfl⟩
  rcases mem_majorArcTriples.mp ht with ⟨hq_div, ha_mem, hh_mem⟩
  dsimp only at hq_div ha_mem hh_mem
  have hq_Q : q ∣ Q₀ := (Nat.mem_divisors.mp (mem_filter.mp hq_div).1).1
  have hq_M : q ∣ M := dvd_trans hq_Q hdvdM
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_Q (Nat.pos_of_ne_zero hQ)
  rcases mem_filter.mp ha_mem with ⟨ha_range, ha_cop⟩
  have ha_lt : a < q := mem_range.mp ha_range
  rcases mem_Icc.mp hh_mem with ⟨hh_lo, hh_hi⟩
  have hnh_mem : -h ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  -- Choose `a' = if q = 1 then 0 else q - a`.
  let a' : ℕ := if q = 1 then 0 else q - a
  refine mem_image.mpr ⟨(q, a', -h), ?_, ?_⟩
  · refine mem_majorArcTriples.mpr ⟨hq_div, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, hnh_mem⟩
    · dsimp [a']
      split_ifs with hq1
      · omega
      · have ha_pos : 0 < a := by
          by_contra ha0
          have ha_eq0 : a = 0 := by omega
          subst ha_eq0
          have : q = 1 := by simpa using ha_cop
          exact hq1 this
        omega
    · dsimp [a']
      split_ifs with hq1
      · subst hq1; simp
      · have ha_le : a ≤ q := ha_lt.le
        exact (Nat.coprime_self_sub_right ha_le).mpr ha_cop
  · unfold majorArcFreq
    dsimp only
    set z : ℤ := ((a * (M / q) : ℕ) : ℤ) + h
    set z' : ℤ := ((a' * (M / q) : ℕ) : ℤ) + -h
    have hsum_mod : (z' + z) % (M : ℤ) = 0 := by
      by_cases hq1 : q = 1
      · have ha0 : a = 0 := by omega
        have ha'0 : a' = 0 := by simp [a', hq1]
        have hzz : z' + z = 0 := by
          simp [z, z', ha0, ha'0]
        rw [hzz, Int.zero_emod]
      · have ha'q : a' = q - a := by simp [a', hq1]
        have hMq : q * (M / q) = M := Nat.mul_div_cancel' hq_M
        have hadd_M : (q - a) * (M / q) + a * (M / q) = M := by
          calc
            (q - a) * (M / q) + a * (M / q) = (q - a + a) * (M / q) := (Nat.add_mul _ _ _).symm
            _ = q * (M / q) := by rw [Nat.sub_add_cancel ha_lt.le]
            _ = M := hMq
        have hc : (((q - a) * (M / q) : ℕ) : ℤ) + ((a * (M / q) : ℕ) : ℤ) = (M : ℤ) := by
          exact_mod_cast hadd_M
        have hzz : z' + z = (M : ℤ) := by
          change (((a' * (M / q) : ℕ) : ℤ) + -h) + (((a * (M / q) : ℕ) : ℤ) + h) = (M : ℤ)
          rw [ha'q]
          linarith
        rw [hzz, Int.emod_self]
    -- Deduce `modNat M z' = (M - modNat M z) % M`.
    set r₀ : ℕ := modNat M z
    have hr₀_lt : r₀ < M := mem_range.mp (modNat_mem_range hM z)
    have hr₀_cast : (r₀ : ℤ) = z % (M : ℤ) := cast_modNat hM z
    have hr'_lt : modNat M z' < M := mem_range.mp (modNat_mem_range hM z')
    have hr'_cast : ((modNat M z' : ℕ) : ℤ) = z' % (M : ℤ) := cast_modNat hM z'
    have hmod_sum : ((modNat M z' : ℕ) + r₀) % M = 0 := by
      have hZ : (((modNat M z' : ℕ) + r₀ : ℕ) : ℤ) % (M : ℤ) = 0 := by
        push_cast
        rw [hr'_cast, hr₀_cast, ← Int.add_emod, hsum_mod]
      exact_mod_cast hZ
    by_cases hr₀0 : r₀ = 0
    · rw [hr₀0] at hmod_sum ⊢
      simp only [Nat.add_zero, Nat.sub_zero, Nat.mod_self] at hmod_sum ⊢
      rwa [Nat.mod_eq_of_lt hr'_lt] at hmod_sum
    · have htarget : (M - r₀) % M = M - r₀ := Nat.mod_eq_of_lt (by omega)
      rw [htarget]
      by_cases hltM : modNat M z' + r₀ < M
      · have hm0 : (modNat M z' + r₀) % M = modNat M z' + r₀ := Nat.mod_eq_of_lt hltM
        omega
      · have hsub_eq : modNat M z' + r₀ = (modNat M z' + r₀ - M) + M := by omega
        rw [hsub_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod_sum
        omega

/-- **Reflection Invariance `r ∈ 𝓜 ↔ K - r ∈ 𝓜` of `concreteMajorArcs (2 * K) Q₀ H`**:
whenever `0 < K`, `Q₀ ≠ 0`, `2 ∣ Q₀`, and `Q₀ ∣ K`, for every `r ∈ Icc 1 (K - 1)`,
`r ∈ concreteMajorArcs (2 * K) Q₀ H ↔ K - r ∈ concreteMajorArcs (2 * K) Q₀ H`. -/
theorem concreteMajorArcs_sub_from_half_iff {K Q₀ H : ℕ}
    (hK : 0 < K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K) :
    ∀ r ∈ Icc 1 (K - 1),
      (r ∈ concreteMajorArcs (2 * K) Q₀ H ↔ K - r ∈ concreteMajorArcs (2 * K) Q₀ H) := by
  have hdvd2K : Q₀ ∣ 2 * K := dvd_mul_of_dvd_right hQK 2
  have h2K_pos : 0 < 2 * K := by omega
  have hper := concreteMajorArcs_half_periodic (H := H) hK hQ hQ_even hQK
  have haux : ∀ x ∈ Icc 1 (K - 1),
      x ∈ concreteMajorArcs (2 * K) Q₀ H → K - x ∈ concreteMajorArcs (2 * K) Q₀ H := by
    intro x hx hmem
    rcases mem_Icc.mp hx with ⟨hx1, hxK1⟩
    have hneg := concreteMajorArcs_neg_mod_mem h2K_pos hQ hdvd2K x hmem
    have hmod : (2 * K - x) % (2 * K) = (K - x) + K := by
      have heq : 2 * K - x = (K - x) + K := by omega
      rw [heq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hneg
    exact (hper (K - x) (by omega)).mpr hneg
  intro r hr
  rcases mem_Icc.mp hr with ⟨hr1, hrK1⟩
  refine ⟨haux r hr, fun hmem => ?_⟩
  have hKr_mem : K - r ∈ Icc 1 (K - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hback : K - (K - r) = r := by omega
  simpa [hback] using haux (K - r) hKr_mem hmem

/-- **Exact Half-Spectrum Variance Identity for `concreteMajorArcs (2 * K) Q₀ H`**:
for every `0 < K`, `Q₀ ≠ 0`, `2 ∣ Q₀`, `Q₀ ∣ K`, `H : ℕ`, and `X : ℕ`,
`∑_{m ∈ range K} (signedMinorArcExcess (2 * K) X oddVonMangoldt (concreteMajorArcs (2 * K) Q₀ H) m)^2 =
  (1 / K) ∑_{r ∈ range K \ concreteMajorArcs (2 * K) Q₀ H} ‖expSum (2 * K) X oddVonMangoldt r‖^4`. -/
theorem sum_range_sq_signedMinorArcExcess_concreteMajorArcs_eq_halfSpectrum_l4
    {K Q₀ H : ℕ} (hK : 0 < K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K) (X : ℕ) :
    ∑ m ∈ range K,
        (signedMinorArcExcess (2 * K) X oddVonMangoldt (concreteMajorArcs (2 * K) Q₀ H) m) ^ 2 =
      (1 / (K : ℝ)) *
        ∑ r ∈ range K \ concreteMajorArcs (2 * K) Q₀ H,
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 :=
  sum_range_sq_signedMinorArcExcess_eq_halfSpectrum_l4 hK X
    (concreteMajorArcs_half_periodic hK hQ hQ_even hQK)
    (concreteMajorArcs_sub_from_half_iff hK hQ hQ_even hQK)

/-- Half-spectrum folding of the minor-arc fourth moment: for any `K > 0` and half-period-invariant
`𝓜`,
`(1 / K) ∑_{r ∈ range K \ 𝓜} ‖S_{2K}(r)‖^4 = (1 / (2 K)) ∑_{r ∈ range (2 K) \ 𝓜} ‖S_{2K}(r)‖^4`. -/
theorem halfSpectrum_minorArc_l4_eq_fullSpectrum_minorArc_l4 {K : ℕ} (hK : 0 < K)
    (X : ℕ) {𝓜 : Finset ℕ} (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜)) :
    (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 =
      (1 / ((2 * K : ℕ) : ℝ)) *
        ∑ r ∈ range (2 * K) \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  let L_set := range K \ 𝓜
  let U_set := L_set.image (fun r => r + K)
  have hpart : range (2 * K) \ 𝓜 = L_set ∪ U_set := by
    ext x
    simp only [mem_sdiff, mem_range, mem_union, mem_image, L_set, U_set]
    constructor
    · rintro ⟨hx2K, hxnot⟩
      by_cases hlt : x < K
      · exact Or.inl ⟨hlt, hxnot⟩
      · refine Or.inr ⟨x - K, ⟨by omega, ?_⟩, by omega⟩
        intro hmem
        have hiff := (hper (x - K) (by omega)).mp hmem
        have hadd : x - K + K = x := by omega
        rw [hadd] at hiff
        exact hxnot hiff
    · rintro (⟨hxK, hxnot⟩ | ⟨r, ⟨hrK, hrnot⟩, rfl⟩)
      · exact ⟨by omega, hxnot⟩
      · exact ⟨by omega, fun hmem => hrnot ((hper r hrK).mpr hmem)⟩
  have hdisj : Disjoint L_set U_set := by
    rw [disjoint_left]
    intro x hxL hxU
    have hxK : x < K := mem_range.mp (mem_sdiff.mp hxL).1
    rcases mem_image.mp hxU with ⟨r, _, rfl⟩
    omega
  have hinj : Set.InjOn (fun r => r + K) (L_set : Set ℕ) :=
    fun r₁ _ r₂ _ heq => by dsimp only at heq; omega
  rw [hpart, sum_union hdisj]
  have hU : ∑ x ∈ U_set, ‖expSum (2 * K) X oddVonMangoldt x‖ ^ 4 =
      ∑ r ∈ L_set, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
    dsimp [U_set]
    rw [sum_image hinj]
    refine sum_congr rfl fun r _ => ?_
    rw [expSum_oddVonMangoldt_add_half hK X r, norm_neg]
  rw [hU]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  field_simp [hKR]
  ring

/-! ## 2. Exact Physical-Space 4th-Order Correlation / Additive-Energy Identity -/

/-- Box-truncated Goldbach convolution on `Icc 1 (X - 1) × Icc 1 (X - 1)`:
`∑_{a ∈ Icc 1 (X - 1), 1 ≤ N - a ≤ X - 1} w(a) w(N - a)`. For `N ≤ X` this equals
`weightedGoldbachConv w N`, while for `X < N ≤ 2 * X - 2` and `w ≥ 0` it is bounded above by
`weightedGoldbachConv w N`. -/
def truncatedGoldbachConv (X : ℕ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 (X - 1)).filter (fun a => a < N ∧ N - a ≤ X - 1), w a * w (N - a)

theorem truncatedGoldbachConv_eq_weightedGoldbachConv {X N : ℕ} (hNX : N ≤ X) (w : ℕ → ℝ) :
    truncatedGoldbachConv X w N = weightedGoldbachConv w N := by
  unfold truncatedGoldbachConv weightedGoldbachConv
  congr 1
  ext a
  simp only [mem_filter, mem_Icc]
  omega

theorem truncatedGoldbachConv_nonneg {X : ℕ} {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) (N : ℕ) :
    0 ≤ truncatedGoldbachConv X w N := by
  unfold truncatedGoldbachConv
  exact sum_nonneg fun a _ => mul_nonneg (hw a) (hw (N - a))

theorem truncatedGoldbachConv_le_weightedGoldbachConv {X : ℕ} {w : ℕ → ℝ}
    (hw : ∀ a, 0 ≤ w a) (N : ℕ) :
    truncatedGoldbachConv X w N ≤ weightedGoldbachConv w N := by
  unfold truncatedGoldbachConv weightedGoldbachConv
  refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun a _ _ => mul_nonneg (hw a) (hw _))
  rcases mem_filter.mp ha with ⟨haI, haN, _⟩
  rcases mem_Icc.mp haI with ⟨ha1, _⟩
  exact mem_Icc.mpr ⟨ha1, by omega⟩

/-- Modulus-`K` Fourier evaluation of `S_{2K, X, oddVonMangoldt}(r)^2` across all `m ∈ range K`
when `1 ≤ X ≤ K`. -/
theorem halfSpectrum_fourier_sq_eq_truncatedGoldbachConv {K X m : ℕ}
    (hX : 1 ≤ X) (hXK : X ≤ K) (hm : m ∈ range K) :
    (1 / (K : ℂ)) *
        ∑ r ∈ range K,
          (expSum (2 * K) X oddVonMangoldt r) ^ 2 * eChar K (-((r : ℤ) * (m : ℤ))) =
      if m ∈ Icc 1 (X - 1) then (truncatedGoldbachConv X oddVonMangoldt (2 * m) : ℂ) else 0 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  have h2K_pos : 0 < 2 * K := by omega
  have hm_lt : m < K := mem_range.mp hm
  -- Unfold to the full modulus-`2K` sum at even target `2 * m` using parity invariance of `S^2`.
  have hdouble :
      (1 / (K : ℂ)) *
          ∑ r ∈ range K,
            (expSum (2 * K) X oddVonMangoldt r) ^ 2 * eChar K (-((r : ℤ) * (m : ℤ))) =
        (1 / ((2 * K : ℕ) : ℂ)) *
          ∑ r ∈ range (2 * K),
            (expSum (2 * K) X oddVonMangoldt r) ^ 2 *
              eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) := by
    have hsplit : range (2 * K) = range K ∪ (range K).image (fun r => r + K) := by
      ext x
      simp only [mem_range, mem_union, mem_image]
      constructor
      · intro hx
        by_cases hlt : x < K
        · exact Or.inl hlt
        · exact Or.inr ⟨x - K, by omega, by omega⟩
      · rintro (hx | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint (range K) ((range K).image (fun r => r + K)) := by
      rw [disjoint_left]
      intro x hxL hxU
      have hxK := mem_range.mp hxL
      rcases mem_image.mp hxU with ⟨r, _, rfl⟩
      omega
    have hinj : Set.InjOn (fun r => r + K) (range K : Set ℕ) :=
      fun r₁ _ r₂ _ heq => by dsimp only at heq; omega
    rw [hsplit, sum_union hdisj, sum_image hinj]
    have hpt1 : ∀ r ∈ range K,
        (expSum (2 * K) X oddVonMangoldt r) ^ 2 *
            eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) =
          (expSum (2 * K) X oddVonMangoldt r) ^ 2 * eChar K (-((r : ℤ) * (m : ℤ))) := by
      intro r _
      congr 1
      have harg : -((r : ℤ) * ((2 * m : ℕ) : ℤ)) = 2 * (-((r : ℤ) * (m : ℤ))) := by
        push_cast; ring
      rw [harg, eChar_two_mul hK_pos]
    have hpt2 : ∀ r ∈ range K,
        (expSum (2 * K) X oddVonMangoldt (r + K)) ^ 2 *
            eChar (2 * K) (-(((r + K : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ))) =
          (expSum (2 * K) X oddVonMangoldt r) ^ 2 * eChar K (-((r : ℤ) * (m : ℤ))) := by
      intro r _
      rw [expSum_oddVonMangoldt_add_half hK_pos X r, neg_sq]
      congr 1
      have harg : -(((r + K : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ)) =
          2 * (-((r : ℤ) * (m : ℤ))) + (- (m : ℤ)) * ((2 * K : ℕ) : ℤ) := by
        push_cast; ring
      rw [harg, eChar_add_int_mul (2 * K) h2K_pos, eChar_two_mul hK_pos]
    rw [sum_congr rfl hpt1, sum_congr rfl hpt2]
    have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    push_cast
    field_simp [hKC]
    ring
  rw [hdouble]
  -- Expand `(expSum (2 * K) X oddVonMangoldt r)^2` and interchange sums via character orthogonality.
  unfold expSum
  have hexp :
      ∑ r ∈ range (2 * K),
        (∑ a ∈ Icc 1 (X - 1), (oddVonMangoldt a : ℂ) * eChar (2 * K) ((r : ℤ) * (a : ℤ))) ^ 2 *
          eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) =
      ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
        (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) *
          (∑ r ∈ range (2 * K),
            eChar (2 * K) ((r : ℤ) * ((a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ)))) := by
    have hpt : ∀ r : ℕ,
        (∑ a ∈ Icc 1 (X - 1), (oddVonMangoldt a : ℂ) * eChar (2 * K) ((r : ℤ) * (a : ℤ))) ^ 2 *
          eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) =
        ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
          (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) *
            eChar (2 * K) ((r : ℤ) * ((a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ))) := by
      intro r
      rw [sq, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      have he : eChar (2 * K) ((r : ℤ) * (a : ℤ)) * eChar (2 * K) ((r : ℤ) * (b : ℤ)) *
          eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) =
          eChar (2 * K) ((r : ℤ) * ((a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ))) := by
        rw [← eChar_add, ← eChar_add]
        congr 1; ring
      calc
        ((oddVonMangoldt a : ℂ) * eChar (2 * K) ((r : ℤ) * (a : ℤ))) *
            ((oddVonMangoldt b : ℂ) * eChar (2 * K) ((r : ℤ) * (b : ℤ))) *
            eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ)))
            = (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) *
                (eChar (2 * K) ((r : ℤ) * (a : ℤ)) * eChar (2 * K) ((r : ℤ) * (b : ℤ)) *
                  eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ)))) := by ring
        _ = _ := by rw [he]
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => by rw [← mul_sum]
  rw [hexp]
  -- Since `1 ≤ a, b ≤ X - 1 ≤ K - 1` and `0 ≤ 2 * m ≤ 2 * K - 2`, `|a + b - 2 * m| < 2 * K` always!
  have horth :
      ∑ a ∈ Icc 1 (X - 1), ∑ b ∈ Icc 1 (X - 1),
        (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) *
          (∑ r ∈ range (2 * K),
            eChar (2 * K) ((r : ℤ) * ((a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ)))) =
      ((2 * K : ℕ) : ℂ) *
        (if m ∈ Icc 1 (X - 1) then (truncatedGoldbachConv X oddVonMangoldt (2 * m) : ℂ) else 0) := by
    have hinner_eval :
        ∀ a ∈ Icc 1 (X - 1),
          ∑ b ∈ Icc 1 (X - 1),
            (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) *
              (∑ r ∈ range (2 * K),
                eChar (2 * K) ((r : ℤ) * ((a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ)))) =
          if a < 2 * m ∧ 2 * m - a ≤ X - 1 then
            (oddVonMangoldt a : ℂ) * (oddVonMangoldt (2 * m - a) : ℂ) * ((2 * K : ℕ) : ℂ)
          else 0 := by
      intro a ha
      rcases mem_Icc.mp ha with ⟨ha1, haX⟩
      have hstep :
          ∑ b ∈ Icc 1 (X - 1),
            (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) *
              (∑ r ∈ range (2 * K),
                eChar (2 * K) ((r : ℤ) * ((a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ)))) =
          ∑ b ∈ Icc 1 (X - 1),
            if a + b = 2 * m then
              (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) * ((2 * K : ℕ) : ℂ)
            else 0 := by
        refine sum_congr rfl fun b hb => ?_
        rcases mem_Icc.mp hb with ⟨hb1, hbX⟩
        have habs : |(a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ)| < ((2 * K : ℕ) : ℤ) := by
          rw [abs_lt]; omega
        rw [sum_range_eChar h2K_pos habs]
        have hiff : (a : ℤ) + (b : ℤ) - ((2 * m : ℕ) : ℤ) = 0 ↔ a + b = 2 * m := by omega
        by_cases hab : a + b = 2 * m
        · simp only [hiff.mpr hab, hab, ↓reduceIte]
        · simp only [mt hiff.mp hab, hab, ↓reduceIte, mul_zero]
      rw [hstep]
      by_cases hcond : a < 2 * m ∧ 2 * m - a ≤ X - 1
      · simp only [hcond, and_self, ↓reduceIte]
        have hmem_b : 2 * m - a ∈ Icc 1 (X - 1) := mem_Icc.mpr ⟨by omega, hcond.2⟩
        have heq_b :
            (∑ b ∈ Icc 1 (X - 1),
              if a + b = 2 * m then
                (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) * ((2 * K : ℕ) : ℂ)
              else 0) =
            ∑ b ∈ Icc 1 (X - 1),
              if b = 2 * m - a then
                (oddVonMangoldt a : ℂ) * (oddVonMangoldt b : ℂ) * ((2 * K : ℕ) : ℂ)
              else 0 := by
          refine sum_congr rfl fun b _ => ?_
          have hb_iff : (a + b = 2 * m) ↔ (b = 2 * m - a) := by omega
          by_cases h : b = 2 * m - a
          · subst h
            have ha_add : a + (2 * m - a) = 2 * m := by omega
            simp only [ha_add, ↓reduceIte]
          · simp only [mt hb_iff.mp h, h, ↓reduceIte]
        rw [heq_b, sum_ite_eq' (Icc 1 (X - 1)) (2 * m - a)]
        simp only [hmem_b, ↓reduceIte]
      · simp only [hcond, ↓reduceIte]
        refine sum_eq_zero fun b hb => ?_
        rcases mem_Icc.mp hb with ⟨hb1, hbX⟩
        have hne : a + b ≠ 2 * m := by omega
        simp only [hne, ↓reduceIte]
    rw [sum_congr rfl hinner_eval]
    by_cases hmI : m ∈ Icc 1 (X - 1)
    · simp only [hmI, ↓reduceIte]
      unfold truncatedGoldbachConv
      rw [sum_filter, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> push_cast <;> ring
    · simp only [hmI, ↓reduceIte, mul_zero]
      refine sum_eq_zero fun a ha => ?_
      rcases mem_Icc.mp ha with ⟨ha1, haX⟩
      rw [mem_Icc] at hmI
      have hnot : ¬ (a < 2 * m ∧ 2 * m - a ≤ X - 1) := by omega
      simp only [hnot, ↓reduceIte]
  rw [horth]
  have h2KC : ((2 * K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2K_pos.ne'
  field_simp [h2KC]

/-- **Exact Half-Spectrum 4th-Order Physical-Space Correlation / Additive-Energy Identity**:
for every `1 ≤ X` and `X ≤ K`,
`(1 / K) ∑_{r ∈ range K} ‖expSum (2 * K) X oddVonMangoldt r‖^4 =
  ∑_{m ∈ Icc 1 (X - 1)} (truncatedGoldbachConv X oddVonMangoldt (2 * m))^2`. -/
theorem halfSpectrum_l4_eq_sum_even_truncatedConv_sq {K X : ℕ}
    (hX : 1 ≤ X) (hXK : X ≤ K) :
    (1 / (K : ℝ)) * ∑ r ∈ range K, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 =
      ∑ m ∈ Icc 1 (X - 1), (truncatedGoldbachConv X oddVonMangoldt (2 * m)) ^ 2 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  let c : ℕ → ℂ := fun r => (expSum (2 * K) X oddVonMangoldt r) ^ 2
  have hpars := parseval_sub_spectrum_l2 hK_pos (Subset.refl (range K)) c
  have hrhs :
      (1 / (K : ℝ)) * ∑ r ∈ range K, ‖c r‖ ^ 2 =
        (1 / (K : ℝ)) * ∑ r ∈ range K, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
    congr 1
    refine sum_congr rfl fun r _ => by dsimp [c]; rw [norm_pow]; ring
  rw [← hrhs, ← hpars]
  have hpt : ∀ m ∈ range K,
      ‖(1 / (K : ℂ)) * ∑ r ∈ range K, c r * eChar K (-((r : ℤ) * (m : ℤ)))‖ ^ 2 =
        if m ∈ Icc 1 (X - 1) then (truncatedGoldbachConv X oddVonMangoldt (2 * m)) ^ 2 else 0 := by
    intro m hm
    dsimp [c]
    rw [halfSpectrum_fourier_sq_eq_truncatedGoldbachConv hX hXK hm]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  rw [sum_congr rfl hpt, ← sum_filter]
  have hfilt : (range K).filter (fun m => m ∈ Icc 1 (X - 1)) = Icc 1 (X - 1) := by
    ext m
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hfilt]

/-- **Half-Spectrum Sine-Minus-Cosine Variance + Major-Arc 4th-Moment Dispersion Inequality**:
for every `1 ≤ X ≤ K` and every half-period-invariant `𝓜`,
`∑_{m ∈ range K} (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m)^2 +
  (1 / K) ∑_{r ∈ range K ∩ 𝓜} ‖S_{2K, X, Λ_odd}(r)‖^4 ≤
  ∑_{m ∈ Icc 1 (X - 1)} (weightedGoldbachConv oddVonMangoldt (2 * m))^2`. -/
theorem sum_range_sq_signedMinorArcExcess_le_sum_weightedGoldbachConv_sq_sub_majorArc_l4
    {K X : ℕ} (hX : 1 ≤ X) (hXK : X ≤ K) {𝓜 : Finset ℕ}
    (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜)) :
    ∑ m ∈ range K, (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2 +
        (1 / (K : ℝ)) * ∑ r ∈ range K ∩ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 ≤
      ∑ m ∈ Icc 1 (X - 1), (weightedGoldbachConv oddVonMangoldt (2 * m)) ^ 2 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  have hvar := sum_range_sq_signedMinorArcExcess_le_halfSpectrum_l4 hK_pos X hper
  have hsplit :
      (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 +
          (1 / (K : ℝ)) * ∑ r ∈ range K ∩ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 =
        (1 / (K : ℝ)) * ∑ r ∈ range K, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
    rw [← mul_add, ← sum_union (disjoint_sdiff_inter (range K) 𝓜), sdiff_union_inter]
  have hodd_nn : ∀ a, 0 ≤ oddVonMangoldt a := fun a => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hconv_le :
      ∑ m ∈ Icc 1 (X - 1), (truncatedGoldbachConv X oddVonMangoldt (2 * m)) ^ 2 ≤
        ∑ m ∈ Icc 1 (X - 1), (weightedGoldbachConv oddVonMangoldt (2 * m)) ^ 2 := by
    refine sum_le_sum fun m _ => ?_
    exact pow_le_pow_left₀ (truncatedGoldbachConv_nonneg hodd_nn (2 * m))
      (truncatedGoldbachConv_le_weightedGoldbachConv hodd_nn (2 * m)) 2
  linarith [halfSpectrum_l4_eq_sum_even_truncatedConv_sq hX hXK]

/-! ## 3. Selberg $\Lambda^2$ Sieve-Majorant Coupling & Unconditional Scale-Invariant $O(X^3)$ Bounds -/

private lemma oddVonMangoldt_le_log_of_le {a M : ℕ} (hM : 1 ≤ M) (haM : a ≤ M) :
    oddVonMangoldt a ≤ Real.log (M : ℝ) := by
  unfold oddVonMangoldt coprimeVonMangoldt
  split_ifs with hca
  · by_cases ha0 : a = 0
    · subst ha0
      simp only [ArithmeticFunction.map_zero]
      exact Real.log_nonneg (by exact_mod_cast hM)
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast ha1) (by exact_mod_cast haM))
  · exact Real.log_nonneg (by exact_mod_cast hM)

/-- **Pointwise Decomposition of `weightedGoldbachConv oddVonMangoldt (2 * m)` into
`goldbachOffsetPrimeCount` and `oddProperPrimePowSum`**:
for every `1 ≤ m`,
`weightedGoldbachConv oddVonMangoldt (2 * m) ≤
  2 * (log(2m))^2 * goldbachOffsetPrimeCount m (m - 1) + (log(2m))^2 +
  2 * oddProperPrimePowSum (2 * m) * log(2m)`. -/
theorem weightedGoldbachConv_oddVonMangoldt_two_mul_le_offsetPrimeCount {m : ℕ} (hm : 1 ≤ m) :
    weightedGoldbachConv oddVonMangoldt (2 * m) ≤
      2 * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 * (goldbachOffsetPrimeCount m (m - 1) : ℝ) +
        (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 +
        2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m : ℕ) : ℝ) := by
  classical
  have h2m_ge1 : 1 ≤ 2 * m := by omega
  set L : ℝ := Real.log ((2 * m : ℕ) : ℝ)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast h2m_ge1)
  have hodd_nn : ∀ a, 0 ≤ oddVonMangoldt a := fun a => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  let I := Icc 1 (2 * m - 1)
  let P_pair : ℕ → Prop := fun a => Nat.Prime a ∧ Nat.Prime (2 * m - a)
  unfold weightedGoldbachConv
  change ∑ a ∈ I, oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤
    2 * L ^ 2 * (goldbachOffsetPrimeCount m (m - 1) : ℝ) + L ^ 2 +
      2 * oddProperPrimePowSum (2 * m) * L
  rw [← sum_filter_add_sum_filter_not I P_pair]
  have hprime_part :
      ∑ a ∈ I.filter P_pair, oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤
        2 * L ^ 2 * (goldbachOffsetPrimeCount m (m - 1) : ℝ) + L ^ 2 := by
    have hpt_L2 : ∀ a ∈ I.filter P_pair,
        oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤ L ^ 2 := by
      intro a ha
      rcases mem_Icc.mp (mem_filter.mp ha).1 with ⟨ha1, ha2m⟩
      have h1 : oddVonMangoldt a ≤ L := oddVonMangoldt_le_log_of_le h2m_ge1 (by omega)
      have h2 : oddVonMangoldt (2 * m - a) ≤ L := oddVonMangoldt_le_log_of_le h2m_ge1 (by omega)
      calc
        oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤ L * L :=
          mul_le_mul h1 h2 (hodd_nn _) hL_nn
        _ = L ^ 2 := (sq L).symm
    have hsum_card :
        ∑ a ∈ I.filter P_pair, oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤
          ((I.filter P_pair).card : ℝ) * L ^ 2 := by
      calc
        ∑ a ∈ I.filter P_pair, oddVonMangoldt a * oddVonMangoldt (2 * m - a)
            ≤ ∑ _a ∈ I.filter P_pair, L ^ 2 := sum_le_sum hpt_L2
        _ = ((I.filter P_pair).card : ℝ) * L ^ 2 := by rw [sum_const, nsmul_eq_mul]
    let K_off := (Icc 1 (m - 1)).filter (fun k => Nat.Prime (m - k) ∧ Nat.Prime (m + k))
    let A := K_off.image (fun k => m - k)
    let B := K_off.image (fun k => m + k)
    have hsub : I.filter P_pair ⊆ A ∪ (B ∪ {m}) := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haI, hpa, hp2ma⟩
      rcases mem_Icc.mp haI with ⟨ha1, ha2m⟩
      simp only [A, B, mem_union, mem_image, mem_singleton]
      by_cases hlt : a < m
      · refine Or.inl ⟨m - a, ?_, by omega⟩
        rw [mem_filter, mem_Icc]
        have hsub1 : m - (m - a) = a := by omega
        have hadd1 : m + (m - a) = 2 * m - a := by omega
        exact ⟨⟨by omega, by omega⟩, by rwa [hsub1], by rwa [hadd1]⟩
      · by_cases heq : a = m
        · exact Or.inr (Or.inr heq)
        · refine Or.inr (Or.inl ⟨a - m, ?_, by omega⟩)
          rw [mem_filter, mem_Icc]
          have hsub2 : m - (a - m) = 2 * m - a := by omega
          have hadd2 : m + (a - m) = a := by omega
          exact ⟨⟨by omega, by omega⟩, by rwa [hsub2], by rwa [hadd2]⟩
    have hcard_nat : (I.filter P_pair).card ≤ 2 * K_off.card + 1 := by
      have h1 := card_le_card hsub
      have h2a := card_union_le A (B ∪ {m})
      have h2b := card_union_le B {m}
      have h2c : ({m} : Finset ℕ).card = 1 := card_singleton m
      have h3 : A.card ≤ K_off.card := card_image_le
      have h4 : B.card ≤ K_off.card := card_image_le
      omega
    have hcard_R : ((I.filter P_pair).card : ℝ) ≤
        2 * (goldbachOffsetPrimeCount m (m - 1) : ℝ) + 1 := by
      unfold goldbachOffsetPrimeCount
      exact_mod_cast hcard_nat
    have hmul := mul_le_mul_of_nonneg_right hcard_R (sq_nonneg L)
    linarith
  have hpp_part :
      ∑ a ∈ I.filter (fun a => ¬ P_pair a), oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤
        2 * oddProperPrimePowSum (2 * m) * L := by
    let g : ℕ → ℝ := fun a => if Nat.Prime a then 0 else oddVonMangoldt a
    have hg_nn : ∀ x, 0 ≤ g x := fun x => by
      dsimp [g]; split_ifs; exact le_rfl; exact hodd_nn x
    have hpt_pp : ∀ a ∈ I.filter (fun a => ¬ P_pair a),
        oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤ (g a + g (2 * m - a)) * L := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haI, hnotP⟩
      rcases mem_Icc.mp haI with ⟨ha1, ha2m⟩
      have h1 : oddVonMangoldt a ≤ L := oddVonMangoldt_le_log_of_le h2m_ge1 (by omega)
      have h2 : oddVonMangoldt (2 * m - a) ≤ L := oddVonMangoldt_le_log_of_le h2m_ge1 (by omega)
      by_cases hpa : Nat.Prime a
      · have hnp2 : ¬ Nat.Prime (2 * m - a) := fun hp2 => hnotP ⟨hpa, hp2⟩
        have hg2 : g (2 * m - a) = oddVonMangoldt (2 * m - a) := by simp [g, hnp2]
        have hga_nn : 0 ≤ g a := hg_nn a
        calc
          oddVonMangoldt a * oddVonMangoldt (2 * m - a)
              ≤ L * oddVonMangoldt (2 * m - a) := mul_le_mul_of_nonneg_right h1 (hodd_nn _)
          _ = g (2 * m - a) * L := by rw [hg2]; ring
          _ ≤ (g a + g (2 * m - a)) * L := by nlinarith
      · have hga : g a = oddVonMangoldt a := by simp [g, hpa]
        have hg2_nn : 0 ≤ g (2 * m - a) := hg_nn (2 * m - a)
        calc
          oddVonMangoldt a * oddVonMangoldt (2 * m - a)
              ≤ oddVonMangoldt a * L := mul_le_mul_of_nonneg_left h2 (hodd_nn _)
          _ = g a * L := by rw [hga]
          _ ≤ (g a + g (2 * m - a)) * L := by nlinarith
    have hsum_le_I :
        ∑ a ∈ I.filter (fun a => ¬ P_pair a), oddVonMangoldt a * oddVonMangoldt (2 * m - a) ≤
          (∑ a ∈ I, g a + ∑ a ∈ I, g (2 * m - a)) * L := by
      calc
        ∑ a ∈ I.filter (fun a => ¬ P_pair a), oddVonMangoldt a * oddVonMangoldt (2 * m - a)
            ≤ ∑ a ∈ I.filter (fun a => ¬ P_pair a), (g a + g (2 * m - a)) * L :=
              sum_le_sum hpt_pp
        _ ≤ ∑ a ∈ I, (g a + g (2 * m - a)) * L :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ I) fun a _ _ =>
                mul_nonneg (add_nonneg (hg_nn a) (hg_nn (2 * m - a))) hL_nn
        _ = (∑ a ∈ I, g a + ∑ a ∈ I, g (2 * m - a)) * L := by
              rw [← sum_mul, sum_add_distrib]
    have hsum_g_sym : ∑ a ∈ I, g (2 * m - a) = ∑ a ∈ I, g a := by
      refine sum_bij (fun a _ => 2 * m - a) ?_ ?_ ?_ ?_
      · intro a ha
        rcases mem_Icc.mp ha with ⟨ha1, ha2m⟩
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        rcases mem_Icc.mp ha₁ with ⟨_, h1⟩
        rcases mem_Icc.mp ha₂ with ⟨_, h2⟩
        omega
      · intro b hb
        rcases mem_Icc.mp hb with ⟨hb1, hb2m⟩
        exact ⟨2 * m - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsum_g_eq : ∑ a ∈ I, g a = oddProperPrimePowSum (2 * m) := by
      unfold oddProperPrimePowSum
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      dsimp [g]
      unfold oddVonMangoldt coprimeVonMangoldt
      by_cases hca : Nat.Coprime a 2 <;> by_cases hpa : Nat.Prime a <;> simp [hca, hpa]
    rw [hsum_g_sym, hsum_g_eq] at hsum_le_I
    linarith
  linarith

private lemma nat_floor_real_sqrt_eq_nat_sqrt (z : ℕ) :
    ⌊Real.sqrt (z : ℝ)⌋₊ = Nat.sqrt z := by
  refine (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨?_, ?_⟩
  · have h1 : ((Nat.sqrt z : ℕ) : ℝ) ^ 2 ≤ (z : ℝ) := by
      have hn := Nat.sqrt_le z
      have hc : ((Nat.sqrt z * Nat.sqrt z : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hn
      simpa [sq] using hc
    have hsr := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hsr
  · have h1 : (z : ℝ) < ((Nat.sqrt z + 1 : ℕ) : ℝ) ^ 2 := by
      have hn := Nat.lt_succ_sqrt z
      have hc : (z : ℝ) < (((Nat.sqrt z + 1) * (Nat.sqrt z + 1) : ℕ) : ℝ) := by exact_mod_cast hn
      simpa [sq] using hc
    have hsr := Real.sqrt_lt_sqrt (Nat.cast_nonneg z) h1
    rw [Real.sqrt_sq (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one] at hsr
    exact hsr

private lemma two_mul_le_pow_seventeen_fourth_isqrt {X : ℕ} (hX : 1 ≤ X) :
    2 * X ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt X))) + 1) ^ 17 := by
  let q1 := Nat.sqrt X
  let q2 := Nat.sqrt q1
  let z := Nat.sqrt q2
  let s := Nat.sqrt z
  change 2 * X ≤ (s + 1) ^ 17
  have hs_ge1 : 1 ≤ s := by
    have hq1 : 1 ≤ q1 := Nat.le_sqrt.mpr (by omega)
    have hq2 : 1 ≤ q2 := Nat.le_sqrt.mpr (by omega)
    have hz : 1 ≤ z := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hz_le : z + 1 ≤ (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt z
    nlinarith
  have hq2_le : q2 + 1 ≤ (s + 1) ^ 4 := by
    have h1 : q2 + 1 ≤ (z + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt q2; nlinarith
    have h2 : (z + 1) ^ 2 ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hz_le 2
    nlinarith [show ((s + 1) ^ 2) ^ 2 = (s + 1) ^ 4 by ring]
  have hq1_le : q1 + 1 ≤ (s + 1) ^ 8 := by
    have h1 : q1 + 1 ≤ (q2 + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt q1; nlinarith
    have h2 : (q2 + 1) ^ 2 ≤ ((s + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hq2_le 2
    nlinarith [show ((s + 1) ^ 4) ^ 2 = (s + 1) ^ 8 by ring]
  have hX_le : X ≤ (s + 1) ^ 16 := by
    have h1 : X < (q1 + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt X; nlinarith
    have h2 : (q1 + 1) ^ 2 ≤ ((s + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left hq1_le 2
    have hr : ((s + 1) ^ 8) ^ 2 = (s + 1) ^ 16 := by ring
    omega
  have h2s : 2 ≤ s + 1 := by omega
  calc
    2 * X ≤ (s + 1) * (s + 1) ^ 16 := Nat.mul_le_mul h2s hX_le
    _ = (s + 1) ^ 17 := by ring

private lemma two_mul_oddProperPrimePowSum_mul_log_le {X m : ℕ}
    (hX : 1 ≤ X) (hm1 : 1 ≤ m) (h2m_le : 2 * m ≤ 2 * X)
    {w : ℝ} (hw_ge1 : (1 : ℝ) ≤ w) (hw16 : w ^ 16 = (X : ℝ))
    (hlog2X_le : Real.log ((2 * X : ℕ) : ℝ) ≤ 4 * w ^ 4) :
    2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m : ℕ) : ℝ) ≤ 68 * (X : ℝ) := by
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hpp_mono : oddProperPrimePowSum (2 * m) ≤ oddProperPrimePowSum (2 * X) := by
    unfold oddProperPrimePowSum
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rcases mem_filter.mp ha with ⟨haI, hcond⟩
    rcases mem_Icc.mp haI with ⟨ha1, ha2m⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, by omega⟩, hcond⟩
  have hc_lt : 2 * X - 1 < (Nat.sqrt (2 * X) + 1) ^ 3 := by
    have h1 : 2 * X < (Nat.sqrt (2 * X) + 1) * (Nat.sqrt (2 * X) + 1) := Nat.lt_succ_sqrt (2 * X)
    have hsq : (Nat.sqrt (2 * X) + 1) * (Nat.sqrt (2 * X) + 1) = (Nat.sqrt (2 * X) + 1) ^ 2 := by
      ring
    have h2 : (Nat.sqrt (2 * X) + 1) ^ 2 ≤ (Nat.sqrt (2 * X) + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hpp1 := oddProperPrimePowSum_le_psi_sqrt_add_odd_cbrt (2 * X) (Nat.sqrt (2 * X)) hc_lt
  have hpsi1 := chebyshev_psi_nat_le_fifteen_eighths (Nat.sqrt (2 * X - 1))
  have hpsi2 := chebyshev_psi_nat_le_fifteen_eighths (Nat.sqrt (2 * X))
  have hsqrt_le : ((Nat.sqrt (2 * X) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * w ^ 8 := by
    have hsq : ((Nat.sqrt (2 * X) : ℕ) : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * w ^ 8) ^ 2 := by
      have hn := Nat.sqrt_le (2 * X)
      have h1 : ((Nat.sqrt (2 * X) * Nat.sqrt (2 * X) : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
        exact_mod_cast hn
      have h2 : ((2 * X : ℕ) : ℝ) = 2 * w ^ 16 := by push_cast; rw [hw16]
      have h3 : ((Nat.sqrt (2 * X) : ℕ) : ℝ) ^ 2 =
          ((Nat.sqrt (2 * X) * Nat.sqrt (2 * X) : ℕ) : ℝ) := by push_cast; ring
      have h4 : ((3 / 2 : ℝ) * w ^ 8) ^ 2 = (9 / 4 : ℝ) * w ^ 16 := by ring
      have hw16_nn : 0 ≤ w ^ 16 := by positivity
      linarith
    by_contra hgt
    push Not at hgt
    have : ((3 / 2 : ℝ) * w ^ 8) ^ 2 < ((Nat.sqrt (2 * X) : ℕ) : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  have hsqrt_mono : ((Nat.sqrt (2 * X - 1) : ℕ) : ℝ) ≤ ((Nat.sqrt (2 * X) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sqrt_le_sqrt (by omega)
  have hodd_exp : (((Nat.log 3 (2 * X - 1) - 1) / 2 : ℕ) : ℝ) ≤ 2 * w ^ 4 := by
    have h2mul : 2 * ((Nat.log 3 (2 * X - 1) - 1) / 2) ≤ Nat.log 3 (2 * X - 1) := by omega
    have hpow3_le : ((3 ^ Nat.log 3 (2 * X - 1) : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
      have h1 : 3 ^ Nat.log 3 (2 * X - 1) ≤ 2 * X - 1 := Nat.pow_log_le_self 3 (by omega)
      exact_mod_cast (h1.trans (by omega : 2 * X - 1 ≤ 2 * X))
    have hl3 := Real.log_le_log
      (by exact_mod_cast (Nat.pow_pos (by decide : 0 < 3))) hpow3_le
    rw [Nat.cast_pow, Real.log_pow] at hl3
    have hl3' : (Nat.log 3 (2 * X - 1) : ℝ) * Real.log 3 ≤ Real.log ((2 * X : ℕ) : ℝ) := by
      simpa using hl3
    have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hl := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hl
    have hL3_le : (Nat.log 3 (2 * X - 1) : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog3_ge1).trans hl3'
    have h2c : (2 : ℝ) * (((Nat.log 3 (2 * X - 1) - 1) / 2 : ℕ) : ℝ) ≤
        (Nat.log 3 (2 * X - 1) : ℝ) := by exact_mod_cast h2mul
    linarith
  have hpsi2_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (2 * X) : ℕ) : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hpp_2X : oddProperPrimePowSum (2 * X) ≤ (135 / 16 : ℝ) * w ^ 12 := by
    have hpc : Chebyshev.psi ((Nat.sqrt (2 * X) : ℕ) : ℝ) ≤ (45 / 16 : ℝ) * w ^ 8 := by linarith
    have hm1_le : (((Nat.log 3 (2 * X - 1) - 1) / 2 : ℕ) : ℝ) *
        Chebyshev.psi ((Nat.sqrt (2 * X) : ℕ) : ℝ) ≤
        (2 * w ^ 4) * ((45 / 16 : ℝ) * w ^ 8) :=
      mul_le_mul hodd_exp hpc hpsi2_nn (by positivity)
    have hr : (2 * w ^ 4) * ((45 / 16 : ℝ) * w ^ 8) = (45 / 8 : ℝ) * w ^ 12 := by ring
    have hw8_le12 : w ^ 8 ≤ w ^ 12 := pow_le_pow_right₀ hw_ge1 (by decide)
    linarith
  have hlog2m_le : Real.log ((2 * m : ℕ) : ℝ) ≤ 4 * w ^ 4 :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * m)) (by exact_mod_cast h2m_le)).trans
      hlog2X_le
  have hlog2m_nn : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m))
  have hprod := mul_le_mul (hpp_mono.trans hpp_2X) hlog2m_le hlog2m_nn (by positivity)
  have hr2 : ((135 / 16 : ℝ) * w ^ 12) * (4 * w ^ 4) = (135 / 4 : ℝ) * w ^ 16 := by ring
  have hw16_nn : 0 ≤ w ^ 16 := by positivity
  linarith

/-- **Selberg $\Lambda^2$ Linear-Scale Upper Bound on Even `oddVonMangoldt` Convolutions**:
evaluating `goldbachOffsetPrimeCount_le_selberg` at uniform sieve cutoff
`z = Nat.sqrt (Nat.sqrt (Nat.sqrt X))` (`≈ X^(1/8)`), `(log(2m))^2 / (log(⌊√z⌋₊ + 1))^2 ≤ 17^2 = 289`
cancels `(log(2m))^2` unconditionally and yields, for every `1 ≤ X` and `m ∈ Icc 1 (X - 1)`,
`weightedGoldbachConv oddVonMangoldt (2 * m) ≤
  (578 * ((2 * m) / φ(2 * m))^2 + 660) * X`. -/
theorem weightedGoldbachConv_oddVonMangoldt_two_mul_le_selberg_linear {X m : ℕ}
    (hX : 1 ≤ X) (hmI : m ∈ Icc 1 (X - 1)) :
    weightedGoldbachConv oddVonMangoldt (2 * m) ≤
      (578 * (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2 + 660) * (X : ℝ) := by
  rcases mem_Icc.mp hmI with ⟨hm1, hmX1⟩
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have h2m_le_2X : 2 * m ≤ 2 * X := by omega
  obtain ⟨r1, hr1⟩ : ∃ r1 : ℝ, r1 = Real.sqrt (X : ℝ) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2 : ℝ, r2 = Real.sqrt r1 := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ r3 : ℝ, r3 = Real.sqrt r2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt r3 := ⟨_, rfl⟩
  have hr1_pos : 0 < r1 := hr1 ▸ Real.sqrt_pos.mpr hXR_pos
  have hr2_pos : 0 < r2 := hr2 ▸ Real.sqrt_pos.mpr hr1_pos
  have hr3_pos : 0 < r3 := hr3 ▸ Real.sqrt_pos.mpr hr2_pos
  have hw_pos : 0 < w := hw ▸ Real.sqrt_pos.mpr hr3_pos
  have hw2 : w ^ 2 = r3 := by rw [hw]; exact Real.sq_sqrt hr3_pos.le
  have hw4 : w ^ 4 = r2 := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = r3 ^ 2 := by rw [hw2]
      _ = r2 := by rw [hr3]; exact Real.sq_sqrt hr2_pos.le
  have hw8 : w ^ 8 = r1 := by
    calc w ^ 8 = (w ^ 4) ^ 2 := by ring
      _ = r2 ^ 2 := by rw [hw4]
      _ = r1 := by rw [hr2]; exact Real.sq_sqrt hr1_pos.le
  have hw16 : w ^ 16 = (X : ℝ) := by
    calc w ^ 16 = (w ^ 8) ^ 2 := by ring
      _ = r1 ^ 2 := by rw [hw8]
      _ = (X : ℝ) := by rw [hr1]; exact Real.sq_sqrt hXR_pos.le
  have hw_ge1 : (1 : ℝ) ≤ w := by
    by_contra hlt
    push Not at hlt
    have h16 : w ^ 16 < (1 : ℝ) ^ 16 := pow_lt_pow_left₀ hlt hw_pos.le (by decide)
    rw [hw16] at h16
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  let z : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt X))
  have hz_ge1 : 1 ≤ z := by
    have h1 : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr hX
    have h2 : 1 ≤ Nat.sqrt (Nat.sqrt X) := Nat.le_sqrt.mpr h1
    exact Nat.le_sqrt.mpr h2
  have hz_le_w2 : (z : ℝ) ≤ w ^ 2 := by
    have hz8_nat : z ^ 8 ≤ X := by
      have a1 : z ^ 2 ≤ Nat.sqrt (Nat.sqrt X) := by
        dsimp [z]; have := Nat.sqrt_le (Nat.sqrt (Nat.sqrt X)); nlinarith
      have a2 : (Nat.sqrt (Nat.sqrt X)) ^ 2 ≤ Nat.sqrt X := by
        have := Nat.sqrt_le (Nat.sqrt X); nlinarith
      have a3 : (Nat.sqrt X) ^ 2 ≤ X := by
        have := Nat.sqrt_le X; nlinarith
      have b1 : (z ^ 2) ^ 2 ≤ (Nat.sqrt (Nat.sqrt X)) ^ 2 := Nat.pow_le_pow_left a1 2
      have b2 : z ^ 4 ≤ Nat.sqrt X := by nlinarith [show (z ^ 2) ^ 2 = z ^ 4 by ring]
      have b3 : (z ^ 4) ^ 2 ≤ (Nat.sqrt X) ^ 2 := Nat.pow_le_pow_left b2 2
      nlinarith [show (z ^ 4) ^ 2 = z ^ 8 by ring]
    have hz8_R : (z : ℝ) ^ 8 ≤ (w ^ 2) ^ 8 := by
      have h1 : (z : ℝ) ^ 8 ≤ (X : ℝ) := by exact_mod_cast hz8_nat
      rw [← hw16] at h1
      have hr : (w ^ 2) ^ 8 = w ^ 16 := by ring
      linarith
    by_contra hgt
    push Not at hgt
    have : (w ^ 2) ^ 8 < (z : ℝ) ^ 8 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  have h1logz_le : 1 + Real.log (z : ℝ) ≤ 2 * w := by
    have hzR_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_ge1
    have hlz : Real.log (z : ℝ) ≤ 2 * Real.log w := by
      have h1 := Real.log_le_log hzR_pos hz_le_w2
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
    linarith
  have hlog2X_le : Real.log ((2 * X : ℕ) : ℝ) ≤ 4 * w ^ 4 := by
    have hcast : ((2 * X : ℕ) : ℝ) = 2 * w ^ 16 := by push_cast; rw [hw16]
    rw [hcast, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    have hw4_pos : 0 < w ^ 4 := by positivity
    have hl4 : Real.log (w ^ 4) ≤ w ^ 4 - 1 := Real.log_le_sub_one_of_pos hw4_pos
    rw [Real.log_pow, Nat.cast_ofNat] at hl4
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hlog2m_le : Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * m)) (by exact_mod_cast h2m_le_2X)
  have hlog2m_nn : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m))
  have hlog2X_nn : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) := hlog2m_nn.trans hlog2m_le
  have hselb := goldbachOffsetPrimeCount_le_selberg hm1 (le_refl (m - 1)) hz_ge1
  have hfloor_eq : ((⌊Real.sqrt (z : ℝ)⌋₊ : ℝ) + 1) = ((Nat.sqrt z + 1 : ℕ) : ℝ) := by
    rw [nat_floor_real_sqrt_eq_nat_sqrt]; push_cast; ring
  rw [hfloor_eq] at hselb
  have hlogs_pos : 0 < Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ) := by
    have hs_ge1 : 1 ≤ Nat.sqrt z := Nat.le_sqrt.mpr hz_ge1
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt z + 1))
  have hlog_ratio :
      (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 / (Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ)) ^ 2 ≤ 289 := by
    rw [div_le_iff₀ (sq_pos_of_pos hlogs_pos)]
    have hpow17 : ((2 * X : ℕ) : ℝ) ≤ (((Nat.sqrt z + 1) ^ 17 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_le_pow_seventeen_fourth_isqrt hX
    have hl17 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * X)) hpow17
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl17
    have h17 : Real.log ((2 * m : ℕ) : ℝ) ≤ 17 * Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ) :=
      hlog2m_le.trans hl17
    have hsq := pow_le_pow_left₀ hlog2m_nn h17 2
    linarith [show (17 * Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ)) ^ 2 =
      289 * (Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ)) ^ 2 by ring]
  have hm1_le_X : ((m - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ X)
  have hmain_le :
      2 * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 *
        ((((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2 *
          (((m - 1 : ℕ) : ℝ) / (Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ)) ^ 2)) ≤
      578 * (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2 * (X : ℝ) := by
    have hrew :
        2 * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 *
          ((((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2 *
            (((m - 1 : ℕ) : ℝ) / (Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ)) ^ 2)) =
        2 * (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2 *
          (((m - 1 : ℕ) : ℝ) *
            ((Real.log ((2 * m : ℕ) : ℝ)) ^ 2 / (Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ)) ^ 2)) := by
      ring
    rw [hrew]
    have hm_prod :
        ((m - 1 : ℕ) : ℝ) *
          ((Real.log ((2 * m : ℕ) : ℝ)) ^ 2 / (Real.log ((Nat.sqrt z + 1 : ℕ) : ℝ)) ^ 2) ≤
        (X : ℝ) * 289 :=
      mul_le_mul hm1_le_X hlog_ratio (by positivity) (by positivity)
    have htot_sq_nn : 0 ≤ 2 * (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hm_prod htot_sq_nn
    linarith
  have hw_le_p : ∀ {a b : ℕ}, a ≤ b → w ^ a ≤ w ^ b := fun hab =>
    pow_le_pow_right₀ hw_ge1 hab
  have hlog_sq : (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 ≤ 16 * w ^ 8 := by
    have h1 := pow_le_pow_left₀ hlog2m_nn hlog2m_le 2
    have h2 := pow_le_pow_left₀ hlog2X_nn hlog2X_le 2
    linarith [show (4 * w ^ 4) ^ 2 = 16 * w ^ 8 by ring]
  have herr1 : 2 * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 * (2 * (z : ℝ)) ≤ 64 * (X : ℝ) := by
    have hmul := mul_le_mul hlog_sq hz_le_w2 (Nat.cast_nonneg z) (by positivity)
    have hr : 16 * w ^ 8 * w ^ 2 = 16 * w ^ 10 := by ring
    have hw10 : w ^ 10 ≤ (X : ℝ) := by rw [← hw16]; exact hw_le_p (by decide)
    linarith
  have herr2 :
      2 * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4) ≤
        512 * (X : ℝ) := by
    have hz2_le : (z : ℝ) ^ 2 ≤ w ^ 4 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_w2 2
      linarith [show (w ^ 2) ^ 2 = w ^ 4 by ring]
    have h1l4 : (1 + Real.log (z : ℝ)) ^ 4 ≤ 16 * w ^ 4 := by
      have hnn : 0 ≤ 1 + Real.log (z : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hz_ge1))
      have h := pow_le_pow_left₀ hnn h1logz_le 4
      linarith [show (2 * w) ^ 4 = 16 * w ^ 4 by ring]
    have hprod1 : (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 ≤ 16 * w ^ 8 := by
      have hm := mul_le_mul hz2_le h1l4 (by positivity) (by positivity)
      linarith [show w ^ 4 * (16 * w ^ 4) = 16 * w ^ 8 by ring]
    have hprod2 := mul_le_mul hlog_sq hprod1 (by positivity) (by positivity)
    have hr : 16 * w ^ 8 * (16 * w ^ 8) = 256 * w ^ 16 := by ring
    linarith
  have herr3 : (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 ≤ 16 * (X : ℝ) := by
    have hw8_X : w ^ 8 ≤ (X : ℝ) := by rw [← hw16]; exact hw_le_p (by decide)
    linarith
  have herr4 := two_mul_oddProperPrimePowSum_mul_log_le hX hm1 h2m_le_2X hw_ge1 hw16 hlog2X_le
  have hdecomp := weightedGoldbachConv_oddVonMangoldt_two_mul_le_offsetPrimeCount hm1
  have hselb_mul := mul_le_mul_of_nonneg_left hselb
    (by positivity : 0 ≤ 2 * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2)
  linarith

/-! ## 4. Linear Fourth-Moment Totient Sum & Unconditional $O(X^3)$ / $O(X)$ Dispersion Bounds -/

private lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    ∏ x ∈ s, (1 + f x) = ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, ih, powerset_insert, sum_union]
    · have himg :
          ∑ t ∈ s.powerset.image (insert a), ∏ x ∈ t, f x =
            f a * ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
        rw [sum_image, mul_sum]
        · refine sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun hmem => has ((mem_powerset.mp ht) hmem)
          rw [prod_insert hat]
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha₁ : a ∉ t₁ := fun h => has ((mem_powerset.mp ht₁) h)
          have ha₂ : a ∉ t₂ := fun h => has ((mem_powerset.mp ht₂) h)
          have h1 : (insert a t₁).erase a = (insert a t₂).erase a := congrArg (fun u => u.erase a) heq
          rwa [erase_insert ha₁, erase_insert ha₂] at h1
      rw [himg]
      ring
    · rw [disjoint_left]
      intro t ht1 ht2
      have hat : a ∉ t := fun h => has ((mem_powerset.mp ht1) h)
      rcases mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact hat (mem_insert_self a u)

private noncomputable def totientFourthExcess (p : ℕ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 - 1

private lemma totientFourthExcess_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ totientFourthExcess p := by
  unfold totientFourthExcess
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h4 : (1 : ℝ) ^ 4 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 :=
    pow_le_pow_left₀ zero_le_one h1 4
  linarith

private lemma two_mul_div_totient_pow_four_eq {m : ℕ} (hm : 1 ≤ m) :
    (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 =
      16 * ∏ p ∈ m.primeFactors.erase 2, (1 + totientFourthExcess p) := by
  have h2m_pos : 1 ≤ 2 * m := by omega
  have htot : (((2 * m).totient : ℕ) : ℝ) =
      ((2 * m : ℕ) : ℝ) * ∏ p ∈ (2 * m).primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (2 * m))
  have htot_pos : (0 : ℝ) < ((2 * m).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr h2m_pos
  have hratio : ((2 * m : ℕ) : ℝ) / (2 * m).totient =
      ∏ p ∈ (2 * m).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hprod_inv :
        (∏ p ∈ (2 * m).primeFactors, ((1 : ℝ) - 1 / (p : ℝ))) *
          (∏ p ∈ (2 * m).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun p hp => ?_
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp_ne, hp1_ne]
    rw [div_eq_iff htot_pos.ne', htot]
    calc
      ((2 * m : ℕ) : ℝ)
          = ((2 * m : ℕ) : ℝ) *
              ((∏ p ∈ (2 * m).primeFactors, ((1 : ℝ) - 1 / (p : ℝ))) *
                (∏ p ∈ (2 * m).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))) := by
            rw [hprod_inv, mul_one]
      _ = (∏ p ∈ (2 * m).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
            (((2 * m : ℕ) : ℝ) * ∏ p ∈ (2 * m).primeFactors, ((1 : ℝ) - 1 / (p : ℝ))) := by
            ring
  have hpf_eq : (2 * m).primeFactors = insert 2 (m.primeFactors.erase 2) := by
    ext p
    simp only [Nat.mem_primeFactors, mem_insert, mem_erase]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · refine Or.inr ⟨hp2, hp, ?_, by omega⟩
        rcases hp.dvd_mul.mp hdvd with h2 | hm_dvd
        · exfalso; exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
        · exact hm_dvd
    · rintro (rfl | ⟨_, hp, hdvd, _⟩)
      · exact ⟨Nat.prime_two, dvd_mul_right 2 m, by omega⟩
      · exact ⟨hp, dvd_mul_of_dvd_right hdvd 2, by omega⟩
  have h2_not : 2 ∉ m.primeFactors.erase 2 := by simp
  rw [hratio, hpf_eq, prod_insert h2_not, mul_pow]
  have hpow4 : ∀ S : Finset ℕ,
      (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ^ 4 =
        ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q T hqT ih => rw [prod_insert hqT, mul_pow, ih, prod_insert hqT]
  rw [hpow4 (m.primeFactors.erase 2)]
  have h2_val : (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ 4 = 16 := by norm_num
  rw [h2_val]
  refine congrArg (16 * ·) (Finset.prod_congr rfl fun p _ => ?_)
  unfold totientFourthExcess
  ring

private lemma totientFourthExcess_div_le_telescoping {p : ℕ} (hp : 5 ≤ p) :
    totientFourthExcess p / (p : ℝ) ≤
      4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
  unfold totientFourthExcess
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hlhs : (((p : ℝ) / ((p : ℝ) - 1)) ^ 4 - 1) / (p : ℝ) =
      ((p : ℝ) ^ 4 - ((p : ℝ) - 1) ^ 4) / ((p : ℝ) * ((p : ℝ) - 1) ^ 4) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  have hrhs : 4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) =
      4 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
    field_simp [hp1_pos.ne', hp2_pos.ne']
    ring
  rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hident :
      4 * ((p : ℝ) * ((p : ℝ) - 1) ^ 4) -
        ((p : ℝ) ^ 4 - ((p : ℝ) - 1) ^ 4) * (((p : ℝ) - 2) * ((p : ℝ) - 1)) =
      ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 2 * ((p : ℝ) - 2) + 5 * (p : ℝ) - 2) := by
    ring
  have hpos_poly : 0 ≤ ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 2 * ((p : ℝ) - 2) + 5 * (p : ℝ) - 2) := by
    have hfac2 : 0 ≤ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 2) + 5 * (p : ℝ) - 2 := by
      have : 0 ≤ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    exact mul_nonneg (by linarith) hfac2
  linarith

private lemma sum_Icc_five_telescoping_le (N : ℕ) :
    ∑ n ∈ Icc 5 N, 4 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) ≤ (4 / 3 : ℝ) := by
  induction N with
  | zero => simp; norm_num
  | succ k ih =>
    by_cases hk4 : k < 4
    · have hemp : Icc 5 (k + 1) = ∅ := Icc_eq_empty (by omega)
      rw [hemp, sum_empty]
      norm_num
    · have hk_ge4 : 4 ≤ k := by omega
      by_cases hk_eq4 : k = 4
      · subst hk_eq4
        have hsing : Icc 5 5 = {5} := by decide
        rw [hsing, sum_singleton]
        norm_num
      · have hk5 : 5 ≤ k := by omega
        -- Direct telescoping induction via `(4/3 - 4/(k - 1))`!
        clear ih
        have hstrong : ∀ m : ℕ, 5 ≤ m →
            ∑ n ∈ Icc 5 m, 4 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
              (4 / 3 : ℝ) - 4 / ((m : ℝ) - 1) := by
          intro m hm5
          induction m, hm5 using Nat.le_induction with
          | base =>
            have hsing : Icc 5 5 = {5} := by decide
            rw [hsing, sum_singleton]
            norm_num
          | succ j hj5 ihj =>
            have hsplit : Icc 5 (j + 1) = insert (j + 1) (Icc 5 j) := by
              ext x
              simp only [mem_Icc, mem_insert]
              omega
            have hnot : j + 1 ∉ Icc 5 j := by simp [mem_Icc]
            rw [hsplit, sum_insert hnot, ihj]
            push_cast
            have hjR : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj5
            have h1 : (j : ℝ) + 1 - 2 = (j : ℝ) - 1 := by ring
            rw [h1]
            ring
        rw [hstrong (k + 1) (by omega)]
        have hpos : (0 : ℝ) ≤ 4 / (((k + 1 : ℕ) : ℝ) - 1) := by
          have hkR : (5 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k + 1)
          exact div_nonneg (by norm_num) (by linarith)
        linarith

/-- **Unconditional Linear Fourth-Moment Singular-Series Bound**:
for every `N : ℕ`,
`∑_{m ∈ Icc 1 N} ((2 * m) / φ(2 * m))^4 ≤ (452 / 3) * N`. -/
theorem sum_two_mul_div_totient_pow_four_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 ≤ (452 / 3 : ℝ) * (N : ℝ) := by
  classical
  let P_N : Finset ℕ := (Icc 3 N).filter Nat.Prime
  have hP_prime : ∀ p ∈ P_N, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have hP_ge3 : ∀ p ∈ P_N, 3 ≤ p := fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1
  have hg_nn : ∀ T ∈ P_N.powerset, 0 ≤ ∏ p ∈ T, totientFourthExcess p := by
    intro T hT
    refine prod_nonneg fun p hp => ?_
    have hpP : p ∈ P_N := (mem_powerset.mp hT) hp
    exact totientFourthExcess_nonneg (by have := hP_ge3 p hpP; omega)
  -- Pointwise expansion and embedding into `P_N.powerset` for each `m ∈ Icc 1 N`.
  have hpt : ∀ m ∈ Icc 1 N,
      (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 ≤
        16 * ∑ T ∈ P_N.powerset,
          if (∏ p ∈ T, p) ∣ m then ∏ p ∈ T, totientFourthExcess p else 0 := by
    intro m hm
    rcases mem_Icc.mp hm with ⟨hm1, hmN⟩
    rw [two_mul_div_totient_pow_four_eq hm1, prod_one_add_eq_sum_powerset]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let S_m := m.primeFactors.erase 2
    have hSm_sub : S_m ⊆ P_N := by
      intro p hp
      rcases mem_erase.mp hp with ⟨hp_ne2, hpf⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hdvd := Nat.dvd_of_mem_primeFactors hpf
      have hp_le : p ≤ N := (Nat.le_of_dvd hm1 hdvd).trans hmN
      have hp_ge2 := hpr.two_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hp_le⟩, hpr⟩
    have hpow_sub : S_m.powerset ⊆ P_N.powerset := powerset_mono.mpr hSm_sub
    have hdvd_of_mem : ∀ T ∈ S_m.powerset, (∏ p ∈ T, p) ∣ m := by
      intro T hT
      have hT_pf : T ⊆ m.primeFactors := (mem_powerset.mp hT).trans (erase_subset 2 m.primeFactors)
      exact (prod_dvd_prod_of_subset T m.primeFactors id hT_pf).trans (Nat.prod_primeFactors_dvd m)
    calc
      ∑ T ∈ S_m.powerset, ∏ p ∈ T, totientFourthExcess p
          = ∑ T ∈ S_m.powerset,
              (if (∏ p ∈ T, p) ∣ m then ∏ p ∈ T, totientFourthExcess p else 0) := by
            refine sum_congr rfl fun T hT => ?_
            simp [hdvd_of_mem T hT]
      _ ≤ ∑ T ∈ P_N.powerset,
            (if (∏ p ∈ T, p) ∣ m then ∏ p ∈ T, totientFourthExcess p else 0) := by
            refine sum_le_sum_of_subset_of_nonneg hpow_sub fun T hT _ => ?_
            split_ifs
            · exact hg_nn T hT
            · exact le_rfl
  -- Sum over `m ∈ Icc 1 N` and swap with `T ∈ P_N.powerset`.
  have hswap :
      ∑ m ∈ Icc 1 N, (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 ≤
        16 * (N : ℝ) * ∏ p ∈ P_N, (1 + totientFourthExcess p / (p : ℝ)) := by
    calc
      ∑ m ∈ Icc 1 N, (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4
          ≤ ∑ m ∈ Icc 1 N,
              (16 * ∑ T ∈ P_N.powerset,
                if (∏ p ∈ T, p) ∣ m then ∏ p ∈ T, totientFourthExcess p else 0) :=
            sum_le_sum hpt
      _ = 16 * ∑ T ∈ P_N.powerset,
            (∏ p ∈ T, totientFourthExcess p) *
              (((Icc 1 N).filter (fun m => (∏ p ∈ T, p) ∣ m)).card : ℝ) := by
            rw [← mul_sum, sum_comm]
            congr 1
            refine sum_congr rfl fun T _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 16 * ∑ T ∈ P_N.powerset,
            (∏ p ∈ T, totientFourthExcess p) * ((N : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun T hT => ?_) (by norm_num)
            refine mul_le_mul_of_nonneg_left ?_ (hg_nn T hT)
            set d : ℕ := ∏ p ∈ T, p
            have hd_pos : 0 < d := prod_pos fun p hp =>
              (hP_prime p ((mem_powerset.mp hT) hp)).pos
            have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
            -- Map `{m ∈ Icc 1 N | d ∣ m}` injectively into `Icc 1 (N / d)` via `m ↦ m / d`.
            have hcard_le : ((Icc 1 N).filter (fun m => d ∣ m)).card ≤ N / d := by
              have himg : ((Icc 1 N).filter (fun m => d ∣ m)).image (fun m => m / d) ⊆
                  Icc 1 (N / d) := by
                intro q hq
                rcases mem_image.mp hq with ⟨m, hm, rfl⟩
                rcases mem_filter.mp hm with ⟨hmI, hdvd⟩
                rcases mem_Icc.mp hmI with ⟨hm1, hmN⟩
                have hdm : d ≤ m := Nat.le_of_dvd hm1 hdvd
                exact mem_Icc.mpr ⟨Nat.div_pos hdm hd_pos, Nat.div_le_div_right hmN⟩
              have hinj : Set.InjOn (fun m => m / d)
                  (((Icc 1 N).filter (fun m => d ∣ m)) : Set ℕ) := by
                intro m₁ hm₁ m₂ hm₂ heq
                have hd₁ : d ∣ m₁ := (mem_filter.mp hm₁).2
                have hd₂ : d ∣ m₂ := (mem_filter.mp hm₂).2
                dsimp only at heq
                rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
              have hc1 := card_le_card himg
              rw [card_image_of_injOn hinj] at hc1
              have hcard_Icc : (Icc 1 (N / d)).card = N / d := by simp
              exact hc1.trans_eq hcard_Icc
            rw [le_div_iff₀ hdR_pos]
            have hnat : ((Icc 1 N).filter (fun m => d ∣ m)).card * d ≤ N :=
              (Nat.mul_le_mul_right d hcard_le).trans (Nat.div_mul_le_self N d)
            exact_mod_cast hnat
      _ = 16 * (N : ℝ) * ∑ T ∈ P_N.powerset, ∏ p ∈ T, (totientFourthExcess p / (p : ℝ)) := by
            rw [mul_assoc]
            congr 1
            rw [mul_sum]
            refine sum_congr rfl fun T _ => ?_
            rw [Nat.cast_prod, prod_div_distrib]
            ring
      _ = 16 * (N : ℝ) * ∏ p ∈ P_N, (1 + totientFourthExcess p / (p : ℝ)) := by
            rw [prod_one_add_eq_sum_powerset]
  -- Bound the Euler product `∏ p ∈ P_N, (1 + g(p) / p) ≤ (113 / 48) * 4`.
  let P5_N : Finset ℕ := (Icc 5 N).filter Nat.Prime
  have h3_not_mem : 3 ∉ P5_N := by simp [P5_N, mem_filter, mem_Icc]
  have hval3 : 1 + totientFourthExcess 3 / ((3 : ℕ) : ℝ) = (113 / 48 : ℝ) := by
    unfold totientFourthExcess; norm_num
  have hprod_P5 :
      ∏ p ∈ P5_N, (1 + totientFourthExcess p / (p : ℝ)) ≤ 4 := by
    have hprod_exp :
        ∏ p ∈ P5_N, (1 + totientFourthExcess p / (p : ℝ)) ≤
          Real.exp (∑ p ∈ P5_N, 4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by
      have hgen : ∀ S : Finset ℕ, S ⊆ P5_N →
          0 ≤ ∏ p ∈ S, (1 + totientFourthExcess p / (p : ℝ)) ∧
          ∏ p ∈ S, (1 + totientFourthExcess p / (p : ℝ)) ≤
            Real.exp (∑ p ∈ S, 4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hpS ih =>
          intro hsubS
          have hp_mem : p ∈ P5_N := hsubS (mem_insert_self p S)
          have hS_sub : S ⊆ P5_N := fun x hx => hsubS (mem_insert_of_mem hx)
          rcases ih hS_sub with ⟨hS_nn, hS_le⟩
          have hp5 : 5 ≤ p := (mem_Icc.mp (mem_filter.mp hp_mem).1).1
          have hg0 := totientFourthExcess_nonneg (by omega : 2 ≤ p)
          have hfp_nn : 0 ≤ 1 + totientFourthExcess p / (p : ℝ) := by
            have := div_nonneg hg0 (Nat.cast_nonneg p); linarith
          have hfp_le : 1 + totientFourthExcess p / (p : ℝ) ≤
              Real.exp (4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by
            have htele := totientFourthExcess_div_le_telescoping hp5
            exact (by linarith : 1 + totientFourthExcess p / (p : ℝ) ≤
              4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) + 1).trans (Real.add_one_le_exp _)
          rw [prod_insert hpS, sum_insert hpS, Real.exp_add]
          exact ⟨mul_nonneg hfp_nn hS_nn,
            mul_le_mul hfp_le hS_le hS_nn (Real.exp_pos _).le⟩
      exact (hgen P5_N (Subset.refl P5_N)).2
    have hsum_le :
        ∑ p ∈ P5_N, 4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) ≤ (4 / 3 : ℝ) := by
      calc
        ∑ p ∈ P5_N, 4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))
            ≤ ∑ n ∈ Icc 5 N, 4 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := by
              refine sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (Icc 5 N)) ?_
              intro n hn _
              have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
              have hsub_nn : 0 ≤ 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
                rw [sub_nonneg]
                exact one_div_le_one_div_of_le (by linarith) (by linarith)
              linarith
        _ ≤ (4 / 3 : ℝ) := sum_Icc_five_telescoping_le N
    have hexp_le4 : Real.exp (4 / 3 : ℝ) ≤ 4 := by
      have h4_exp : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, ← Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ)),
          Real.log_pow, Nat.cast_ofNat]
      rw [h4_exp]
      exact Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
    exact hprod_exp.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp_le4)
  have hprod_P5_nn : 0 ≤ ∏ p ∈ P5_N, (1 + totientFourthExcess p / (p : ℝ)) := by
    refine prod_nonneg fun p hp => ?_
    have hp5 : 5 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hg0 := totientFourthExcess_nonneg (by omega : 2 ≤ p)
    have := div_nonneg hg0 (Nat.cast_nonneg p)
    linarith
  have hprod_le_insert :
      ∏ p ∈ P_N, (1 + totientFourthExcess p / (p : ℝ)) ≤
        (113 / 48 : ℝ) * ∏ p ∈ P5_N, (1 + totientFourthExcess p / (p : ℝ)) := by
    by_cases hN3 : 3 ≤ N
    · have hPN_eq : P_N = insert 3 P5_N := by
        ext p
        simp only [P_N, P5_N, mem_filter, mem_Icc, mem_insert]
        constructor
        · rintro ⟨⟨hp3, hpN⟩, hpr⟩
          by_cases hp_eq3 : p = 3
          · exact Or.inl hp_eq3
          · have hp_ne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hpr (by decide)
            exact Or.inr ⟨⟨by omega, hpN⟩, hpr⟩
        · rintro (rfl | ⟨⟨hp5, hpN⟩, hpr⟩)
          · exact ⟨⟨le_rfl, hN3⟩, by decide⟩
          · exact ⟨⟨by omega, hpN⟩, hpr⟩
      rw [hPN_eq, prod_insert h3_not_mem, hval3]
    · have hemp1 : P_N = ∅ := by
        ext p; simp only [P_N, mem_filter, mem_Icc, notMem_empty, iff_false]; omega
      have hemp2 : P5_N = ∅ := by
        ext p; simp only [P5_N, mem_filter, mem_Icc, notMem_empty, iff_false]; omega
      rw [hemp1, hemp2, prod_empty]
      norm_num
  have hprod_bound : ∏ p ∈ P_N, (1 + totientFourthExcess p / (p : ℝ)) ≤ (452 / 48 : ℝ) := by
    linarith
  have hN_nn : (0 : ℝ) ≤ 16 * (N : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hprod_bound hN_nn
  linarith

/-- **Unconditional Scale-Invariant $O(X^3)$ Upper Bound on Even `oddVonMangoldt` Convolution
Squares**: coupling `weightedGoldbachConv_oddVonMangoldt_two_mul_le_selberg_linear` with
`sum_two_mul_div_totient_pow_four_le` eliminates all logarithmic factors and proves, for every
`1 ≤ X`,
`∑_{m ∈ Icc 1 (X - 1)} (weightedGoldbachConv oddVonMangoldt (2 * m))^2 ≤ 102000000 * X^3`. -/
theorem sum_even_weightedGoldbachConv_sq_le_cubic {X : ℕ} (hX : 1 ≤ X) :
    ∑ m ∈ Icc 1 (X - 1), (weightedGoldbachConv oddVonMangoldt (2 * m)) ^ 2 ≤
      102000000 * (X : ℝ) ^ 3 := by
  have hodd_nn : ∀ a, 0 ≤ oddVonMangoldt a := fun a => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hpt : ∀ m ∈ Icc 1 (X - 1),
      (weightedGoldbachConv oddVonMangoldt (2 * m)) ^ 2 ≤
        (668168 * (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 + 871200) * (X : ℝ) ^ 2 := by
    intro m hm
    have hconv_nn : 0 ≤ weightedGoldbachConv oddVonMangoldt (2 * m) := by
      unfold weightedGoldbachConv
      exact sum_nonneg fun a _ => mul_nonneg (hodd_nn a) (hodd_nn _)
    have hlin := weightedGoldbachConv_oddVonMangoldt_two_mul_le_selberg_linear hX hm
    have hsq := pow_le_pow_left₀ hconv_nn hlin 2
    set u : ℝ := (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 2
    have hcauchy : ((578 * u + 660) * (X : ℝ)) ^ 2 ≤
        (668168 * u ^ 2 + 871200) * (X : ℝ) ^ 2 := by
      have hdiff :
          (668168 * u ^ 2 + 871200) * (X : ℝ) ^ 2 - ((578 * u + 660) * (X : ℝ)) ^ 2 =
            ((578 * u - 660) * (X : ℝ)) ^ 2 := by
        ring
      nlinarith [sq_nonneg ((578 * u - 660) * (X : ℝ))]
    have hu2 : u ^ 2 = (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 := by
      dsimp [u]; ring
    rw [hu2] at hcauchy
    exact hsq.trans hcauchy
  have hsum_tot := sum_two_mul_div_totient_pow_four_le (X - 1)
  have hX1_le : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : X - 1 ≤ X)
  have hX1_nn : (0 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc
    ∑ m ∈ Icc 1 (X - 1), (weightedGoldbachConv oddVonMangoldt (2 * m)) ^ 2
        ≤ ∑ m ∈ Icc 1 (X - 1),
            (668168 * (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 + 871200) * (X : ℝ) ^ 2 :=
          sum_le_sum hpt
    _ = (668168 * (∑ m ∈ Icc 1 (X - 1), (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4) +
          871200 * (((Icc 1 (X - 1)).card : ℕ) : ℝ)) * (X : ℝ) ^ 2 := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
          ring
    _ ≤ (668168 * ((452 / 3 : ℝ) * (X : ℝ)) + 871200 * (X : ℝ)) * (X : ℝ) ^ 2 := by
          have hcard : (((Icc 1 (X - 1)).card : ℕ) : ℝ) ≤ (X : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : X - 1 + 1 - 1 ≤ X)
          have htot_X : ∑ m ∈ Icc 1 (X - 1), (((2 * m : ℕ) : ℝ) / (2 * m).totient) ^ 4 ≤
              (452 / 3 : ℝ) * (X : ℝ) :=
            hsum_tot.trans (mul_le_mul_of_nonneg_left hX1_le (by norm_num))
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (X : ℝ))
    _ ≤ 102000000 * (X : ℝ) ^ 3 := by
          have hXR_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
          nlinarith [sq_nonneg (X : ℝ)]

/-- **Unconditional Scale-Invariant $O(X^3)$ Bound on the Half-Spectrum Minor-Arc 4th Moment**
(eliminating the $\log X$ factor of Parseval): for every `1 ≤ X`, `X ≤ K`, and arbitrary
`𝓜 : Finset ℕ`,
`(1 / K) ∑_{r ∈ range K \ 𝓜} ‖expSum (2 * K) X oddVonMangoldt r‖^4 ≤ 102000000 * X^3`. -/
theorem halfSpectrum_minorArc_l4_le_cubic {K X : ℕ} (hX : 1 ≤ X) (hXK : X ≤ K)
    (𝓜 : Finset ℕ) :
    (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 ≤
      102000000 * (X : ℝ) ^ 3 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  have hsub :
      ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 ≤
        ∑ r ∈ range K, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
  have h1 :
      (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 ≤
        (1 / (K : ℝ)) * ∑ r ∈ range K, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 :=
    mul_le_mul_of_nonneg_left hsub (by positivity)
  have hodd_nn : ∀ a, 0 ≤ oddVonMangoldt a := fun a => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have h2 :
      ∑ m ∈ Icc 1 (X - 1), (truncatedGoldbachConv X oddVonMangoldt (2 * m)) ^ 2 ≤
        ∑ m ∈ Icc 1 (X - 1), (weightedGoldbachConv oddVonMangoldt (2 * m)) ^ 2 :=
    sum_le_sum fun m _ =>
      pow_le_pow_left₀ (truncatedGoldbachConv_nonneg hodd_nn (2 * m))
        (truncatedGoldbachConv_le_weightedGoldbachConv hodd_nn (2 * m)) 2
  exact (h1.trans_eq (halfSpectrum_l4_eq_sum_even_truncatedConv_sq hX hXK)).trans
    (h2.trans (sum_even_weightedGoldbachConv_sq_le_cubic hX))

/-- **Unconditional Scale-Invariant $O(X^3)$ Bound on Half-Spectrum Sine-Minus-Cosine Variance**:
for every `1 ≤ X ≤ K` and every half-period-invariant `𝓜`,
`∑_{m ∈ range K} (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m)^2 ≤ 102000000 * X^3`. -/
theorem sum_range_sq_signedMinorArcExcess_le_cubic {K X : ℕ} (hX : 1 ≤ X) (hXK : X ≤ K)
    {𝓜 : Finset ℕ} (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜)) :
    ∑ m ∈ range K, (signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m) ^ 2 ≤
      102000000 * (X : ℝ) ^ 3 :=
  (sum_range_sq_signedMinorArcExcess_le_halfSpectrum_l4 (lt_of_lt_of_le hX hXK) X hper).trans
    (halfSpectrum_minorArc_l4_le_cubic hX hXK 𝓜)

/-- **100% Unconditional Half-Spectrum Variance & Scale-Invariant $O(X)$ Dispersion Bound on
`dyadicGoldbachFailures X` (`X ≥ 2048`, Zero Unproved Hypotheses)**:
combining the unconditional dyadic parity major-arc margin
`arcMainTerm_parity_dyadic_unconditional_margin` (`μ = X / 12` for all `X ≥ 2048`), the exact
half-spectrum variance equality `sum_range_sq_signedMinorArcExcess_concreteMajorArcs_eq_halfSpectrum_l4`,
and the Selberg $\Lambda^2$ cubic dispersion bound `halfSpectrum_minorArc_l4_le_cubic` proves:
1. `|dyadicGoldbachFailures X| * (X / 12)^2 ≤
     ∑_{m ∈ range X} (signedMinorArcExcess (2 * X) X oddVonMangoldt (concreteMajorArcs (2 * X) 2 0) m)^2`,
2. `|dyadicGoldbachFailures X| ≤ 144 * 102000000 * X` (scale-invariant $O(X)$ with zero $\log X$
   loss and zero unproved AP hypotheses!). -/
theorem card_dyadicGoldbachFailures_unconditional_linear_bound {X : ℕ} (hX : 2048 ≤ X) :
    ((dyadicGoldbachFailures X).card : ℝ) * ((1 / 12 : ℝ) * (X : ℝ)) ^ 2 ≤
        ∑ m ∈ range X,
          (signedMinorArcExcess (2 * X) X oddVonMangoldt
            (concreteMajorArcs (2 * X) 2 0) m) ^ 2 ∧
      ((dyadicGoldbachFailures X).card : ℝ) ≤ 14688000000 * (X : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : 0 < X := by omega
  have h2X_pos : 0 < 2 * X := by omega
  have hM_eq : concreteMajorArcs (2 * X) 2 0 = {0, X} := by
    have htriples : majorArcTriples 2 0 = {(1, 0, 0), (2, 1, 0)} := by
      ext ⟨q, a, h⟩
      rw [mem_majorArcTriples]
      dsimp only
      have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
      rw [hdiv2]
      simp only [mem_filter, mem_insert, mem_singleton, mem_range, mem_Icc,
        Nat.cast_zero, neg_zero, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, _⟩, ⟨ha_lt, ha_cop⟩, ⟨hh_lo, hh_hi⟩⟩
        · exact Or.inl ⟨rfl, by omega, by omega⟩
        · have ha_ne0 : a ≠ 0 := by
            intro h0; subst h0; norm_num at ha_cop
          exact Or.inr ⟨rfl, by omega, by omega⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨Or.inl rfl, squarefree_one⟩, ⟨by omega, by decide⟩, ⟨le_rfl, le_rfl⟩⟩
        · exact ⟨⟨Or.inr rfl, Nat.prime_two.squarefree⟩, ⟨by omega, by decide⟩, ⟨le_rfl, le_rfl⟩⟩
    unfold concreteMajorArcs
    rw [htriples]
    ext r
    simp only [image_insert, image_singleton, mem_insert, mem_singleton, majorArcFreq, modNat]
    have h1 : (((0 * (2 * X / 1) : ℕ) : ℤ) + 0) % ((2 * X : ℕ) : ℤ) = 0 := by simp
    have hdiv : 2 * X / 2 = X := Nat.mul_div_right X (by decide : 0 < 2)
    have h2 : (((1 * (2 * X / 2) : ℕ) : ℤ) + 0) % ((2 * X : ℕ) : ℤ) = (X : ℤ) := by
      rw [hdiv, one_mul, add_zero]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg X) (by exact_mod_cast (by omega : X < 2 * X))
    rw [h1, h2]
    simp
  have hper : ∀ r < X,
      (r ∈ concreteMajorArcs (2 * X) 2 0 ↔ r + X ∈ concreteMajorArcs (2 * X) 2 0) := by
    intro r hr
    rw [hM_eq]
    simp only [mem_insert, mem_singleton]
    omega
  have hsym : ∀ r ∈ Icc 1 (X - 1),
      (r ∈ concreteMajorArcs (2 * X) 2 0 ↔ X - r ∈ concreteMajorArcs (2 * X) 2 0) := by
    intro r hr
    rcases mem_Icc.mp hr with ⟨hr1, hrX1⟩
    rw [hM_eq]
    simp only [mem_insert, mem_singleton]
    omega
  have hsub : concreteMajorArcs (2 * X) 2 0 ⊆ range (2 * X) :=
    concreteMajorArcs_subset_range h2X_pos
  have hμ_nn : (0 : ℝ) ≤ (1 / 12 : ℝ) * (X : ℝ) := by positivity
  have hfail := card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4 hX1 (le_refl (2 * X)) hsub hμ_nn
    (fun N hNIoc _ hEven => arcMainTerm_parity_dyadic_unconditional_margin hX N hNIoc hEven)
  rw [← halfSpectrum_minorArc_l4_eq_fullSpectrum_minorArc_l4 hX_pos X hper,
    ← sum_range_sq_signedMinorArcExcess_eq_halfSpectrum_l4 hX_pos X hper hsym] at hfail
  refine ⟨hfail, ?_⟩
  have hcub := sum_range_sq_signedMinorArcExcess_le_cubic hX1 (le_refl X) hper
  have hcomb := hfail.trans hcub
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  have hXR_sq_pos : (0 : ℝ) < (X : ℝ) ^ 2 := sq_pos_of_pos hXR_pos
  have hmul_le :
      (((dyadicGoldbachFailures X).card : ℝ) * (1 / 144 : ℝ)) * (X : ℝ) ^ 2 ≤
        (102000000 * (X : ℝ)) * (X : ℝ) ^ 2 := by
    linarith [show ((dyadicGoldbachFailures X).card : ℝ) * ((1 / 12 : ℝ) * (X : ℝ)) ^ 2 =
        (((dyadicGoldbachFailures X).card : ℝ) * (1 / 144 : ℝ)) * (X : ℝ) ^ 2 by ring,
      show 102000000 * (X : ℝ) ^ 3 = (102000000 * (X : ℝ)) * (X : ℝ) ^ 2 by ring]
  have hdiv := le_of_mul_le_mul_right hmul_le hXR_sq_pos
  linarith

end TruthMines.GoldbachConjecture
