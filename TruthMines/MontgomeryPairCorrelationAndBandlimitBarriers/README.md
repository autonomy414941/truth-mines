# Montgomery's Pair Correlation Conjecture, Simple Zeros, and Bandlimit Barriers

Pure-kernel Lean 4 formalization of **Montgomery's Pair Correlation Conjecture** for critical-line zeros of `riemannZeta`, non-weakening three-regime interval equivalences, closed-form parabolic quintic simple-zero proportion sharpening (`2848 / 4235 > 2 / 3`), universal Boas–Kac / Neyman–Pearson `[-1, 1]` bandlimit barriers, and Goldston–Montgomery short-interval prime variance laws with bandlimit indeterminacy.

## Contents

1. **GUE Pair Kernel & General/Positive-Interval Equivalence**
   ([`GueKernelAndIntervalEquivalence.lean`](GueKernelAndIntervalEquivalence.lean)):
   - Pure-kernel `analyticOrderNatAt` multiplicity for critical-line ordinates `1/2 + iγ` and local finiteness on compact intervals.
   - Exact Fejér tent Fourier cosine transform $\int_{-1}^1 (1 - |\alpha|) \cos(2\pi \alpha u)\,d\alpha = \operatorname{sinc}(\pi u)^2$, strict positivity of $\int_\alpha^\beta (1 - \operatorname{sinc}(\pi u)^2)\,du$, and implication of arbitrarily small normalized zero gaps ($\mu^- = 0$).
   - Non-weakening three-regime equivalence (`general_interval_pair_correlation_iff_three_regimes`): general-interval GUE convergence holds iff positive-interval GUE holds, diagonal multiplicities satisfy essential simplicity ($R_T(0,0) \to 1$, implying $100\%$ simple zeros), and microscopic off-diagonal mass vanishes in $(0, \delta]$.
   - Two separation barriers (`uniform_double_multiplicity_separates_general_from_positive`, `microscopic_doublet_separates_general_from_positive_and_simple`).
2. **Parabolic Quintic Simple-Zero Kernel**
   ([`ParabolicQuinticSimpleZeroKernel.lean`](ParabolicQuinticSimpleZeroKernel.lean)):
   - Bandlimited positivity simple-zero transfer (`bandlimited_positivity_simple_zero_lower_bound`).
   - Fejér tent baseline `B(fejerTent) = 4 / 3` (`2 / 3` simple-zero proportion).
   - Closed-form rational parabolic quintic autocorrelation kernel `parabolicQuinticHat` (`-(24/605)|α|⁵ + (96/121)|α|³ - (12/11)α² - (81/121)|α| + 609/605` on `[-1, 1]`) with exact squared Fourier cosine transform on `ℝ` and `B = 5622 / 4235 < 4 / 3`, sharpening the simple-zero bound to `2848 / 4235 ≈ 0.672491 > 2 / 3`.
3. **Fejér Sampling Engine & Universal `[-1, 1]` Bandlimit Barriers**
   ([`FejerSamplingAndBandlimitBarriers.lean`](FejerSamplingAndBandlimitBarriers.lean)):
   - One-period Fejér cosine sampling concentration (`tendsto_integral_mul_fejerCosineKernel`).
   - Boas–Kac peak inequality (`1 ≤ gHat 0`) for every continuous even `[-1, 1]`-bandlimited non-negative kernel with `g(0) = 1`.
   - Two-tier Neyman–Pearson barriers: `B(gHat) ≥ 9 / 8` (`2 - B ≤ 7 / 8 < 1`) whenever `|gHat α| ≤ gHat 0`, and `B(gHat) ≥ 5 / 4` (`2 - B ≤ 3 / 4 < 1`) whenever `0 ≤ gHat α ≤ gHat 0`.
4. **Goldston–Montgomery Short-Interval Prime Variance & Bandlimit Indeterminacy**
   ([`GoldstonMontgomeryPrimeVariance.lean`](GoldstonMontgomeryPrimeVariance.lean)):
   - Large-scale universality `V_κ(F) = 1 / (3 κ)` for all `κ ≥ 1` and all `F` agreeing with `|α|` on `[-1, 1]`.
   - Exact GUE short-interval law `V_κ(gueFormFactor) = 1 - κ + κ² / 3 → 1` (`κ → 0⁺`).
   - Bandlimit indeterminacy barrier (`goldstonMontgomeryVariance_bandlimit_indeterminacy_barrier`): `bandlimitCutoffForm` and `doubleTailRampForm` both agree with `|α|` on `[-1, 1]` yet strictly bracket `V_κ(gueFormFactor)` for every `0 < κ ≤ 1 / 2`.
5. **Frontier Registration**
   ([`Questions.lean`](Questions.lean)):
   - Registers `MontgomeryPositiveIntervalConjecture`, `MontgomeryGeneralIntervalConjecture`, `RiemannZetaSimpleZerosConjecture`, and three settled `@[open_question]` theorems under `#frontier`.
