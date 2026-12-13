# Strict Upper Bound on the Real Grothendieck Constant (`TruthMines.RealGrothendieckConstant`)

Let $K_G^{\mathbb{R}}$ (`realGrothendieckConstant`) denote the real Grothendieck constant — the infimum
of all $K \in \mathbb{R}$ (`IsRealGrothendieckBound K`) such that for every finite real matrix
$M \in \mathbb{R}^{m \times n}$, every finite-dimensional real Euclidean space `EuclideanSpace ℝ ι`
(`[Fintype ι]`, equivalently any real Hilbert space by finite-dimensional span), and all unit vectors
$x_1, \dots, x_m, y_1, \dots, y_n$ (`‖x i‖ = ‖y j‖ = 1`),

$$\left|\sum_{i=1}^m \sum_{j=1}^n M_{i,j}\,\langle x_i, y_j\rangle\right|
  \;\le\; K \sup_{|\varepsilon_i| = |\delta_j| = 1} \left|\sum_{i=1}^m \sum_{j=1}^n M_{i,j}\,\varepsilon_i\,\delta_j\right|$$

(where the right-hand sign supremum `signOpt M` coincides with the multilinear box supremum over
$[-1,1]^m \times [-1,1]^n$ by `abs_sum_le_signOpt_of_abs_le_one`).

This package establishes an unconditional, pure-kernel Lean 4 proof (`0 sorry`, `0 native_decide`,
standard 3 axioms `[propext, Classical.choice, Quot.sound]` only) across 104 modules that

$$K_G^{\mathbb{R}} \;<\; \frac{1779685}{1000000} \;=\; 1.779685 \;<\; \frac{1779688}{1000000} \;=\; 1.779688.$$

This strictly improves Krivine's classical arcsin bound $\frac{\pi}{2\ln(1+\sqrt{2})} \approx 1.782213978$,
Braverman–Makarychev–Makarychev–Naor ($K_G^{\mathbb{R}} < \frac{\pi}{2\ln(1+\sqrt{2})} - \varepsilon_0$),
Bo Peng's October 2026 computer-assisted bound $\frac{44496791}{25000000} = 1.77987164$
([arXiv:2610.24417](https://arxiv.org/abs/2610.24417)), and Ali Uyar's 2026 outward-rounded Arb/rational
certificate $1.779706143292$ ([doi:10.5281/zenodo.24852153](https://doi.org/10.5281/zenodo.24852153),
[project summary](https://aliuyar.dev/math/real-grothendieck-constant-bounds/)).

## Main Theorems

All headline theorems are exported by
`TruthMines/RealGrothendieckConstant/CubicHyperplaneMixtureUpperBound.lean` and registered in
`#frontier` via `TruthMines/RealGrothendieckConstant/Questions.lean`:

- `realGrothendieckConstant_lt_1779685_div_1000000` and
  `realGrothendieckConstant_lt_1779688_div_1000000`:
  $$K_G^{\mathbb{R}} < \frac{1779685}{1000000} < \frac{1779688}{1000000}.$$
- `realGrothendieckConstant_lt_uyar` and `realGrothendieckConstant_lt_peng`:
  $$K_G^{\mathbb{R}} < \frac{1779706143292}{1000000000000} < \frac{44496791}{25000000}.$$
- `cTableApprox_head_surplus_ge` (`HeadContractionSoundness.lean`): certified `420`-mini-band
  `128`-bit (`2^{54}` / `2^{108}` fixed-point) polynomial head contraction proving
  $$c_{\mathrm{approx}}(1) - \sum_{m=2}^{2944} |c_{\mathrm{approx}}(m)| \;\ge\; \frac{88263153}{100000000} \;=\; 0.88263153.$$
- `head_l1_error_pengPreprocessorPoly_2943` (`CubicHyperplaneMixtureUpperBound.lean`) via
  `sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le` (`InnerWaveHermiteCertificate.lean`) and
  `sum_range_succ_abs_multiGaussianPolyCoeff_sub_le_odd_unnormalized` (`InnerWaveHermiteBounds.lean`):
  dimension-free $\ell^2 \to \ell^1\{1,\dots,2944\}$ head perturbation bound
  $$\sum_{m=1}^{2944} |c(m) - c_{\mathrm{approx}}(m)| \;\le\; \frac{\pi}{2}\,\varepsilon\,(2 + \varepsilon) \;\le\; \frac{123}{100000000} \;=\; 1.23 \times 10^{-6}$$
  at certified five-dimensional Hermite–Fourier $\ell^2$ error $\varepsilon = 39 \times 10^{-8}$.
- `tail_pengPreprocessorPoly_2943` (`PeriodicKernelTailBounds.lean`): certified odd-mode $\ell^1$
  series tail bound $\sum_{m \ge 2945} |c(m)| \le \frac{40}{10000000} = 4 \times 10^{-6}$ via
  near-$1$ fourth radial-angular derivative bounds on the unit circle (`r_0 = 1 - 10^{-7}`).

Combining these three budgets inside `realGrothendieckConstant_lt_of_mixtureBudgets`
(`MixtureBudgetTransfer.lean`) yields the certified denominator floor
$\Gamma_0 = \frac{88262625}{100000000} = 0.88262625$, satisfying
$\pi < 2 \times \frac{1779685}{1000000} \times \Gamma_0$.

## Architecture & Module Inventory

1. **Bilinear Duality, Gaussian Rounding, and Multi-Stream Mehler Series**
   - `Definitions.lean`, `SheppardHyperplane.lean`, `ArcsinSeriesAndKrivine.lean`,
     `KrivineUpperBound.lean`, `TensorFeatureTransfer.lean`, `MixtureBudgetTransfer.lean`:
     formal definition of `realGrothendieckConstant` over arbitrary real inner-product spaces,
     Sheppard's Gaussian hyperplane rounding identity
     $\mathbb{E}[\operatorname{sgn}\langle g, u\rangle \operatorname{sgn}\langle g, v\rangle] = \frac{2}{\pi}\arcsin\langle u, v\rangle$,
     Krivine's classic upper bound, sign-realizable majorant transfer (`IsSignRealizableKernel`),
     and `realGrothendieckConstant_lt_of_mixtureBudgets`.
   - `HermiteMehlerExpansion.lean`, `HermiteMehlerCompleteness.lean`, `MehlerKernelSeries.lean`,
     `ConditionalHermiteTransforms.lean`, `PolynomialHeadPropagation.lean`:
     orthonormal probabilists' Hermite basis, bivariate Mehler expansion, Fubini projection of
     5-stream Gaussian sign kernels onto 4D auxiliary Gaussian space, and odd-parity polynomial
     Mehler coefficient propagation.

2. **Doubly-Periodic Shift Kernel and Radial-Angular Series Tail Certificate**
   - `DoublyPeriodicKernel.lean`, `ComplexGaussianDensityBounds.lean`,
     `CircleParsevalAndChainRule.lean`, `PeriodicWaveMomentBounds.lean`,
     `PeriodicWaveSobolevBounds.lean`, `OuterSmoothedJetBounds.lean`,
     `SmoothedMixedEnergyBounds.lean`, `FourierTailBounds.lean`:
     exact rational $8\pi$-outer / $16\pi$-inner doubly-periodic shift kernel
     `doublyPeriodicShift` paired with the degree-$81$ odd polynomial `pengPreprocessorPoly`,
     complex Gaussian holomorphic continuation, and fourth radial-angular derivative estimates.
   - `PeriodicKernelTailChecker.lean`, `PeriodicKernelTailCertificate.lean`,
     `PeriodicKernelTailBounds.lean`:
     pure-kernel (`decide +kernel`) arithmetic certificate and analytical bridge proving
     $\sum_{m \ge 2945} |c(m)| \le 4 \times 10^{-6}$.

3. **Pure-Kernel Codec, Overflow-Free SWAR Primitives, and Hermite–Fourier $\ell^2$ Certificates**
   - `HermiteTableCodec.lean`, `SignedKroneckerEngine.lean`, `SignedKroneckerDecoding.lean`,
     `HeadContractionEngine.lean`, `KroneckerPackingSoundness.lean`,
     `KroneckerTreeSoundness.lean`, `SwarButterflySoundness.lean`:
     `36`-bit biased (`+ 2^{35}`) factor codec for the rank-$104$ outer tables
     (`OuterEvenLeftFactorTable.lean`, `OuterOddLeftFactorTable.lean`, `OuterRightFactorTable.lean`)
     and $633$-harmonic inner wave tables (`InnerEven*HermiteTable.lean`,
     `InnerOdd*HermiteTable.lean`), guarded carry-safe parallel SWAR $\ell^1$ accumulators
     (`swarSumAbs_sound`), $O(\log L)$ butterfly stride expansion
     (`applyStrideSteps_mkExpandStrideSteps_eq`), unsigned-biased modular Cauchy convolution
     (`biasedRadixMul_limb_eq`), and balanced signed radix-$2^w$ decoding
     (`signedDecodePow2_eq`, `signedDecodeTree_eq_signedDecodePow2`).
   - `OuterHermiteProfileBounds.lean`, `OuterHermiteProfileEngine.lean`,
     `OuterHermiteWitnessTables.lean`, `OuterHermiteSymmetryCore.lean`,
     `OuterHermite*Checker.lean` (`11` checkers including `OuterHermiteColNormChecker.lean` and
     the split symmetry checkers), `OuterHermiteFactorSoundness.lean`,
     `OuterHermiteFourierCertificate.lean`:
     Turán quadratic Lyapunov stability, Kummer `erf` tail bounds, direct `Nat` column/row $\ell^1$
     and Gershgorin Gram matrix certificates on the $633 \times 104$ factor tables, and full
     outer Hermite–Fourier $\ell^2$ error bound.
   - `InnerWaveHermiteBounds.lean`, `InnerWaveHermiteEngine.lean`, `InnerWaveStageFastEngine.lean`,
     `InnerWaveGaussTables.lean`, `InnerWaveWitnessTables.lean`, `InnerWave*Checker.lean`
     (`17` checkers across Gaussian, carrier-norm, and `14` `32`-mode sub-band stages),
     `InnerWaveHermiteCertificate.lean`:
     windowed $20$-periodic Gaussian plane-wave Bessel bounds and full 5D Hermite–Fourier table
     approximation theorem `sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le`
     ($\sum \|h - \tilde{h}\|_2^2 \le (39 \times 10^{-8})^2$).

4. **Zero-Cache `128`-Bit `420`-Mini-Band Head Contraction and Final Synthesis**
   - `HeadContractionFastEngine.lean`, `HeadContractionSuperRankCore.lean`,
     `HeadContractionSuperRankLemmas.lean`, `HeadContractionSuperRankEngine.lean`,
     `HeadContraction*Checker.lean` (`14` spectral carrier checkers covering `420` upper-triangle
     mini-bands), `HeadContractionAssemblyChecker.lean`, `HeadContractionSoundness.lean`:
     primitive `reduce_nat` unrolled `16`-pair Stage-Two accumulations and branch-free monus
     `104`-leaf Stage-Three inner-product binary trees (`computeMiniBandSuperRank_eq`),
     bit-sliced $4$-bit Hadamard products, `128`-bit (`2^{54}` / `2^{108}` fixed-point) modular
     quartic convolution, progressive `64`-step active-limb shrinking, certified weighted outer
     $\ell^1$ row-norm error propagation (`outerWeightedNorms_ok`), strict slot-headroom bound
     $|\text{totalCoeff}_k| < 2^{127}$ guaranteeing wrap-free balanced signed radix-$2^{128}$
     recovery (`globalHeadSurplus128_ok`), and `cTableApprox_head_surplus_ge`.
   - `CubicHyperplaneMixtureUpperBound.lean`, `Questions.lean`:
     unconditional synthesis of $K_G^{\mathbb{R}} < \frac{1779685}{1000000}$ and `#frontier`
     registration.

## Prior Work & Attribution

- **Alexandre Grothendieck**, *Résumé de la théorie métrique des produits tensoriels topologiques*,
  *Boletim da Sociedade de Matemática de São Paulo* **8** (1953), 1–79.
- **Jean-Louis Krivine**, *Constantes de Grothendieck et fonctions de type positif sur les sphères*,
  *Advances in Mathematics* **31** (1979), 16–30 (`< \pi / (2 \ln(1 + \sqrt{2})) \approx 1.782213978`).
- **Mark Braverman, Konstantin Makarychev, Yury Makarychev, and Assaf Naor**,
  *The Grothendieck constant is strictly smaller than Krivine's bound*, *Forum of Mathematics, Pi*
  **1** (2013), e4.
- **Steven Heilman, Chris Jones, and Giulio Malavolta**, *Primal/Dual Method for the Grothendieck
  Constant*, [arXiv:2610.10477](https://arxiv.org/abs/2610.10477) (2026):
  $1.773 \le K_G^{\mathbb{R}} \le 1.7799$.
- **Bo Peng**, *Certified Fourier rounding for the real Grothendieck inequality*,
  [arXiv:2610.24417](https://arxiv.org/abs/2610.24417) (Oct 17, 2026):
  $K_G^{\mathbb{R}} < \frac{44496791}{25000000} = 1.77987164$.
- **Ali Uyar**, *Certified Two-Sided Bounds for the Real Grothendieck Constant: A Perturbed Degree-21
  Hermite Game, Localized High-Order Tail Estimates, and an Independent Radial Rounding Scheme*,
  Zenodo (Dec 2026), [doi:10.5281/zenodo.24852153](https://doi.org/10.5281/zenodo.24852153) and
  [project overview](https://aliuyar.dev/math/real-grothendieck-constant-bounds/):
  outward-rounded 384-bit Arb and rational certificate
  $1.77321150574 < \frac{100000000000000}{56394851756937} \le K_G^{\mathbb{R}} < 1.779706143292$.
