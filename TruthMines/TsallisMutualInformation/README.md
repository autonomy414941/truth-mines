# Order-1/2 Tsallis Mutual Information on the Binary Symmetric Channel (`TsallisMutualInformation`)

Targets **Conjecture 3.11** of A. Javanmard, V. Mirrokni, and D. P. Woodruff,
*A Proof of the Symmetric $q$-Stability Conjecture for Boolean Functions on $[1/2, 9]$*
([`arXiv:2612.11578`](https://arxiv.org/abs/2612.11578), Dec 2026): for every finite coordinate
set $\iota$, correlation $\rho \in [-1, 1]$, BSC crossover probability $d(\rho) = (1 - |\rho|)/2$,
binary order-$1/2$ Tsallis entropy $b(p) = 2(\sqrt{p} + \sqrt{1 - p} - 1)$, and **arbitrary-bias**
Boolean function $g : (\iota \to \mathrm{Bool}) \to \{0, 1\}$,

$$I_{1/2}^{\mathrm{Tsallis}}(g(X); Y) := b(\mathbb{E}[g]) - \mathbb{E}[b(T_\rho g)] \le b(1/2) - b(d(\rho)),$$

with strict equality for $0 < |\rho| < 1$ **if and only if** $g$ is a coordinate dictator or
anti-dictator.

## Literature Context vs. Verified Open-Regime Extensions

- **Previously established in literature**:
  - Balanced ($\mathbb{E}[g] = 1/2$) symmetric $q$-stability across $q \in [1/2, 9]$ and
    $|\rho| \le 1$ (`arXiv:2612.11578`, Theorems 1.1--1.3);
  - General-bias Courtade--Kumar Shannon mutual information ($q = 1$, Samorodnitsky 2016;
    `arXiv:2612.11578`, Theorem 3.3);
  - Arbitrary-bias Conjecture 3.11 in the high-correlation band $|\rho| \ge 9/10$
    (`arXiv:2612.11578`, Theorem 3.10 via Appendix A Proposition A.1).
- **Unconditionally verified open-regime extensions in this library (`0 sorry`, `0 native_decide`)**:
  1. **Unconditional High-Correlation Closure Across $|\rho| \in [81/100, 1]$ (Breaking Below $9/10$ All the Way to $1$)**
     (`NearOneTwoPt.lean`: `tsallisMI_band_81_100_to_1`, `tsallisMI_band_81_100_to_lt_1`):
     merges `HighCorrelation/VerifiedBands.lean` (`Glue.M0 .. Glue.M3`, $37/55$ pair data shards
     covering $|\rho| \in [81/100, R_{\mathrm{upper}}] \supset [81/100, 31/32]$) with the
     unconditional near-one geometric-mean closure across $|\rho| \in [24/25, 1]$
     (`tsallisMI_near_one_24_25_to_1_unconditional`), overlapping on $[24/25, 31/32]$ and proving
     two-way strict dictator/anti-dictator uniqueness (`<-> IsZeroOneDictator g`) for both Tsallis
     and Shannon mutual information across the entire interval $81/100 \le |\rho| < 1$.
  2. **Complete YTable-Free Polynomial Geometric-Mean Near-One Engine ($|\rho| \in [24/25, 1]$)**
     (`NearOne.lean`, `NearOneBase3.lean`, `NearOneCS.lean`, `NearOneTwoPtCheck.lean`,
     `NearOneTwoPtCert0..7.lean`, `NearOneTwoPtSound.lean`, `NearOneTwoPt.lean`):
     replaces the `5,695`-line ODE spline table with a single kernel-certified even degree-18
     polynomial profile `nearOnePolyProfile` and unconditionally discharges all three 12-band
     induction obligations:
     - `GmBase3NearOne`: 56 dyadic interval cells across all 7 monotone 3-bit orbits (`NearOneBase3.lean`);
     - `GmCSStepBand`: analytic even divided-difference small-step proof + 14,553 2D jet leaves (`NearOneCS.lean`);
     - `GmTwoPtBand`: 36,524 kernel-checked 3D `Ball`/`Jet` and desingularized `Iv` leaves across
       `NearOneTwoPtCert0..7.lean` (`8/8` shards compiled) + full real-analysis soundness
       `gmTwoPtBand_holds` (`NearOneTwoPtSound.lean`, `NearOneTwoPt.lean`).
  3. **Low-Correlation & Level-1 Stratified Arbitrary-Bias Closure**
     (`LowCorrelation.lean`, `UnbalancedLowModerate.lean`, `Core/BooleanAnalysis/LowCorrelation/`):
     - Unconditional balanced $[0, 1]$-bounded and $\{0, 1\}$ closure across $|\rho| \le 1/4$
       (`tsallisMI_low_correlation_balanced_unitBounded`, `tsallisMI_low_correlation_balanced`);
     - Pure-polynomial dual-Bonami $L^{4/3} \to L^2$ inequality
       $(\mathbb{E}[(T_{\sqrt{3}/3}(g - p))^2])^2 \le p^3$ (`dual_bonami_sq_le_cube_of_isZeroOne`),
       closing all zero-level-one ($W_1 = 0$) and antipodally symmetric Boolean functions uniformly
       across all biases $\mathbb{E}[g] \in [0, 1]$ on $0 < |\rho| \le 7/50$;
     - General arbitrary-bias level-1 Fourier stratification (`tsallisMI_unbalanced_bounded_level_one`,
       `tsallisMI_unbalanced_small_level_one_7_50`) across all biases $p \in [0, 1]$ and
       $0 < |\rho| \le 1/\sqrt{3}$ whenever $W_1[g] \le \eta p(1 - p)$.

## Next Relay Steps (Phase 11)

- Finish compiling the remaining 18 `M4` pair shards (`Data/M4c1_00 .. M4c3_05` and `Glue/M4`) to
  promote `tsallisMI_high_correlation_5_7_to_1_of_pair` (`NearOneTwoPt.lean`) to unconditional
  closure of the entire $[5/7, 1]$ interval (all near-one obligations are already discharged).
- Extend arbitrary-bias bounds across the remaining moderate/low window $(0, 5/7)$ for large
  level-1 Fourier weight functions.
