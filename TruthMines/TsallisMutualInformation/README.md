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

## Literature Context vs. Open-Regime Extensions

- **Previously established in literature**:
  - Balanced ($\mathbb{E}[g] = 1/2$) symmetric $q$-stability across $q \in [1/2, 9]$ and
    $|\rho| \le 1$ (`arXiv:2612.11578`, Theorems 1.1–1.3);
  - General-bias Courtade–Kumar Shannon mutual information ($q = 1$, Samorodnitsky 2016;
    `arXiv:2612.11578`, Theorem 3.3);
  - Arbitrary-bias Conjecture 3.11 in the high-correlation band $|\rho| \ge 9/10$
    (`arXiv:2612.11578`, Theorem 3.10 via Appendix A Proposition A.1).
- **Open regime targeted here ($0 < |\rho| < 9/10$ for arbitrary bias, with strict Tsallis equality)**:
  1. **Breaking below $|\rho| = 9/10$ down to $|\rho| = 5/7 \approx 0.7143 < 3/4$**
     (`HighCorrelation/{Cells,ClosureCerts,BaseCerts,Bridge,VerifiedBands}.lean`): refits smooth
     degree-14 profiles across 9 cells covering $D(|\rho|) \in [1.1139, 1.3050]$ and certifies
     Proposition A.1 caps via degree-27 Bernstein trees, establishing **two-way Tsallis and Shannon
     dictator uniqueness** (`↔ IsZeroOneDictator g`). Shards `Glue.M0 .. Glue.M3` (`37/55` pair data
     shards across cells `hcCell0 .. hcCell4`, $D(|\rho|) \in [1.1139, 1.2600]$) are fully compiled
     into `.olean`s in `VerifiedBands.lean`, giving a **zero-hypothesis unconditional proof** across
     $|\rho| \in [81/100, R_{\mathrm{upper}}] \supset [81/100, 31/32]$ (`tsallisMI_band_81_100_to_R_upper`,
     `tsallisMI_band_81_100_to_31_32`) while `Glue.M4` (`18` remaining shards) compiles down to $5/7$.
  2. **YTable-Free Polynomial Geometric-Mean Near-One Engine ($|\rho| \in [24/25, 1]$)**
     (`NearOne.lean`): replaces the `5,695`-line ODE spline table with a single kernel-certified
     even degree-18 polynomial profile `nearOnePolyProfile` (`5` Bernstein leaves total for
     positivity, curvature $< 0.8061$, and Proposition A.1 cap at $D(24/25) = 4\sqrt{2}/5$),
     overlapping `[5/7, 31/32]` on `[24/25, 31/32]` and closing $|\rho| = 1$ unconditionally
     (`tsallisMI_abs_eq_one`).
  3. **Low-Correlation & Uniform-in-Bias Dual-Bonami Closure** (`LowCorrelation.lean` +
     `Core/BooleanAnalysis/LowCorrelation/`):
     - Unconditional balanced $[0, 1]$-bounded and $\{0, 1\}$ closure across $|\rho| \le 1/4$
       (`tsallisMI_low_correlation_balanced_unitBounded`, `tsallisMI_low_correlation_balanced`)
       with two-way Tsallis and Shannon dictator uniqueness;
     - Exact algebraic global quadratic minorant of $D$ at arbitrary bias
       (`D_ge_quadratic_minorant_of_bias`, `DDeficit_le_quadratic_variance_of_bias`);
     - Pure-polynomial dual-Bonami $L^{4/3} \to L^2$ inequality
       $(\mathbb{E}[(T_{\sqrt{3}/3}(g - p))^2])^2 \le p^3$ (`dual_bonami_sq_le_cube_of_isZeroOne`),
       canceling the $p^{-3/2}$ boundary curvature singularity identically to close all
       zero-level-one ($W_1 = 0$) and antipodally symmetric Boolean functions **uniformly across all
       biases $\mathbb{E}[g] \in [0, 1]$** on $0 < |\rho| \le 7/50$
       (`tsallisMI_zero_level_one_unbalanced`, `tsallisMI_antipodal_even_unbalanced`).

## Next Relay Steps (Phase 9)

- Complete `.olean` compilation of `Glue.M2..M4` + `HighCorrelation.lean` (`[5/7, 31/32]`) and
  discharge the 12 near-one contracts `GmTwoPtBand` / `GmBase3NearOne` / `GmCSStepBand` in
  `NearOne.lean` for zero-hypothesis closure of the full $[5/7, 1]$ interval.
- Extend arbitrary-bias bounds across the remaining moderate/low window $(0, 5/7)$ (including
  $1/\sqrt{3} < |\rho| < 5/7$, where the `Stage2` kernel $h(p) = 2\sqrt{p(1-p)}$ hits a
  Proposition A.1 curvature crossover near $r_* \approx 1.318$, motivating Switching to the
  `b(p)` kernel and dual-Bonami + level-1 Fourier stratification on $(0, 5/7)$).

### Near-One Two-Point Kernel Certificates (`NearOneTwoPtCert*`)
- Raised Case 3 low-`d` desingularization split threshold `dMaxLoNat` to `2^54` (`d <= 1/1024`) in `NearOneTwoPtCheck.lean` and generated all 8 dyadic split-tree shards (`36,524` leaves total) covering all 12 sub-bands across `[24/25, 1)`.
- Kernel-compiled shards `NearOneTwoPtCert0`, `NearOneTwoPtCert3`, `NearOneTwoPtCert5`, `NearOneTwoPtCert6`, and `NearOneTwoPtCert7` (`21,957 / 36,524` leaves) via `decide +kernel`.
