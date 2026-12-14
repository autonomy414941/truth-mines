# Order-1/2 Tsallis Mutual Information on the Binary Symmetric Channel (`TsallisMutualInformation`)

Formalizes **Conjecture 3.11** of A. Javanmard, V. Mirrokni, and D. P. Woodruff,
*A Proof of the Symmetric $q$-Stability Conjecture for Boolean Functions on $[1/2, 9]$*
([`arXiv:2612.11578`](https://arxiv.org/abs/2612.11578), Dec 2026): for every finite coordinate
set $\iota$, correlation $\rho \in [-1, 1]$, BSC crossover probability $d(\rho) = (1 - |\rho|)/2$,
binary order-$1/2$ Tsallis entropy $b(p) = 2(\sqrt{p} + \sqrt{1 - p} - 1)$, and **arbitrary-bias**
Boolean function $g : (\iota \to \mathrm{Bool}) \to \{0, 1\}$,

$$I_{1/2}^{\mathrm{Tsallis}}(g(X); Y) := b(\mathbb{E}[g]) - \mathbb{E}[b(T_\rho g)] \le b(1/2) - b(d(\rho)),$$

with strict equality for $0 < |\rho| < 1$ **if and only if** $g$ is a coordinate dictator or
anti-dictator.

## Literature & External Prior-Art Context

- **Javanmard, Mirrokni, and Woodruff ([`arXiv:2612.11578`](https://arxiv.org/abs/2612.11578), Dec 2026)**:
  - Balanced ($\mathbb{E}[g] = 1/2$) symmetric $q$-stability across $q \in [1/2, 9]$ and
    $|\rho| \le 1$ (Theorems 1.1--1.3);
  - General-bias Courtade--Kumar Shannon mutual information ($q = 1$, Samorodnitsky 2016; Theorem 3.3);
  - Arbitrary-bias Conjecture 3.11 in the high-correlation band $|\rho| \ge 9/10$ (Theorem 3.10 via
    Appendix A Proposition A.1).
- **Linh V. H. Le ([`10.5281/zenodo.25080909`](https://doi.org/10.5281/zenodo.25080909) / v2 [`10.5281/zenodo.25087947`](https://doi.org/10.5281/zenodo.25087947), Dec 11, 2026)**:
  - *The Arbitrary-Mean Order-1/2 Tsallis Mutual Information Inequality on the Boolean Cube*
    (detected via `tools/check_prior_art.py`): resolves Conjecture 3.11 across all $\rho \in [-1, 1]$
    and arbitrary mean $c \in [0, 1]$ via analytic reductions and a standalone `python-flint`
    (`flint.arb`) outward-rounded ball-arithmetic certificate archive (no Lean 4 formalization).

## Unconditionally Verified Lean 4 Results in This Package (`0 sorry`, `0 native_decide`)

1. **Full Unconditional High-Correlation Closure Across $|\rho| \in [5/7, 1]$**
   (`HighCorrelation.lean`: `tsallisMI_high_correlation_5_7_to_1`,
   `tsallisMI_high_correlation_5_7_to_lt_1`, `tsallisMI_band_5_7_to_R_upper`,
   `tsallisMI_band_5_7_to_31_32`):
   - Compiles and links all $55/55$ kernel-checked two-point pair certificate shards
     (`Glue.M0 .. Glue.M4` and `Pair.Assembly` across cells `hcCell0 .. hcCell8`, covering
     $|\rho| \in [5/7, R_{\mathrm{upper}}] \supset [5/7, 31/32]$) with the unconditional near-one
     geometric-mean closure across $|\rho| \in [24/25, 1]$ (`NearOneTwoPt.lean`), overlapping on
     $[24/25, 31/32]$ and proving two-way strict dictator/anti-dictator uniqueness
     ($\leftrightarrow \mathrm{IsZeroOneDictator}\ g$) for **both** order-$1/2$ Tsallis and Shannon
     mutual information across the entire interval $5/7 \le |\rho| < 1$.
2. **Complete YTable-Free Polynomial Geometric-Mean Near-One Engine ($|\rho| \in [24/25, 1]$)**
   (`NearOne.lean`, `NearOneBase3.lean`, `NearOneCS.lean`, `NearOneTwoPtCheck.lean`,
   `NearOneTwoPtCert0..7.lean`, `NearOneTwoPtSound.lean`, `NearOneTwoPt.lean`):
   - Replaces the `5,695`-line ODE spline table with a single kernel-certified even degree-18
     polynomial profile `nearOnePolyProfile` and unconditionally discharges all three 12-band
     induction obligations (`GmBase3NearOne` across 56 dyadic cells in `NearOneBase3.lean`;
     `GmCSStepBand` across 14,553 2D jet leaves in `NearOneCS.lean`; and `GmTwoPtBand` across
     36,524 3D `Ball`/`Jet`/desingularized `Iv` leaves in `NearOneTwoPtCert0..7.lean` +
     `NearOneTwoPtSound.lean`).
3. **Low- and Moderate-Correlation Spectral & Dual-Bonami Bounds**
   (`LowCorrelation.lean`, `UnbalancedLowModerate.lean`, `Core/BooleanAnalysis/LowCorrelation/`):
   - Unconditional balanced $[0, 1]$-bounded and $\{0, 1\}$ closure across $|\rho| \le 1/4$
     (`tsallisMI_low_correlation_balanced_unitBounded`, `tsallisMI_low_correlation_balanced`);
   - Pure-polynomial dual-Bonami $L^{4/3} \to L^2$ inequality
     $(\mathbb{E}[(T_{\sqrt{3}/3}(g - p))^2])^2 \le p^3$ (`dual_bonami_sq_le_cube_of_isZeroOne`),
     closing all zero-level-one ($W_1 = 0$) and antipodally symmetric Boolean functions uniformly
     across all biases $\mathbb{E}[g] \in [0, 1]$ on $0 < |\rho| \le 7/50$
     (`tsallisMI_zero_level_one_low_correlation`, `tsallisMI_antipodal_low_correlation`);
   - General positive-$W_1$ deficit upper bound `DDeficit_le_of_W1_and_dual_bonami` across all
     $|\rho| \le \sqrt{3}/3$ and $0 < \mathbb{E}[g] < 1$, yielding strict inequality via
     `tsallisMI_linear_fourier_cap_unbalanced` whenever
     $(W_1(2g - 1) / (4 \min(\mathbb{E}[g], 1 - \mathbb{E}[g])^{3/2})) \rho^2 + 9\rho^4 < \sqrt{2} - D(\rho)$,
     and unconditional extreme tail-bias closure (with no $W_1$ restriction) on $0 < |\rho| \le 7/50$
     (`tsallisMI_extreme_bias_unbalanced`) and uniformly on $0 < |\rho| \le 1/10$ for
     $\min(\mathbb{E}[g], 1 - \mathbb{E}[g]) \le 1 / 671846400$ (`tsallisMI_uniform_extreme_bias_tenth`);
   - Three-tier spectral damping bound `E_T_sub_E_sq_le_spectral_damping` and sufficiency theorem
     `tsallisMI_moderate_spectral_cap_unbalanced` ($0 < |\rho| < 1$), yielding unconditional closure
     across all $0 < |\rho| \le 5/7$ for degree-$\ge 3$ ($W_1 = W_2 = 0$) functions with bias
     $\mathbb{E}[g] \in [63/200, 137/200]$ (`tsallisMI_degree_three_moderate_5_7_unbalanced`).

## Remaining Lean Formalization Gap & Prior-Art Status

- Within Lean 4, the remaining unclosed arbitrary-bias region lies in $0 < |\rho| < 5/7$ outside the
  thresholds above (including both moderate-correlation $W_1 = 0, W_2 > 0$ functions on
  $(7/50, 5/7)$ and general large-$W_1$ functions).
- Because `tools/check_prior_art.py` identified external prior art settling Conjecture 3.11 across
  the full domain (`10.5281/zenodo.25087947`, Dec 11, 2026), further Lean formalization of
  $(0, 5/7)$ would constitute re-formalization of a settled result under `REVIEW.md` §1 unless a
  genuinely open extension beyond `arXiv:2612.11578` and `10.5281/zenodo.25087947` is targeted.
