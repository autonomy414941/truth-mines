# Order-1/2 Tsallis Mutual Information and Unbalanced Courtade–Kumar Campaign

## Target Problem

**Conjecture 3.11** of Javanmard, Mirrokni, and Woodruff (*q-Stability and Tsallis Entropy Bounds for Boolean Functions*, `arXiv:2612.11578`, December 2026):

Let $\iota$ be any finite coordinate set, $\rho \in [-1, 1]$, $d(\rho) := \frac{1 - |\rho|}{2}$, and $b(p) := 2(\sqrt{p} + \sqrt{1 - p} - 1)$ be the binary order-$1/2$ Tsallis entropy on $[0, 1]$. For every arbitrary-bias Boolean function $g : (\iota \to \mathrm{Bool}) \to \{0, 1\}$,

$$I_{1/2}^{\mathrm{Tsallis}}(g(X); Y) := b(\mathbb{E}[g]) - \mathbb{E}[b(T_\rho g)] \le b(1/2) - b(d(\rho)),$$

with equality for $0 < |\rho| < 1$ if and only if $g$ is a coordinate dictator or anti-dictator. Equivalently, for $f = 2g - 1 \in \{-1, 1\}$ and $D(t) := \sqrt{1 + \sqrt{1 - t^2}}$,

$$D(\mathbb{E}[f]) - \mathbb{E}[D(T_\rho f)] \le \sqrt{2} - D(\rho).$$

By **Lemma 3.8** of `arXiv:2612.11578`, binary Shannon entropy $h_2(p) = -p \ln p - (1 - p) \ln(1 - p)$ factors as $h_2(p) = \Psi(s_1(p))$ for a strictly increasing and strictly convex function $\Psi : [0, \sqrt{2} - 1] \to [0, \ln 2]$, where $s_1(p) = b(p)/2$. Consequently, Conjecture 3.11 strictly dominates the **General Unbalanced Courtade–Kumar Theorem**

$$I(g(X); Y) := h_2(\mathbb{E}[g]) - \mathbb{E}[h_2(T_\rho g)] \le \ln 2 - h_2(d(\rho))$$

across all biases and correlations $\rho \in [-1, 1]$ and yields a self-contained pure-kernel Lean 4 proof of unbalanced Courtade–Kumar with strict dictator uniqueness.

## Phase 1 Machine-Checked Architecture (`0 sorry`, `0 native_decide`)

### Shared Discrete Harmonic Analysis Core (`TruthMines/Core/BooleanAnalysis/`)
Distilled from `google-research/symmetric-q-stability-lean` (commit `d891d0d792fc`, Apache-2.0; see `TruthMines/Core/NOTICE` and `TruthMines/Core/LICENSE-APACHE`) into pure-Mathlib Lean 4.35.0 modules:
* `Basic.lean`: Bonami–Beckner noise operator `T`, Walsh–Fourier expansion, Plancherel identity, strict interior contraction `abs_T_lt_one_of_not_isConst`, and Parseval second-moment characterization of signed dictators `isDictator_of_E_T_sq_eq`.
* `HalfStability.lean`: Algebraic and analytic properties of `D`, `s1`, `tsallisHalf`, `phi`, and `omega`, including strict concavity `D_strictConcaveOn`, degree-6 polynomial enclosures `phi_ge_partial` / `phi_le_partial_add_tail`, and quadratic minorant `omega_quadratic_minorant`.
* `MonotoneCompression.lean`: Arbitrary-bias coordinate polarization `compress`, `compressList`, and reflection rigidity `compression_main`.
* `ActiveCoordinates.lean`: Active-coordinate set `activeSet`, influence cap `bcap`, domain `InOmega`, and `exists_active_coord_le_bcap` for functions with at least $4$ active coordinates.
* `Hypercontractivity.lean`: Finite-type hypercube induction `HC.cube_induction`, semigroup law `T_T`, Bonami $L^4$/$L^6$ hypercontractivity, and Rademacher sub-Gaussian double-factorial bounds `E_radSum_pow_le`.

### Campaign Modules (`TruthMines/TsallisMutualInformation/`)
* `Basic.lean`:
  * Trusted statements `OrderHalfTsallisMIConjecture`, `SignedOrderHalfTsallisConjecture`, and `UnbalancedCourtadeKumar`, together with the $\{0, 1\} \leftrightarrow \{-1, 1\}$ equivalence `orderHalfTsallisMIConjecture_iff_signed`.
  * Data-processing nonnegativity `tsallisMI_nonneg`, boundary correlations ($\rho \in \{0, \pm 1\}$), dictator sharpness `tsallisMI_of_isZeroOneDictator`, antipodal/bias/dual symmetries, and the arbitrary-bias monotone nonnegative-mean reduction with strict dictator rigidity `monotone_nonneg_mean_reduction`.
  * Unconditional extreme-bias theorem `tsallisMI_lt_of_extreme_bias` ($s_1(\mathbb{E}[g]) \le s_1(1/2) - s_1(d(\rho))$) and dimension $\le 1$ theorem `DDeficit_of_card_le_one`.
* `RelativeConvexity.lean`:
  * Full Lean 4 proof of **Lemma 3.8** (`binEntropy_eq_Psi_s1`, `Psi_strictMonoOn`, `Psi_strictConvexOn`) via the $D$-coordinate bridge $\Gamma(u) = h_2\bigl(\frac{1 - u\sqrt{2 - u^2}}{2}\bigr)$ on $[1, \sqrt{2}]$ and the strong convexity lower bound $\Gamma''(u) > 2(u^2 - 1) > 0$ (`two_mul_sq_sub_one_lt_GammaDeriv2`).
  * Pointwise and global deduction of Unbalanced Courtade–Kumar **with automatic strict dictator uniqueness** from the *nonstrict* order-$1/2$ Tsallis bound (`shannonMI_le_and_dictator_of_tsallisMI_le`, `unbalanced_courtade_kumar_of_tsallisMI`), plus unconditional extreme-bias Courtade–Kumar `shannonMI_lt_of_extreme_bias`.
* `Reductions.lean`:
  * **High-correlation profile & active-coordinate engine**: `isConst_of_activeSet_empty`, `eq_sgn_of_monotone_card_activeSet_eq_one`, `DDeficit_of_monotone_card_activeSet_le_one`, `monotone_active_split_step`, and Proposition A.1(1) (`profile_criterion_implies_tsallis_and_shannon`).
  * **Differential Tsallis dissipation engine**: exact correlation derivative `hasDerivAt_E_D_T`, semigroup integration bridge `DDeficit_le_of_differential_dissipation` / `tsallisMI_and_shannonMI_of_differential_dissipation`, unconditional parity bounds `DDeficit_chi_lt`, and strict degree-2 parity dissipation across $r \in (0, 3/4]$ (`parity_two_differential_dissipation`).
  * **Biased hypercontractivity**: centered $L^4$/$L^6$ noise bounds `centered_T_pow_four_le`, `centered_T_pow_six_le`, and the Sub-Gaussian Level-1 Weight Inequality `level_one_pow_le_of_isZeroOne` ($W_1(2g - 1)^m \le 4^m (2m - 1)!! \, p^{2m - 1}$), eliminating the $p \to 0$ boundary curvature blow-up $-D''(2p - 1) \sim p^{-3/2}$.

## Multi-Turn Relay Roadmap to Ready PR

1. **Phase 2 — High-Correlation Closure $|\rho| \in [3/4, 1]$ via Engine 1**:
   * Close $|\rho| \in [9/10, 1]$ using the geometric-mean lower profile induction on monotone Boolean functions (`ActiveCoordinates` base $|\mathrm{activeSet}(f)| \le 3$ + inductive split `monotone_active_split_step`) feeding into `profile_criterion_implies_tsallis_and_shannon`.
   * Close the upper-moderate band $|\rho| \in [3/4, 9/10]$ via asymmetric/dual concave polynomial lower profiles $L_\rho(m)$ satisfying $D(m) - L_\rho(m) \le \sqrt{2} - D(\rho)$ on $m \in [0, 1]$.
2. **Phase 3 — Low- and Moderate-Correlation Closure $|\rho| \in (0, 3/4]$ via Engine 2**:
   * Prove the Differential Order-$1/2$ Tsallis Entropy Dissipation Inequality $-\frac{d}{dr}\mathbb{E}[D(T_r f)] \le -D'(r)$ on $r \in (0, 3/4]$ (or direct biased Taylor–hypercontractive deficit closure combining `centered_T_pow_four_le`, `centered_T_pow_six_le`, `level_one_pow_le_of_isZeroOne`, and near-dictator local expansion), then integrate via `DDeficit_le_of_differential_dissipation` and assemble `OrderHalfTsallisMIConjecture` and `UnbalancedCourtadeKumar` unconditionally across all $\rho \in [-1, 1]$.

## Verification

```sh
lake build TruthMines.TsallisMutualInformation.Basic TruthMines.TsallisMutualInformation.RelativeConvexity TruthMines.TsallisMutualInformation.Reductions
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  $(find TruthMines/Core/BooleanAnalysis TruthMines/TsallisMutualInformation -name '*.lean' | sort)
```
