# Semilocal Weil Explicit-Formula Trace Localization and Suzuki's Varying Analytic Gauge

Pure-kernel Lean 4 (`v4.35.0`) formalization of analytic results on the **semilocal Weil
explicit-formula trace** (`arXiv:2611.13129v1`, Andrews, Connes, and La Gatta, Nov 9, 2026;
`arXiv:2612.11934v1`, Connes and Kastoris, Dec 7, 2026) and **Suzuki's varying analytic gauge for
the screw-function operator program** (`arXiv:2606.09096v4`, Suzuki, Nov 15, 2026), anchored
directly to Mathlib's `RiemannHypothesis` and `riemannZeta`
(`Mathlib.NumberTheory.LSeries.RiemannZeta`).

## Mathematical Contributions and 1-to-1 Lean Correspondence

### 1. Completed `riemannXi`, Suzuki's Varying Analytic Gauge, and Unconditional Blaschke Isometry (`XiCaratheodoryAndSuzukiVaryingGauge.lean`)

In Corollary 1.6 (`(1.12)`, p. 6) of [`arXiv:2606.09096v4`](https://arxiv.org/abs/2606.09096v4),
Masatoshi Suzuki showed that the Riemann Hypothesis follows if there exist parameters
$\lambda(a) < \lambda_a$, $\theta(a) \in [0, 2\pi)$, and a varying analytic gauge $\phi(a, z)$ on
the open upper half-plane $\mathbb{C}_+$ such that
$$\lim_{a \to \infty} e^{\phi(a, z)} W(a, \theta(a); z) = \frac{\xi(1/2 - iz)}{\xi(1/2 - iz) + \xi'(1/2 - iz)}$$
locally uniformly on $\mathbb{C}_+$; moreover, in §7.9 (p. 29) Suzuki established the finite-window
de Branges Blaschke zero-flipping norm axiom on $\widehat{H}(A_a)$ only under the assumption of
`RiemannHypothesis`.

- **Non-weakening completed-$\xi$ equivalence** (`riemannHypothesis_iff_riemannXi_zeros`,
  `riemannHypothesis_iff_criticalXi_real_zeros`): defines the entire completed zeta function
  `riemannXi s = completedRiemannZeta₀ s * (s * (s - 1)) / 2 + 1 / 2` ($\xi(0) = \xi(1) = 1/2$,
  $\xi(1 - s) = \xi(s)$, $\xi(2) = \pi/6$, $\xi(4) = \pi^2/15$) and proves without weakening that
  Mathlib's `RiemannHypothesis` is equivalent to critical-line zero localization of `riemannXi`
  (`s.re = 1 / 2`, equivalently `z.im = 0` for `criticalXi z = riemannXi (1 / 2 - I * z)`), using
  Hadamard–de la Vallée Poussin nonvanishing on $\operatorname{Re} s \ge 1$ and functional symmetry.
- **Unconditional lower-half-plane pole obstruction to entire varying gauges**
  (`suzukiDenom_has_lowerHalfPlane_zero`, `suzuki_entire_varying_gauge_pole_obstruction`): proves
  directly on Mathlib's `riemannXi` (using Lagrange's mean value theorem on $\log\xi$ over $[2, 4]$
  and $[400, 402]$ together with the intermediate value theorem) that there exists a purely
  imaginary lower-half-plane point $z_* \in \mathbb{C}$ (`z_star.re = 0`,
  `-401.5 < z_star.im < -1.5`) at which the numerator `criticalXi z_star` is nonzero while the
  denominator `suzukiDenom z_star = criticalXi z_star + deriv riemannXi (1 / 2 - I * z_star)`
  vanishes. Consequently, for every nontrivial filter $l$ and any $a$-dependent gauges
  $\phi(a, z)$, no finite limit $L = \lim e^{\phi(a, z_*)} W(a, z_*)$ can satisfy the cleared
  Suzuki limit equation `suzukiDenom z_star * (exp(phi a z_star) * W a z_star) → criticalXi z_star`;
  any varying gauge realizing `(1.12)` cannot extend analytically across $z_*$.
- **Unconditional finite-window ODE Blaschke zero-flipping Fourier identity and quadratic norm
  isometry** (`blaschkeFlippedWave_fourier_mul_eq`,
  `symmetricOperator_blaschke_quadratic_isometry`): constructs for any continuous $v : \mathbb{R} \to \mathbb{C}$
  with $\int_{-a}^{a} e^{i w x} v(x)\,dx = 0$ the ODE divisor wave
  $u(x) = -i e^{-i w x} \int_{-a}^{x} e^{i w y} v(y)\,dy$ (`u(-a) = u(a) = 0`,
  $(i\partial_x - w) u = v$, $(i\partial_x - \overline{w}) u = v_w$), proves
  $(z - w)\widehat{v_w}(z) = (z - \overline{w})\widehat{v}(z)$ for all $z \in \mathbb{C}$, and
  proves that for **every** Hermitian sesquilinear form $Q$ (even indefinite, without assuming RH)
  and **every** $Q$-symmetric linear operator $D$ (`Q (D u) u = Q u (D u)`),
  $$Q\big((D - \overline{w}) u, (D - \overline{w}) u\big) = Q\big((D - w) u, (D - w) u\big).$$
- **Carathéodory–Schur disk equivalence and inner-ratio gauge cancellation**
  (`caratheodory_pos_re_iff_schur_and_disk`, `suzukiTarget_disk_iff_pos_logDeriv`,
  `suzuki_varying_gauge_schur_reduction`): proves the decomposition
  `suzukiTargetRatio z = (1 + suzukiSchurInner z) / 2` and the equivalences
  `0 < Re(ξ'/ξ) ↔ ‖suzukiSchurInner z‖ < 1 ↔ ‖suzukiTargetRatio z - 1/2‖ < 1/2`, and shows that
  under any canonical factorization $W_a(z) = G_a(z)(1 - \eta_a \Theta_a(z))$ (`‖η_a‖ = 1`,
  `‖Θ_a(z)‖ ≤ 1`), normalizing the varying gauge against the outer factor
  (`exp(phi a z) * G a z → 1 / 2`) cancels $\phi(a, z)$ identically and reduces `(1.12)` to
  `eta a * Theta a z → -suzukiSchurInner z`.

### 2. Polar Negative-Pair Isolation and Quantitative Hilbert-Space Resolution of `(66)` (`PolarHankelTruncationAndTailRate.lean`)

In Section 8.3 and Section 8.8 Remaining Question 1 (`(66)`, pp. 42–46 & 52) of
[`arXiv:2611.13129v1`](https://arxiv.org/abs/2611.13129v1), Andrews, Connes, and La Gatta isolate
the negative part $N_t^{(n_0)} = \sum_{n > n_0} \kappa_n(t) |a_n\rangle\langle a_n|$ of the
semilocal uncertainty operator $1 - P_t - \widehat{P}_t$ and pose the quantitative bounded-frequency
localization problem
$$\sum_{n > n_0} \kappa_n(t) \|\chi_R^{1/2} a_n\|^2 \le \varepsilon_2(n_0, R) \xrightarrow{n_0 \to \infty} 0 \quad \text{polynomially in } R,$$
where Lemma 8.9 proved rapid singular-value decay $s_k(\Gamma_t M_\chi) \le C_N (R^c / (k + 1))^N$
together with the $n_0$-independent trace bound $\le C R^A$, and Lemma 8.6 established
Connes–Consani quasi-inner angle decay $\kappa_n(t) \le C_S / \sqrt{n + 1}$.

- **Halmos near-self-dual orthonormal system and two-scale pair-block bound**
  (`SemilocalHankelSingularSystem.orthonormal_nearSelfDualVec`,
  `SemilocalHankelSingularSystem.inner_nearSelfDual_antiSelfDual_eq_zero`,
  `halmos_two_scale_pair_block_lower_bound`): proves orthonormality and mutual orthogonality of
  $a_n = (e_n + U^{-1} g_n) / \sqrt{2(1 + \kappa_n)}$ and
  $b_n = (e_n - U^{-1} g_n) / \sqrt{2(1 - \kappa_n)}$, and establishes the two-scale pair-block
  inequality `(69)–(70)` of `arXiv:2611.13129v1`.
- **Polar decoupling and symmetric Ky Fan min-sum isolation**
  (`SemilocalHankelSingularSystem.polar_negative_pair_pointwise_bound`,
  `ky_fan_min_sum_general_pair_bound`, `polar_negative_pair_ky_fan_isolation`): decouples
  $\|X a_n\|^2 \le (\|X e_n\|^2 + \|X g_n\|^2)/(1 + \kappa_n)$ from the positive Sonin operator
  $\Gamma'_t = (1 - P_t) U^* P_{1/t}$ whenever $X$ commutes with $U^{-1}$, and proves from
  Bessel's inequality and Schmidt mode duality on $\Gamma \circ X$ and $\Gamma^* \circ X$ that
  for every finite set $F$ of indices $n > n_0$:
  $$\sum_{n \in F} \kappa_n \|X a_n\|^2 \le \sum_{k=0}^\infty \min(\kappa_{n_0 + 1}, s_k(\Gamma X)) + \sum_{k=0}^\infty \min(\kappa_{n_0 + 1}, s_k(\Gamma^* X)).$$
- **Explicit polynomial tail rate** (`telescoping_power_tail_le`,
  `ky_fan_min_sum_optimized_power_rate`, `semilocal_negative_tail_polynomial_localization`): proves
  $\sum_{m=0}^\infty (m + K + 1)^{-N} \le K^{-(N-1)}$ ($N \ge 2$, $K \ge 1$) and optimizes the rank
  split $K = \lfloor B \kappa_{n_0+1}^{-1/N}\rfloor + 1$ to obtain the explicit polynomial bound
  $$\sum_{n \in F} \kappa_n \|X a_n\|^2 \le 2\left((1 + C_N) B \left(\frac{C_S}{\sqrt{n_0 + 2}}\right)^{1 - 1/N} + \frac{C_S}{\sqrt{n_0 + 2}}\right)$$
  from the singular-value decay $s_k \le C_N (B / (k + 1))^N$ ($B = R^c$) and angle bound
  $\kappa_n \le C_S / \sqrt{n + 1}$.

### 3. Phase-Velocity Demodulation, Flat-Top Cauchy–Lorentz Reproducing Kernel, and Two-Regime Weil Coercivity (`PhaseDemodulationAndUnconditionalWeilTrace.lean`)

- **Non-archimedean local prime ratio and multi-prime Rankin $S$-smooth tail**
  (`localPrimeRatio_unimodular_and_laurent_hasSum`, `localPrimeLaurent_lone_norm_eq`,
  `multiPrime_smooth_rankin_log_tail_le`, `squarefree_denom_three_quarters_sum_eq`): proves exact
  unimodularity, conjugate-inversion symmetry, convergent Laurent expansion, and closed-form
  $\ell^1$ norm $1 + 2 p^{-1/2}$ of Tate's local factor ratio $u_p(i\tau)$, together with the
  multi-prime $S$-smooth Rankin inequality
  $$\sum_{\substack{e \in E \\ \mathrm{val}(e) > X}} \mathrm{val}(e)^{-1/2} \log\frac{\mathrm{val}(e)}{X} \le 4 X^{-1/4} \prod_{i=1}^r \frac{1}{1 - p_i^{-1/4}}.$$
- **Log-space modulation/dilation identities, three-piece off-diagonal operator decomposition, and
  linear $O(R)$ local Mellin mass** (`mellinModulate_commutes_and_logShift_shifts_cutoff`,
  `offDiagonal_three_piece_operator_identity`,
  `phaseDemodulated_multiPrime_unitWindow_trace_bound`,
  `uniform_unitWindow_density_implies_linear_local_mass`): proves $W_{-\omega} P_{e^A} W_\omega = P_{e^A}$,
  $\theta(e^{-\alpha}) P_{e^A} \theta(e^\alpha) = P_{e^{A - \alpha}}$, exact operator decomposition
  $(1 - P_b) M P_a = (1 - P_b) M P_b + ((1 - P_a) M P_a) Q_{ba} + Q_{ba} M Q_{ba}$ ($b < a$), the
  resulting $\omega$-uniform multi-prime unit-window trace bound for $\alpha_\omega \ge 0$, and
  linear $O(R)$ local mass $\int_{-R}^R \rho(s)\,ds \le 2 \lceil R \rceil M_{\mathrm{unit}}$.
- **Constructive flat-top trapezoid Fourier envelope and two-regime `(H2')` decay**
  (`flatTopFourier_eq_closed_form`, `norm_flatTopFourier_le_eight_div_one_add_sq`,
  `lorentz_convolved_unitWindow_highFreq_le_log`,
  `twoRegime_weilTailEpsilon_nonneg_and_tendsto_zero`, `conditioned_weil_coercive_positivity`,
  `hilbert_schur_complement_and_window_monotonicity`): evaluates the Fourier transform of
  `flatTopTrapezoid` as $2(\cos\xi - \cos 2\xi)/\xi^2$ ($\xi \ne 0$), proves the global
  Cauchy–Lorentz bound $\|\widehat{\psi_0}(\xi)\| \le 8/(1 + \xi^2)$, bounds the high-frequency
  Lorentz-convolved unit-window density against $\log(2 + |\tau|)$, proves
  `Tendsto (weilTailEpsilon L M_unit C_N C_S c N) atTop (𝓝 0)` at the balanced split
  $R(n_0) = 5 + (n_0 + 2)^{(1 - 1/N)/(4c)}$, and establishes conditioned coercive Weil positivity
  $QW_\lambda(f, f) \ge \frac{\log\sigma}{2}\|f\|^2$ together with the Hilbert-space Schur
  complement and window-monotonicity reduction. (Published semilocal trace-formula inputs from
  `arXiv:2611.13129v1`—Theorem 8.1, Lemma 8.6, Lemma 8.9's Cayley singular-value bound, and
  Lemma 8.13—enter explicitly as documented hypotheses of the bridge theorems.)
- **Pole-sector even/odd sign dichotomy and exact Volterra hyperbolic left inverse**
  (`pole_sector_even_pos_odd_neg_and_gram_norms`,
  `volterraCoshOp_hasDerivAt_and_exact_left_inverse`): proves automatic nonnegativity
  $2 M_+(f) M_-(f) = 2 M_+(f)^2 \ge 0$ of the pole term on even log-profiles versus
  $-2 M_+(f)^2 \le 0$ on odd log-profiles, evaluates the exact hyperbolic Gram norms
  $4(\sinh L \pm L)$, and proves $(V_\kappa R)'(y) - \kappa^2 \int_0^y (V_\kappa R)(s)\,ds = R(y)$
  for every continuous $R : \mathbb{R} \to \mathbb{R}$.

## Verification

```bash
lake build TruthMines.WeilTraceAndSuzukiGauge.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/WeilTraceAndSuzukiGauge/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
python3 -E -B tools/check_records.py
```
