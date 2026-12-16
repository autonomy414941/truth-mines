# Four-Dimensional `SU(N)` Lattice Yang–Mills Theory: Non-Perturbative Bounds, Reflection Positivity, Center-Neutral Transfer Contraction, Infinite-Volume `ℤ⁴` Mass Gap, and Continuum Bridge

This directory develops a machine-checked non-perturbative infrastructure in Lean 4 (`0 sorry`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) toward the Clay Mathematics
Institute Millennium Problem on **four-dimensional quantum Yang–Mills existence and mass gap**
([Jaffe and Witten, *Quantum Yang–Mills Theory*](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf))
for compact non-Abelian gauge groups $SU(N)$ ($N \ge 2$).

Every finite-volume theorem below is proved directly on the four-dimensional periodic hypercubic
torus $\Lambda_L = \prod_{\mu=0}^3 (\mathbb{Z} / L_\mu \mathbb{Z})$ over the true compact Lie group
`SUN N = Matrix.specialUnitaryGroup (Fin N) ℂ` equipped with its normalized Haar probability
measure `configHaar N L` and the fundamental Wilson lattice gauge action
([Wilson, *Phys. Rev. D* 10 (1974), 2445](https://doi.org/10.1103/PhysRevD.10.2445))

$$
S_W(\beta, U) \;=\; \beta \sum_{p \in \mathrm{Plaquette4D}(L)}
  \left(1 - \frac{1}{N} \operatorname{Re}\operatorname{Tr}(U_p)\right),
\qquad \beta = \frac{2N}{g_0^2},
$$

with zero unproved physics axioms, zero scalar or finite-group proxies, and explicit satisfiability
witnesses for every continuum/thermodynamic interface predicate.

## Machine-Checked Results

### 1. Compact `SU(N)` Haar Measure, Quadratic Casimir, and Unbroken `ℤ_N` Center Symmetry
- **[SUNHaar.lean](SUNHaar.lean)** constructs the compact topological group `SUN N`, its unique
  Borel Haar probability measure `sunHaar N` (left-, right-, and inversion-invariant, with
  `IsOpenPosMeasure`), and the `ℤ_N` center subgroup `centerPhase N k` satisfying
  $\sum_{k \in \mathbb{Z}_N} \omega^k = 0$ for all $N \ge 2$ (`sum_centerScalar_eq_zero`).
- **[SUNCasimir.lean](SUNCasimir.lean)** constructs an explicit $N^2$-element **Hermitian**
  traceless generator family `suGenerator N α` (`suGenerator_isHermitian`, `suGenerator_trace_eq_zero`)
  whose unitary curves `sunExp B hB htr t = exp(i t B)` stay inside `SUN N` and satisfy the exact
  quadratic Casimir identity (`sum_suGenerator_sq`, $N \ge 1$):
  $$\sum_{\alpha \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N} (T_\alpha)^2 \;=\; \left(N - \frac{1}{N}\right) I_N.$$
- **[Lattice4DWilson.lean](Lattice4DWilson.lean)** defines 4D sites `Site4D L`, directed links
  `Link4D L`, oriented plaquettes `Plaquette4D L`, product Haar probability measure `configHaar N L`,
  partition function positivity `partitionFunction_pos`, local $SU(N)^{\Lambda_L}$ gauge invariance
  (`wilsonExpectation_of_gaugeInvariant`), and unbroken temporal $\mathbb{Z}_N$ center symmetry
  (`wilsonExpectationC_polyakovLoop_eq_zero`): on every 4D periodic torus and at every $\beta \in \mathbb{R}$,
  the winding-1 Polyakov loop expectation vanishes identically for $N \ge 2$.

### 2. Exact `SU(N)` Dyson–Schwinger Identity and All-`β` Casimir Plaquette Scaling
- **[PlaquetteIncidence.lean](PlaquetteIncidence.lean)** proves 4D plaquette-link incidence bounds
  (`4` distinct boundary links per plaquette, at most `6` incident plaquettes per link when
  $L_\mu \ge 2$) and the single-link perturbation trace formula via `rootedIncidentHolonomy`.
- **[DysonSchwingerIdentity.lean](DysonSchwingerIdentity.lean)** differentiates left Haar
  translations $U \mapsto \exp(i t B)_e U$ under the 4D `SU(N)` integral to prove the exact
  single-link Schwinger–Dyson identity (`dysonSchwinger_link`):
  $$\left\langle \big(D_{e, B} S_W(\beta, U)\big)^2 \right\rangle_{N, L, \beta}
    \;=\; \left\langle D^2_{e, B} S_W(\beta, U) \right\rangle_{N, L, \beta}.$$
- **[CasimirPlaquetteScaling.lean](CasimirPlaquetteScaling.lean)** sums `dysonSchwinger_link` over
  all links and all $N^2$ generators `suGenerator N α` and combines Cauchy–Schwarz with incidence
  multiplicity `6` to establish **volume-uniform all-coupling bounds** for all $N \ge 2$ and $L_\mu \ge 2$:
  - `avgPlaquette_nonneg`: $0 \le u_p(N, L, \beta)$ for all $\beta \ge 0$;
  - `avgPlaquette_le_casimir_ratio` and `plaquetteDefect_ge_casimir_ratio` (for all $\beta > 0$):
    $$u_p(N, L, \beta) \;\le\; \frac{12\beta}{(N^2 - 1) + 12\beta}, \qquad
      1 - u_p(N, L, \beta) \;\ge\; \frac{N^2 - 1}{(N^2 - 1) + 12\beta}.$$
- **[PlaquetteThermodynamics.lean](PlaquetteThermodynamics.lean)** establishes infinite-temperature
  vanishing (`avgPlaquette_zero`), **strict all-coupling positivity and sub-uniticity**
  $0 < u_p(N, L, \beta) < 1$ for every $N \ge 2$, $L_\mu \ge 2$, and $\beta > 0$ (`avgPlaquette_pos`,
  `avgPlaquette_lt_one`), and **self-contained volume-uniform weak-coupling UV ordering**
  (`exists_beta_plaquetteDefect_le`): for every $N \ge 1$ and $\varepsilon > 0$, there exists a
  threshold $\beta_0(N, \varepsilon) > 0$ independent of $L$ such that $0 \le 1 - u_p(N, L, \beta) \le \varepsilon$
  across all 4D periodic tori $L$ and all $\beta \ge \beta_0$.

### 3. Simon–Yaffe `ℤ_N^R` Perimeter-Type Decay, 4D OS Site-Reflection Positivity, and Unconditional Bachas Concavity
- **[WilsonLoopDefs.lean](WilsonLoopDefs.lean)**, **[CenterVortexDecay.lean](CenterVortexDecay.lean)**,
  and **[HypercubicAxisSwap.lean](HypercubicAxisSwap.lean)** define gauge-invariant $R \times T$
  rectangular Wilson loops `rectWilsonLoop` ($|W_{R\times T}(U)| \le 1$) and prove an exact
  multi-slab $\mathbb{Z}_N^R$ conditional Haar factorization identity
  (`wilsonExpectationC_rectWilsonLoop_centerFactorization`) together with `(0 ↔ 1)` hypercubic
  axis-swap symmetry (`wilsonExpectationC_rectWilsonLoop_swap01`), yielding an **all-coupling
  isotropic non-Abelian perimeter-type decay bound** (`norm_wilsonExpectationC_rectWilsonLoop_le_min`,
  formalizing on 4D `SU(N)` tori the perimeter-type center-disorder decay mechanism of
  [Simon and Yaffe, *Phys. Lett. B* 115 (1982), 145–147](https://www.sciencedirect.com/science/article/pii/0370269382908152))
  for all $N \ge 2$, $\beta \ge 0$, $1 \le R < L_0$, and $1 \le T < L_1$:
  $$\left\|\langle W_{R\times T}\rangle_{N, L, \beta}\right\|
    \;\le\; \min\!\left((1 - e^{-12\beta})^R,\; (1 - e^{-12\beta})^T\right)
    \;=\; (1 - e^{-12\beta})^{\max(R, T)}.$$
- **[TimeReflectionAction.lean](TimeReflectionAction.lean)**,
  **[OSReflectionPositivity.lean](OSReflectionPositivity.lean)**, and
  **[WilsonLoopLogConvexity.lean](WilsonLoopLogConvexity.lean)** construct involutive 4D Euclidean
  **site-hyperplane** reflection `siteReflectConfig` across $x_0 = 0$ and $x_0 = M$ on even-period
  tori $L_0 = 2M$ (`M ≥ 1`), prove exact three-way Wilson action splitting across
  `IsPosHalfPlaquette`, `IsNegHalfPlaquette`, and `IsBoundaryPlaquette` (with zero cross-terms),
  and apply Fubini factorization over boundary, positive-half, and negative-half link fibers to
  prove **4D Osterwalder–Seiler site-hyperplane reflection positivity**
  ([Osterwalder and Seiler, *Ann. Physics* 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8))
  (`wilsonExpectationC_siteReflect_pos`, `wilsonExpectationC_siteReflect_cauchy_schwarz`),
  even-width Wilson-loop positivity, reflection-positivity Cauchy–Schwarz, and three-point
  log-convexity along both loop axes.
- **[StaticPotentialConfinement.lean](StaticPotentialConfinement.lean)** defines the finite-$T$
  static quark–antiquark potential $V_{N, L, \beta, T}(R) = -\frac{1}{T}\ln\operatorname{Re}\langle W_{R\times T}\rangle$
  and proves:
  - Strict all-coupling potential floor (`finiteStaticPotential_ge_centerRate`:
    $V_{N, L, \beta, T}(R) \ge -\ln(1 - e^{-12\beta}) > 0$ for $1 \le R < L_0$, $1 \le T \le L_1$,
    $\beta > 0$) and two-axis Simon–Yaffe perimeter-type lower bound
    (`finiteStaticPotential_ge_max_centerRate`: for $1 \le R < L_0$ and $1 \le T < L_1$,
    $V_{N, L, \beta, T}(R) \ge \max\!\big(1, \frac{R}{T}\big)\big(-\ln(1 - e^{-12\beta})\big)$);
  - **Single-hypothesis 4D `SU(N)` Bachas spatial concavity** (`finiteStaticPotential_concave_even`,
    machine-checking [Bachas, *Phys. Rev. D* 33 (1986), 2723](https://doi.org/10.1103/PhysRevD.33.2723)
    on 4D `SU(N)`): assuming only $0 < \operatorname{Re}\langle W_{(2r)\times T}\rangle$,
    strict positivity of both neighbor loops $(2(r-1))\times T$ and $(2(r+1))\times T$ is derived
    automatically via OS Cauchy–Schwarz and $|W| \le 1$, giving
    $2\,V_{N, L, \beta, T}(2r) \ge V_{N, L, \beta, T}(2(r-1)) + V_{N, L, \beta, T}(2(r+1))$;
  - Thermodynamic-limit profile inheritance (`isStaticPotentialProfile_of_tendsto_wilson`),
    everywhere-attractive monotonicity (`staticPotential_monotone`), subadditivity
    (`staticPotential_subadditive`), asymptotic string-tension convergence $V(r) \ge \sigma(V) r$
    (`staticPotential_tendsto_stringTension_and_lowerBound`), and exact recovery
    $\sigma(V) = \sigma$ on `isStaticPotentialProfile_linearPlusPerimeter`
    (`asymptoticStringTension_linearPlusPerimeter_eq`, `asymptoticStringTension_linearPlusPerimeter_pos`),
    distinguishing strictly confining ($\sigma > 0$) from screened perimeter ($\sigma = 0$) regimes.
- **[UnconditionalLoopConfinement.lean](UnconditionalLoopConfinement.lean)** proves two-axis OS
  plaquette-to-loop domination $\|\langle W_{1\times 1}\rangle_\beta\|^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$
  (`rectWilsonLoop_even_ge_plaquette_pow`) and hypercubic plaquette equidistribution on isotropic
  even tori `isoTorus (2 * M)`, eliminating **all** loop-positivity hypotheses across every
  $N \ge 2$, $M \ge 1$, and $\beta > 0$:
  - **Unconditional all-coupling Wilson-loop positivity** (`rectWilsonLoop_even_pos_all_couplings`):
    $0 < u_p(\beta)^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$;
  - **Unconditional all-coupling 4D `SU(N)` Bachas spatial concavity**
    (`finiteStaticPotential_concave_unconditional`) and unconditional two-axis Simon–Yaffe potential
    floor (`finiteStaticPotential_ge_max_centerRate_unconditional`), both with zero positivity hypotheses;
  - **Unconditional all-coupling two-sided finite-loop log-per-area enclosure**
    (`rectWilsonLoop_logPerArea_twoSided_bounds`, for $1 \le r, t < M$):
    $$0 \;<\; \frac{-\ln(1 - e^{-12\beta})}{\min(2r, 2t)}
      \;\le\; \frac{-\ln\operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta}{(2r)(2t)}
      \;\le\; -\ln u_p(\beta);$$
  - **Self-contained volume- and loop-size-uniform weak-coupling UV log-per-area vanishing**
    (`exists_beta_logPerArea_le`) as $\beta \to \infty$, without external companion preprints.

### 4. Center-Neutral Conditional-Transfer Contraction, Glueball OS Hankel Positivity, and Two-Loop RG Continuum Bridge
- **[TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean)** and
  **[SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean)** prove the dihedral reflection–shift
  relation `siteReflectConfig (timeShiftConfig τ U) = timeShiftConfig (-τ) (siteReflectConfig U)`
  (`siteReflectConfig_timeShiftConfig`) and establish **all-$\beta$ 4D `SU(N)` OS Hankel matrix
  positive-semidefiniteness** (`sliceConnectedCorrelator_hankel_complex_nonneg`,
  `sliceConnectedCorrelator_hankel_real_nonneg`) for the connected two-point correlator
  $C_O(\tau) = \langle O(0) O(\tau)\rangle_\beta - \langle O\rangle_\beta^2$ of any zero-slice
  spatial observable, together with $|C_O(\tau)| \le C_O(0)$ (`abs_sliceConnectedCorrelator_le_zero`),
  even-time log-convexity (`sliceConnectedCorrelator_even_logConvex`), and **strict zero-time
  positivity** $0 < C_{P_{12}}(0)$ (`zeroSliceSpatialPlaquette_correlator_zero_pos`) for the
  concrete local gauge-invariant $0^{++}$ spatial-plaquette observable `zeroSliceSpatialPlaquette`.
- **[FoldedSliceDecomposition.lean](FoldedSliceDecomposition.lean)** and
  **[CenterNeutralClusterGap.lean](CenterNeutralClusterGap.lean)** address center-neutral glueball
  decay directly on 4D periodic `SU(N)` tori $L_0 = 2M$:
  - Prove that **every** zero-slice spatial observable (including `zeroSliceSpatialPlaquette`) is
    strictly invariant under all temporal hyperplane $\mathbb{Z}_N$ center twists
    (`IsZeroSliceSpatialObservable.temporalCenterTwist_eq`,
    `zeroSliceSpatialPlaquette_temporalCenterTwist`);
  - Construct the folded-slice conditional Gibbs transfer operator `foldedTransfer M k β` across
    nested link regions `IsPastFoldedLink M k` ($0 \le k < M$), proving continuity, support
    advancement (`foldedTransfer_congr_succ`), the exact Fubini tower identity
    (`wilsonExpectation_foldedTransfer_mul`), and the Doeblin $L^2$-variance contraction
    $\langle (T_k h)^2\rangle_\beta \le (1 - e^{-12\beta L_1 L_2 L_3})\langle h^2\rangle_\beta$
    (`wilsonExpectation_foldedTransfer_sq_le`);
  - Deduce **unconditional full-spectrum exponential clustering across the entire zero-slice
    spatial observable algebra** (`sliceConnectedCorrelator_sq_le_cylinderDecay`,
    `abs_sliceConnectedCorrelator_le_foldedCylinderDecay`) across the full periodic time circle
    $0 \le \tau \le 2M$ with $m_{\mathrm{cyl}}(L, \beta) = -\frac{1}{2}\ln(1 - e^{-12\beta L_1 L_2 L_3}) > 0$:
    $$|C_O(\tau)| \;\le\; C_O(0)\,\exp\!\Big(-m_{\mathrm{cyl}}(L, \beta)\,\min(\tau,\, 2M - \tau)\Big),$$
    and concrete 4D periodic `SU(N)` satisfiability (`zeroSliceSpatialPlaquette_centerNeutral_pos_and_expDecay`)
    combining $0 < C_{P_{12}}(0)$ with OS-positive half-torus ($2t \le M$) exponential decay
    $0 \le C_{P_{12}}(2t) \le C_{P_{12}}(0)\,e^{-m_{\mathrm{cyl}}(L, \beta)\,(2t)}$.
- **[ContinuumMassGapBridge.lean](ContinuumMassGapBridge.lean)** formalizes the two-loop `SU(N)`
  asymptotic-freedom spacing
  $$a(N, \Lambda_L, \beta) \;=\; \Lambda_L^{-1} \left(\frac{2 N b_0}{\beta}\right)^{-51/121}
    \exp\!\left(-\frac{\beta}{4 N b_0}\right)
    \;\propto\; \beta^{51/121} \exp\!\left(-\frac{12\pi^2}{11 N^2}\beta\right)$$
  with universal exponent $b_1 / (2 b_0^2) = 51 / 121$ (`twoLoopExponent_eq`,
  `inv_four_mul_betaCoeff0`, `tendsto_twoLoopLatticeSpacing_zero`), continuum OS correlators
  `IsContinuumOSCorrelator` (witnessed by `isContinuumOSCorrelator_expDecay`), unconditional
  monotone Euclidean-time decay (`continuumOSCorrelator_antitone`), monotone effective-mass descent
  (`continuumEffectiveMass_nonneg_and_antitone`), half-torus ($2t \le M_k$, avoiding periodic
  wrap-around) RG-scaled physical mass-gap and thickness-$\ell_k$ block-collar contraction transfer
  (`continuum_sliceCorrelator_exponential_massGap`, `continuum_massGap_of_blockCollarContraction`),
  and the exact UV sub-criticality limits (`singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`,
  `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`, for all $N \ge 2$ and $\Lambda_L > 0$):
  $$\lim_{\beta \to \infty} \frac{-\ln(1 - e^{-12\beta})}{a(N, \Lambda_L, \beta)} \;=\; 0,
    \qquad
    \lim_{\beta \to \infty} \frac{m_{\mathrm{cyl}}(L, \beta)}{a(N, \Lambda_L, \beta)} \;=\; 0,$$
  stemming from $\frac{1}{4 N b_0(N)} = \frac{12\pi^2}{11 N^2} < 12 \le 12 L_1 L_2 L_3$
  (`inv_four_mul_betaCoeff0_lt_twelve`).

### 5. Volume-Uniform Dobrushin Contraction and Unique Infinite-Volume `ℤ⁴` Glueball Mass Gap (`0 < β < 1/72`)
- **[SingleLinkDobrushin.lean](SingleLinkDobrushin.lean)** develops a link-local Dobrushin–Glauber
  heat-bath calculus ([Dobrushin, *Funct. Anal. Appl.* 2 (1968), 302–312](https://doi.org/10.1007/BF01075682))
  on compact 4D `SU(N)` lattice gauge fields:
  - Defines linkwise oscillation semi-norms $\delta_e(F) = \sup_{U, V_1, V_2} |F(U_{e \leftarrow V_1}) - F(U_{e \leftarrow V_2})|$,
    proving telescoping total-oscillation domination (`abs_sub_le_sum_linkOsc`) and Gibbs covariance
    domination $|\langle (H - \langle H\rangle)(G - \langle G\rangle)\rangle_\beta| \le (\sum_{b \in B} \delta_b(G))(\sum_e \delta_e(H))$
    (`abs_wilsonCovariance_le_mul_sum_linkOsc`);
  - Constructs the single-link `SU(N)` conditional heat-bath operator `linkGibbsUpdate e₀ β`, proving
    Gibbs stationarity (`wilsonExpectation_linkGibbsUpdate_mul`), self-oscillation annihilation
    $\delta_{e_0}(\Gamma_{e_0} F) = 0$ (`linkOsc_linkGibbsUpdate_self`), the neighbor Dobrushin bound
    $\delta_{e'}(\Gamma_{e_0} F) \le \delta_{e'}(F) + (1 - e^{-4\beta m(e_0, e')})\delta_{e_0}(F)$
    (`linkOsc_linkGibbsUpdate_ne_le`), the `L`- and `N`-independent 4D hypercubic shared-plaquette
    degree $\sum_{e' \ne e_0} m(e_0, e') \le 18$ (`sum_sharedIncidentPlaquettes_le_eighteen`), and the
    exponentially weighted Dobrushin row-sum bound $\le 72 \beta e^\gamma$
    (`weighted_dobrushin_row_sum_le`).
- **[VolumeUniformClusterGap.lean](VolumeUniformClusterGap.lean)** iterates sequential complement
  heat-bath sweeps `gibbsComplementSweep` across $(Link4D\ L) \setminus B_\tau$ to eliminate all
  spatial cross-section dependence $L_1 L_2 L_3$ in the strong-coupling regime $0 < \beta < 1/72$:
  - **Volume- and `N`-uniform all-observable exponential clustering**
    (`abs_sliceConnectedCorrelator_le_volumeUniformDecay`): for **every** $N \ge 1$, **every** 4D
    periodic torus $L$ (`[∀ μ, NeZero (L μ)]`), **every** $\beta, \gamma \ge 0$ with $72\beta e^\gamma < 1$,
    **every** continuous zero-slice spatial observable $O$, and **every** $1 \le \tau < L_0$,
    $$|C_O(\tau)| \;\le\; \frac{72\beta e^\gamma}{1 - 72\beta e^\gamma}
      \left(\sum_{e \in B_0} \delta_e(O)\right)^2
      \exp\!\Big(-\gamma \min(\tau,\, L_0 - \tau)\Big);$$
  - **Volume-uniform zero-time variance lower bound**
    (`zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform`, `haarTraceVariance_pos`): via
    single-link conditional total variance and right-invariance of `sunHaar N`, proves
    $0 < e^{-12\beta}\,v_{\mathrm{Haar}}(N) \le C_{P_{12}}(0) \le 1$ across all $N \ge 2$,
    $L_\mu \ge 2$, and $\beta \ge 0$ uniformly in volume, alongside $\sum_{e \in B_0} \delta_e(P_{12}) \le 8$
    (`sum_linkOsc_zeroSliceSpatialPlaquette_le_eight`), yielding subsequential thermodynamic
    existence and exponential decay (`exists_infiniteVolume_zeroSlicePlaquette_massGap`).
- **[UniqueInfiniteVolumeLimit.lean](UniqueInfiniteVolumeLimit.lean)** eliminates subsequential
  compactness entirely by embedding finite 4D boxes `Lbox M` into arbitrary ambient 4D periodic tori
  $L$ ($\forall \mu,\; M \le L_\mu$):
  - Proves exact box-to-torus single-link heat-bath intertwining on interior links
    (`linkGibbsUpdate_restrictToBox`) and the **4D Dobrushin finite-volume comparison inequality
    for arbitrary continuous local box observables** (`abs_wilsonExpectation_restrictToBox_sub_le`);
  - Deduces the **exponential finite-volume Cauchy bound**
    (`abs_sliceConnectedCorrelator_zeroSliceSpatialPlaquette_sub_le`,
    `abs_sliceConnectedCorrelator_sub_infiniteVolume_le`): whenever
    $\forall \mu,\; 2R + \tau + 3 \le L^{(1)}_\mu, L^{(2)}_\mu$ ($R \ge 1$, $0 < \beta < 1/72$),
    $$\left|C_{P_{12}}^{(L^{(1)}, x_1)}(\tau) - C_{P_{12}}^{(L^{(2)}, x_2)}(\tau)\right|
      \;\le\; \frac{64\sqrt{72\beta}}{1 - \sqrt{72\beta}}\,\exp\!\big(-m_{\mathrm{Dob}}(\beta)\,R\big);$$
  - Constructs the **unique canonical infinite-volume 4D `SU(N)` ($N \ge 2$) $\mathbb{Z}^4$
    $0^{++}$ glueball two-point function** `infiniteVolumePlaquetteCorrelator N β : ℕ → ℝ` (with
    zero choice of subsequence) and proves (`unique_infiniteVolume_zeroSlicePlaquette_massGap`,
    `tendsto_infiniteVolumePlaquetteCorrelator_of_exhausting`) that **every** exhausting 4D torus
    sequence $L^{(k)} \to \infty^4$ (regardless of anisotropic aspect ratios or even/odd parity!)
    converges to $G_\infty(\tau) = \mathrm{infiniteVolumePlaquetteCorrelator}\ N\ \beta\ \tau$,
    with $0 < e^{-12\beta}\,v_{\mathrm{Haar}}(N) \le G_\infty(0) \le 1$, Osterwalder–Schrader
    reflection positivity, monotone descent, three-point log-convexity, and exponential clustering
    $|G_\infty(\tau)| \le \frac{64\sqrt{72\beta}}{1 - \sqrt{72\beta}} e^{-m_{\mathrm{Dob}}(\beta)\tau}$
    ($\tau \ge 1$) at rate $m_{\mathrm{Dob}}(\beta) = -\frac{1}{2}\ln(72\beta) > 0$.

## Comparison with Public Benchmarks and Remaining Continuum Obstacle

- **OpenAI / Yang–Mills Group Assessment ([Nov 25, 2026](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.pdf)):**
  verifies fixed-volume UV scaling and subsequential infinite-volume Wightman distributions, while
  explicitly noting that neither a mass gap nor a unique infinite-volume limit is established.
- **Palomar Registry `PALOMAR-2026-12-12-000048` ([Dec 12, 2026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000048&version=1)):**
  proves abstract Hilbert-space operator inequalities reducing a transfer-matrix spectral gap to
  assumed collar-decay hypotheses without formalizing `SU(N)` Haar integration, the 4D Wilson action,
  reflection positivity, Wilson loops, or slice correlators.
- **AIRR Lattice Yang–Mills Records ([ARR-2026-5X5WNY29FY9HD9T9](https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/), [ARR-2026-6XR934XYNJ9V1B0P](https://airr.science/papers/ARR-2026-6XR934XYNJ9V1B0P/), [ARR-2026-3D3MXHMDWF9XV8G8](https://airr.science/papers/ARR-2026-3D3MXHMDWF9XV8G8/)):**
  prove prose fixed-lattice upper bounds, obligation-DAG audits, and strong-coupling ($\beta \ll 1$)
  expansions whose accompanying zero-Mathlib Lean 4 files formalize only finite integer/rational
  arithmetic or ordered-field skeletons without `SU(N)` Haar integration, 4D Bochner expectations,
  matrix-exponential Dyson–Schwinger differentiation, or transcendental `exp`/`log` bounds.

Our modules supply the all-$\beta$ 4D `SU(N)` Haar-measure, Dyson–Schwinger, Simon–Yaffe center
disorder, OS site-reflection-positivity, unconditional Bachas-concavity, full-spectrum center-neutral
conditional-transfer clustering, glueball Hankel-spectral foundation, and unconditional
infinite-volume $\mathbb{Z}^4$ glueball mass-gap theorem ($0 < \beta < 1/72$), and isolate the exact
weak-coupling ultraviolet gap remaining toward the Millennium Problem on $\mathbb{R}^4$: extending
volume-uniform exponential clustering from the strong-coupling regime $\beta < 1/72$ across
multi-scale block-collar RG steps achieving
$-\ln(q_k) / (\ell_k \, a(N, \Lambda_L, \beta_k)) \ge m_{\mathrm{phys}} > 0$ as $\beta_k \to \infty$
and $L_k \to \infty$.
