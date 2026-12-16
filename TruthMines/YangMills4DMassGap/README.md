# Four-Dimensional `SU(N)` Lattice Yang–Mills Theory: Non-Perturbative Bounds, All-Order OS Hankel Reflection Positivity, Block-Transfer Contraction, Strong-Coupling `ℤ⁴` Dobrushin Limit, and Continuum Bridge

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
  - Strict all-coupling potential floor (`finiteStaticPotential_ge_centerRate`: assuming
    $0 < \operatorname{Re}\langle W_{R\times T}\rangle$,
    $V_{N, L, \beta, T}(R) \ge -\ln(1 - e^{-12\beta}) > 0$ for $1 \le R < L_0$, $1 \le T \le L_1$,
    $\beta > 0$) and two-axis Simon–Yaffe perimeter-type lower bound
    (`finiteStaticPotential_ge_max_centerRate`: assuming $0 < \operatorname{Re}\langle W_{R\times T}\rangle$,
    for $1 \le R < L_0$ and $1 \le T < L_1$,
    $V_{N, L, \beta, T}(R) \ge \max\!\big(1, \frac{R}{T}\big)\big(-\ln(1 - e^{-12\beta})\big)$;
    for even-by-even loops on `isoTorus (2 * M)`, this positivity hypothesis is discharged
    unconditionally in `UnconditionalLoopConfinement.lean`);
  - **Single-hypothesis 4D `SU(N)` Bachas spatial concavity** (`finiteStaticPotential_concave_even`,
    machine-checking [Bachas, *Phys. Rev. D* 33 (1986), 2723](https://doi.org/10.1103/PhysRevD.33.2723)
    on 4D `SU(N)`): assuming only $0 < \operatorname{Re}\langle W_{(2r)\times T}\rangle$,
    $2\,V_{N, L, \beta, T}(2r) \ge V_{N, L, \beta, T}(2(r-1)) + V_{N, L, \beta, T}(2(r+1))$;
  - Conditional thermodynamic-limit profile inheritance (`isStaticPotentialProfile_of_tendsto_wilson`,
    assuming pointwise convergence of `finiteStaticPotential`), monotonicity (`staticPotential_monotone`),
    subadditivity (`staticPotential_subadditive`), conditional Fekete string-tension convergence
    $V(r) \ge \sigma(V) r$ (`staticPotential_tendsto_stringTension_and_lowerBound` on abstract
    `IsStaticPotentialProfile V`, which permits both confining $\sigma > 0$ and screened $\sigma = 0$
    profiles and does not claim unconditional existence of the $T \to \infty$ static potential or
    $\sigma > 0$ from the Wilson measure), and exact recovery $\sigma(V) = \sigma$ on
    `isStaticPotentialProfile_linearPlusPerimeter`
    (`asymptoticStringTension_linearPlusPerimeter_eq`, `asymptoticStringTension_linearPlusPerimeter_pos`).
- **[UnconditionalLoopConfinement.lean](UnconditionalLoopConfinement.lean)** proves two-axis OS
  plaquette-to-loop domination $\|\langle W_{1\times 1}\rangle_\beta\|^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$
  (`rectWilsonLoop_even_ge_plaquette_pow`) on isotropic even tori `isoTorus (2 * M)`, eliminating
  all loop-positivity hypotheses across every $N \ge 2$, $M \ge 1$, and $\beta > 0$:
  - `rectWilsonLoop_even_pos_all_couplings`: $0 < u_p(\beta)^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$;
  - `finiteStaticPotential_concave_unconditional` and `finiteStaticPotential_ge_max_centerRate_unconditional`;
  - `rectWilsonLoop_logPerArea_twoSided_bounds` (for $1 \le r, t < M$) and `exists_beta_logPerArea_le`.

### 4. Center-Neutral Block-Transfer Contraction, All-Order OS Hankel Positivity, and Non-Collapsing Continuum Bridge
- **[TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean)** and
  **[SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean)** prove the dihedral reflection–shift
  relation `siteReflectConfig (timeShiftConfig τ U) = timeShiftConfig (-τ) (siteReflectConfig U)`
  (`siteReflectConfig_timeShiftConfig`) and establish **all-$\beta$ 4D `SU(N)` sampled and unit-step
  OS Hankel matrix positive-semidefiniteness**
  (`sliceConnectedCorrelator_hankel_sampled_complex_nonneg`,
  `sliceConnectedCorrelator_hankel_complex_nonneg`, `sliceConnectedCorrelator_hankel_real_nonneg`)
  for the connected two-point correlator $C_O(\tau) = \langle O(0) O(\tau)\rangle_\beta - \langle O\rangle_\beta^2$
  of any continuous zero-slice spatial observable, together with $|C_O(\tau)| \le C_O(0)$
  (`abs_sliceConnectedCorrelator_le_zero`), even-time log-convexity
  (`sliceConnectedCorrelator_even_logConvex`), and strict zero-time positivity for both the
  single-plane spatial plaquette `zeroSliceSpatialPlaquette`
  (`zeroSliceSpatialPlaquette_correlator_zero_pos`) and the **`S₃`-symmetric cubic-axis-averaged
  zero-slice spatial scalar plaquette**
  `zeroSliceCubicScalarPlaquette` $= \frac{1}{3}(P_{12} + P_{13} + P_{23})$
  (`zeroSliceCubicScalarPlaquette_pullSpatialPerm`,
  `sliceConnectedCorrelator_zeroSliceCubicScalarPlaquette_spatialPerm`,
  `zeroSliceCubicScalarPlaquette_correlator_zero_pos`).
- **[FoldedSliceDecomposition.lean](FoldedSliceDecomposition.lean)** and
  **[CenterNeutralClusterGap.lean](CenterNeutralClusterGap.lean)** construct single-rung and
  thickness-$\ell$ block conditional Gibbs transfer operators directly on 4D periodic `SU(N)` tori
  $L_0 = 2M$:
  - Prove exact temporal $\mathbb{Z}_N$ center-neutrality of all zero-slice spatial observables
    (`IsZeroSliceSpatialObservable.temporalCenterTwist_eq`), construct `foldedTransfer M k β` with
    Doeblin $L^2$-variance contraction $1 - e^{-12\beta L_1 L_2 L_3}$
    (`wilsonExpectation_foldedTransfer_sq_le`), and deduce full-circle periodic wrap-around
    exponential clustering (`abs_sliceConnectedCorrelator_le_foldedCylinderDecay`);
  - Construct the thickness-$\ell$ block folded transfer operator `blockFoldedTransfer M k β ℓ` and
    formalize genuine block $L^2$-variance contraction `HasBlockTransferContraction N L M ℓ β q`
    (certifying finite-torus non-vacuity via `hasBlockTransferContraction_of_doeblin` with
    $q = (1 - e^{-12\beta L_1 L_2 L_3})^{\ell/2}$; note that $\ell$ cancels in $-\ln(q)/(\ell a)$,
    so this finite-torus witness does not discharge weak-coupling continuum contraction), proving:
    1. **Integer-floor half-torus decay with automatic remainder control**
       (`sliceConnectedCorrelator_le_of_blockTransferContraction`): $|C_O(\tau)| \le C_O(0)\,q^{\lfloor \tau / \ell \rfloor}$
       for all $0 \le \tau \le M$ via conditional tower orthogonality on the incomplete block $[\lfloor\tau/\ell\rfloor\ell, \tau]$;
    2. **Exact fractional even-time and parity-free unit-step half-torus decay without remainder loss**
       (`logConvex_pow_le_endpoints`, `sliceConnectedCorrelator_even_le_of_blockTransferContraction`,
       `sliceConnectedCorrelator_unit_le_of_blockTransferContraction`):
       $$0 \;\le\; C_O(\tau) \;\le\; C_O(0)\,\exp\!\left(-\frac{-\ln q}{\ell}\,\tau\right)
         \qquad \forall\; 0 \le \tau \le \lfloor M / \ell\rfloor \ell \quad (\ell \ge 1);$$
    3. **Direct multiscale slab collapse, Elitzur pure-gauge zero-mode annihilation, and two-region gauge-invariant slab covariance equivalence**
       (`foldedTransfer_gaugeTransform`, `blockFoldedTransfer_eq_foldedTransfer_last`,
       `pastGaugeProject`, `blockFoldedTransfer_pastGaugeProject_eq`,
       `blockFoldedTransfer_sub_pastGaugeProject_eq_zero`,
       `HasGaugeInvariantBlockTransferContraction`, `hasBlockTransferContraction_iff_gaugeInvariant`,
       `HasGaugeInvariantSlabCovarianceDecay`,
       `hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance`):
       collapses the $\ell$-fold iterated operator `blockFoldedTransfer M k β ℓ h` identically to
       the single direct slab conditional expectation `foldedTransfer M (k + ℓ - 1) β h` across an
       interior buffer slab of thickness $\ell - 1$, proves that for $\ell \ge 2$ and **all**
       $\beta \in \mathbb{R}$ (including $\beta \to \infty$) all pure-gauge fluctuations
       $h - \mathrm{pastGaugeProject}_{M,k}(h)$ are identically annihilated (`= 0`), and proves
       that `HasBlockTransferContraction N L M ℓ β q` ($\ell \ge 2$) holds **if and only if** any
       two globally $SU(N)$ gauge-invariant observables $(h, g)$ separated by the buffer slab of
       thickness $\ell - 1$ satisfy $\langle h g\rangle_\beta^2 \le q^2 \langle h^2\rangle_\beta \langle g^2\rangle_\beta$.
- **[LinkReflectionPositivity.lean](LinkReflectionPositivity.lean)** formalizes **exact 4D `SU(N)`
  link-hyperplane (mid-plane) Osterwalder–Seiler reflection positivity** across $x_0 = 1/2$ and
  $x_0 = M + 1/2$ (`linkReflectConfig`, `wilsonExpectationC_linkReflect_pos`) via conditional Haar
  gauge elimination of both crossing temporal link slabs and real/imaginary `SU(N)` matrix-entry
  series factorization ($L_0 = 2M$, $M \ge 2$, $\beta \ge 0$), establishing:
  - **All-order shifted OS Hankel positivity** (`sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg`,
    `sliceConnectedCorrelator_shiftedHankel_complex_nonneg` for $C_O(\tau_i + \tau_j + 1)$),
    all-time non-negativity $0 \le C_O(\tau)$ (`sliceConnectedCorrelator_nonneg_all_times`),
    unit-step three-point log-convexity $C_O(\tau)^2 \le C_O(\tau - 1) C_O(\tau + 1)$
    (`sliceConnectedCorrelator_unit_logConvex`), unit-step monotonicity
    (`sliceConnectedCorrelator_unit_antitone`), and parity-free block-transfer decay
    (`sliceConnectedCorrelator_unit_le_of_blockTransferContraction`);
  - **Strict all-coupling ($\beta > 0$) positive-time non-vanishing on every even-time 4D `SU(N)` torus**
    (`zeroSliceSpatialPlaquette_correlator_pos`, `zeroSliceCubicScalarPlaquette_correlator_pos`):
    $0 < C_{P_{12}}(\tau)$ and $0 < C_{P_{\mathrm{cubic}}}(\tau)$ for **every** $\tau \in \mathbb{N}$
    (odd and even), every $N \ge 2$, every $\beta > 0$, and every even-time 4D torus ($L_0 = 2M$, $M \ge 2$, $L_\mu \ge 2$).
- **[ContinuumMassGapBridge.lean](ContinuumMassGapBridge.lean)** connects 4D `SU(N)` block-transfer
  contraction and double-Hankel positivity to the two-loop asymptotic-freedom spacing
  `twoLoopLatticeSpacing N Λ_L β` ($b_1 / (2 b_0^2) = 51 / 121$, `twoLoopExponent_eq`,
  `tendsto_twoLoopLatticeSpacing_zero`):
  - Formalizes **full all-order Stieltjes double-Hankel positivity**
    `IsStieltjesHankelPositiveCorrelator G` (both unshifted $G(i+j)$ and shifted $G(i+j+1)$ across all
    matrix orders $K$, witnessed by `isStieltjesHankelPositiveCorrelator_expDecay`, restricting the
    spectral measure to $[0, \infty)$), proves that **combining Stieltjes double-Hankel positivity
    with the zero-time upper bound `∀ n, G n ≤ G 0`** (inherited on finite tori from periodic
    reflection boundary symmetry `sliceConnectedCorrelator_unit_antitone`, which confines the
    transfer spectrum to $[0, 1]$) algebraically yields unit-step `IsContinuumOSCorrelator G` and
    `Antitone G` (`IsStieltjesHankelPositiveCorrelator.isContinuumOSCorrelator`), proves parity-free
    inheritance from finite 4D `SU(N)` tori (`continuum_sliceCorrelator_stieltjesHankelPositive` and
    shifted-origin `continuum_positiveTimeOrigin_stieltjesHankelPositive`), and proves **log-convex
    endpoint self-improvement** (`IsContinuumOSCorrelator.le_mul_exp_of_eventually_le`,
    `IsContinuumOSCorrelator.le_mul_pow_of_forall_lt`), completely eliminating arbitrary
    exponential-decay prefactors;
  - Proves **UV-safe positive-time-origin conditional continuum scaling bridges** at fixed physical
    sampling step $\delta > 0$: because 4D local composite fields exhibit a short-distance contact
    singularity $C_k(0) / C_k(m_k) \to +\infty$ as $a_k \to 0$,
    `sliceConnectedCorrelator_positiveTimeOrigin_le_of_blockTransferContraction`,
    `continuum_positiveTimeOrigin_massGap_of_blockTransferContraction`,
    `continuum_positiveTimeOrigin_cubicPlaquette_massGap`, and
    `continuum_positiveTimeOrigin_cubicPlaquette_massGap_of_gaugeInvariantSlabCovariance` formulate
    the continuum correlator starting at positive physical time $\delta > 0$,
    $$H(n) \;:=\; \lim_{k \to \infty} \frac{C_k\big((n + 1)\,m_k\big)}{C_k(m_k)} \qquad (n \in \mathbb{N}),$$
    **never requiring $C_k(0) / C_k(m_k)$ to converge finitely** (allowing $C_k(0) / C_k(m_k) \to +\infty$
    under sub-horizon logarithmic UV growth $(m_k \ln(C_k(0)/C_k(m_k))) / M_k \to 0$, satisfied for any
    polynomial UV divergence $C_k(0)/C_k(m_k) \lesssim a_k^{-\Delta}$ once $M_k a_k / \ln(1/a_k) \to \infty$),
    discharging finite-lattice denominator positivity $0 < C_{P_{\mathrm{cubic}}, k}(m_k)$
    unconditionally on the $S_3$-symmetric spatial plaquette, and proving $H(0) = 1$,
    `IsStieltjesHankelPositiveCorrelator H`, `Antitone H`, unit-prefactor decay
    $0 \le H(n) \le \exp(-m_{\mathrm{phys}} n \delta)$, and (when $H(1) > 0$) strict positivity
    $H(n) > 0$ for all $n$ plus two-sided effective-mass convergence to $m_{\mathrm{gap}} \ge m_{\mathrm{phys}} > 0$
    (alongside the unshifted smeared-observable bridge
    `continuum_infinitePhysicalVolume_unit_massGap_of_blockTransferContraction` under
    $\forall \mu \in \{0,1,2,3\},\; L_k(\mu)\,a(N, \Lambda_L, \beta_k) \to \infty$);
  - Proves exact UV sub-criticality (`singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`,
    `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`) from $\frac{1}{4 N b_0(N)} = \frac{12\pi^2}{11 N^2} < 12$.

### 5. Strong-Coupling Single-Link Dobrushin Contraction and Self-Improved Unit-Prefactor `L²(ℋ_OS)` Spectral Gap on `ℤ⁴` (`0 < β < 1/72`)
- **[SingleLinkDobrushin.lean](SingleLinkDobrushin.lean)** formalizes a link-local Dobrushin
  heat-bath calculus ([Dobrushin, *Funct. Anal. Appl.* 2 (1968), 302–312](https://doi.org/10.1007/BF01075682))
  directly on the 4D `SU(N)` Wilson Haar-Gibbs measure (`linkOsc`, `linkGibbsUpdate`,
  `linkOsc_linkGibbsUpdate_self`, `linkOsc_linkGibbsUpdate_ne_le`,
  `sum_sharedIncidentPlaquettes_le_eighteen`, `weighted_dobrushin_row_sum_le` $\le 72 \beta e^\gamma$).
- **[VolumeUniformClusterGap.lean](VolumeUniformClusterGap.lean)** iterates sequential complement
  heat-bath sweeps `gibbsComplementSweep` across $(Link4D\ L) \setminus B_\tau$ for $72\beta e^\gamma < 1$:
  - **Finite-torus $C^0$ oscillation-weighted exponential clustering**
    (`abs_sliceConnectedCorrelator_le_volumeUniformDecay`: prefactor depends on observable oscillation
    sum $(\sum_{e \in B_0} \delta_e(O))^2$, uniform in $L$ and $N$ once $\sum_e \delta_e(O)$ is bounded),
    applied to `zeroSliceSpatialPlaquette` and `zeroSliceCubicScalarPlaquette` ($\sum_e \delta_e \le 8$);
  - **Volume-uniform zero-time variance lower bounds** for both $P_{12}$ and the $S_3$-symmetric
    spatial plaquette $P_{\mathrm{cubic}}$
    (`zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform`:
    $e^{-12\beta} v_{\mathrm{Haar}}(N) \le C_{P_{12}}(0) \le 1$;
    `zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform`:
    $\frac{1}{9} e^{-12\beta} v_{\mathrm{Haar}}(N) \le C_{P_{\mathrm{cubic}}}(0) \le 1$).
- **[UniqueInfiniteVolumeLimit.lean](UniqueInfiniteVolumeLimit.lean)** embeds finite 4D boxes
  `Lbox S` into arbitrary 4D periodic tori $L$, proves interior heat-bath intertwining
  (`linkGibbsUpdate_restrictToBox`) and finite-volume comparison (`abs_wilsonExpectation_restrictToBox_sub_le`),
  and generalizes thermodynamic uniqueness and decay to **arbitrary $C^0$ continuous gauge-invariant
  finite-box zero-slice spatial observables** `IsLocalZeroSliceBoxObservable Φ` (`liftLocalZeroSliceObservable Φ x`):
  - **Universal subsequence-free $\mathbb{Z}^4$ thermodynamic convergence**
    (`tendsto_infiniteVolumeLocalCrossCorrelator_of_exhausting`,
    `abs_sliceConnectedCrossCorrelator_liftLocal_sub_le`) along **every** exhausting 4D torus sequence
    $L^{(k)} \to \infty^4$ (arbitrary anisotropic aspect ratios, even or odd);
  - **Self-improved unit-prefactor infinite-volume $L^2(\mathcal{H}_{\mathrm{OS}})$ contraction at the full doubled rate $m(\beta) = -\ln(72\beta) > 0$**
    (`infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap`,
    `abs_infiniteVolumeLocalCrossCorrelator_le_sharp_l2`): combining $C^0$ Dobrushin clustering at
    every $0 < \gamma < -\ln(72\beta)$ with 4D `SU(N)` site- and link-hyperplane OS reflection
    positivity (`IsStieltjesHankelPositiveCorrelator`) and log-convex self-improvement eliminates
    both the observable oscillation prefactor $(\sum_e \delta_e(\Phi))^2$ and the spatial support-box
    volume $S^3$, proving for **all** $C^0$ local zero-slice observables $\Phi, \Psi$ and **all** $\tau \in \mathbb{N}$:
    $$0 \le G_\Phi(\tau) \le G_\Phi(0)\,(72\beta)^\tau, \qquad
      |G_{\Phi, \Psi}(\tau)| \le (72\beta)^\tau \sqrt{G_\Phi(0)\,G_\Psi(0)};$$
  - Instantiates both `unique_infiniteVolume_zeroSlicePlaquette_sharp_massGap` and the
    $S_3$-symmetric spatial-plaquette infinite-volume correlator decay theorem
    `unique_infiniteVolume_zeroSliceCubicPlaquette_sharp_massGap`
    ($0 < \frac{1}{9} e^{-12\beta} v_{\mathrm{Haar}}(N) \le G_{\mathrm{cubic}, \infty}(0) \le 1$; note
    that `SliceCorrelatorHankel.lean` proves invariance under spatial axis permutations $S_3$ rather
    than full signed octahedral $O_h$ representation projection, and the infinite-volume theorem
    proves strictly positive zero-time variance $G_{\mathrm{cubic}, \infty}(0) > 0$ together with
    exponential upper decay $0 \le G_{\mathrm{cubic}, \infty}(\tau) \le G_{\mathrm{cubic}, \infty}(0)(72\beta)^\tau$
    without yet establishing strict positive-time non-vanishing $G_{\mathrm{cubic}, \infty}(\tau) > 0$ on $\mathbb{Z}^4$).

## Comparison with Prior Literature, Public Benchmarks, and Remaining Continuum Obstacles

- **Strong-Coupling Infinite-Volume Uniqueness and Exponential Decay — [Osterwalder and Seiler (1978)](https://doi.org/10.1016/0003-4916(78)90039-8), [Shen, Zhu, and Zhu, *Commun. Math. Phys.* 400 (2023), 805–851 (`arXiv:2204.12737`)](https://arxiv.org/abs/2204.12737) (Eq. (1.3), Theorem 1.2, Corollary 1.6), and AIRR Strong-Coupling Preprints ([ARR-2026-3D3MXHMDWF9XV8G8](https://airr.science/papers/ARR-2026-3D3MXHMDWF9XV8G8/), [ARR-2026-7AMMR2RJT19NSB7N](https://airr.science/papers/ARR-2026-7AMMR2RJT19NSB7N/)):**
  Strong-coupling lattice mass-gap and uniqueness theorems at fixed lattice spacing are classical in
  mathematical physics (Osterwalder–Seiler 1978); all fixed-$\beta$ results in Modules 23–25 operate
  at fixed lattice spacing and are **not** claimed as an independent mathematical advance beyond the
  published strong-coupling literature or as a solution to the weak-coupling continuum Clay Millennium Problem:
  1. *Coupling domain*: In Wilson normalization $\beta = 2N / g_0^2$, Shen–Zhu–Zhu (`arXiv:2204.12737`, Eq. (1.3), Theorem 1.2, Corollary 1.6) establish infinite-volume uniqueness and exponential correlation decay for $\beta < N^2 / 48$ via continuous-time Langevin Ricci curvature (and [ARR-2026-7AMMR2RJT19NSB7N](https://airr.science/papers/ARR-2026-7AMMR2RJT19NSB7N/) claims temporal-gauge Stein–Weingarten LSI bounds up to $\beta < (3/100) N^2$), which strictly contain our $N$-independent single-link Dobrushin domain $0 < \beta < 1 / 72$ for all $N \ge 2$.
  2. *Relationship to smooth-observable decay, OS log-convexity, and Lean 4 formalizations*: Because 4D Osterwalder–Seiler reflection positivity, log-convex prefactor elimination, and Stone–Weierstrass $C^\infty \to C^0$ uniform approximation on the compact manifold $SU(N)^{B_0}$ can likewise be combined with known smooth-observable exponential decay bounds (such as Shen–Zhu–Zhu Corollary 1.6), unit-prefactor elimination on $C^0$ local zero-slice observables is an exact structural consequence of OS double-Hankel positivity rather than an independent extension beyond the known strong-coupling regime. What Modules 23–25 provide is a self-contained, zero-`sorry` Lean 4 proof directly from $SU(N)$ Haar integration and the 4D periodic Wilson action with explicit discrete Dobrushin rate $-\ln(72\beta)$ and subsequence-free convergence across arbitrary anisotropic exhausting 4D tori $L^{(k)} \to \infty^4$ (comparing with the recent Lean 4 formalization [ARR-2026-3D3MXHMDWF9XV8G8](https://airr.science/papers/ARR-2026-3D3MXHMDWF9XV8G8/) of Dec 13, 2026, which covers $0 < \beta \le \frac{1}{4}\ln(393/392) \approx 6.37 \times 10^{-4}$ on $(\mathbb{Z}/N\mathbb{Z})^3$ via a subsequential discrete-time thermodynamic limit).
- **OpenAI / Yang–Mills Group Assessment ([Nov 25, 2026](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.pdf)) and Palomar `PALOMAR-2026-12-12-000048` ([Dec 12, 2026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000048&version=1)):**
  verify fixed-volume UV scaling or abstract Hilbert-space collar-decay operator reductions while leaving the continuum mass gap and unique continuum infinite-volume limit open.

**Independent Open Obstacles Remaining for the 4D Yang–Mills Continuum Millennium Problem:**
`continuum_positiveTimeOrigin_cubicPlaquette_massGap`,
`continuum_positiveTimeOrigin_cubicPlaquette_massGap_of_gaugeInvariantSlabCovariance`, and
`continuum_infinitePhysicalVolume_unit_massGap_of_blockTransferContraction` are **conditional
single-channel fixed-step ($\delta > 0$) continuum scaling bridges**. Constructing quantum Yang–Mills
theory on $\mathbb{R}^4$ with a positive mass gap requires resolving four distinct open steps:
1. **Infinite physical 4-volume ($a_k L_k(\mu) \to \infty$ for all $\mu \in \{0, 1, 2, 3\}$)**: explicitly enforced as a hypothesis in the continuum bridge theorems;
2. **Weak-coupling ($\beta_k \to \infty$) spatial-volume-uniform multiscale slab contraction**: proving `HasGaugeInvariantSlabCovarianceDecay N (L_k) (M_k) (ℓ_k) (β_k) (q_k)` (equivalently `HasBlockTransferContraction`) across physical block thickness $\ell_k \propto a(N, \Lambda_L, \beta_k)^{-1}$ ($\ell_k \ge 2$) with $-\ln(q_k)/(\ell_k a_k) \ge m_{\mathrm{phys}} > 0$ uniformly in spatial volume $L_k(1) L_k(2) L_k(3)$ (independent of single-slice Doeblin iteration, where $\ell_k$ cancels and the physical rate vanishes by `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`);
3. **Positive-time continuum correlator convergence, sub-horizon UV log control, and positive-time non-collapse ($H(1) > 0$) as $a_k \to 0$**: while `continuum_positiveTimeOrigin_cubicPlaquette_massGap` avoids any finite convergence assumption on $C_k(0) / C_k(m_k)$ at $t = 0$ and discharges finite-torus denominator positivity $0 < C_{P_{\mathrm{cubic}}, k}(m_k)$ unconditionally, proving existence of $H(n) = \lim_{k \to \infty} C_k((n+1) m_k) / C_k(m_k)$ with $(m_k \ln(C_k(0)/C_k(m_k))) / M_k \to 0$ and non-vanishing positive-time decay ratio $H(1) = \lim_{k \to \infty} C_k(2 m_k) / C_k(m_k) > 0$ as $a_k \to 0$ remains open;
4. **Full $\mathbb{R}^4$ Osterwalder–Schrader reconstruction and all-sector Hamiltonian gap**: establishing full $SO(4)$ Euclidean invariance, Wightman/OS axioms on $\mathbb{R}^4$, and a uniform spectral gap across the entire vacuum-orthogonal Hilbert space $\Omega^\perp$ beyond single zero-slice correlator channels.
