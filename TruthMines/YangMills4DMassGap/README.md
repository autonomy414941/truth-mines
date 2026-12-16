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
  OS Hankel matrix positive-semidefiniteness on the half-torus** ($L_0 = 2M$:
  `sliceConnectedCorrelator_hankel_sampled_complex_nonneg` for $\tau_j \le M$,
  `sliceConnectedCorrelator_hankel_complex_nonneg` and `sliceConnectedCorrelator_hankel_real_nonneg`
  for $K \le M$) for the connected two-point correlator
  $C_O(\tau) = \langle O(0) O(\tau)\rangle_\beta - \langle O\rangle_\beta^2$ of any continuous
  zero-slice spatial observable, together with $|C_O(\tau)| \le C_O(0)$ across all $\tau \in \mathbb{N}$
  (`abs_sliceConnectedCorrelator_le_zero`), half-torus even-time log-convexity
  (`sliceConnectedCorrelator_even_logConvex` for $1 \le t$ and $t + 1 \le M$), and strict zero-time
  positivity for both the single-plane spatial plaquette `zeroSliceSpatialPlaquette`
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
    3. **Direct multiscale slab collapse, Elitzur pure-gauge zero-mode annihilation, centered two-region gauge-invariant slab covariance–variance equivalence, and conditional-variance Poincaré floor**
       (`foldedTransfer_gaugeTransform`, `blockFoldedTransfer_eq_foldedTransfer_last`,
       `pastGaugeProject`, `blockFoldedTransfer_pastGaugeProject_eq`,
       `blockFoldedTransfer_sub_pastGaugeProject_eq_zero`,
       `HasGaugeInvariantBlockTransferContraction`, `hasBlockTransferContraction_iff_gaugeInvariant`,
       `HasGaugeInvariantSlabCovarianceDecay`,
       `hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance`,
       `HasCenteredGaugeInvariantSlabCovarianceDecay`,
       `hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance`,
       `hasCenteredGaugeInvariantSlabCovarianceDecay_zero_coupling`,
       `wilsonExpectation_foldedTransfer_pythagoras`,
       `HasGaugeInvariantSlabConditionalVarianceFloor`,
       `hasBlockTransferContraction_iff_slabConditionalVarianceFloor`):
       collapses the $\ell$-fold iterated operator `blockFoldedTransfer M k β ℓ h` identically to
       the single direct slab conditional expectation `foldedTransfer M (k + ℓ - 1) β h` across an
       interior buffer slab of thickness $\ell - 1$, proves that for $\ell \ge 2$ and **all**
       $\beta \in \mathbb{R}$ (including $\beta \to \infty$) all pure-gauge fluctuations
       $h - \mathrm{pastGaugeProject}_{M,k}(h)$ are identically annihilated (`= 0`), and proves that
       for $\ell \ge 2$ on $L_0 = 2M$, `HasBlockTransferContraction N L M ℓ β q` is **equivalent** to:
       - **Centered two-region gauge-invariant slab covariance–variance decay**
         (`HasCenteredGaugeInvariantSlabCovarianceDecay`, valid for **arbitrary** continuous
         globally $SU(N)$ gauge-invariant $h$ on `IsPastFoldedLink M (s * ℓ)` and $g$ on
         `¬IsPastFoldedLink M (s * ℓ + ℓ - 1)` without mean-zero restrictions, and equivalently
         $\langle h g\rangle_\beta^2 \le q^2 \langle h^2\rangle_\beta \langle g^2\rangle_\beta$ when
         $\langle h\rangle_\beta = 0$):
         $$\operatorname{Cov}_{N, L, \beta}(h, g)^2 \;\le\; q^2\,\operatorname{Var}_{N, L, \beta}(h)\,\operatorname{Var}_{N, L, \beta}(g);$$
       - **Interior-slab gauge-invariant conditional-variance Poincaré floor**
         (`HasGaugeInvariantSlabConditionalVarianceFloor`, for continuous globally $SU(N)$
         gauge-invariant $h$ on `IsPastFoldedLink M (s * ℓ)` with $\langle h\rangle_\beta = 0$):
         $$(1 - q^2)\,\langle h^2\rangle_\beta \;\le\;
           \big\langle \big(h - \mathrm{foldedTransfer}_{M,\,s\ell + \ell - 1,\,\beta}(h)\big)^2\big\rangle_\beta.$$
- **[LinkReflectionPositivity.lean](LinkReflectionPositivity.lean)** formalizes **exact 4D `SU(N)`
  link-hyperplane (mid-plane) Osterwalder–Seiler reflection positivity** across $x_0 = 1/2$ and
  $x_0 = M + 1/2$ (`linkReflectConfig`, `wilsonExpectationC_linkReflect_pos`) via conditional Haar
  gauge elimination of both crossing temporal link slabs and real/imaginary `SU(N)` matrix-entry
  series factorization ($L_0 = 2M$, $M \ge 2$, $\beta \ge 0$), establishing:
  - **All-order shifted OS Hankel positivity and half-torus unit-step log-convexity / monotonicity**
    (`sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg` for $\tau_j + 1 \le M$,
    `sliceConnectedCorrelator_shiftedHankel_complex_nonneg` for $K + 1 \le M$ on $C_O(\tau_i + \tau_j + 1)$,
    all-time non-negativity $0 \le C_O(\tau)$ for all $\tau \in \mathbb{N}$ via periodic reflection
    `sliceConnectedCorrelator_nonneg_all_times`, half-torus unit-step three-point log-convexity
    $C_O(\tau)^2 \le C_O(\tau - 1) C_O(\tau + 1)$ for $1 \le \tau \le M$ in
    `sliceConnectedCorrelator_unit_logConvex`, **half-torus unit-step monotonicity**
    $C_O(\tau_2) \le C_O(\tau_1)$ for $0 \le \tau_1 \le \tau_2 \le M$ in
    `sliceConnectedCorrelator_unit_antitone`—noting that periodic mirror symmetry
    $C_O(2M - \tau) = C_O(\tau)$ reflects the profile symmetrically on $[M, 2M]$—and parity-free
    half-torus block-transfer decay for $0 \le \tau \le \lfloor M/\ell\rfloor \ell$ in
    `sliceConnectedCorrelator_unit_le_of_blockTransferContraction`);
  - **Strict all-coupling ($\beta > 0$) positive-time non-vanishing and 4D-volume-uniform localized mid-plane reflection-series unit-step lower bounds**
    (`zeroSliceSpatialPlaquette_correlator_pos`, `zeroSliceCubicScalarPlaquette_correlator_pos`,
    `sliceConnectedCorrelator_ge_pow_unit_ratio`,
    `zeroSliceSpatialPlaquette_correlator_zero_sq_le_one`,
    `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one`):
    $0 < C_{P_{12}}(\tau)$ and $0 < C_{P_{\mathrm{cubic}}}(\tau)$ for **every** $\tau \in \mathbb{N}$
    (odd and even, extended across all $\mathbb{N}$ by periodic reflection and period-$2M$
    invariance), every $N \ge 2$, every $\beta > 0$, and every even-time 4D torus ($L_0 = 2M$,
    $M \ge 2$, $L_\mu \ge 2$ for all $\mu$), together with the **4D-volume-uniform all-coupling ($\beta > 0$)
    unit-step lower bounds** (proved by isolating only the $|S| \le 4|\iota|$ crossing temporal
    plaquettes incident to the observable's zero-slice spatial links while keeping the remaining
    mid-plane crossing plaquettes inside an exact reflection-positive complementary kernel)
    $$C_{P_{12}}(0)^2 \;\le\; e^{12\beta}\!\left(2 + \frac{768 N^6}{\beta^4}\right) C_{P_{12}}(1), \qquad
      C_{P_{\mathrm{cubic}}}(0)^2 \;\le\; e^{36\beta}\!\left(2 + \frac{768 N^6}{\beta^4}\right) C_{P_{\mathrm{cubic}}}(1),$$
    and $C_O(0)\,(C_O(1)/C_O(0))^\tau \le C_O(\tau)$ for all $0 \le \tau \le M$ — with constants
    **completely independent of all four torus dimensions $L_0, L_1, L_2, L_3$**.
- **[ContinuumMassGapBridge.lean](ContinuumMassGapBridge.lean)** connects 4D `SU(N)` block-transfer
  contraction and double-Hankel positivity to the two-loop asymptotic-freedom spacing
  `twoLoopLatticeSpacing N Λ_L β` ($b_1 / (2 b_0^2) = 51 / 121$, `twoLoopExponent_eq`,
  `tendsto_twoLoopLatticeSpacing_zero`):
  - Formalizes **full all-order Stieltjes double-Hankel positivity**
    `IsStieltjesHankelPositiveCorrelator G` (both unshifted $G(i+j)$ and shifted $G(i+j+1)$ across all
    matrix orders $K$, witnessed by `isStieltjesHankelPositiveCorrelator_expDecay`, restricting the
    spectral measure to $[0, \infty)$), proves that **combining Stieltjes double-Hankel positivity
    with the zero-time upper bound `∀ n, G n ≤ G 0`** (inherited from half-torus periodic
    reflection monotonicity `sliceConnectedCorrelator_unit_antitone` once $(n+1) m_k \le M_k$, which
    confines the transfer spectrum to $[0, 1]$) algebraically yields unit-step
    `IsContinuumOSCorrelator G` and `Antitone G` on all $n \in \mathbb{N}$
    (`IsStieltjesHankelPositiveCorrelator.isContinuumOSCorrelator`), proves parity-free inheritance
    from finite 4D `SU(N)` tori (`continuum_sliceCorrelator_stieltjesHankelPositive` and
    shifted-origin `continuum_positiveTimeOrigin_stieltjesHankelPositive`), and proves **log-convex
    endpoint self-improvement** (`IsContinuumOSCorrelator.le_mul_exp_of_eventually_le`,
    `IsContinuumOSCorrelator.le_mul_pow_of_forall_lt`), completely eliminating arbitrary
    exponential-decay prefactors;
  - Separates **unconditional subsequential positive-time continuum existence** from **macroscopic-physical-volume fixed-physical-thickness contraction and positive-time non-collapse**:
    1. *Unconditional subsequential fixed-$\delta$ single-channel continuum correlator existence (zero `hlim` and zero block-contraction hypotheses)*
       (`exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes`): along any weak-coupling
       lattice sequence with $\beta_k \to \infty$, $L_k(\mu)\,a(N, \Lambda_L, \beta_k) \to \infty$
       ($\mu \in \{0,1,2,3\}$), and $m_k\,a(N, \Lambda_L, \beta_k) \to \delta > 0$, half-torus OS
       monotonicity forces $0 \le C_{P_{\mathrm{cubic}}, k}((n+1)m_k) / C_{P_{\mathrm{cubic}}, k}(m_k) \le 1$
       eventually for each fixed $n$, so Tychonoff compactness of $[0, 1]^{\mathbb{N}}$ extracts a
       subsequence $\varphi$ along which $H(n) = \lim_{j \to \infty} C_{\varphi(j)}((n+1)m_{\varphi(j)}) / C_{\varphi(j)}(m_{\varphi(j)})$
       exists simultaneously for all $n \in \mathbb{N}$ with $H(0) = 1$,
       `IsStieltjesHankelPositiveCorrelator H`, `IsContinuumOSCorrelator H`, and `Antitone H`
       (never requiring $C_k(0) / C_k(m_k)$ to converge finitely; by itself this fixed-$\delta$
       single-observable compactness limit permits both massless $H \equiv 1$ and infinite-mass
       collapse $H(n) = \mathbf{1}_{n=0}$);
    2. *Macroscopic-physical-volume (`D_phys ≤ L'_i a(β_k)`) and spatial-volume-uniform fixed-physical-thickness (`ℓ = ⌈d_blk / a⌉`) non-collapsing two-sided single-channel continuum mass-gap construction*
       (`tendsto_ceil_div_twoLoopLatticeSpacing_mul`,
       `tendsto_uvContactHorizon_zero_of_correlator_zero_ge`,
       `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling`,
       `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling`,
       `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlab_and_doubling`,
       `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlabConditionalVarianceFloor_and_doubling`):
       setting $\ell(\beta) := \lceil d_{\mathrm{blk}} / a(N, \Lambda_L, \beta)\rceil$ ($d_{\mathrm{blk}} > 0$,
       so $\ell(\beta_k) \ge 2$ eventually and $\ell(\beta_k)\,a(\beta_k) \to d_{\mathrm{blk}}$), if a
       single contraction constant $q_0 \in (0, 1)$ satisfies
       `HasCenteredGaugeInvariantSlabCovarianceDecay` (equivalently
       `HasGaugeInvariantSlabConditionalVarianceFloor`) **uniformly across all 4D periodic tori $L'$
       ($L'_0 = 2M'$) of macroscopic physical spatial width $L'_1 a(\beta_k), L'_2 a(\beta_k), L'_3 a(\beta_k) \ge D_{\mathrm{phys}} > 0$**
       (avoiding femtoscopic $a_k L_{\min} \to 0$ tori while covering every infinite-physical-4-volume
       sequence $L_k(\mu)\,a(\beta_k) \to \infty$), together with sub-horizon UV log growth
       $(m_k \ln(C_k(0)/C_k(m_k))) / M_k \to 0$ (**discharged unconditionally** under
       $(m_k^2 \beta_k) / M_k \to 0$ in `VolumeUniformClusterGap.lean` below) and **uniform
       positive-time doubling** $c_0\,C_k(m_k) \le C_k(2 m_k)$ ($c_0 > 0$, ruling out
       infinite-mass collapse $H = \mathbf{1}_{n=0}$), then the extracted continuum correlator $H$
       satisfies $c_0 \le H(1)$, strict all-time bounds
       $$0 \;<\; c_0^n \;\le\; H(n) \;\le\; \exp\!\left(-\frac{-\ln q_0}{d_{\mathrm{blk}}}\,n\delta\right)
         \qquad \forall\; n \in \mathbb{N},$$
       and a **two-sided finite positive single-channel continuum effective-mass sandwich**
       $$0 \;<\; \frac{-\ln q_0}{d_{\mathrm{blk}}} \;\le\; m_{\mathrm{gap}} \;\le\; \frac{-\ln c_0}{\delta} \;<\; +\infty$$
       (where $m_{\mathrm{gap}} = \lim_{n \to \infty} -\frac{1}{\delta}\ln(H(n+1)/H(n))$ is the
       fixed-step continuum effective mass in the `zeroSliceCubicScalarPlaquette` channel, distinct
       from the full all-sector Hamiltonian spectral gap on $\Omega^\perp$ over $\mathbb{R}^4$ in
       [Jaffe and Witten, p. 6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6);
       alongside sequence-specific conditional bridges
       `continuum_positiveTimeOrigin_cubicPlaquette_massGap`,
       `continuum_positiveTimeOrigin_cubicPlaquette_massGap_of_gaugeInvariantSlabCovariance`, and
       `continuum_infinitePhysicalVolume_unit_massGap_of_blockTransferContraction`);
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
  - **Volume-uniform zero-time variance and all-coupling ($\beta > 0$) positive-time ratio lower bounds, plus unconditional continuum UV contact-horizon discharge**
    (`zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform`:
    $e^{-12\beta} v_{\mathrm{Haar}}(N) \le C_{P_{12}}(0) \le 1$;
    `zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform`:
    $\frac{1}{9} e^{-12\beta} v_{\mathrm{Haar}}(N) \le C_{P_{\mathrm{cubic}}}(0) \le 1$;
    `zeroSliceSpatialPlaquette_correlator_ratio_ge_volumeUniform` and
    `zeroSliceCubicScalarPlaquette_correlator_ratio_ge_volumeUniform`: explicit closed-form
    all-coupling $\beta > 0$, 4D-volume-uniform lower bounds
    $C_{P_{12}}(0)\,r_P(N,\beta)^\tau \le C_{P_{12}}(\tau)$ and
    $C_{P_{\mathrm{cubic}}}(0)\,r_C(N,\beta)^\tau \le C_{P_{\mathrm{cubic}}}(\tau)$ for all
    $0 \le \tau \le M$, where $r_C(N,\beta) = v_{\mathrm{Haar}}(N) / (9 e^{48\beta}(2 + 768 N^6 / \beta^4)) > 0$;
    `tendsto_cubicPlaquette_uvContactHorizon_zero`: **unconditionally discharges `huv_log`** across
    every 4D `SU(N)` ($N \ge 2$) scaling sequence under the purely geometric temporal-extent choice
    $(m_k^2 \beta_k) / M_k \to 0$, yielding the **`huv_log`-free two-hypothesis continuum mass-gap
    theorems**
    `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling_uvDischarged`
    and
    `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling_uvDischarged`).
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
  - **Strict all-time positive-time non-vanishing, explicit two-sided exponential bounds, and effective-mass convergence on infinite volume $\mathbb{Z}^4$**
    (`unique_infiniteVolume_zeroSlicePlaquette_sharp_massGap`,
    `unique_infiniteVolume_zeroSliceCubicPlaquette_sharp_massGap`,
    `unique_infiniteVolume_zeroSlicePlaquette_twoSided_and_effectiveMass`,
    `unique_infiniteVolume_zeroSliceCubicPlaquette_twoSided_and_effectiveMass`):
    passing the 4D-volume-uniform ratio bounds to the unique $\mathbb{Z}^4$ limit proves
    $0 < G_\infty(\tau)$ and $0 < G_{\mathrm{cubic}, \infty}(\tau)$ for **all** $\tau \in \mathbb{N}$
    ($0 < \beta < 1/72$, $N \ge 2$), explicit two-sided exponential bounds
    $G_{\mathrm{cubic}, \infty}(0)\,r_C(N, \beta)^\tau \le G_{\mathrm{cubic}, \infty}(\tau) \le G_{\mathrm{cubic}, \infty}(0)(72\beta)^\tau$,
    and convergence of the $\mathbb{Z}^4$ effective mass $-\ln(G_{\mathrm{cubic}, \infty}(\tau+1)/G_{\mathrm{cubic}, \infty}(\tau))$
    to a finite positive $\mathbb{Z}^4$ spectral gap $m_{\mathbb{Z}^4} \in [-\ln(72\beta), -\ln r_C(N, \beta)]$
    (note that `SliceCorrelatorHankel.lean` proves invariance under spatial axis permutations $S_3$
    rather than full signed octahedral $O_h$ representation projection).

## Comparison with Prior Literature, Public Benchmarks, and Remaining Continuum Obstacles

| Work | Model & Observable Scope | Volume Quantification | Weak-Coupling ($\beta \to \infty$) Rate Achieved |
| :--- | :--- | :--- | :--- |
| **[Shen, Zhu, and Zhu (2023), `arXiv:2204.12737`](https://arxiv.org/abs/2204.12737)** (paper; cf. [Osterwalder–Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8), [ARR-2026-7AMMR2RJT19NSB7N](https://airr.science/papers/ARR-2026-7AMMR2RJT19NSB7N/)) | 4D `SU(N)` Wilson lattice gauge theory; smooth cylinder / gauge-invariant observables via Langevin Ricci curvature | Subsequence-free unique $\mathbb{Z}^4$ thermodynamic limit at fixed lattice spacing | None (strong coupling $\beta < N^2 / 48$, fixed lattice spacing) |
| **[Eriksson (Dec 13, 2026), `ARR-2026-3D3MXHMDWF9XV8G8`](https://airr.science/papers/ARR-2026-3D3MXHMDWF9XV8G8/)** (Lean 4) | 3+1D normalized `SU(k)` Wilson transfer operator ($k \ge 2$) on $(\mathbb{Z}/N\mathbb{Z})^3$ contracting $\Omega^\perp$ by $1/2$ per step | Spatial-volume-uniform across $(\mathbb{Z}/N\mathbb{Z})^3$ ($N \ge 2$); subsequential discrete-time thermodynamic limit | None (strong coupling $0 < \beta \le \frac{1}{4}\ln(393/392) \approx 6.37 \times 10^{-4}$, fixed lattice spacing) |
| **[Palomar `PALOMAR-2026-12-12-000048`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000048&version=1)** (`YMCollarReduction`, Lean 4) | Abstract Hilbert-space bounded self-adjoint operator $T$ and abstract trial words (no `SU(N)` Haar measure, 4D lattice configs, gauge group action, or Wilson action) | Abstract operator parameters (no 4D lattice torus or spatial volume) | None (abstract operator reduction only) |
| **This Draft (`TruthMines.YangMills4DMassGap`, Lean 4)** | Concrete 4D periodic `SU(N)` Haar–Wilson Gibbs measure (`N ≥ 2`), all-order site + link OS Hankel positivity, all-coupling 4D-volume-uniform positive-time lower bounds, centered two-region gauge-invariant slab covariance & interior-slab Poincaré floor (`ℓ ≥ 2`), UV-safe positive-time-origin continuum ratio $H(n)$ (`huv_log` discharged unconditionally), and $C^0$ local zero-slice observables on $\mathbb{Z}^4$ | Subsequence-free anisotropic $\mathbb{Z}^4$ limit with strict all-time $G_\infty(\tau) > 0$ ($0 < \beta < 1/72$); unconditional subsequential fixed-$\delta$ continuum limit $[0, 1]^{\mathbb{N}}$; macroscopic physical-volume ($\forall i,\; L'_i a(\beta_k) \ge D_{\mathrm{phys}} > 0$) fixed-physical-thickness ($\ell = \lceil d_{\mathrm{blk}} / a(\beta)\rceil$) single-channel continuum mass-gap bridge | None unconditionally proved yet (**open target**: uniform $q_0 < 1$ in `HasCenteredGaugeInvariantSlabCovarianceDecay` at $\ell(\beta) = \lceil d_{\mathrm{blk}} / a(\beta)\rceil$ across macroscopic spatial widths $L'_i a(\beta) \ge D_{\mathrm{phys}}$ as $\beta \to \infty$, plus positive-time doubling $c_0 > 0$) |

- **Strong-Coupling Context (`0 < β < 1/72` vs. Classical Literature):**
  Strong-coupling lattice mass-gap and uniqueness theorems at fixed lattice spacing are classical
  ([Osterwalder–Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8); [Shen–Zhu–Zhu 2023, `arXiv:2204.12737`](https://arxiv.org/abs/2204.12737), Eq. (1.3), Theorem 1.2, Corollary 1.6 covering $\beta < N^2 / 48$).
  All fixed-$\beta$ theorems in Modules 23–25 operate strictly within that classical strong-coupling
  regime (providing a self-contained, zero-`sorry` Lean 4 proof directly from `SU(N)` Haar integration
  with unit-prefactor OS log-convex self-improvement at rate $-\ln(72\beta)$ and strict all-time
  positivity $G_\infty(\tau) > 0$ across arbitrary anisotropic exhausting 4D tori) and are **not**
  claimed as an advance beyond published strong-coupling results or as a solution to the
  weak-coupling continuum Clay Millennium Problem.
- **Target Open Weak-Coupling Estimate Isolated by Sections 6, 9 & 10:**
  Unlike `PALOMAR-2026-12-12-000048` (which works on an abstract Hilbert space without `SU(N)` gauge
  fields) and fixed-spacing strong-coupling formalizations (`ARR-2026-3D3MXHMDWF9XV8G8`), Sections 6,
  9, and 10 of `CenterNeutralClusterGap.lean`, `ContinuumMassGapBridge.lean`, and
  `VolumeUniformClusterGap.lean` isolate a concrete, purely gauge-invariant 4D `SU(N)` weak-coupling
  target directly on the Wilson Haar-Gibbs measure with **`huv_log` already discharged
  unconditionally** under $(m_k^2 \beta_k) / M_k \to 0$: proving
  `HasCenteredGaugeInvariantSlabCovarianceDecay N L' M' ⌈d_blk / a(β)⌉ β q₀` (equivalently the
  interior-slab conditional-variance Poincaré floor
  `HasGaugeInvariantSlabConditionalVarianceFloor N L' M' ⌈d_blk / a(β)⌉ β q₀`) with a single
  $q_0 \in (0, 1)$ uniformly across all macroscopic physical spatial widths
  $L'_1 a(\beta), L'_2 a(\beta), L'_3 a(\beta) \ge D_{\mathrm{phys}} > 0$ as $\beta \to \infty$
  (avoiding femtoscopic $a(\beta) L_{\min} \to 0$ deconfinement tori, with pure-gauge zero modes
  already eliminated at $\ell \ge 2$ by `blockFoldedTransfer_sub_pastGaugeProject_eq_zero`), paired
  with uniform positive-time doubling $c_0\,C_k(m_k) \le C_k(2 m_k)$ ($c_0 > 0$).

**Independent Open Obstacles Remaining for the 4D Yang–Mills Continuum Millennium Problem:**
While `exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes` proves **unconditional
subsequential existence** of a normalized Stieltjes/double-Hankel-positive fixed-$\delta$
positive-time single-observable continuum correlator $H : \mathbb{N} \to [0, 1]$ ($H(0) = 1$,
`Antitone H`) along every scaling sequence $\beta_k \to \infty$, and
`tendsto_cubicPlaquette_uvContactHorizon_zero` **unconditionally discharges the UV contact-term
horizon `huv_log`** under the geometric temporal-extent choice $(m_k^2 \beta_k) / M_k \to 0$,
constructing quantum Yang–Mills theory on $\mathbb{R}^4$ with a finite positive mass gap requires
resolving four open steps:
1. **Weak-coupling ($\beta_k \to \infty$) macroscopic-physical-volume fixed-physical-thickness slab contraction (`hmacro_slab` / `hmacro_floor`)**: proving `HasCenteredGaugeInvariantSlabCovarianceDecay` (or `HasGaugeInvariantSlabConditionalVarianceFloor`) at physical block thickness $\ell(\beta_k) = \lceil d_{\mathrm{blk}} / a(N, \Lambda_L, \beta_k)\rceil$ with a uniform $q_0 \in (0, 1)$ across all macroscopic physical spatial widths $L'_1 a(\beta_k), L'_2 a(\beta_k), L'_3 a(\beta_k) \ge D_{\mathrm{phys}} > 0$ (independent of single-slice Doeblin iteration, whose physical rate vanishes as $\beta_k \to \infty$ by `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`);
2. **Uniform positive-time doubling (`hdoubling`, ruling out infinite-mass collapse $H = \mathbf{1}_{n=0}$)**: proving a uniform positive-time lower ratio $c_0\,C_k(m_k) \le C_k(2 m_k)$ ($c_0 > 0$) at physical lag $m_k a_k \to \delta > 0$ as $a_k \to 0$, so that $0 < (- \ln q_0) / d_{\mathrm{blk}} \le m_{\mathrm{gap}} \le (-\ln c_0) / \delta < +\infty$;
3. **Uniqueness (subsequence and mesh-$\delta$ independence) of the continuum scaling limit**: upgrading fixed-$\delta$ subsequential compactness convergence (`StrictMono φ`) to a unique continuous-time continuum limit independent of the chosen subsequence and lattice regularization;
4. **Full $\mathbb{R}^4$ Osterwalder–Schrader reconstruction and all-sector Hamiltonian spectral gap**: establishing full $SO(4)$ Euclidean invariance, Wightman/OS axioms on $\mathbb{R}^4$, and a uniform spectral gap across the entire vacuum-orthogonal Hilbert space $\Omega^\perp$ ([Jaffe and Witten, p. 6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6)) beyond single zero-slice correlator channels.
