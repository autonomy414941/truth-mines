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
    subadditivity (`staticPotential_subadditive`), and conditional Fekete string-tension convergence
    $V(r) \ge \sigma(V) r$ (`staticPotential_tendsto_stringTension_and_lowerBound` on abstract
    `IsStaticPotentialProfile V`, which permits both confining $\sigma > 0$ and screened $\sigma = 0$
    profiles and does not claim $\sigma > 0$ from the Wilson measure; witnessed directly from 4D
    `SU(N)` Wilson-loop expectations by `exists_subseq_wilson_staticPotentialProfile` in
    `UnconditionalLoopConfinement.lean`).
- **[UnconditionalLoopConfinement.lean](UnconditionalLoopConfinement.lean)** proves two-axis OS
  plaquette-to-loop domination $\|\langle W_{1\times 1}\rangle_\beta\|^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$
  (`rectWilsonLoop_even_ge_plaquette_pow`) on isotropic even tori `isoTorus (2 * M)`, eliminating
  all loop-positivity hypotheses across every $N \ge 2$, $M \ge 1$, and $\beta > 0$ (this classical
  reflection-positivity / Jensen plaquette-power lower bound overlaps Theorem 3.2(1) / Theorem 4 of
  [Eriksson (Nov 29, 2026), `ARR-2026-7Q0QKC6WC58YMAN6` v1](https://airr.science/papers/ARR-2026-7Q0QKC6WC58YMAN6/),
  which proves $d_\rho^{-1}\langle \chi_\rho(W(\gamma_{R,T}))\rangle \ge (d_\rho^{-1}\langle \chi_\rho(U_p)\rangle)^{R T} > 0$
  for $1 \le R, T \le L - 1$ on $T_L^d$ via temporal-gauge transfer-matrix positivity and two-direction
  Jensen convexity, and is included here as a self-contained Lean 4 building block to discharge
  Wilson-loop positivity hypotheses rather than claimed as an independent mathematical novelty):
  - `rectWilsonLoop_even_pos_all_couplings`: $0 < u_p(\beta)^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$;
  - `finiteStaticPotential_concave_unconditional` and `finiteStaticPotential_ge_max_centerRate_unconditional`;
  - `rectWilsonLoop_logPerArea_twoSided_bounds` (for $1 \le r, t < M$), `exists_beta_logPerArea_le`,
    and `exists_subseq_wilson_staticPotentialProfile` (subsequential thermodynamic/large-$T$
    Wilson-measure static-potential witness satisfying `IsStaticPotentialProfile V` and
    $V(r) \ge -\ln(1 - e^{-12\beta}) > 0$ for all $r \ge 1$ across $\beta \ge \beta_0$).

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
  (`zeroSliceSpatialPlaquette_correlator_zero_pos`) and the **`S₃`-axis-permutation-invariant
  3-plaquette positive-quadrant spatial scalar plaquette**
  `zeroSliceCubicScalarPlaquette` $= \frac{1}{3}(P_{12} + P_{13} + P_{23})$
  (`zeroSliceCubicScalarPlaquette_pullSpatialPerm`,
  `sliceConnectedCorrelator_zeroSliceCubicScalarPlaquette_spatialPerm`,
  `zeroSliceCubicScalarPlaquette_correlator_zero_pos`; note that `zeroSliceCubicScalarPlaquette`
  averages only the 3 positive-quadrant plaquettes at $x$ and is **not** invariant under spatial
  coordinate reflections $x_k \mapsto -x_k$, which is superseded by the full 48-element signed
  octahedral $O_h$ 12-plaquette clover `zeroSliceOctahedralScalarPlaquette` in Section 7 below).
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
       - **Submultiplicative slab-thickness amplification**
         (`hasBlockTransferContraction_mul`,
         `hasCenteredGaugeInvariantSlabCovarianceDecay_mul_thickness`,
         `hasGaugeInvariantSlabConditionalVarianceFloor_mul_thickness`): for $2 \le \ell$ and
         $1 \le m$, thickness-$\ell$ contraction at rate $q$ amplifies to thickness $m\ell$ at rate
         $q^m$ (retaining conditional-variance fraction $1 - q^{2m}$; note that the physical decay
         rate $(-\ln(q^m)) / (m\ell a) = (-\ln q)/(\ell a)$ is invariant under $m$-fold stacking, so
         thickness amplification amplifies an already uniform $q_0 < 1$ at physical scale
         $\ell = \lceil d_{\mathrm{blk}} / a\rceil$ across macroscopic multiples rather than
         rescuing a contraction factor that approaches $1$ too rapidly as $\beta \to \infty$).
       - **Exact 4D `SU(N)` temporal-crown axial gauge elimination, Markov 3D spatial-boundary-slice projection, separation-`ℓ` if-and-only-if reduction, and single-collar conditional-fluctuation variance-ratio floor**
         (`IsFoldedBoundarySpatialLink`, `isFoldedBoundarySpatialLink_midpoint_iff`,
         `singleSliceGaugeTransform`, `isFoldedBoundarySpatialLink_singleSliceGaugeTransform`,
         `gaugeInvariant_congr_comp_and_boundary_of_not_past_pred`,
         `gaugeInvariant_congr_midpointSpatialSlice_of_not_past_pred`,
         `compBoundaryTransfer`, `pastBoundaryTransfer`,
         `wilsonCovariance_past_comp_boundaryTransfer_eq`, `HasSpatialBoundarySliceCovarianceDecay`,
         `hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices`,
         `hasSpatialBoundarySliceCovarianceDecay_of_centeredSlabCovariance`,
         `hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices`,
         `hasSpatialBoundarySliceCovarianceDecay_of_doeblin`,
         `hasSpatialBoundarySliceCovarianceDecay_zero_coupling`,
         `wilsonVariance_foldedTransfer_pythagoras`,
         `blockFoldedTransfer_congr_spatialBoundarySlice`,
         `HasSpatialCollarConditionalVarianceFloor`,
         `hasSpatialBoundarySliceCovarianceDecay_iff_spatialCollarVarianceFloor`,
         `hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor`): gauges away both pendant outer
         temporal-link crowns $k_2 - 1 \to k_2$ and $2M - k_2 \to 2M - k_2 + 1$ simultaneously on
         `¬IsPastFoldedLink M (k₂ - 1)` for every $2 \le k_2 \le M$ (collapsing the endpoint case
         $k_2 = M$ directly onto the single midpoint 3D spatial slice $x_0 = M$), proves that
         `blockFoldedTransfer M k β ℓ h` ($2 \le \ell$, $k + \ell \le M$) maps every continuous
         globally `SU(N)` gauge-invariant past observable $h$ **directly** onto a pure 3D
         spatial-collar observable on `IsFoldedBoundarySpatialLink M (k + ℓ)`
         (`blockFoldedTransfer_congr_spatialBoundarySlice`), and proves **three-way exact equivalence (`↔`) at identical separation $\ell$** ($2 \le \ell$) between:
         1. Full 4D bulk `HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q`;
         2. Two-collar 3D spatial-boundary-slice `HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) β q` across all $(s + 1)\ell \le M$; and
         3. The **single-observable 3D spatial-collar conditional-fluctuation variance-ratio floor** `HasSpatialCollarConditionalVarianceFloor N L M (s * ℓ) ℓ β q`:
            $$(1 - q^2)\,\operatorname{Var}_\beta(h) \;\le\; \left\langle \big(h - \mathrm{blockFoldedTransfer}_{M, s\ell, \beta, \ell}(h)\big)^2 \right\rangle_\beta$$
            across every single continuous gauge-invariant joint two-slice 3D collar observable $h$
            supported on `IsFoldedBoundarySpatialLink M (s * ℓ)` (with **no** second observable $g$ and
            100% of temporal-link and 4D bulk observables eliminated; note that at $k = 0$ and $k = M$
            the collar is a single 3D spatial slice, whereas at interior radii $1 \le k < M$ it consists
            of the two disjoint 3D spatial slices $x_0 = k$ and $x_0 = 2M - k$ carrying decoupled
            $G_{\mathrm{3D}} \times G_{\mathrm{3D}}$ slice gauge invariance
            `isFoldedBoundarySpatialLink_singleSliceGaugeTransform`, on which $h$ may depend **jointly**
            under the 4D Wilson Gibbs measure; and because the equivalence preserves the exact
            contraction rate $q$, the finite-torus Doeblin witness approaches $1$ in the
            weak-coupling / large-volume limit while the $\beta = 0$ witness $q = 0$ does not yield a
            uniform $q_0 < 1$ as $\beta_k \to \infty$).
       - **Two-replica inner conditional resampling, volume-free multi-link Glauber orthogonal telescope with explicit residual, exhaustive multi-sweep residual decay, and plaquette-disjoint undistorted collapse**
         (`foldedCondVariance`, `foldedCondVariance_eq_foldedTransfer_sub_sq`,
         `foldedCondVariance_congr_spatialBoundarySlice`,
         `wilsonExpectation_foldedCondVariance_eq`,
         `hasSpatialCollarConditionalVarianceFloor_iff_twoReplica`,
         `not_mem_boundaryFinset_of_isRungPlaquette_of_isPastFoldedLink`,
         `actionRung_update_of_isPastFoldedLink`,
         `linkHaarMean`, `linkHaarVariance`, `linkHaarVariance_eq_half_twoReplica`,
         `exp_neg_twelve_mul_linkHaarVariance_le_linkGibbsUpdate`,
         `pastLinkGibbsSweep`, `pastLinkGibbsFluctSum`, `pastLinkHaarVarSum`,
         `wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum`,
         `wilsonExpectation_foldedCondVariance_nil_residual`,
         `exp_neg_twelve_mul_pastLinkHaarVarSum_le_pastLinkGibbsFluctSum`,
         `pastLinkGibbsFluctSum_le_exp_twelve_mul_pastLinkHaarVarSum`,
         `exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance`,
         `exp_neg_twelve_mul_linkHaarVariance_le_blockFoldedTransfer_fluct`,
         `iteratedPastFoldedLinkList_residual_and_haarVarSum_bounds_of_spatialCollar`,
         `pastLinkHaarVarSum_eq_sum_of_plaquetteDisjoint`,
         `exp_neg_twelve_mul_sum_linkHaarVariance_le_blockFoldedTransfer_fluct`,
         `wilsonVariance_eq_half_twoReplica`,
         `pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct`,
         `hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio`,
         `link_mem_boundaryFinset_coord0`,
         `sharedIncidentPlaquettes_empty_of_foldedBoundarySlices`):
         formulates both unconditional variance `wilsonVariance` (`wilsonVariance_eq_half_twoReplica`)
         and single-collar conditional fluctuation (`foldedCondVariance`) symmetrically as half the
         expected squared two-replica difference $\frac{1}{2}\mathbb{E}[(h(U^{(1)}) - h(U^{(2)}))^2]$
         (localized onto the outer 3D spatial collar `IsFoldedBoundarySpatialLink M (k + ℓ)` for
         $2 \le \ell$), proves that all inner links `IsPastFoldedLink M k` are completely disjoint
         from the $6 L_1 L_2 L_3$ outer rung plaquettes `IsRungPlaquette M (k + ℓ - 1)` when
         $2 \le \ell$ (`actionRung_update_of_isPastFoldedLink`) and that the two spatial boundary
         slices $x_0 = k$ and $x_0 = 2M - k$ of `IsFoldedBoundarySpatialLink M k` share **zero**
         incident 4D plaquettes for all $1 \le k < M$
         (`sharedIncidentPlaquettes_empty_of_foldedBoundarySlices`), decomposes
         $\langle \mathrm{foldedCondVariance}_{M,m,\beta}(h)\rangle_\beta$ along any ordered sweep
         $es = [e_1, \dots, e_r]$ of links in `IsPastFoldedLink M m` ($\Gamma_0 h = h$,
         $\Gamma_{j+1} h = \mathrm{linkGibbsUpdate}_{e_{j+1},\beta}(\Gamma_j h)$) into the exact
         orthogonal sum **plus non-negative residual variance**:
         $$\langle \mathrm{foldedCondVariance}_{M,m,\beta}(h)\rangle_\beta
           \;=\; \underbrace{\sum_{j=0}^{r-1}\left\langle (\Gamma_j h - \Gamma_{j+1} h)^2\right\rangle_\beta}_{\mathrm{pastLinkGibbsFluctSum}}
           \;+\; \underbrace{\left\langle (\Gamma_r h - \mathrm{foldedTransfer}_{M,m,\beta}(h))^2\right\rangle_\beta}_{\ge\, 0\;\text{(residual variance)}}$$
         (yielding the **unit-prefactor, $e^{-12\beta}$-free conditional-Gibbs Dirichlet sufficient criterion**
         `hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio`: proving
         $(1 - q^2)\operatorname{Var}_\beta(h) \le \mathrm{pastLinkGibbsFluctSum}(es(h), \beta, h)$
         for a suitable past-link sequence $es(h)$ is **sufficient** to establish
         `HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q` at arbitrary block radius $k$ and
         arbitrary coupling $\beta$ without any $e^{-12\beta}$ uniform-Haar penalty—noting that
         because it drops the non-negative residual variance
         $\langle (\Gamma_r h - \mathrm{foldedTransfer}_{M,m,\beta}(h))^2\rangle_\beta$, it is a
         sufficient rather than necessary route when $es(h)$ is a short boundary list), satisfies the two-sided volume-free
         6-plaquette uniform-Haar sandwich
         $$e^{-12\beta}\,\mathrm{pastLinkHaarVarSum}(es,\beta,h)
           \;\le\; \mathrm{pastLinkGibbsFluctSum}(es,\beta,h)
           \;\le\; e^{12\beta}\,\mathrm{pastLinkHaarVarSum}(es,\beta,h)$$
         (where $\mathrm{pastLinkHaarVarSum}(es,\beta,h) = \sum_{j=0}^{r-1}\langle\operatorname{Var}_{\mathrm{Haar},e_{j+1}}(\Gamma_j h)\rangle_\beta$
         replaces full-slice Doeblin $e^{-12\beta L_1 L_2 L_3}$ loss by $e^{-12\beta}$), and
         quantifies update-sequence selection in two regimes: (a) across **all** target 3D collar
         observables $h$, $K$ full sweeps `es_K = iteratedPastFoldedLinkList L M (k + ℓ - 1) K`
         bound the residual by $(72\beta)^{2K}(\sum_{e \in \mathrm{collar}}\delta_e(h))^2$ **only
         when $72\beta \le 1$** (sending `pastLinkGibbsFluctSum` to the full conditional fluctuation
         as $K \to \infty$ when $0 \le \beta < 1/72$ in
         `iteratedPastFoldedLinkList_residual_and_haarVarSum_bounds_of_spatialCollar`, so increasing
         sweep count $K$ alone cannot produce a weak-coupling $\beta \to \infty$ uniform variance
         ratio); and (b) across **all** couplings $\beta \ge 0$, along any pairwise
         plaquette-disjoint link list for separated additive observables $h = \sum_{i=1}^r f_i + f_0$,
         intermediate $\Gamma_j$ distortion vanishes identically so `pastLinkHaarVarSum` collapses
         to $\sum_{i=1}^r \langle\operatorname{Var}_{\mathrm{Haar},e_i}(f_i)\rangle_\beta$
         (`pastLinkHaarVarSum_eq_sum_of_plaquetteDisjoint`).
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
    (`plaquetteAvg_correlator_zero_sq_le_one`, `zeroSliceSpatialPlaquette_correlator_pos`,
    `zeroSliceCubicScalarPlaquette_correlator_pos`,
    `sliceConnectedCorrelator_ge_pow_unit_ratio`,
    `zeroSliceSpatialPlaquette_correlator_zero_sq_le_one`,
    `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one`):
    $0 < C_{P_{12}}(\tau)$ and $0 < C_{P_{\mathrm{cubic}}}(\tau)$ for **every** $\tau \in \mathbb{N}$
    (odd and even, extended across all $\mathbb{N}$ by periodic reflection and period-$2M$
    invariance), every $N \ge 2$, every $\beta > 0$, and every even-time 4D torus ($L_0 = 2M$,
    $M \ge 2$, $L_\mu \ge 2$ for all $\mu$), together with the **4D-volume-uniform all-coupling ($\beta > 0$)
    unit-step lower bounds** (proved for arbitrary finite zero-slice spatial plaquette averages via
    `plaquetteAvg_correlator_zero_sq_le_one` by isolating only the $|S| \le 4|\iota|$ crossing
    temporal plaquettes incident to the observable's zero-slice spatial links while keeping the
    remaining mid-plane crossing plaquettes inside an exact reflection-positive complementary kernel)
    $$C_{P_{12}}(0)^2 \;\le\; e^{12\beta}\!\left(2 + \frac{768 N^6}{\beta^4}\right) C_{P_{12}}(1), \qquad
      C_{P_{\mathrm{cubic}}}(0)^2 \;\le\; e^{36\beta}\!\left(2 + \frac{768 N^6}{\beta^4}\right) C_{P_{\mathrm{cubic}}}(1),$$
    and $C_O(0)\,(C_O(1)/C_O(0))^\tau \le C_O(\tau)$ for all $0 \le \tau \le M$ — with constants
    **completely independent of all four torus dimensions $L_0, L_1, L_2, L_3$**.
  - **Direct comparison against existing reflection-positivity and variational bounds ([Eriksson Nov 29, 2026, `ARR-2026-7Q0QKC6WC58YMAN6` v1](https://airr.science/papers/ARR-2026-7Q0QKC6WC58YMAN6/) Theorem 3.2(2)–(3) / Theorem 5; [Eriksson Nov 30, 2026, `ARR-2026-7QJ1HPN56J8JN92P`](https://airr.science/papers/ARR-2026-7QJ1HPN56J8JN92P/versions/v1/) Theorem 2.1) and strong-coupling covariance bounds ([Shen–Zhu–Zhu 2023, `arXiv:2204.12737`](https://arxiv.org/pdf/2204.12737#page=7) Theorem 1.2 & Corollary 1.6):**
    1. *All-coupling ($\beta > 0$) Haar + mid-plane OS proof vs. deep strong-coupling Kotecký–Preiss cluster certification*: `ARR-2026-7Q0QKC6WC58YMAN6` v1 Theorem 3.2(2)–(3) / Theorem 5 writes the variational glueball mass ceiling $m_G \le -\ln(\operatorname{Cov}_\beta(O_{p_0}, O_{p_1}) / \operatorname{Var}_\beta(O_{p_0}))$ conditional on $\operatorname{Cov}_\beta(O_{p_0}, O_{p_1}) > 0$, and certifies $\operatorname{Cov}_\beta(O_{p_0}, O_{p_1}) > 0$ quantitatively **only in the deep strong-coupling Kotecký–Preiss regime** ($\beta \in [10^{-10}, 10^{-4}]$, $\le 2 \times 10^{-5}$ in 4D, via 3-cube Haar gluing minus an $O(\beta^8)$ 10-plaquette polymer remainder imported from an unrefereed companion preprint, with Lean 4 checking only integer combinatorics and 22 rounded table entries). By contrast, `zeroSliceSpatialPlaquette_correlator_pos`, `zeroSliceCubicScalarPlaquette_correlator_pos`, `zeroSliceSpatialPlaquette_correlator_zero_sq_le_one`, and `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one` are proved in Lean 4 directly from compact `SU(N)` Haar integration and exact 4D mid-plane link OS reflection positivity with **zero cluster expansion across all couplings $\beta > 0$ (including arbitrary $\beta \to \infty$)**;
    2. *Local unaveraged vs. spatially averaged observables*: `ARR-2026-7QJ1HPN56J8JN92P` Theorem 2.1 bounds the zero-momentum spatially averaged slice operator $O_t$ at fixed spatial size $N_s$, whereas `zeroSliceSpatialPlaquette_correlator_zero_sq_le_one` and `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one` bound point-localized single and cubic spatial plaquettes $P_{12}(x)$ and $P_{\mathrm{cubic}}(x)$ with zero spatial averaging;
    3. *Uniformity across finite temporal extent $L_0$ and arbitrary 4D volume*: `ARR-2026-7QJ1HPN56J8JN92P` Eq. (6) takes the $N_\tau \to \infty$ limit at fixed finite $N_s$, whereas the localized mid-plane reflection-series bound holds uniformly on **every** finite even-time 4D torus ($L_0 = 2M \ge 4$, $L_1, L_2, L_3 \ge 2$) and is preserved along any convergent infinite-volume subsequence or thermodynamic limit state on $\mathbb{Z}^4$ (and unconditionally on the unique $\mathbb{Z}^4$ limit proved for $0 < \beta < 1/72$ in `UniqueInfiniteVolumeLimit.lean`);
    4. *Explicit closed-form $(\beta, N)$-only constants vs. susceptibility ratios and anisotropic / strong-coupling bounds*: `ARR-2026-7QJ1HPN56J8JN92P` bounds $M_{0^{++}}(N_s) \le 2\operatorname{arccoth}(\chi_{0^{++}}^{(\infty)} / G_0^{(\infty)})$ in terms of the uncomputed infinite-time integrated susceptibility ratio $\chi_{0^{++}}^{(\infty)} / G_0^{(\infty)}$, [Shen–Zhu–Zhu Theorem 1.2 & Corollary 1.6](https://arxiv.org/pdf/2204.12737#page=7) establish unique $\mathbb{Z}^4$ Gibbs states and strong-coupling $\beta < N^2/48$ covariance *upper* bounds rather than all-coupling correlator *lower* bounds, and [Preprints.org `202611.1282.v2`](https://doi.org/10.20944/preprints202611.1282.v2) (Nov 20, 2026) bounds $SU(2)$ plaquette correlations only for unequal spatial/temporal couplings at fixed spatial cutoff while restricting its torus transfer-matrix gap to strong coupling $0 \le \beta_W \le 9/25$; by contrast, `plaquetteAvg_correlator_zero_sq_le_one` yields an explicit closed-form $(\beta, N)$-only ratio $r_C(N, \beta) = v_{\mathrm{Haar}}(N) / (9 e^{48\beta}(2 + 768 N^6 / \beta^4))$ across all $\beta > 0$, arbitrary $N \ge 2$, and arbitrary 4D isotropic Wilson tori;
    5. *Role in continuum scaling ($t = 0$ UV contact-horizon suppression via temporal extent $M_k$ vs. positive-time $t = m_k$ effective-mass ceilings)*: because $r_C(N, \beta) \asymp c_N e^{-48\beta}$ (and $r_{\mathrm{oct}}(N, \beta) \asymp c'_N e^{-156\beta}$ for the 12-plaquette clover) at fixed $N$ as $\beta \to \infty$, the *upper* bound $\ln(C_k(0)/C_k(m_k)) \le m_k \ln(1/r_C(N, \beta_k)) = O(m_k \beta_k)$ suffices to suppress the finite-torus UV contact correction $(m_k \ln(C_k(0)/C_k(m_k))) / M_k \to 0$ unconditionally whenever the temporal half-extent $M_k$ grows faster than $m_k^2 \beta_k$ (`tendsto_cubicPlaquette_uvContactHorizon_zero`, `tendsto_octahedralPlaquette_uvContactHorizon_zero`). By contrast, at fixed physical lag $m_k a(\beta_k) \to \delta > 0$, our unconditional per-step base $r_{\mathrm{oct}}(N, \beta_k) \asymp c'_N e^{-156\beta_k} \to 0$ (as opposed to the $1 - O(a(\beta_k))$ single-step ratio $C_k(m_k + 1)/C_k(m_k) \ge \exp(-K a(\beta_k)) \to 1$ required by `hsingle_step`) makes $C_k(m_k)/C_k(0) \ge r_{\mathrm{oct}}(N, \beta_k)^{m_k} \to 0$ trivial in the weak-coupling limit (note that a vanishing lower bound does **not** prove that $C_k(0)/C_k(m_k)$ diverges, and suppressing $(m_k \ln(C_k(0)/C_k(m_k)))/M_k$ via large $M_k$ is distinct from controlling $C_k(m_k + 1)/C_k(m_k)$ itself)—motivating the positive-time single-step hypothesis `hsingle_step` below.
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
    2. *4D macroscopic-physical-spacetime (`D_time ≤ M' a(β_k)`, `D_phys ≤ L'_i a(β_k)`), macroscopic-physical-volume, and spatial-volume-uniform fixed-physical-thickness (`ℓ = ⌈d_blk / a⌉`) non-collapsing two-sided single-channel continuum mass-gap construction*
       (`tendsto_ceil_div_twoLoopLatticeSpacing_mul`,
       `tendsto_uvContactHorizon_zero_of_correlator_zero_ge`,
       `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_doubling`,
       `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling`,
       `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling`,
       `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlab_and_doubling`,
       `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlabConditionalVarianceFloor_and_doubling`):
       setting $\ell(\beta) := \lceil d_{\mathrm{blk}} / a(N, \Lambda_L, \beta)\rceil$ ($d_{\mathrm{blk}} > 0$,
       so $\ell(\beta_k) \ge 2$ eventually and $\ell(\beta_k)\,a(\beta_k) \to d_{\mathrm{blk}}$), if a
       single contraction constant $q_0 \in (0, 1)$ satisfies
       `HasCenteredGaugeInvariantSlabCovarianceDecay` (equivalently
       `HasGaugeInvariantSlabConditionalVarianceFloor`) **uniformly across 4D periodic tori $L'$
       ($L'_0 = 2M'$) of macroscopic physical temporal half-period $M' a(\beta_k) \ge D_{\mathrm{time}} > 0$
       and macroscopic physical spatial width $L'_1 a(\beta_k), L'_2 a(\beta_k), L'_3 a(\beta_k) \ge D_{\mathrm{phys}} > 0$**
       (because `hmacro_4d_slab` existentially quantifies $D_{\mathrm{time}} > 0$, choosing
       $D_{\mathrm{time}} > d_{\mathrm{blk}}$—e.g. $D_{\mathrm{time}} \ge 2 d_{\mathrm{blk}}$, while
       still covering every infinite-physical-4-volume target sequence $L_k(\mu)\,a(\beta_k) \to \infty$—genuinely
       excludes short thermal temporal periods $M' \approx \ell_k$ of physical circumference
       $\approx 2 d_{\mathrm{blk}}$, whereas choosing $D_{\mathrm{time}} \le d_{\mathrm{blk}}$ would
       still permit $M' = \ell_k$; on every qualifying macroscopic torus,
       `HasCenteredGaugeInvariantSlabCovarianceDecay` bounds the centered two-region maximal
       correlation uniformly away from $1$ across all block-aligned slab indices $s \in \mathbb{N}$
       with $(s + 1)\,\ell_k \le M'$, covering slabs $[s\ell_k, s\ell_k + \ell_k - 1]$ including
       $s = 0$ once $\ell_k \le M'$), together with sub-horizon UV log growth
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
    $(m_k^2 \beta_k) / M_k \to 0$;
    `sliceConnectedCorrelator_ge_pow_posTime_unit_ratio`,
    `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_posTimeStepCeiling_uvDischarged`,
    `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlabConditionalVarianceFloor_and_posTimeStepCeiling_uvDischarged`,
    `sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio`, and
    `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio_uvDischarged`:
    propagates a **single-lattice-step positive-time effective-mass ceiling**
    $e^{-K a(\beta_k)} C_k(m_k) \le C_k(m_k + 1)$ ($K \ge 0$, evaluated at $t = m_k$ where
    $m_k a(\beta_k) \to \delta > 0$, completely free of the $t = 0$ UV contact singularity) via
    unit-step OS log-convexity to $e^{-K m_k a(\beta_k)} C_k(m_k) \le C_k(2 m_k)$, discharging both
    `huv_log` and `hdoubling` and yielding the $\delta$-exact continuum sandwich
    $e^{-K n\delta} \le H(n) \le \exp(-\frac{-\ln q_0}{d_{\mathrm{blk}}}\,n\delta)$ and
    $0 < \frac{-\ln q_0}{d_{\mathrm{blk}}} \le m_{\mathrm{gap}} \le K$—and further reduces that
    single-step ceiling to a **macroscopic positive-time half-interval bound**
    $c_{\mathrm{half}}\,C_k(\lfloor m_k / 2\rfloor) \le C_k(m_k)$ ($0 < c_{\mathrm{half}}$ across
    physical time $[\delta/2, \delta]$), since monotonicity of $C(t+1)/C(t)$ forces
    $C_k(m_k+1)/C_k(m_k) \ge c_{\mathrm{half}}^{1/(m_k - \lfloor m_k/2\rfloor)}$ and
    $c_{\mathrm{half}}^2\,C_k(m_k) \le C_k(2 m_k)$ ($c_{\mathrm{half}} \le 1$,
    $c_{\mathrm{half}}^2 \le H(1)$, and $0 < \frac{-\ln q_0}{d_{\mathrm{blk}}} \le m_{\mathrm{gap}} \le \frac{2(-\ln c_{\mathrm{half}})}{\delta}$),
    alongside
    `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling_uvDischarged`
    and
    `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling_uvDischarged`,
    plus general disjoint-support covariance decay `abs_wilsonCovariance_le_volumeUniformDecay`).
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
  - **Strict all-time positive-time non-vanishing, explicit two-sided exponential bounds, and single-observable effective-mass convergence on infinite volume $\mathbb{Z}^4$**
    (`unique_infiniteVolume_zeroSlicePlaquette_sharp_massGap`,
    `unique_infiniteVolume_zeroSliceCubicPlaquette_sharp_massGap`,
    `unique_infiniteVolume_zeroSlicePlaquette_twoSided_and_effectiveMass`,
    `unique_infiniteVolume_zeroSliceCubicPlaquette_twoSided_and_effectiveMass`):
    passing the 4D-volume-uniform ratio bounds to the unique $\mathbb{Z}^4$ limit proves
    $0 < G_\infty(\tau)$ and $0 < G_{\mathrm{cubic}, \infty}(\tau)$ for **all** $\tau \in \mathbb{N}$
    ($0 < \beta < 1/72$, $N \ge 2$), explicit two-sided exponential bounds
    $G_{\mathrm{cubic}, \infty}(0)\,r_C(N, \beta)^\tau \le G_{\mathrm{cubic}, \infty}(\tau) \le G_{\mathrm{cubic}, \infty}(0)(72\beta)^\tau$,
    and convergence of the **single-observable channel effective mass**
    $-\ln(G_{\mathrm{cubic}, \infty}(\tau+1)/G_{\mathrm{cubic}, \infty}(\tau))$ (and $-\frac{1}{\tau}\ln(G_{\mathrm{cubic}, \infty}(\tau)/G_{\mathrm{cubic}, \infty}(0))$)
    to a finite positive single-channel decay rate $m_{\mathrm{cubic}, \mathbb{Z}^4} \in [-\ln(72\beta), -\ln r_C(N, \beta)]$
    (distinct from claiming that `zeroSliceCubicScalarPlaquette` overlaps the absolute lowest
    excitation of the full Hilbert space $\mathcal{H}_{\mathrm{OS}}(\mathbb{Z}^4)$, whereas the
    **universal decay-rate lower bound $-\ln(72\beta)$** across **all** local observables is proved
    in the preceding bullet and extended to all multi-time local observables in Section 6 below;
    note also that `SliceCorrelatorHankel.lean` proves invariance under spatial axis permutations
    $S_3$ rather than full signed octahedral $O_h$ representation projection).

### 6. All-Sector Multi-Time Osterwalder–Schrader Hilbert-Space (`ℋ_OS` / `Ω^⊥`) Semigroup Contraction
- **[MultiTimeOSHilbert.lean](MultiTimeOSHilbert.lean)** extends the reflection-positive transfer
  calculus and $\mathbb{Z}^4$ Hilbert-space contraction from zero-slice spatial observables
  `IsZeroSliceSpatialObservable` (where $F \circ \Theta_s = F$) to **arbitrary multi-time
  positive-window gauge-invariant observables** `IsMultiTimePosWindowObservable r F` supported on
  both temporal and spatial links in `IsClosedPosHalfLink r` ($t \in [0, r]$):
  - **Bounded Stieltjes double-Hankel automatic monotonicity**
    (`IsStieltjesHankelPositiveCorrelator.isContinuumOSCorrelator_of_bddAbove`): every bounded-above
    sequence $G : \mathbb{N} \to \mathbb{R}$ satisfying unshifted and shifted Hankel positivity
    automatically obeys `IsContinuumOSCorrelator G` and `Antitone G` (in particular $G(n) \le G(0)$),
    eliminating finite-torus periodic-mirror symmetry hypotheses when $F \circ \Theta_s \ne F$;
  - **Real observable covariances, all-order Hankel positivity, parity-free OS Cauchy–Schwarz, and genuine $r = 1$ witnesses**
    (`osCrossCorrelator`, `osCorrelator`, `osCrossCorrelator_comm`,
    `osCorrelator_hankel_sampled_complex_nonneg`,
    `osCorrelator_shiftedHankel_sampled_complex_nonneg`, `osCorrelator_unit_logConvex`,
    `osCrossCorrelator_sq_le_mul`, `IsMultiTimePosWindowObservable.timeShift`,
    `osCrossCorrelator_timeShift`): defines the real-valued vacuum-subtracted observable covariance
    `osCrossCorrelator N L β F G τ` $:= \operatorname{Cov}_\beta(F \circ \Theta_s, G \circ T_\tau)$
    (with complexification and OS null-space quotienting formalized explicitly in `OSQuotientSpace`
    below), proves UV-regularized time-shifted semigroup consistency
    `osCrossCorrelator N L β (F ∘ T_a) (G ∘ T_b) τ = osCrossCorrelator N L β F G (a + b + τ)`,
    and constructs two concrete non-zero-slice $r = 1$ witnesses:
    1. `temporalPlaquette01` (temporal-spatial electric plaquette $\frac{1}{N}\operatorname{Re}\operatorname{Tr}(U_{x,01})$, `not_isZeroSliceSpatialObservable_temporalPlaquette01`);
    2. `twoSlicePlaquetteDiff` (odd-parity two-slice difference $D_P(x) = P_{12}(x + e_0) - P_{12}(x)$ satisfying $D_P \circ \Theta_\ell = -D_P$ in `twoSlicePlaquetteDiff_linkReflectConfig` and `osCorrelator N L β D_P 0` $= C_P(0) - 2 C_P(1) + C_P(2)$ in `osCorrelator_twoSlicePlaquetteDiff_zero_eq`);
  - **Pairwise channel contraction, joint multi-channel OS block-Hankel Gram families, complexified null-space quotient pre-Hilbert space `OSQuotientSpace`, OS-norm-bounded two-stage compactness vs. contraction, and non-trivial continuum `OSQuotientSpace` mass-gap sandwich**
    (`abs_osCrossCorrelator_le_of_blockTransferContraction`,
    `zeroTemp_allSector_osHilbert_contraction_of_centeredSlabCovariance`,
    `continuum_allSector_osHilbert_contraction_of_physicalSlabRate`,
    `IsJointMultiChannelOSGramFamily`, `isJointMultiChannelOSGramFamily_expDecay_witness`,
    `IsJointMultiChannelOSGramFamily.stieltjes_diag`,
    `OSFormalState`, `osNullSubmodule`, `OSQuotientSpace`, `osQuotientInner`, `osQuotientNormSq`,
    `osQuotientNormSq_nonneg_and_eq_zero_iff`, `osQuotientShift`, `osChannelClass`,
    `osQuotientShift_semigroup_and_contraction`,
    `osCrossCorrelator_jointHankel_sampled_complex_nonneg`,
    `osCrossCorrelator_jointShiftedHankel_sampled_complex_nonneg`,
    `osCorrelator_pow_le_chord`, `osCorrelator_rescaled_le_of_osNormBound`,
    `osCorrelator_rescaled_le_of_osNormBound_and_blockTransfer`,
    `exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound`,
    `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`,
    `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction`,
    `exists_subseq_nonTrivial_continuum_osQuotient_massGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio`):
    while `continuum_allSector_osHilbert_contraction_of_physicalSlabRate` bounds individual pairwise
    rescaled channel limits $(\Gamma_F, \Gamma_G, \Gamma_{FG})$, realizing an arbitrary finite family
    of channels $\{F_{k,\alpha}\}_{\alpha \in \iota}$ on a **single common OS Hilbert space with a
    common self-adjoint contraction semigroup** requires passing **joint multi-channel complex
    block-Hankel reflection positivity** along a **single common subsequence** of the 4D `SU(N)`
    Wilson measures. Sections 5 and 6 formalize the complexified multi-time formal state space
    `OSFormalState ι = (ℕ × ι) →₀ ℂ`, quotient by the OS null space
    $\mathcal{N} = \{\psi : \langle\psi, \psi\rangle = 0\}$ (`OSQuotientSpace hΓ`, prior to Cauchy
    metric completion), prove strict positive-definiteness (`osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0`,
    ruling out zero-norm-difference cross-correlator mismatches) and self-adjoint time-shift
    semigroup descent `osQuotientShift`, and separate continuum existence, contraction, and
    non-triviality cleanly into three stages:
    1. *Stage 1 — Pure all-coupling OS-norm subsequential compactness (`exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound`, zero slab-contraction hypothesis)*:
       using the finite-torus multi-time OS log-convex chord inequality
       $(\mathrm{osCorrelator}(F, \tau))^K \le (\mathrm{osCorrelator}(F, 0))^{K - \tau}(\mathrm{osCorrelator}(F, K))^\tau$
       (`osCorrelator_pow_le_chord`, applied at $K = M_k - r$), replaces uniform Euclidean variance
       boundedness $(Z_k(\alpha))^2 \operatorname{Var}_\beta(F_k(\alpha)) \le V_{\max}$ with OS
       Hilbert-norm boundedness $(Z_k(\alpha))^2\,\mathrm{osCorrelator}(F_k(\alpha), 0) \le B_{\mathrm{os}}$
       plus sub-horizon UV variance control
       $(m_k / M_k)\ln\max(1, (Z_k(\alpha))^2 \operatorname{Var}_\beta(F_k(\alpha))) \to 0$ (natively
       accommodating positive-time-shifted unit-OS-norm channels whose Euclidean variance ratio
       $C_k(0)/C_k(2 a_k) \to +\infty$ diverges due to the $t = 0$ UV contact singularity) and
       extracts a common subsequence $\varphi$ converging to a non-expansive self-adjoint semigroup
       `osQuotientShift` on `OSQuotientSpace hΓ`;
    2. *Stage 2 — Contraction upgrade under `hmacro_4d_slab` (`exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`)*:
       invokes Stage 1 directly and upgrades `osQuotientShift` via
       `osCorrelator_rescaled_le_of_osNormBound_and_blockTransfer` to unit-prefactor exponential
       contraction across **every** complex multi-channel superposition $\Psi, \Phi \in$ `OSQuotientSpace hΓ`:
       $$\|\langle \Psi, T^n \Phi\rangle\|_{\mathbb{C}}
         \;\le\; \sqrt{\|\Psi\|_{\mathcal{H}_{\mathrm{OS}}}^2\,\|\Phi\|_{\mathcal{H}_{\mathrm{OS}}}^2}\,
         \exp\!\left(-\frac{-\ln q_0}{d_{\mathrm{blk}}}\,n\delta\right), \qquad
         \|T^n \Psi\|_{\mathcal{H}_{\mathrm{OS}}}^2
         \;\le\; \|\Psi\|_{\mathcal{H}_{\mathrm{OS}}}^2\,
         \exp\!\left(-2\,\frac{-\ln q_0}{d_{\mathrm{blk}}}\,n\delta\right);$$
    3. *Stage 3 — Unified **non-trivial** continuum `OSQuotientSpace` with two-sided mass-gap sandwich (`exists_subseq_nonTrivial_continuum_osQuotient_massGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio`)*:
       adjoins the canonical positive-time-shifted ($a_k = \min(\lfloor(m_k + 1)/2\rfloor, L_k(0) - 1)$)
       unit-OS-norm cubic-plaquette anchor channel `none : Option ι` to any finite auxiliary
       multi-time family $\iota$, manages `htemp_sched` ($(m_k^2 \beta_k)/M_k \to 0$, which
       **unconditionally discharges** sub-horizon UV variance control for `none`), `hmacro_4d_slab`,
       and `hhalf_ratio` ($c_{\mathrm{half}}\,C_k(\lfloor m_k/2\rfloor) \le C_k(m_k)$) independently,
       and proves along **one single common subsequence $\varphi$** on **one single `OSQuotientSpace hΓ` (`Option ι`)**
       that $\Gamma(\mathrm{none}, \mathrm{none}, 0) = 1$,
       `osQuotientNormSq hΓ (osChannelClass hΓ none) = 1` (`osChannelClass hΓ none ≠ 0`, ruling out
       $Z_k \equiv 0$ / $\Gamma \equiv 0$), $0 < c_{\mathrm{half}}^2 \le \Gamma(\mathrm{none}, \mathrm{none}, 1)$,
       `osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0` with
       $(c_{\mathrm{half}}^2)^{2n} \le \|T^n [\mathrm{none}]\|_{\mathcal{H}_{\mathrm{OS}}}^2$ for all
       $n \in \mathbb{N}$, a two-sided continuum **single-channel anchor effective-mass** sandwich
       $$0 \;<\; \frac{-\ln q_0}{d_{\mathrm{blk}}} \;\le\; m_{\mathrm{gap}} \;\le\; \frac{2(-\ln c_{\mathrm{half}})}{\delta} \;<\; +\infty$$
       (where $m_{\mathrm{gap}} = \lim_{n \to \infty} -\frac{1}{\delta}\ln(\Gamma(\mathrm{none}, \mathrm{none}, n+1)/\Gamma(\mathrm{none}, \mathrm{none}, n))$
       is the effective mass of the `none` anchor channel and can strictly exceed the all-sector
       quotient spectral gap if an auxiliary channel decays more slowly; Section 7 below defines the
       true all-sector quotient spectral gap $\Delta_{\mathrm{OS}}(\delta)$ and proves
       $0 < (-\ln q_0)/d_{\mathrm{blk}} \le \Delta_{\mathrm{OS}}(\delta) \le m_{\mathrm{gap}} \le 2(-\ln c_{\mathrm{half}})/\delta$),
       and simultaneous unit-prefactor contraction across all states in `OSQuotientSpace hΓ`;
  - **Subsequence-free $\mathbb{Z}^4$ multi-time & joint multi-channel quotient contraction and strict odd-parity sector non-degeneracy across `0 < β < 1/72`**
    (`IsLocalMultiTimeBoxObservable`, `tendsto_infiniteVolumeOSCrossCorrelator_of_exhausting`,
    `infiniteVolumeOSCorrelator_stieltjes_and_sharp_massGap`,
    `abs_infiniteVolumeOSCrossCorrelator_le_sharp`,
    `infiniteVolume_jointMultiChannel_osQuotient_contraction`,
    `infiniteVolumeOSCorrelator_twoSlicePlaquetteDiff_zero_pos`): proves subsequence-free $\mathbb{Z}^4$
    convergence across arbitrary anisotropic exhausting 4D tori, pairwise covariance bounds
    $|G_{\Phi,\Psi}(\tau)| \le (72\beta)^\tau \sqrt{G_\Phi(0)\,G_\Psi(0)}$, full complexified
    null-space quotient semigroup contraction
    $$\|\langle \Psi, T_{\mathbb{Z}^4}^\tau \Xi\rangle\|_{\mathbb{C}}
      \;\le\; (72\beta)^\tau \sqrt{\|\Psi\|_{\mathcal{H}_{\mathrm{OS}}(\mathbb{Z}^4)}^2\,\|\Xi\|_{\mathcal{H}_{\mathrm{OS}}(\mathbb{Z}^4)}^2}$$
    for **all** superpositions $\Psi, \Xi \in$ `OSQuotientSpace hΓ` of finite families of $C^0$ local
    multi-time gauge-invariant box observables and all $\tau \in \mathbb{N}$ (extending by standard
    Cauchy metric completion from the dense quotient pre-Hilbert space `OSQuotientSpace hΓ` to the
    completed Hilbert space),
    and combines unit-step OS log-convexity $G_P(1)^2 \le G_P(0) G_P(2)$ with $G_P(1) \le 72\beta\,G_P(0)$
    to prove strict non-degeneracy of the odd-parity sector `twoSlicePlaquetteDiff` in $\mathcal{H}_{\mathrm{OS}}(\mathbb{Z}^4)$
    across the **entire** Dobrushin regime $0 < \beta < 1/72$, $N \ge 2$:
    $$0 \;<\; (1 - 72\beta)^2 e^{-12\beta}\,v_{\mathrm{Haar}}(N)
      \;\le\; G_{D_P}(0).$$

### 7. Exact Quotient Operator-Norm Spectral Gap `Δ_OS(δ)`, 48-Element Semidirect-Product Spatial `O_h` Plus Charge-Conjugation `ℤ_2^{(C)}` (96-Element Direct-Product `O_h × ℤ_2^{(C)}`, Lattice `A_1^{++}`) Clover Plaquette, and Mesh-Independent Continuous-Time Continuum Limit
- **[ContinuumSpectralAndOctahedral.lean](ContinuumSpectralAndOctahedral.lean)** resolves three
  structural distinctions between single-channel and all-sector continuum spectral gaps, between
  $S_3$ axis-permutation symmetry and full $48$-element signed octahedral $O_h \cong S_3 \ltimes (\mathbb{Z}/2\mathbb{Z})^3$
  plus commuting $2$-element charge conjugation $\mathbb{Z}_2^{(C)}$ (forming the $96$-element direct
  product $O_h \times \mathbb{Z}_2^{(C)}$, where $O_h$ acts faithfully on spatial sites while
  $\mathbb{Z}_2^{(C)}$ lies in the kernel on $C = +1$ observables, explicitly distinguished from
  continuum $SO(3)$ spin $J^{PC} = 0^{++}$), and between discrete fixed-mesh ratios $H : \mathbb{N} \to \mathbb{R}$ and mesh-independent
  continuous-time correlators $H_{\mathrm{cont}} : \mathbb{R} \to \mathbb{R}$:
  - **Self-adjoint quotient time-shift operator-norm power identity, all-sector spectral gap $\Delta_{\mathrm{OS}}(\delta)$ vs. single-channel anchor effective mass $m_{\mathrm{gap}}$, and sequence-specific `hseq_slab` decoupling**
    (`osQuotientShiftOpNormSq`, `osQuotientShiftOpNorm`, `osQuotientSpectralGap`,
    `osQuotientShiftOpNorm_bounds_and_le_iff`, `osQuotientShiftOpNorm_eq_pow`,
    `osQuotientSpectralGap_sandwich_of_anchorChannel`,
    `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_seqSlab_and_osNormBound`,
    `exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio`,
    `exists_subseq_nonTrivial_continuum_osQuotient_octahedralPlaquette_of_seqSlab_and_halfIntervalRatio`,
    `exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap`,
    `exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio`):
    defines the operator norm $\|T_n\|_{\mathrm{op}} = \mathrm{osQuotientShiftOpNorm}\;h\Gamma\;h\mathrm{bd}\;n$
    on `OSQuotientSpace hΓ` (where "all-sector" refers specifically to the span of the chosen
    finite observable family `ι` and anchor `none` inside `OSQuotientSpace hΓ`, not arbitrary
    physical states outside that family), combines submultiplicativity with self-adjoint Cauchy–Schwarz
    log-convexity $\|T_n \Psi\|^2 = \langle T_{n-1}\Psi, T_{n+1}\Psi\rangle \le \|T_{n-1}\Psi\|\,\|T_{n+1}\Psi\|$
    to prove the **exact power identity** $\|T_n\|_{\mathrm{op}} = \|T_1\|_{\mathrm{op}}^n$ for every
    $n \in \mathbb{N}$ whenever $\exists \Psi_0 \ne 0$, decouples target-sequence slab contraction
    `hseq_slab` (requiring `HasCenteredGaugeInvariantSlabCovarianceDecay` only along the target
    sequence $(L_k, M_k)$ itself rather than uniformly across unrelated tori $L'$) from
    `hmacro_4d_slab`, establishes on the unified `Option ι` continuum quotient space both the
    **two-sided unit-step operator-norm sandwich**
    $$0 \;<\; c_{\mathrm{half}}^2 \;\le\; \|T_1\|_{\mathrm{op}} \;\le\; \exp\!\left(-\delta\,\frac{-\ln q_0}{d_{\mathrm{blk}}}\right) \;<\; 1$$
    and the **four-term all-sector spectral-gap vs. single-channel anchor effective-mass chain**
    $$0 \;<\; \frac{-\ln q_0}{d_{\mathrm{blk}}} \;\le\; \Delta_{\mathrm{OS}}(\delta) \;\le\; m_{\mathrm{gap}} \;\le\; \frac{2(-\ln c_{\mathrm{half}})}{\delta} \;<\; +\infty,$$
    with uniform exponential decay $\|T_n \Psi\|_{\mathcal{H}_{\mathrm{OS}}}^2 \le \exp(-2 \Delta_{\mathrm{OS}}(\delta)\,n\delta)\,\|\Psi\|_{\mathcal{H}_{\mathrm{OS}}}^2$ across every $\Psi \in$ `OSQuotientSpace hΓ`,
    and (`exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap`) extracts a
    **single common subsequence $\varphi$** realizing both the $O_h$-anchored `Option ι` quotient
    space `OSQuotientSpace hΓ` and the continuous-time limit $H_{\mathrm{cont}} : \mathbb{R} \to \mathbb{R}$
    with exact discrete-time matching $\Gamma(\mathrm{none}, \mathrm{none}, n) = H_{\mathrm{cont}}(n\delta)$
    for all $n \in \mathbb{N}$ and identical anchor effective mass $m_{\mathrm{gap}}$;
  - **Constructive spatial-reflection breaking of `zeroSliceCubicScalarPlaquette`, genuine 48-element semidirect-product $O_h \cong S_3 \ltimes (\mathbb{Z}/2\mathbb{Z})^3$ group action, and $C = +1$ charge-conjugation lattice-$A_1^{++}$ 12-plaquette clover `zeroSliceOctahedralScalarPlaquette`**
    (`spatialReflectSite`, `spatialReflectConfig`, `measurePreserving_spatialReflectConfig`,
    `wilsonAction_spatialReflectConfig`, `wilsonExpectation_spatialReflectConfig`,
    `timeShiftConfig_spatialReflectConfig`,
    `exists_zeroSliceCubicScalarPlaquette_spatialReflectConfig_ne`, `CloverIdx`, `card_cloverIdx`,
    `zeroSliceCloverPlaquette`, `zeroSliceOctahedralScalarPlaquette`,
    `zeroSliceOctahedralScalarPlaquette_spatialReflectConfig`,
    `sliceConnectedCorrelator_zeroSliceOctahedralScalarPlaquette_spatialReflect`,
    `zeroSliceOctahedralScalarPlaquette_pullSpatialPerm`,
    `sliceConnectedCorrelator_zeroSliceOctahedralScalarPlaquette_spatialPerm`, `spIsoTorus`,
    `OctahedralGroup48`, `card_octahedralGroup48`, `instGroupOctahedralGroup48`,
    `octahedralActSite_one`, `octahedralActSite_mul`, `instMulActionOctahedralGroup48Site`,
    `octahedralActSite_injective`, `octahedralToPermHom_injective`,
    `octahedralActConfig_one`, `octahedralActConfig_mul`,
    `sunChargeConj`, `chargeConjConfig`, `chargeConjConfig_involutive`,
    `wilsonAction_chargeConjConfig`, `wilsonExpectation_chargeConjConfig`,
    `zeroSliceOctahedralScalarPlaquette_chargeConjConfig`,
    `chargeConjConfig_octahedralActConfig`,
    `osCrossCorrelator_eq_zero_of_chargeConj_even_odd`,
    `OctahedralChargeGroup96`, `card_octahedralChargeGroup96`, `instGroupOctahedralChargeGroup96`,
    `octahedralChargeActConfig`, `octahedralChargeActConfig_mul`,
    `zeroSliceOctahedralScalarPlaquette_octahedralChargeActConfig`,
    `octahedralChargeActConfig_chargeConj_kernel_on_C_even`,
    `zeroSliceOctahedralScalarPlaquette_octahedralAct`,
    `zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one`,
    `zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform`,
    `linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge`,
    `wilsonVariance_blockFoldedTransfer_octahedralPlaquette_le_volumeUniform`,
    `zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge`,
    `tendsto_octahedralPlaquette_uvContactHorizon_zero`):
    proves constructively for all $N \ge 2$ and $L_1 \ge 3$ that `zeroSliceCubicScalarPlaquette 0`
    is **not** invariant under spatial reflection $x_1 \mapsto -x_1$, constructs the $12$-plaquette
    vertex-sharing spatial clover `zeroSliceOctahedralScalarPlaquette x` averaging all $4$ spatial
    quadrants in each of the $3$ spatial planes, formalizes `OctahedralGroup48` as an explicit
    48-element semidirect-product `Group` (`(π₁, ε₁) * (π₂, ε₂) = (π₁ * π₂, fun k => bne (ε₁ (π₂ k)) (ε₂ k))`)
    with genuine left `MulAction` on `Site4D (spIsoTorus L₀ L_s)`, **injective group homomorphism**
    `MulAction.toPermHom OctahedralGroup48 (Site4D (spIsoTorus L₀ L_s))` for $L_s \ge 3$
    (`octahedralToPermHom_injective`), and **contravariant configuration pullback**
    `octahedralActConfig (g * h) U = octahedralActConfig h (octahedralActConfig g U)`
    (`octahedralActConfig_mul`), proves invariance under entrywise link complex conjugation
    `chargeConjConfig` ($W \mapsto W^*$, $C = +1$) commuting with `OctahedralGroup48` to form the
    **96-element direct-product group** `OctahedralChargeGroup96` ($|O_h \times \mathbb{Z}_2^{(C)}| = 96$,
    where `chargeConjElem96` acts non-trivially on raw `SU(N)` link configurations for $N \ge 2$ yet
    lies in the kernel of the induced action on every $C = +1$ observable—and on all gauge-invariant
    Wilson loops for $SU(2)$ by pseudoreality—so spatial site faithfulness of 48-element $O_h$ does
    not extend to a faithful action of 96-element $O_h \times \mathbb{Z}_2^{(C)}$ on the $C = +1$
    sector: `octahedralChargeActConfig_chargeConj_kernel_on_C_even`) while enforcing
    exact $\mathcal{H}_{\mathrm{OS}}$ orthogonality (`osCrossCorrelator = 0`) against every $C = -1$
    observable—thereby machine-certifying **lattice $A_1^{++}$ quantum numbers** under
    $O_h$ and $\mathbb{Z}_2^{(C)}$ (explicitly distinct from continuum $SO(3)$ spin $J^{PC} = 0^{++}$,
    because the trivial cubic representation $A_1$ also subduces higher continuum spins
    $J = 4, 6, \dots$; see [Athenodorou and Teper 2021, `arXiv:2106.00364`](https://arxiv.org/abs/2106.00364))—and
    proves 4D-volume-uniform all-coupling bounds separating equal-time variance and single-block
    contraction from even-torus mid-plane reflection bounds:
    - **Equal-time variance enclosure, volume-uniform single-block contraction, and plaquette-disjoint `t = 0` multi-clover absolute fluctuation floor**
      (`zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform` for $L_0 \ge 2$,
      $L_1, L_2, L_3 \ge 3$, $\beta \ge 0$;
      `wilsonVariance_blockFoldedTransfer_octahedralPlaquette_le_volumeUniform` for $L_0 = 2M$,
      $1 \le \ell \le M$, $L_1, L_2, L_3 \ge 3$, $\beta \ge 0$; and
      `wilsonExpectation_blockFoldedTransfer_fluct_sum_octahedralPlaquette_ge` across pairwise
      plaquette-disjoint `t = 0` clover linear combinations $H = \sum_{i=1}^r c_i P_{\mathrm{oct}}(x_i)$,
      yielding the *absolute* fluctuation bound $\frac{1}{144} e^{-12\beta} v_{\mathrm{Haar}}(N)\sum_{i=1}^r c_i^2 \le \langle (H - \mathrm{blockFoldedTransfer}_{M,0,\beta,\ell}(H))^2\rangle_\beta$
      with zero intermediate heat-bath distortion—still carrying $e^{-12\beta}$ and remaining far from
      a $\beta$-uniform *variance-ratio* floor `HasSpatialCollarConditionalVarianceFloor` across
      arbitrary nonlinear/overlapping gauge-invariant observables jointly depending on two spatial
      boundary slices at general block positions $s\ell_k$):
      $$\frac{1}{144} e^{-12\beta}\,v_{\mathrm{Haar}}(N) \;\le\; C_{\mathrm{oct}}(0) \;\le\; 1, \qquad
        \operatorname{Var}_\beta\!\big(\mathrm{blockFoldedTransfer}_{M,0,\beta,\ell}(P_{\mathrm{oct}})\big)
        \;\le\; \left(1 - \frac{1}{144} e^{-12\beta}\,v_{\mathrm{Haar}}(N)\right)\operatorname{Var}_\beta(P_{\mathrm{oct}});$$
    - **Unit-step mid-plane reflection lower bound and strict all-time positivity**
      (`zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one` on even temporal extent
      $L_0 = 2M$ with $M \ge 2$ and $\beta > 0$ for arbitrary $L_1, L_2, L_3 \ge 1$; and
      `zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge` when additionally
      $L_1, L_2, L_3 \ge 3$):
      $$C_{\mathrm{oct}}(0)^2 \;\le\; e^{144\beta}\!\left(2 + \frac{768 N^6}{\beta^4}\right) C_{\mathrm{oct}}(1), \qquad
        0 < C_{\mathrm{oct}}(0)\!\left(\frac{v_{\mathrm{Haar}}(N)}{144\,e^{156\beta}(2 + 768 N^6/\beta^4)}\right)^\tau \le C_{\mathrm{oct}}(\tau) \quad (\tau \le M),$$
      which unconditionally discharges the UV contact horizon `huv_log` under $(m_k^2 \beta_k)/M_k \to 0$
      (`tendsto_octahedralPlaquette_uvContactHorizon_zero`), while its $e^{-156\beta}$ per-step factor
      vanishes at fixed physical lag $m_k a_k \to \delta > 0$ and therefore cannot discharge `hhalf_ratio`;
  - **Finite-torus and continuum `(q₀, d_blk, c_half, δ)` / `(B_half, δ)` mutual compatibility gates, exact separation-`ℓ_k` 3D spatial-collar variance-floor substitution for `hseq_slab`, and spatially isotropic (`spIsoTorus`) lattice-`A_1^{++}`-certified continuum mass-gap theorem**
    (`halfIntervalRatio_sq_le_of_centeredSlabCovariance`,
    `octahedralPlaquette_halfIntervalRatio_sq_le_of_centeredSlabCovariance`,
    `continuum_slab_and_halfInterval_compatibility_of_octahedralPlaquette`,
    `halfIntervalLogStepSum`, `halfIntervalLogStepSum_le_iff_exp_neg_mul_le`,
    `halfIntervalLogStepSum_octahedralPlaquette_nonneg_and_iff`,
    `continuum_collarFloor_and_halfIntervalLogStepSum_compatibility_of_octahedralPlaquette`,
    `exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices`,
    `exists_subseq_spIso_octahedralCertified_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices`,
    `exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor`,
    `exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor_and_logStepSum`):
    proves on every single finite even-time 4D torus ($L_0 = 2M$, $M \ge 2$, $\ell \ge 2$, $m \ge 2$,
    $2m \le \lfloor M/\ell\rfloor \ell$) the explicit compatibility inequality
    $$c_{\mathrm{half}}^2 \;\le\; \exp\!\left(-\frac{-\ln q}{\ell}\,m + \frac{m^2\,\ln\!\big(144\,e^{156\beta}(2 + 768 N^6/\beta^4)/v_{\mathrm{Haar}}(N)\big)}{\lfloor M/\ell\rfloor\ell - m}\right),$$
    formulates `hhalf_ratio` equivalently via the telescopic half-interval logarithmic step-ratio sum
    `halfIntervalLogStepSum C m` $= \sum_{d=0}^{m - \lfloor m/2\rfloor - 1} \ln(C(\lfloor m/2\rfloor + d)/C(\lfloor m/2\rfloor + d + 1)) \le B_{\mathrm{half}}$
    ($c_{\mathrm{half}} = e^{-B_{\mathrm{half}}}$), brackets `halfIntervalLogStepSum C m` via OS
    log-convexity (`halfIntervalLogStepSum_sandwich_of_logConvex`,
    `halfIntervalLogStepSum_octahedralPlaquette_sandwich`) between $(m - \lfloor m/2\rfloor)\ln(C(m)/C(m+1))$
    and $(m - \lfloor m/2\rfloor)\ln(C(\lfloor m/2\rfloor)/C(\lfloor m/2\rfloor + 1))$ (showing
    `halfIntervalLogStepSum ≤ B_half` implies the right-endpoint step ceiling strictly one-way—with
    non-reversibility witnessed by `twoExpLogConvexProfile_rightStepBounded_but_halfIntervalLogStepSum_atTop`—while
    a uniform $O(a_k)$ step ceiling at the half-interval start $t = \lfloor m/2\rfloor$ gives the
    reverse implication via `halfIntervalLogStepSum_le_of_leftEndpoint_step`), proves along any continuum scaling sequence
    ($(m_k^2 \beta_k)/M_k \to 0$, $m_k a_k \to \delta > 0$) that candidate constants
    $(q_0, d_{\mathrm{blk}})$ and $(c_{\mathrm{half}}, \delta)$ (or $B_{\mathrm{half}}$) must obey
    $c_{\mathrm{half}}^2 = e^{-2 B_{\mathrm{half}}} \le \exp(-\delta(-\ln q_0)/d_{\mathrm{blk}}) < 1$
    (forcing strict $c_{\mathrm{half}} < 1$, $0 < \frac{\delta(-\ln q_0)}{2 d_{\mathrm{blk}}} \le B_{\mathrm{half}}$,
    and $0 < (-\ln q_0)/d_{\mathrm{blk}} \le 2 B_{\mathrm{half}}/\delta$),
    replaces the 4D bulk slab-contraction hypothesis `hseq_slab` in the unified `OSQuotientSpace` +
    continuous-time $H_{\mathrm{cont}}$ theorem directly by the **single-observable 3D spatial-collar
    conditional-fluctuation variance-ratio floor** `HasSpatialCollarConditionalVarianceFloor` at
    separation $\ell_k = \lceil d_{\mathrm{blk}} / a_k\rceil$ (or two-collar
    `HasSpatialBoundarySliceCovarianceDecay`, while explicitly retaining as conditional inputs the
    temporal horizon schedule `htemp_sched`, the normalized positive-time half-interval ratio
    `hhalf_ratio` / `hlog_step_sum` needed for the finite mass ceiling $2 B_{\mathrm{half}}/\delta$,
    and auxiliary-channel OS-norm / UV bounds `hos_bd`, `huv_os`), and proves on spatially isotropic
    4D torus sequences `spIsoTorus (2 * Mseq k) (Ls_seq k)` ($L_{s,k} \ge 3$) genuine faithful
    48-element semidirect-product $O_h$ site action (`octahedralToPermHom_injective`) and 96-element
    direct-product $O_h \times \mathbb{Z}_2^{(C)}$ configuration symmetry (`octahedralChargeActConfig_mul`,
    `osCrossCorrelator` orthogonality to every $C = -1$ sector)—certifying **lattice $A_1^{++}$**
    invariance at every lattice step alongside the continuum spectral-gap sandwich (whereas general
    anisotropic sequences $L_k$ carry 8-element $(\mathbb{Z}/2\mathbb{Z})^3$ spatial-reflection
    symmetry, and full continuum Euclidean $SO(4)$ restoration and $J = 0$ vs. $J \ge 4$ spin
    decoupling remain open);
  - **Lattice-spacing-uniform positive-time asymptotic equicontinuity and mesh-independent continuous-time continuum limit $H_{\mathrm{cont}} : \mathbb{R} \to \mathbb{R}$**
    (`posTimeStepCorrelator`, `sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity`,
    `continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap`,
    `exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_halfIntervalRatio`,
    `exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon`,
    `exists_subseq_continuousTime_cubicPlaquette_massGap_of_seqSlab_and_halfIntervalRatio`,
    `exists_subseq_continuousTime_octahedralPlaquette_massGap_of_seqSlab_and_halfIntervalRatio`):
    upgrades the positive-time half-interval hypothesis $c_{\mathrm{half}}\,C_k(\lfloor m_k / 2\rfloor) \le C_k(m_k)$
    via unit-step OS log-convexity directly to an $O(1/m_k)$ single-lattice-step floor and an
    asymptotic variation bound with additive $O(a_k)$ discretization error on each fixed compact
    interval $[0, T]$ for sufficiently large $k$ (respecting the jump discontinuities of the
    piecewise-constant finite-lattice step functions `posTimeStepCorrelator`), extracting a single
    subsequence $\varphi$ along which `posTimeStepCorrelator` ($C_{\varphi(j)}(m_{\varphi(j)} + \lfloor t / a_{\varphi(j)}\rfloor) / C_{\varphi(j)}(m_{\varphi(j)})$
    for $t \ge 0$) converges **uniformly on every compact interval $[0, T]$** to a continuous,
    monotone, Lipschitz function $H_{\mathrm{cont}} : \mathbb{R} \to \mathbb{R}$ ($H_{\mathrm{cont}}(0) = 1$)
    satisfying fixed-step consistency $C((n+1)m)/C(m) \to H_{\mathrm{cont}}(n\delta)$, simultaneous
    `IsStieltjesHankelPositiveCorrelator` and `IsContinuumOSCorrelator` on **every** real mesh
    $\Delta t > 0$, the unit-prefactor continuous-time sandwich
    $$0 \;<\; \exp\!\left(-\frac{2(-\ln c_{\mathrm{half}})}{\delta}\,t\right) \;\le\; H_{\mathrm{cont}}(t) \;\le\; \exp\!\left(-\frac{-\ln q_0}{d_{\mathrm{blk}}}\,t\right) \qquad \forall\; t \ge 0,$$
    and **complete mesh independence**: $(-\ln H_{\mathrm{cont}}(t))/t \to m_{\mathrm{gap}}$ as
    $t \to \infty$ together with `continuumEffectiveMass Δt (fun n => H_cont (n * Δt)) → m_gap` for
    **every** $\Delta t > 0$.

### 8. Plaquette-Disjoint Heat-Bath Commutativity, Fixed-Order Two-Slice (`1 ≤ k`) & Separated Zero-Slice (`k = 0`) Bilinear Clover Contractions, Conditional `O(a(β_k))` Single-Slice Consistency Ceilings, Interior-Slab `ℓ`-Rung Contraction, `e^{-12β}`-Free Polynomial `Ω((1 + β)^{-3})` Dyson–Schwinger Coercivity, and Common-Subsequence `δ` vs. `2δ` Mass-Gap Invariance
- **[TwoSliceAndReferenceScaleBridge.lean](TwoSliceAndReferenceScaleBridge.lean)** establishes five
  structural bridges addressing (a) deterministic fixed-order variance-normalized contraction across
  both two-slice (`1 ≤ k`) and separated zero-slice (`k = 0`) nonlinear bilinear `O_h`-clover
  polynomials, (b) the exact orthogonal multiscale thickness decomposition together with a
  conditional consistency check (`hsingle_step` + `htemp_sched`) bounding fixed-thickness
  (`ℓ₀ ≥ 2`), even-position (`ℓ = 1` / collar-only), and past-algebra per-rung (`∀ m < M_k`)
  variance-ratio floors by `O(a(β_k)) → 0`, (c) interior-slab link update extensions across `ℓ`
  rungs and exact `↔` equivalence between per-rung conditional-variance floors and one-step
  folded-transfer variance contraction (`η = 2 γ_phys a` compounding across `ℓ = ⌈d_blk / a⌉` rungs
  into `q₀ = exp(-γ_phys d_blk) < 1`), (d) unconditional `e^{-12β}`-free polynomial `Ω((1 + β)^{-3})`
  Dyson–Schwinger conditional-Gibbs and one-/multi-rung coercivity across single plaquettes, linear
  `O_h`-clover observables, and extensive 3D spatial-volume-normalized zero-momentum (`p = 0`,
  `A_1^{++}`) slice sums across all `SU(N)` (`N ≥ 2`), and (e) reference-scale consistency between
  $\delta$ and $2\delta$:
  - **Plaquette-disjoint `linkGibbsUpdate` commutativity, order-invariance of two-link `pastLinkGibbsFluctSum`, and deterministic fixed-order variance-normalized two-slice ($1 \le k$) & separated zero-slice ($k = 0$) bilinear clover contractions**
    (`sharedIncidentPlaquettes_empty_symm`,
    `linkGibbsUpdate_comm_of_sharedIncidentPlaquettes_empty`,
    `pastLinkGibbsFluctSum_pair_comm_of_sharedIncidentPlaquettes_empty`,
    `sliceOctahedralScalarPlaquette`, `sliceOctahedralCloverAnchorLink`,
    `wilsonVariance_blockFoldedTransfer_twoSliceOctahedralClover_le_volumeUniform`,
    `pastLinkGibbsFluctSum_and_blockFoldedTransfer_twoSliceBilinearOctahedralClover_ge_wilsonVariance`,
    `pastLinkGibbsFluctSum_shiftedProduct_twoSliceOctahedralClover_ge_wilsonVariance`,
    `link_mem_boundaryFinset_coord`,
    `zeroSliceClover_disjoint_and_indep_of_coord3_sep`,
    `zeroSliceClover_coord3_shift_two_sep`,
    `pastLinkGibbsFluctSum_and_blockFoldedTransfer_zeroSliceSeparatedBilinearOctahedralClover_ge_wilsonVariance`):
    1. Whenever $e_1 \ne e_2$ share no 4D plaquette (`sharedIncidentPlaquettes e₁ e₂ = ∅`),
       Fubini's theorem on `(sunHaar N).prod (sunHaar N)` gives exact heat-bath commutativity
       $\mathrm{linkGibbsUpdate}_{e_1,\beta}(\mathrm{linkGibbsUpdate}_{e_2,\beta} F) = \mathrm{linkGibbsUpdate}_{e_2,\beta}(\mathrm{linkGibbsUpdate}_{e_1,\beta} F)$
       and exact order-invariance
       $\mathrm{pastLinkGibbsFluctSum}([e_1, e_2], \beta, F) = \mathrm{pastLinkGibbsFluctSum}([e_2, e_1], \beta, F) = \langle (F - \mathrm{linkGibbsUpdate}_{e_2,\beta}(\mathrm{linkGibbsUpdate}_{e_1,\beta} F))^2\rangle_\beta$
       across all continuous $F$ and all $\beta \in \mathbb{R}$;
    2. For every interior block radius $1 \le k$ and thickness $1 \le \ell$ with $k + \ell \le M$ on
       any even-time 4D torus ($L_0 = 2M$, $L_1, L_2, L_3 \ge 3$, $N \ge 2$, $\beta \ge 0$), every
       two-slice linear combination
       $H_{\mathrm{lin}}(U) = c_+ P_{\mathrm{oct}}(k, \mathbf{x}_+)(U) + c_- P_{\mathrm{oct}}(2M - k, \mathbf{x}_-)(U)$
       satisfies $\frac{1}{288} e^{-12\beta}\,v_{\mathrm{Haar}}(N)\,\operatorname{Var}_\beta(H_{\mathrm{lin}}) \le \langle (H_{\mathrm{lin}} - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(H_{\mathrm{lin}}))^2\rangle_\beta$,
       and every **4-parameter nonlinear cross-slice bilinear polynomial**
       $H(U) = c_+ P_+(U) + c_- P_-(U) + c_{\times}\,P_+(U)\,P_-(U) + c_0$ satisfies exact
       order-invariance and **simultaneous deterministic fixed-order** $\operatorname{Var}_\beta(H)$-normalized
       bounds along both $[e_+, e_-]$ and $[e_-, e_+]$:
       $$\frac{1}{1152} e^{-12\beta}\,v_{\mathrm{Haar}}(N)\,\operatorname{Var}_\beta(H)
           \;\le\; \mathrm{pastLinkGibbsFluctSum}([e_+, e_-], \beta, H)
           \;=\; \mathrm{pastLinkGibbsFluctSum}([e_-, e_+], \beta, H)
           \;\le\; \left\langle \big(H - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(H)\big)^2 \right\rangle_\beta$$
       (with $\frac{1}{144(1 + |a_+|)^2} e^{-12\beta} v_{\mathrm{Haar}}(N)\operatorname{Var}_\beta(H_{\times}) \le \mathrm{pastLinkGibbsFluctSum}([e_+, e_-], \beta, H_{\times})$
       for shifted products $H_{\times} = c_{\times}(P_+ - a_+)(P_- - a_-)$);
    3. At the **$s = 0$ ($k = 0$) merged zero-slice** `IsFoldedBoundarySpatialLink M 0`
       ($\{x_0 = 0\}$, $1 \le \ell \le M$), for any two spatially separated zero-slice sites
       $\mathbf{x}_1, \mathbf{x}_2$ whose anchor links are plaquette-disjoint and mutually
       clover-independent (concretely witnessed for all $L_3 \ge 4$ by
       $\mathbf{x}_2 = \mathrm{update}\,\mathbf{x}_1\,3\,(\mathbf{x}_1(3) + 2)$ via
       `zeroSliceClover_disjoint_and_indep_of_coord3_sep` and `zeroSliceClover_coord3_shift_two_sep`),
       every 4-parameter separated zero-slice bilinear clover polynomial
       $H_0(U) = c_1 P_{\mathrm{oct}}(0, \mathbf{x}_1)(U) + c_2 P_{\mathrm{oct}}(0, \mathbf{x}_2)(U) + c_{\times} P_{\mathrm{oct}}(0, \mathbf{x}_1)(U) P_{\mathrm{oct}}(0, \mathbf{x}_2)(U) + c_0$
       likewise obeys the deterministic fixed-order bound
       $\frac{1}{1152} e^{-12\beta} v_{\mathrm{Haar}}(N)\operatorname{Var}_\beta(H_0) \le \mathrm{pastLinkGibbsFluctSum}([e_1, e_2], \beta, H_0) = \mathrm{pastLinkGibbsFluctSum}([e_2, e_1], \beta, H_0) \le \langle (H_0 - \mathrm{blockFoldedTransfer}_{M,0,\beta,\ell}(H_0))^2\rangle_\beta$.
  - **Exact orthogonal block-thickness increment and collective slab-residual lower bound across $1 \le \ell_1 \le \ell_2$ ($k \ge 0$)**
    (`blockFoldedTransfer_fluct_eq_add_thickness_increment`,
    `collarOnly_pastLinkGibbsFluctSum_ceiling_and_collectiveSlabResidual_ge`):
    for every $k \ge 0$ (both $k = 0$ and $1 \le k$), $1 \le \ell_1 \le \ell_2$ ($k + \ell_2 \le M$),
    coupling $\beta \in \mathbb{R}$, and continuous $h$ supported on `IsPastFoldedLink M k`,
    $$\left\langle \big(h - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell_2}(h)\big)^2 \right\rangle_\beta
      \;=\; \left\langle \big(h - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell_1}(h)\big)^2 \right\rangle_\beta
      \;+\; \left\langle \big(\mathrm{blockFoldedTransfer}_{M,k,\beta,\ell_1}(h) - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell_2}(h)\big)^2 \right\rangle_\beta.$$
    Consequently, for **every** collar-only update list `es` (`∀ e ∈ es, IsPastFoldedLink M k e`,
    including $[e_+, e_-]$ and $[e_1, e_2]$), `pastLinkGibbsFluctSum N L es β h` is capped by the
    $\ell$-independent single-slice ($\ell = 1$) fluctuation
    $\langle (h - \mathrm{blockFoldedTransfer}_{M,k,\beta,1}(h))^2\rangle_\beta$, while **100% of
    the thickness-$\ell$ multiscale slab increment**
    $\langle (\mathrm{blockFoldedTransfer}_{M,k,\beta,1}(h) - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(h))^2\rangle_\beta$
    sits inside the discarded collective residual
    $\langle (\mathrm{pastLinkGibbsSweep}_{es,\beta}(h) - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(h))^2\rangle_\beta$
    (which carries at least $(1 - q^2)\operatorname{Var}_\beta(h) - \langle (h - \mathrm{blockFoldedTransfer}_{M,k,\beta,1}(h))^2\rangle_\beta$
    whenever `HasSpatialCollarConditionalVarianceFloor N L M k ℓ β q` holds). Three distinct
    mechanisms should be kept cleanly separated here: (i) this thickness-1 ceiling
    `pastLinkGibbsFluctSum N L es β h ≤ ⟨(h - blockFoldedTransfer M k β 1 h)²⟩_β` holds
    **unconditionally** for every collar-only list `es ⊆ IsPastFoldedLink M k` across all
    $\beta \in \mathbb{R}$ (it does *not* by itself assert an $e^{-12\beta}$ upper bound on
    `pastLinkGibbsFluctSum`; the $e^{-12\beta}$ loss specifically enters when bounding conditional
    Gibbs variance from *below* via local $\beta = 0$ uniform-Haar comparisons such as
    `exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance`); (ii) as a **conditional
    consistency check** in the weak-coupling continuum regime ($\beta_k \to \infty$), *assuming*
    `hsingle_step` and `htemp_sched`, any variance-ratio floor $1 - q_k^2$ holding uniformly across
    even collar positions $2s$ for thickness-1 conditional variance (or collar-only
    `pastLinkGibbsFluctSum` of *any* list length, or any per-rung floor $\eta_k$ across
    `IsPastFoldedLink M_k m`) is bounded above by $O(a(\beta_k)) \to 0$; and (iii) under those
    same continuum-scaling hypotheses, any uniform contraction $q_0 \in (0, 1)$ at physical
    thickness $\ell_k = \lceil d_{\mathrm{blk}} / a(\beta_k)\rceil$ places $(1 - O(a(\beta_k)))$
    of its variance reduction in the $\ell_k - 1$ interior-slab rungs
    $\langle (\mathrm{blockFoldedTransfer}_{M,k,\beta,1}(h) - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell_k}(h))^2\rangle_\beta$.
  - **Conditional consistency check (under `hsingle_step` and `htemp_sched`): $O(a(\beta_k))$ rate ceiling for fixed-thickness ($\ell_0 \ge 2$), even-position ($2s$) single-slice / collar-only, and past-algebra per-rung variance-ratio floors**
    (`fixedThickness_and_evenPosition_collarOnly_varianceRatio_le_of_singleStep`,
    `continuum_no_uniform_fixedThickness_or_evenPosition_collarOnly_floor_of_singleStep`,
    `pastPerRungFloor_ceiling_of_singleStep`):
    substituting fixed slab thickness $\ell_0 \ge 2$ and doubled reference lag $2 m$ ($1 \le m$,
    $4 m \le (M/\ell_0)\ell_0$) into `octahedralPlaquette_halfIntervalRatio_sq_le_of_centeredSlabCovariance`
    together with `halfIntervalLogStepSum_two_mul_le_of_singleStep` and
    `hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor` yields on every
    even-time 4D torus ($L_0 = 2M \ge 4$, $L_1, L_2, L_3 \ge 3$, $N \ge 2$, $\beta > 0$) the
    explicit finite-volume ceiling
    $$1 - q^2 \;\le\; \frac{\ell_0\,(2 B_{\mathrm{step}} + E_{\mathrm{oct}}(\beta, M, m, \ell_0))}{m}$$
    whenever `HasSpatialCollarConditionalVarianceFloor N L M (s * ℓ₀) ℓ₀ β q` holds across all
    block positions $s$ with $(s + 1)\ell_0 \le M$. Along any continuum scaling sequence
    ($L_{k,0} = 2 M_k$, $L_{k,i} \ge 3$, $\beta_k \to \infty$, $m_k a(\beta_k) \to \delta > 0$,
    $(m_k^2 \beta_k)/M_k \to 0$) satisfying the single-step ceiling
    $m_k \ln(C_k(m_k)/C_k(m_k + 1)) \le B_{\mathrm{step}}$:
    1. For every fixed lattice thickness $\ell_0 \ge 2$, any variance-ratio sequence $1 - q_k^2$
       holding across all block positions $(s + 1)\ell_0 \le M_k$ satisfies
       $$\forall \varepsilon > 0,\; \forall^{\infty} k,\quad
         1 - q_k^2 \;\le\; \left(\frac{2\ell_0 B_{\mathrm{step}}}{\delta} + \varepsilon\right) a(\beta_k) \;\longrightarrow\; 0,$$
       **ruling out any constant $q_0 \in (0, 1)$** at fixed lattice thickness $\ell_0 \ge 2$;
    2. Specializing to $\ell_0 = 2$ via `blockFoldedTransfer_fluct_eq_add_thickness_increment`
       ($1 \le 2$) and `collarOnly_pastLinkGibbsFluctSum_ceiling_and_collectiveSlabResidual_ge`,
       any variance-ratio sequence $1 - q_k^2$ holding uniformly across **all even collar positions
       $2s$ ($2(s + 1) \le M_k$)** for either the full single-slice ($\ell = 1$) conditional variance
       `HasSpatialCollarConditionalVarianceFloor N L_k M_k (2 * s) 1 β_k q_k` or **arbitrary-length**
       collar-only update lists `es ⊆ IsPastFoldedLink M_k (2 * s)` satisfies
       $1 - q_k^2 \le \big(\frac{4 B_{\mathrm{step}}}{\delta} + \varepsilon\big) a(\beta_k) \to 0$;
    3. Aligning the quantifier directly with the past-measurable per-rung hypothesis (`∀ m < M_k`)
       via `pastPerRungFloor_ceiling_of_singleStep`, any sequence $\eta_k$ satisfying
       $\eta_k \operatorname{Var}_{\beta_k}(g) \le \langle (g - \mathrm{foldedTransfer}_{M_k,m,\beta_k}(g))^2\rangle_{\beta_k}$
       for all gauge-invariant `IsPastFoldedLink M_k m`-measurable $g$ obeys the tighter ceiling
       $\eta_k \le \big(\frac{2 B_{\mathrm{step}}}{\delta} + \varepsilon\big) a(\beta_k) \to 0$,
       and any physical rate $2\gamma_{\mathrm{phys}} a(\beta_k) \le \eta_k$ automatically obeys
       the sharp mass-gap compatibility bound $\gamma_{\mathrm{phys}} \le B_{\mathrm{step}} / \delta$.
  - **Interior-slab link update extensions across $\ell$ rungs, $\operatorname{Var}_\beta(h)$-normalized beyond-thickness-1 contraction, and exact equivalence (`↔`) of per-rung floors to one-step folded-transfer spectral gap**
    (`blockFoldedTransfer_fluct_eq_sum_unitRungs_and_interiorSlabUpdates`,
    `wilsonVariance_beyondUnitStep_and_slabContraction_of_perRungFloor`,
    `perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction`,
    `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor`):
    1. *Orthogonal $\ell$-rung sum and interior-slab link updates (`0` $e^{-12\beta}$ loss)*:
       for $1 \le \ell$ and $k + \ell \le M$, $\langle (h - T_\ell h)^2\rangle_\beta = \sum_{j=0}^{\ell-1} \langle (T_j h - T_{j+1} h)^2\rangle_\beta$
       and the beyond-thickness-1 multiscale increment equals the $\ell - 1$ interior-slab rungs
       $$\left\langle (T_1 h - T_\ell h)^2 \right\rangle_\beta
           \;=\; \sum_{i=0}^{\ell-2} \left\langle (T_{i+1} h - T_{i+2} h)^2 \right\rangle_\beta
           \;\ge\; \sum_{i=0}^{\ell-2} \mathrm{pastLinkGibbsFluctSum}\big(es_{\mathrm{rung}}(i + 1),\; \beta,\; T_{i+1} h\big)$$
       for any interior-slab link lists $es_{\mathrm{rung}}(i + 1) \subseteq \mathrm{IsPastFoldedLink}_{M,\,k + i + 1}$
       (and appending interior-slab links $es_{\mathrm{int}} \subseteq \mathrm{IsPastFoldedLink}_{M,\,k + \ell - 1}$
       after any collar list $es_{\mathrm{collar}} \subseteq \mathrm{IsPastFoldedLink}_{M, k}$ adds
       $\mathrm{pastLinkGibbsFluctSum}(es_{\mathrm{int}}, \beta, \mathrm{pastLinkGibbsSweep}_{es_{\mathrm{collar}},\beta}(h))$
       inside $\langle (h - T_\ell h)^2\rangle_\beta$ with prefactor $1$);
    2. *$\operatorname{Var}_\beta(h)$-normalized beyond-thickness-1 lower bound*: whenever each unit
       rung $m \in [k, k + \ell - 1]$ satisfies the gauge-invariant single-slice conditional-variance
       floor $\eta \operatorname{Var}_\beta(g) \le \langle (g - \mathrm{foldedTransfer}_{M,m,\beta}(g))^2\rangle_\beta$
       ($0 \le \eta \le 1$), iterating Pythagoras across $\ell$ rungs yields
       $\operatorname{Var}_\beta(T_\ell h) \le (1 - \eta)^\ell \operatorname{Var}_\beta(h) \le e^{-\eta \ell} \operatorname{Var}_\beta(h)$,
       $(1 - e^{-\eta \ell})\operatorname{Var}_\beta(h) \le \langle (h - T_\ell h)^2\rangle_\beta$, and—whenever
       the thickness-1 term satisfies $\langle (h - T_1 h)^2\rangle_\beta \le \varepsilon_1 \operatorname{Var}_\beta(h)$—the
       $\operatorname{Var}_\beta(h)$-normalized **beyond-thickness-1 increment bound**
       $$\big(1 - (1 - \eta)^{\ell - 1}\big)(1 - \varepsilon_1)\,\operatorname{Var}_\beta(h)
           \;\le\; \left\langle \big(\mathrm{blockFoldedTransfer}_{M,k,\beta,1}(h) - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(h)\big)^2 \right\rangle_\beta;$$
    3. *Exact equivalence (`↔`) to one-step folded-transfer variance contraction and compounding across $\ell = \lceil d_{\mathrm{blk}}/a\rceil$ rungs*:
       `perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction` proves by Pythagoras
       that the per-rung conditional-variance hypothesis
       $\eta \operatorname{Var}_\beta(g) \le \langle (g - \mathrm{foldedTransfer}_{M,m,\beta}(g))^2\rangle_\beta$
       on continuous gauge-invariant `IsPastFoldedLink M m`-measurable $g$ is **if-and-only-if
       equivalent** to one-step folded-transfer variance contraction
       $\operatorname{Var}_\beta(\mathrm{foldedTransfer}_{M,m,\beta}(g)) \le (1 - \eta)\operatorname{Var}_\beta(g)$.
       Accordingly, setting $\eta = 2\gamma_{\mathrm{phys}} a$ in
       `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor` already encodes a
       physical one-step folded-transfer spectral gap of order $\gamma_{\mathrm{phys}} a$ on the
       past algebra (it is *not* a reduction of `HasSpatialCollarConditionalVarianceFloor` to a
       strictly weaker open input, and instead certifies algebraically that an $O(a)$ one-step
       spectral gap compounds across $\ell = \lceil d_{\mathrm{blk}}/a\rceil$ rungs into
       $q_0 = \exp(-\gamma_{\mathrm{phys}} d_{\mathrm{blk}}) \in (0, 1)$, consistent with
       `pastPerRungFloor_ceiling_of_singleStep`).
  - **Unconditional $e^{-12\beta}$-free polynomial $\Omega((1 + \beta)^{-3})$ Dyson–Schwinger conditional-Gibbs and one- and multi-rung folded-transfer coercivity on 4D `SU(N)` ($N \ge 2$)**
    (`plaquette_defect_le_six_mul_avgPlaquette_defect`,
    `exists_beta_individualPlaquette_ge_half`,
    `dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette`,
    `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube`,
    `weakCoupling_inv_beta_cube_coercivity_singlePlaquette`,
    `pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint`,
    `allCoupling_polynomial_coercivity_octahedralClover_and_twoSliceLinear`,
    `sliceZeroMomentumOctahedralClover`,
    `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_cube`):
    eliminates the $e^{-12\beta}$ local-Haar comparison factor completely for bounded-multiplicity
    plaquette and $O_h$-clover channels by differentiating the conditional-Gibbs residual
    $F(U_t) - \mathrm{linkGibbsUpdate}_{e_0,\beta}(F)(U_t)$ twice along left `SU(N)` Casimir
    generators (using heat-bath shift invariance $\mathrm{linkGibbsUpdate}_{e_0,\beta}(F)(U_t) = \mathrm{linkGibbsUpdate}_{e_0,\beta}(F)(U)$):
    1. *Exact non-perturbative second-variation conditional-Gibbs Dyson–Schwinger identity & all-$\beta > 0$ Casimir Cauchy–Schwarz bound*:
       for any linear plaquette functional $F(U) = \sum_{i \in \iota} w_i P_{ps(i)}(U) + c_0$ on
       any 4D torus ($L_\mu \ge 2$, $N \ge 2$, $\beta > 0$) and link $e_0$,
       $$\frac{(N^2 - 1)\,\big(\sum_{i : e_0 \in \partial ps(i)} w_i \langle P_{ps(i)}\rangle_{N,L,\beta}\big)^2}{1728\,\beta^3 + 72(N^2 - 1)\beta^2}
           \;\le\; \left\langle \big(F - \mathrm{linkGibbsUpdate}_{e_0,\beta}(F)\big)^2 \right\rangle_{N,L,\beta};$$
    2. *Sharp $\Omega(\beta^{-2})$ fourth-moment Dyson–Schwinger upgrade (all $N \ge 2$, 4D-volume-uniform, **$N$-uniform**)*:
       integrating by parts on $X_\alpha^3$ ($X_\alpha = \partial_{e_0,\alpha} S$) yields the exact
       non-perturbative fourth-moment identity
       $\mathbb{E}[X_\alpha^4] = 3\,\mathbb{E}[X_\alpha^2\,\partial_{e_0,\alpha}^2 S]$
       (`wilsonExpectation_pow_four_firstVar_eq_three_mul`). Combined with the spectral-theorem
       pointwise bound $|\partial_{e_0,\alpha}^2 S| \le 6\beta / N$
       (`abs_actionSecondVar_suGenerator_le`) and $\mathbb{E}[X_\alpha^2] = \mathbb{E}[\partial_{e_0,\alpha}^2 S]$,
       this bounds $\mathbb{E}[A^2] \le 108(N^2 - 1)\beta^2$ and $\mathbb{E}[K_{\mathrm{ds}}^2] \le 288(N^2 - 1)\beta^2$,
       upgrading the denominator from $O(\beta^3)$ to **sharp $O(\beta^2)$**
       (`linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq`):
       $$\frac{(N^2 - 1)\,\big(\sum_{i : e_0 \in \partial ps(i)} w_i \langle P_{ps(i)}\rangle_{N,L,\beta}\big)^2}{288\,N^2\,\beta^2}
           \;\le\; \left\langle \big(F - \mathrm{linkGibbsUpdate}_{e_0,\beta}(F)\big)^2 \right\rangle_{N,L,\beta};$$
    3. *4D-volume-uniform individual-plaquette weak-coupling positivity and all-`SU(N)` single-plaquette sharp $\Omega(\beta^{-2})$ coercivity*:
       4D site-translation invariance gives $0 \le 1 - \langle P_{p_0}\rangle_{N,L,\beta} \le 6(1 - u_p(N,L,\beta))$
       for every individual plaquette $p_0$, yielding a 4D-volume-uniform threshold $\beta_0(N) > 0$
       with $1/2 \le \langle P_{p_0}\rangle_{N,L,\beta} \le 1$ for all $\beta \ge \beta_0(N)$ and hence
       (`weakCoupling_inv_beta_sq_coercivity_singlePlaquette`, sharpening
       `weakCoupling_inv_beta_cube_coercivity_singlePlaquette`):
       $$\frac{N^2 - 1}{1152\,N^2\,\beta^2}
           \;\le\; \left\langle \big(P_{p_0} - \mathrm{linkGibbsUpdate}_{e_0,\beta}(P_{p_0})\big)^2 \right\rangle_{N,L,\beta}
           \;\le\; \operatorname{Var}_{N,L,\beta}(P_{p_0})$$
       across **all $N \ge 2$** with an **$N$-uniform** prefactor $(N^2 - 1)/(1152\,N^2) \ge 1/1536$;
    4. *All-coupling ($\forall \beta \ge 0$) polynomial one- and multi-rung variance-ratio coercivity $\gg a(\beta)^p$ ($\forall p > 0$)*:
       combining multi-link plaquette-disjoint fluctuation additivity
       `pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint` with $[0, \beta_0(N)]$ compactness gives
       a single color-only constant $c_{\mathrm{poly}}(N) \in (0, 1)$ (4D-volume-uniform and
       $(M, k, \ell)$-independent) such that $a(\beta)^p / (c_{\mathrm{poly}} / (2(1 + \beta)^3)) \to 0$
       as $\beta \to \infty$ for **every** $\Lambda_L > 0$ and **every** $p > 0$, while for both
       joint two-slice ($1 \le k$, $1 \le \ell$, $k + \ell \le M$, including **one rung $\ell = 1$**)
       linear $O_h$-clover observables $H = c_+ P_{\mathrm{oct}}(k, \mathbf{x}_+) + c_- P_{\mathrm{oct}}(2M - k, \mathbf{x}_-) + c_0$
       and separated zero-slice ($k = 0$, $1 \le \ell \le M$, $L_3 \ge 4$, including **one rung $\ell = 1$**)
       linear $O_h$-clover observables $H_0 = c_1 P_{\mathrm{oct}}(0, \mathbf{x}_1) + c_2 P_{\mathrm{oct}}(0, \mathbf{x}_2) + c_0$:
       $$\frac{c_{\mathrm{poly}}(N)}{2(1 + \beta)^3}\,\operatorname{Var}_\beta(H)
           \;\le\; \mathrm{pastLinkGibbsFluctSum}(es, \beta, H)
           \;\le\; \left\langle \big(H - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(H)\big)^2 \right\rangle_\beta;$$
    5. *Exact 3D spatial-sum susceptibility identity & sharp $\Omega(\beta^{-2})$ $1 / (L_1 L_2 L_3)$-free extensive zero-momentum ($A_1^{++}$) bounds*:
       by 3D spatial translation invariance, `wilsonVariance_sliceZeroMomentumOctahedralClover_eq_sum_spatialCov`
       proves the exact identity
       $$\operatorname{Var}_\beta\!\big(O_{\mathrm{zm}}(\tau)\big)
           \;=\; \sum_{\mathbf{y} \in \Lambda_3}
             \operatorname{Cov}_\beta\!\big(P_{\mathrm{oct}}(\tau, \mathbf{0}),\, P_{\mathrm{oct}}(\tau, \mathbf{y})\big)$$
       for $O_{\mathrm{zm}}(\tau) = (L_1 L_2 L_3)^{-1/2} \sum_{\mathbf{y} \in \Lambda_3} P_{\mathrm{oct}}(\tau, \mathbf{y})$
       (`sliceZeroMomentumOctahedralClover`). Pairing this with the explicit pairwise
       plaquette-disjoint 3D boundary-collar sublattice $es_{\mathrm{sub}}$ of size
       $(L_1 / 2) L_2 (L_3 / 2) \ge (L_1 L_2 L_3) / 9$,
       `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq` proves for all $N \ge 2$,
       $\beta \ge \beta_0(N)$, $L_0 = 2M \ge 2$, $L_1, L_2, L_3 \ge 3$, and $0 \le k$, $1 \le \ell$,
       $k + \ell \le M$:
       - **Unconditional** $1 / V_3$-free, $N$-uniform **absolute** lower bound:
         $$\frac{(N^2 - 1)\,c_{\mathrm{zm}}^2}{1492992\,N^2\,\beta^2}
             \;\le\; \mathrm{pastLinkGibbsFluctSum}(es_{\mathrm{sub}}, \beta, H)
             \;\le\; \left\langle \big(H - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(H)\big)^2 \right\rangle_\beta
             \;\le\; \operatorname{Var}_\beta(H)
             \;=\; c_{\mathrm{zm}}^2 \sum_{\mathbf{y} \in \Lambda_3}
               \operatorname{Cov}_\beta\!\big(P_{\mathrm{oct}}(0, \mathbf{0}),\, P_{\mathrm{oct}}(0, \mathbf{y})\big);$$
       - **Conditional** **variance-ratio** contraction (explicitly requiring a volume-uniform
         upper bound $\chi_{\max}$ on the 3D spatial sum of equal-time connected correlators):
         whenever $\sum_{\mathbf{y} \in \Lambda_3} \operatorname{Cov}_\beta(P_{\mathrm{oct}}(0, \mathbf{0}), P_{\mathrm{oct}}(0, \mathbf{y})) \le \chi_{\max}$,
         $$\frac{N^2 - 1}{1492992\,N^2\,\chi_{\max}\,\beta^2}\,\operatorname{Var}_\beta(H)
             \;\le\; \mathrm{pastLinkGibbsFluctSum}(es_{\mathrm{sub}}, \beta, H)
             \;\le\; \left\langle \big(H - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell}(H)\big)^2 \right\rangle_\beta;$$
    6. *Time-evolved per-rung variance-loss tracking & transparent UV-vs-IR physical scope*:
       `blockFoldedTransfer_iterated_rungLoss_product` proves exact additive telescoping
       $\operatorname{Var}_\beta(T_\ell h) + \sum_{j=0}^{\ell-1} \langle (T_j h - T_{j+1} h)^2 \rangle_\beta = \operatorname{Var}_\beta(h)$
       with per-rung lower bounds $\mathrm{pastLinkGibbsFluctSum}(es_j, \beta, T_j h) \le \langle (T_j h - T_{j+1} h)^2\rangle_\beta$
       and rung-dependent multiplicative contraction
       $\operatorname{Var}_\beta(T_\ell h) \le \big(\prod_{j=0}^{\ell-1} (1 - \eta_j)\big)\operatorname{Var}_\beta(h)$
       whenever $\eta_j \operatorname{Var}_\beta(T_j h) \le \mathrm{pastLinkGibbsFluctSum}(es_j, \beta, T_j h)$.
       This cleanly separates the equal-time ($j = 0$) UV rung—where our sharp $\Omega(\beta^{-2})$
       bounds apply to specific linear/clover/zero-momentum combinations—from the time-evolved
       ($j \ge 1$) IR rungs $T_j h$ and general continuous gauge-invariant boundary observables.
       Both main continuum hypotheses (`HasSpatialCollarConditionalVarianceFloor` and `hsingle_step`),
       as well as a volume-uniform weak-coupling upper bound $\chi_{\max}$ on
       $\sum_{\mathbf{y}} \operatorname{Cov}_\beta(P_{\mathrm{oct}}(0,\mathbf{0}), P_{\mathrm{oct}}(0,\mathbf{y}))$,
       remain independently open.
- **Time-evolved `L²(μ_β)` projection calculus, exact midpoint reflection identity `Var_β(T_j O) = C_O(2j)` (`L 0 = 4j, j ≥ 2`), UV-vs-IR rung-`j` Hankel-defect balance, and unconditional `Ω(β⁻²)` positive-time glueball correlator drops** (`foldedTransfer_selfAdjoint_and_orthProj_past`, `blockFoldedTransfer_rungFluct_inner_eq_cov_diff`, `wilsonVariance_blockFoldedTransfer_ge_correlator_ratio`, `wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator`, `quarterTorus_uvIr_rungLoss_balance`, `positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq` in `TwoSliceAndReferenceScaleBridge.lean` Section 6): proves `L²(μ_β)` self-adjointness of `foldedTransfer`, sharp folded-torus time-evolved variance lower bounds $2 C_O(j)^2 \le (C_O(0) + C_O(2j)) \operatorname{Var}_\beta(T_j O)$ (certifying $0 < \operatorname{Var}_\beta(T_j P_{\mathrm{oct}})$ at every intermediate rung $1 \le j < M$ for all $\beta > 0$), the exact midpoint shifted-reflection identity $\operatorname{Var}_\beta(\mathrm{blockFoldedTransfer}_{2j, 0, \beta, j}(O)) = C_O(2j)$ and $\sum_{r=0}^{j-1} \langle (T_r O - T_{r+1} O)^2\rangle_\beta = C_O(0) - C_O(2j)$ on $L_0 = 4j$ ($j \ge 2$), the exact UV-vs-IR Hankel-defect balance $C_O(2j)\,\delta_{\mathrm{UV}} \le (2 C_O(2j)(C_O(0) + C_O(2j)) - 4 C_O(j)^2) + 4 C_O(j)\sqrt{\Delta_j \delta_{\mathrm{UV}}}$ (reducing under $C_O(2j) > 0$ to $\delta_{\mathrm{UV}} \le 2(C_O(0) - C_O(2j)) + 4\sqrt{\Delta_j \delta_{\mathrm{UV}}}$ and $\delta_{\mathrm{UV}} \le 4 \sum_{r < j} \Delta_r + 16 \Delta_j$), and unconditional $N$-uniform $\Omega(\beta^{-2})$ positive-time correlator drops across all $1 \le \tau \le 2M - 1$: unconditional multiplicative contraction $C_{P_{\mathrm{oct}}}(\tau) \le (1 - (N^2 - 1)/(331776 N^2 \beta^2)) C_{P_{\mathrm{oct}}}(0)$ for local $O_h$-clovers, and unconditional $1 / (L_1 L_2 L_3)$-free absolute drop $C_{O_{\mathrm{zm}}}(0) - C_{O_{\mathrm{zm}}}(\tau) \ge (N^2 - 1)/(2985984 N^2 \beta^2)$ plus $\chi_{\max}$-conditional multiplicative contraction $C_{O_{\mathrm{zm}}}(\tau) \le (1 - (N^2 - 1)/(2985984 N^2 \chi_{\max} \beta^2)) C_{O_{\mathrm{zm}}}(0)$ for the 3D zero-momentum $A_1^{++}$ slice sum.

    *Direct side-by-side comparison with [Lee (`10.5281/zenodo.24150425`)](https://doi.org/10.5281/zenodo.24150425) (metadata-only comparison; Lee's full PDF was not independently verified against our Lean proofs):*

    | Dimension | [Lee (Nov 2026), `10.5281/zenodo.24150425`](https://doi.org/10.5281/zenodo.24150425) | This Suite (`TwoSliceAndReferenceScaleBridge.lean`) |
    | :--- | :--- | :--- |
    | **Gauge group** | `SU(2)` | All `SU(N)` (`N ≥ 2`), with **$N$-uniform** prefactor $(N^2 - 1)/(C N^2)$ |
    | **Coupling / coefficient freedom** | Arbitrary signed/inhomogeneous real plaquette couplings $\lambda_p$ (full Loewner Hessian $H(\lambda) \succeq c_*(1 + \|\lambda\|_\infty)^{-2} I$ for arbitrary real linear combinations of plaquettes) | Uniform positive Wilson coupling $\beta > 0$ (`β ≥ β₀(N)` or all `β ≥ 0` on clovers); arbitrary non-negative / single-sign-incident weights $w_i$ on plaquette linear combinations, plus $O_h$-clover two-slice/zero-slice linear combinations and extensive 3D zero-momentum sums |
    | **Variance target** | Unconditional global covariance matrix / variance $\operatorname{Var}_\lambda(\sum_p w_p P_p)$ | **Conditional** single-link / multi-link Gibbs fluctuation variance $\langle (F - \mathrm{linkGibbsUpdate}_{e_0,\beta} F)^2 \rangle_\beta$ and folded-transfer rung loss $\langle (H - \mathrm{blockFoldedTransfer}_{M,k,\beta,\ell} H)^2 \rangle_\beta \le \operatorname{Var}_\beta(H)$ |
    | **Weak-coupling $\beta$ exponent** | Sharp $\Omega(\beta^{-2})$ (all-coupling $(1 + \|\lambda\|_\infty)^{-2}$) | Sharp **$\Omega(\beta^{-2})$** (`weakCoupling_inv_beta_sq_coercivity_singlePlaquette`, `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq`), plus $\Omega((1 + \beta)^{-3})$ all-coupling clover variance-ratio floor |
    | **Role in the 4D Mass-Gap program** | Static equal-time variance coercivity (rules out UV variance collapse; does not bound $\tau \ge 1$ correlators or transfer contraction) | Feeds directly into the exact conditional-Gibbs / folded-transfer rung-loss pipeline (`pastLinkGibbsFluctSum ≤ ⟨(H - T_ℓ H)²⟩_β`), removing $e^{-12\beta}$ and $1 / V_3$ dilution on the $j = 0$ equal-time UV rung; does **not** yet close `HasSpatialCollarConditionalVarianceFloor` on time-evolved $j \ge 1$ IR states $T_j h$ or arbitrary continuous boundary observables, nor `hsingle_step` or $\chi_{\max}$ |
  - **Common-subsequence $\delta$ vs. $2\delta$ continuous-time shift-ratio identity $H_{2\delta}(t) = H_\delta(t + \delta) / H_\delta(\delta)$, quantitative floor $\exp(-B_{\mathrm{step}}) \le H_\delta(\delta)$, and identical physical effective mass $m_{\mathrm{gap}}(2\delta) = m_{\mathrm{gap}}(\delta)$**
    (`exists_subseq_spIso_singleStep_delta_and_twoDelta_shiftIdentity_and_same_massGap`):
    under the single-step ceiling $m_k \ln(C_k(m_k)/C_k(m_k + 1)) \le B_{\mathrm{step}}$ at
    $m_k a_k \to \delta > 0$, 3D spatial-collar variance floor
    `HasSpatialCollarConditionalVarianceFloor` at $\ell_k = \lceil d_{\mathrm{blk}} / a_k\rceil$,
    geometric temporal horizon $(m_k^2 \beta_k)/M_k \to 0$, and **auxiliary finite-channel-family
    hypotheses on the unshifted positive-window channels $\alpha \in \iota$** (`hR_phys`: physical
    window width $r_{k,\alpha}\,a_k \le R_{\mathrm{phys}}$; `hos_bd`: **lag-zero** rescaled OS-norm
    bound $Z_{k,\alpha}^2 \cdot \mathrm{osCorrelator}(F_{k,\alpha}, 0) \le B_{\mathrm{os}}$; and
    `huv_os`: sub-horizon UV bound
    $\big(m_k \ln\max(1,\; Z_{k,\alpha}^2 \operatorname{Var}_{\beta_k}(F_{k,\alpha}))\big)/M_k \to 0$—distinguished
    from the clover anchor channel `Option.none`, which is internally time-shifted into the positive
    half-torus by $a_{k,2} = \min(\lfloor(2 m_k + 1)/2\rfloor, L_{k,0} - 1)$ and normalized by
    $(\mathrm{osCorrelator}(F_{\mathrm{ext}, k}(\mathrm{none}), 0))^{-1/2}$ with its OS/UV bounds
    discharged automatically from `hsingle_step` and `htemp_sched`), extracts **one common
    subsequence $\varphi$** along which:
    1. Both continuous-time correlators $H_\delta$ (`posTimeStepCorrelator` normalized at $m_k$)
       and $H_{2\delta}$ (`posTimeStepCorrelator` normalized at $2 m_k$) converge uniformly on every
       compact $[0, T]$ and satisfy the **sharp two-sided continuous-time sandwiches**
       $$\exp\!\left(-\frac{B_{\mathrm{step}}}{\delta}\,t\right)
           \;\le\; H_\delta(t),\; H_{2\delta}(t)
           \;\le\; \exp\!\left(-\frac{-\ln q_0}{d_{\mathrm{blk}}}\,t\right) \qquad \forall\; t \ge 0;$$
    2. Both $0 < H_\delta(\delta)$ and the **explicit quantitative floor**
       $\exp(-B_{\mathrm{step}}) \le H_\delta(\delta)$ are returned in the theorem conclusion
       alongside the **exact continuous-time shift-ratio identity**
       $$H_{2\delta}(t) \;=\; \frac{H_\delta(t + \delta)}{H_\delta(\delta)} \qquad \forall\; t \ge 0;$$
    3. Both $(-\ln H_\delta(t))/t$ and $(-\ln H_{2\delta}(t))/t$ (as well as
       `continuumEffectiveMass Δt` on every mesh $\Delta t > 0$) converge as $t \to \infty$ to the
       **exact same physical mass** $m_{\mathrm{gap}}(2\delta) = m_{\mathrm{gap}}(\delta) = m_{\mathrm{gap}}$,
       bridging the unshifted-$\delta$ single-channel theorem and the doubled-reference $2\delta$
       finite-channel-family `OSQuotientSpace` quotient spectral-gap chain
       $$0 \;<\; \frac{-\ln q_0}{d_{\mathrm{blk}}} \;\le\; \Delta_{\mathrm{OS}}(2\delta) \;\le\; m_{\mathrm{gap}} \;\le\; \frac{B_{\mathrm{step}}}{\delta} \;<\; +\infty.$$
- **[ActionSusceptibilityAndThermodynamics.lean](ActionSusceptibilityAndThermodynamics.lean)**
  proves the exact 4D $SU(N)$ fluctuation–dissipation theorem, a volume-uniform weak-coupling
  specific-heat floor, and exact `blockFoldedTransfer` covariance self-adjointness and zero-slice
  Casimir-kernel intertwining:
  - *Exact 4D fluctuation–dissipation theorem & Cauchy–Schwarz response bound*
    (`hasDerivAt_wilsonExpectation`, `hasDerivAt_avgPlaquette`,
    `deriv_wilsonExpectation_sq_le_plaquetteSusceptibility4D_mul_variance`,
    `intervalIntegral_plaquetteSusceptibility4D_eq`, `exists_beta_plaquetteSusceptibility4D_le`):
    for every continuous $F : \mathrm{GaugeConfig}\,N\,L \to \mathbb{R}$,
    $\frac{d}{d\beta}\langle F\rangle_\beta = \operatorname{Cov}_\beta(F, P_{\mathrm{tot}})$ and
    $\frac{d}{d\beta}\mathrm{avgPlaquette}(N, L, \beta) = \chi_{\mathrm{plaq}}^{4D}(N, L, \beta) := \operatorname{Var}_\beta(P_{\mathrm{tot}}) / |\mathrm{Plaq}(L)|$,
    yielding $(\frac{d}{d\beta}\langle F\rangle_\beta)^2 \le |\mathrm{Plaq}(L)|\,\chi_{\mathrm{plaq}}^{4D}(\beta)\,\operatorname{Var}_\beta(F)$
    and $\int_{\beta_1}^{\beta_2} \chi_{\mathrm{plaq}}^{4D}(\beta)\,d\beta = \mathrm{avgPlaquette}(\beta_2) - \mathrm{avgPlaquette}(\beta_1)$.
  - *Volume-uniform sharp $\Omega(\beta^{-2})$ plaquette-susceptibility lower bound & weak-coupling
    specific-heat floor* (`wilsonVariance_eq_linkGibbsUpdate_fluct_add`,
    `pastLinkGibbsFluctSum_le_wilsonVariance`, `wilsonCovariance_totalPlaquetteSum_dsCasimirKernel`,
    `plaquetteSusceptibility4D_ge_inv_beta_sq`, `plaquetteSusceptibility4D_pos`,
    `avgPlaquette_strictMonoOn_Ioi`, `specificHeat4D_ge_const_of_weakCoupling`): combining exact
    multi-link Gibbs telescoping with $S_4$ axis-permutation symmetry and a 4D plaquette-disjoint
    sublattice of density $\ge 1/27$ yields, for all $N \ge 2$, $L_\mu \ge 2$, and $\beta > 0$,
    $$\frac{N^2 - 1}{1296\,N^2\,\beta^2}\,\mathrm{avgPlaquette}(N, L, \beta)^2 \;\le\; \chi_{\mathrm{plaq}}^{4D}(N, L, \beta),$$
    strict monotonicity of $\beta \mapsto \mathrm{avgPlaquette}(N, L, \beta)$ on $(0, \infty)$, and
    a volume-uniform weak-coupling specific-heat floor
    $(N^2 - 1)/(5184\,N^2) \le C_v^{4D}(N, L, \beta) := \beta^2 \chi_{\mathrm{plaq}}^{4D}(N, L, \beta)$
    for all $\beta \ge \beta_0(N)$ and all $L_\mu \ge 2$.
  - *Exact `foldedTransfer` / `blockFoldedTransfer` covariance self-adjointness & zero-slice
    Casimir-kernel intertwining* (`wilsonCovariance_foldedTransfer_left`,
    `wilsonCovariance_blockFoldedTransfer_left`, `dsCasimirKernel_congr_isPastFoldedLink_of_zeroSlice`,
    `wilsonCovariance_blockFoldedTransfer_zeroSlice_dsCasimirKernel`):
    $\operatorname{Cov}_\beta(T_j F, G) = \operatorname{Cov}_\beta(F, T_j G)$, and for every
    spatial link $e_0$ on the $t = 0$ slice, `dsCasimirKernel β e₀` depends only on
    `IsPastFoldedLink M m` ($1 \le m < M$), yielding
    $\operatorname{Cov}_\beta(T_j h, K_{\mathrm{DS}}(e_0)) = \operatorname{Cov}_\beta(h, \mathrm{foldedTransfer}_{M, j-1, \beta}(K_{\mathrm{DS}}(e_0)))$
    for every rung $2 \le j \le M$ and every continuous zero-slice observable $h$.
- **[CorrelatorBetaDerivativeAndThermalBridge.lean](CorrelatorBetaDerivativeAndThermalBridge.lean)**
  proves exact $\beta$-derivatives of connected correlators, effective mass, susceptibility, and
  specific heat, establishes strict convexity and a volume-uniform Casimir logarithmic upper bound
  for the 4D free-energy density, and bridges the 4D plaquette susceptibility unconditionally to
  the spatial-hyperplane 2-point susceptibility and exponential-decay mass-gap ceiling:
  - *Exact $\beta$-derivatives of connected correlators, effective mass, and higher cumulants*
    (`hasDerivAt_wilsonCovariance`, `hasDerivAt_wilsonVariance`,
    `hasDerivAt_axisConnectedCorrelator`, `hasDerivAt_sliceConnectedCorrelator`,
    `hasDerivAt_effectiveMass_of_pos`, `hasDerivAt_plaquetteSusceptibility4D`,
    `hasDerivAt_specificHeat4D`): proves
    $\frac{d}{d\beta}\operatorname{Cov}_\beta(F, G) = \operatorname{Cov}_\beta((F - \langle F\rangle_\beta)(G - \langle G\rangle_\beta), P_{\mathrm{tot}})$,
    the exact $\beta$-derivative of the lattice effective mass $m_{\mathrm{eff}}(\beta, \tau) = -\ln(C(\beta, \tau+1)/C(\beta, \tau))$,
    and $\frac{d}{d\beta}\chi_{\mathrm{plaq}}^{4D}(\beta) = \langle(P_{\mathrm{tot}} - \langle P_{\mathrm{tot}}\rangle_\beta)^3\rangle_\beta / |\mathrm{Plaq}(L)|$.
  - *4D free-energy density strict convexity & volume-uniform Casimir logarithmic bound*
    (`freeEnergyDensity4D`, `hasDerivAt_freeEnergyDensity4D`, `convexOn_freeEnergyDensity4D_univ`,
    `strictConvexOn_freeEnergyDensity4D_Ioi`, `freeEnergyDensity4D_eq_integral`,
    `freeEnergyDensity4D_le_neg_casimir_log`, `neg_beta_le_freeEnergyDensity4D_and_nonpos`):
    for $f(N, L, \beta) := |\mathrm{Plaq}(L)|^{-1}\ln Z(N, L, \beta)$, proves
    $\frac{d}{d\beta} f = \mathrm{avgPlaquette} - 1$, global convexity on $\mathbb{R}$, strict
    convexity on $(0, \infty)$, and the volume-uniform bounds for all $N \ge 2$, $L_\mu \ge 2$,
    $\beta \ge 0$:
    $$-\beta \;\le\; f(N, L, \beta) \;\le\; -\frac{N^2 - 1}{12}\ln\!\left(1 + \frac{12\beta}{N^2 - 1}\right) \;\le\; 0.$$
  - *Unconditional 4D-action to spatial-hyperplane susceptibility bridge & exponential-decay
    mass-gap ceiling* (`sum_axisHyperplanePlaquetteSum_eq_two_mul_totalPlaquetteSum`,
    `wilsonVariance_totalPlaquetteSum_le_sum_axisHyperplane`,
    `wilsonVariance_totalPlaquetteSum_le_four_mul_spatial_of_symmetric`,
    `three_halves_plaquetteSusceptibility4D_le_spatial_4dSusceptibility_div_vol3`,
    `spatial_4dSusceptibility_div_vol3_ge_inv_beta_sq`,
    `one_sub_decayRate_le_of_plaquetteSusceptibility4D`): on every symmetric even 4D torus
    $L_\mu = 2M$ ($M \ge 2$), $N \ge 2$, $\beta > 0$, letting
    $O_0 = \mathrm{axisHyperplanePlaquetteSum}\;0\;0$, proves
    $$\frac{N^2 - 1}{864\,N^2\,\beta^2}\,\mathrm{avgPlaquette}(N, L, \beta)^2 \;\le\; \frac{3}{2}\,\chi_{\mathrm{plaq}}^{4D}(N, L, \beta) \;\le\; \frac{1}{(2M)^3}\sum_{r < 2M} C_{O_0}(r),$$
    and under exponential decay $C_{O_0}(r) \le C_{O_0}(0)\,q^r$ ($0 \le q < 1$),
    $$1 - q \;\le\; \frac{2}{3}\,\frac{C_{O_0}(0)/(2M)^3}{\chi_{\mathrm{plaq}}^{4D}(N, L, \beta)} \;\le\; \frac{864\,N^2\,\beta^2}{(N^2 - 1)\,\mathrm{avgPlaquette}(N, L, \beta)^2}\,\frac{C_{O_0}(0)}{(2M)^3}.$$
- **[WeakCouplingFreeEnergyAndStringTensionRate.lean](WeakCouplingFreeEnergyAndStringTensionRate.lean)**
  upgrades the existential weak-coupling thresholds (`∃ β₀ > 0`) for the 4D average plaquette,
  specific heat, spatial susceptibility, and rectangular Wilson-loop log-per-area string tension to
  **explicit, closed-form, 4D-volume-uniform quantitative rates** and extracts a subsequential
  infinite-volume thermodynamic free-energy density:
  - *Exact unitary Frobenius–defect identity & constructive `SU(N)` Haar Frobenius-ball lower bound*
    (`frobNormSq`, `frobNormSq_sub_one_of_mem_unitaryGroup`, `plaquetteDefect_eq_frobNormSq_div`,
    `plaquetteDefect_le_two_div_dim_mul_sum_frobNormSq`, `sunFrobBall_measureReal_ge`): proves
    $1 - \operatorname{Re}\operatorname{Tr}(W)/N = \|W - I_N\|_F^2/(2N)$ on $U(N)$, quadratic
    plaquette-defect subadditivity $1 - \operatorname{Re}\operatorname{Tr}(U_p)/N \le (2/N)\sum_{k=0}^3 \|U_{e_k} - I_N\|_F^2$,
    and the grid-covering + Haar left-invariance lower bound
    $K^{-2N^2} \le (\mathrm{sunHaar}\;N).\mathrm{real}(\{W \in SU(N) : \|W - I_N\|_F^2 \le 8 N^2 / K^2\})$
    for every $K \ge 1$.
  - *Two-sided volume-uniform $-\Theta_N(\ln \beta)$ free-energy asymptotics & infinite-volume
    thermodynamic limit* (`three_mul_card_link4D_eq_two_mul_card_plaquette4D`,
    `freeEnergyDensity4D_ge_grid_bound`, `freeEnergyDensity4D_ge_neg_constructive_log`,
    `freeEnergyDensity4D_twoSided_log_bounds`, `abs_freeEnergyDensity4D_sub_le`,
    `exists_subseq_thermodynamic_freeEnergyDensity4D`): proves for all $N \ge 2$, $L_\mu \ge 2$,
    $\beta \ge 0$:
    $$-1 - \frac{4N^2}{3}\ln 2 - \frac{2N^2}{3}\ln(1 + 64N\beta) \;\le\; f(N, L, \beta) \;\le\; -\frac{N^2 - 1}{12}\ln\!\left(1 + \frac{12\beta}{N^2 - 1}\right) \;\le\; 0,$$
    1-Lipschitz equicontinuity on $[0, \infty)$, and subsequential compact-uniform convergence along
    any torus sequence $L_k$ ($L_{k,\mu} \ge 2$) to a convex, antitone, 1-Lipschitz thermodynamic
    free-energy density $f_\infty : \mathbb{R} \to \mathbb{R}$ obeying the same $-\Theta_N(\ln \beta)$
    bounds.
  - *Convexity slope duality, constructive $O(\ln \beta / \beta)$ plaquette-defect & Wilson-loop
    string-tension decay, and explicit $\beta \ge 1024 N^5$ thresholds*
    (`plaquetteDefect_le_neg_freeEnergyDensity4D_div_beta`,
    `plaquetteDefect_twoSided_weakCoupling_rate`, `avgPlaquette_ge_half_of_ge_explicit`,
    `specificHeat4D_and_spatialSusceptibility_ge_explicit`,
    `rectWilsonLoop_logPerArea_le_weakCoupling_rate`): deduces
    $1 - \mathrm{avgPlaquette}(N, L, \beta) \le -f(N, L, \beta)/\beta$, yielding for all $\beta > 0$:
    $$\frac{N^2 - 1}{(N^2 - 1) + 12\beta} \;\le\; 1 - \mathrm{avgPlaquette}(N, L, \beta) \;\le\; \frac{1 + \frac{4N^2}{3}\ln 2 + \frac{2N^2}{3}\ln(1 + 64N\beta)}{\beta},$$
    and for all $\beta \ge 1024 N^5$: $\mathrm{avgPlaquette}(N, L, \beta) \ge 1/2$,
    $(N^2 - 1)/(5184 N^2) \le C_v^{4D}(N, L, \beta)$,
    $(N^2 - 1)/(3456 N^2 \beta^2) \le (2M)^{-3}\sum_{r < 2M} C_{O_0}(r)$, and the volume- and
    loop-size-uniform Wilson-loop log-per-area string-tension rate
    $$0 \;<\; \frac{-\ln(1 - e^{-12\beta})}{\min(2r, 2t)} \;\le\; \frac{-\ln(\operatorname{Re}\langle W_{(2r)\times(2t)}(x_0)\rangle_\beta)}{(2r)(2t)} \;\le\; \frac{2 + \frac{8N^2}{3}\ln 2 + \frac{4N^2}{3}\ln(1 + 64N\beta)}{\beta}.$$
- **[SUNLieBallAndExactFreeEnergy.lean](SUNLieBallAndExactFreeEnergy.lean)** eliminates the ambient
  $2 N^2$ vs. $\dim \mathfrak{su}(N) = N^2 - 1$ exponent gap in the 4D weak-coupling free-energy
  density and removes the $\ln \beta$ factor from the weak-coupling plaquette-defect and
  Wilson-loop string-tension upper bounds (machine-checking the 4D periodic $SU(N)$ counterpart of
  the spanning-tree gauge-fixing + Haar Lie-ball peeling framework of
  [Chatterjee, *Commun. Math. Phys.* 385 (2021), 1007–1039 (`arXiv:2006.16229`)](https://arxiv.org/abs/2006.16229)):
  - *Exact $(N^2 - 1)$-dimensional `SU(N)` Haar Frobenius-ball sandwich & Gaussian Haar peeling*
    (`sunLieExp`, `sunFrobBall_measureReal_twoSided_lieDim`, `integral_exp_neg_frobNormSq_le_lieDim`):
    constructs an explicit $(N^2 - 1)$-dimensional real Lie-algebra coordinate map into $SU(N)$
    with two-sided Frobenius distortion bounds and combines Jacobian pushforward with compact
    volumetric packing to prove $c_-(N)\,r^{(N^2 - 1)/2} \le (\mathrm{sunHaar}\;N).\mathrm{real}(\mathrm{sunFrobBall}\;N\;r) \le c_+(N)\,r^{(N^2 - 1)/2}$
    and $\int_{SU(N)} e^{-\alpha \|W - I_N\|_F^2}\,d\mu_{\mathrm{Haar}}(W) \le C_{\mathrm{peel}}(N)\,\alpha^{-(N^2 - 1)/2}$.
  - *4D comb axial spanning-tree gauge fixing, Stage-1 triangular Haar peeling, exact
    $-((N^2 - 1)/4)\ln \beta$ free-energy slope, and log-free $\Theta_N(\beta^{-1})$ plaquette defect*
    (`combTreeGauge`, `integral_gaugeInvariant_eq_combTreeProject`,
    `inhomogeneousPartition_le_stage1_peeling`, `freeEnergyDensity4D_ge_exact_lie_slope`,
    `freeEnergyDensity4D_le_exact_lie_slope`, `thermodynamic_freeEnergyDensity4D_exact_lie_slope`,
    `plaquetteDefect_twoSided_inv_beta`, `rectWilsonLoop_logPerArea_le_inv_beta`): fixes all
    $|V(\Lambda_L)| - 1$ links of a 4D comb spanning tree to $I_N$ (leaving $3|V(\Lambda_L)| + 1$
    non-tree links, matching $3|V| = |E| - |V| = \frac{1}{2}|\mathrm{Plaq}|$), peels the Stage-1
    axis-3 non-tree links slice-by-slice to cancel the exact leading Gaussian power
    $-\frac{N^2 - 1}{4}\ln \beta$ up to $O_N(1)$ uniformly in 4D volume, and via convexity slope
    duality upgrades the plaquette defect $1 - u_p(N, L, \beta)$ and even Wilson-loop log-per-area
    rate from $O_N(\ln \beta / \beta)$ to log-free $\Theta_N(\beta^{-1})$ / $O_N(\beta^{-1})$.
- **[ChessboardPeierlsAndGaussianBochnerCorrelator.lean](ChessboardPeierlsAndGaussianBochnerCorrelator.lean)**
  eliminates the weak-coupling ($\beta \to \infty$) exponential decay factor $e^{-O(\beta)}$ in
  positive-time ($\tau = 1$) 4D `SU(N)` ($N \ge 2$) gauge-invariant correlator lower bounds,
  establishing **unconditional, 4D-volume-uniform polynomial-in-$\beta^{-1}$ positive-time
  correlator survival**, **$\beta$-uniform Balaban large-field Peierls exponential concentration**,
  an **$O_N(\ln \beta)$ lattice effective-mass ceiling**, and a **logarithmic continuum UV
  contact-horizon schedule**:
  - *1D Gaussian Bochner–Fourier representation, unitary sphere cancellation & coordinate-inductive
    Bochner transfer* (`cexp_gaussCoordFactor_eq_integral`, `sum_subCrossEntryFn_sq`,
    `prod_gaussCoordFactor_eq_exp_neg_card_mul_prod`, `bochnerPairC_prod_gaussCoordFactor_sq_le`,
    `plaquetteAvg_correlator_zero_sq_le_poly_mul_restPair_one`): rewrites the mid-plane crossing
    Boltzmann weight $\exp(-\beta \sum_{p \in S}(1 - \operatorname{Re}\operatorname{Tr}(U_p)/N))$
    via the exact unitary identity $\sum_{\gamma} X_\gamma(u)^2 = N|S|$ on $SU(N)^{E_+}$ as a
    product of $2 N^2 |S|$ sphere-regularized 1D Gaussian kernels with **zero** $e^{-\beta|S|}$
    loss, and inducts one real matrix entry at a time over positive 1D Gaussian Fourier measures to
    prove $(C_O(0))^2 \le e^{2|S|}(2 + 8192 N^{10})\beta^{N^2|S|}\,\mathrm{restPair}_S(\beta; 1, 1)\,C_O(1)$
    for every zero-slice spatial plaquette average $O$ and all $\beta \ge 2$.
  - *4D periodic block-link chessboard reflection positivity & Balaban large-field Peierls
    exponential concentration* (`plaqWeightExp_chessboard_4D`,
    `wilsonExpectation_plaqWeightExp_le_of_avoid_axis3`, `balaban_largeField_peierls_exp_le_const`,
    `balaban_largeField_markov_tail_le`, `restPair_spatialPlaquette_le_const_of_log_le`,
    `restPair_one_one_le_poly_of_spatialBox`): replicates any localized plaquette-defect exponential
    across all four torus axes into $Q = \Theta(|V(\Lambda_L)|)$ disjoint copies via link-reflection
    Cauchy–Schwarz and cancels the leading $-\frac{3(N^2-1)}{2}|V|\ln\beta$ partition-function term
    against `inhomogeneousPartition_le_stage1_peeling`, proving the $\beta$- and $L$-independent
    Peierls bound $\langle \exp(\gamma(1 - \operatorname{Re}\operatorname{Tr}(U_p)/N))\rangle_\beta \le C_{\mathrm{Peierls}}(N)$
    ($0 \le \gamma \le \beta$, $\beta \ge 1$, $\ln\beta \le L_\mu$), full-rate large-field Markov
    concentration $\mathbb{P}_\beta(1 - \operatorname{Re}\operatorname{Tr}(U_p)/N \ge \delta) \le C_{\mathrm{Peierls}}(N) e^{-\beta\delta}$,
    an $O_N(1)$ bound on $\mathrm{restPair}_{S_{P_{12}}}(\beta; 1, 1)$ when $\ln\beta \le L_3$, and
    an unconditional polynomial bound $\mathrm{restPair}_S(\beta; 1, 1) \le C_{\mathrm{box}}(N)\beta^{D_{\mathrm{box}}(N)}$
    requiring **no** $\ln\beta \le L$ hypothesis.
  - *Polynomial positive-time correlator survival, $O_N(\ln\beta)$ effective-mass ceiling &
    logarithmic continuum UV contact-horizon schedule*
    (`zeroSliceSpatialPlaquette_correlator_zero_sq_le_sharp_poly_one_of_log_le`,
    `zeroSliceSpatialPlaquette_correlator_zero_sq_le_poly_one`,
    `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_poly_one`,
    `zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_poly_one`,
    `weakCoupling_positiveTime_correlator_poly_lower_and_log_mass_ceiling`,
    `tendsto_octahedralPlaquette_uvContactHorizon_zero_of_log_schedule`): combines polynomial
    $(C_O(0))^2 / C_O(1)$ bounds with sharp $\Omega(\beta^{-2})$ equal-time variance coercivity to
    prove unconditional 4D-volume-uniform positive-time correlator survival
    $c(N)\,\beta^{-Q(N)} \le C_O(1)$ (sharp $\beta^{-(4N^2 + 4)}$ for $P_{12}$ when $\ln\beta \le L_3$),
    upgrades the weak-coupling lattice effective-mass ceiling $\ln(C_O(0)/C_O(1))$ from $O_N(\beta)$
    to $O_N(\ln\beta)$, and relaxes the continuum UV contact-term horizon schedule in
    `tendsto_octahedralPlaquette_uvContactHorizon_zero` from $(m_k^2 \beta_k)/M_k(0) \to 0$ to
    $(m_k^2 \ln\beta_k)/M_k(0) \to 0$.
- **[ExactPeriodicChessboardAndPolymerPeierls.lean](ExactPeriodicChessboardAndPolymerPeierls.lean)**
  removes the dyadic block-link replication loss (`441 / 16` and `1029 / 16`), the single-plaquette
  restriction, the isotropic-torus restriction on weak-coupling Wilson-loop string-tension decay,
  the temporal logarithmic-extent hypothesis $\ln\beta \le L_0$, and non-constructive compactness
  existentials (`∃ β₀`) across 4D non-Abelian $SU(N)$ ($N \ge 2$) Wilson lattice gauge theory:
  - *Exact 1D & 4D periodic reflection-positivity chessboard theorem* (`periodic_chessboard_1d`,
    `planePlaqExpect_chessboard_4D`; cf. [Fröhlich, Israel, Lieb, and Simon 1978](https://doi.org/10.1007/BF01940763),
    [Biskup 2009, `arXiv:0902.2428`](https://arxiv.org/abs/0902.2428)): proves the exact 1D periodic
    chessboard inequality $(E(a_0))^n \le \prod_{u \in \mathbb{Z}/n\mathbb{Z}} E(\mathrm{const}(a_0(u)))$
    for arbitrary even $n = 2M$ ($M \ge 1$, odd or even $M$ with **zero dyadic $2^r$ restriction**)
    via finite-maximizer constant-run doubling, and combines OS site reflection (in-plane axes)
    with mid-plane link reflection (orthogonal axes, aligned by $(1 - t) - 1 = -(t - 1) - 1$) and
    $S_4$ hypercubic transport to prove exact 4D chessboard factorization across all 6 coordinate
    planes and **arbitrary signed/inhomogeneous** site weights on every even 4D periodic torus
    $L_\mu = 2 M_\mu$ ($M_\mu \ge 2$, $\beta \ge 0$).
  - *Multi-plaquette Kotecký–Preiss / Balaban polymer Peierls concentration, all-order joint
    curvature moments & 4D large-field percolation suppression*
    (`singlePlane_polymer_peierls_exp_le`, `polymer_largeField_peierls_exp_le`,
    `polymer_largeField_simultaneous_prob_le`, `joint_plaquette_frobNormSq_moment_le`,
    `card_connectedPlaqPolymers_le`, `connected_largeField_polymer_cluster_prob_le`; cf.
    [Chatterjee 2021, `arXiv:2006.16229`](https://arxiv.org/abs/2006.16229),
    [Piazza and Shen 2026, `arXiv:2610.35286`](https://arxiv.org/abs/2610.35286),
    [Shen 2026, `arXiv:2611.39042`](https://arxiv.org/abs/2611.39042)): because every 2D coordinate
    plane in 4D spacetime avoids at least one spatial axis $i \in \{1, 2, 3\}$, Stage-1 Haar
    peeling requires **only** spatial logarithmic volume $\ln\beta \le L_1, L_2, L_3$ (with
    arbitrary even temporal extent $L_0 \ge 4$), proving exact-exponent single-plane ($0 \le \gamma \le \beta$,
    sharpening `balabanPeierlsConst` by $441/16 = 27.5625\times$) and 6-plane Hölder multi-plaquette
    polymer Peierls exponential concentration ($0 \le \gamma \le \beta/6$), simultaneous large-field
    polymer decay $\mathbb{P}_\beta(\forall p \in \Gamma,\, 1 - \operatorname{Re}\operatorname{Tr}(U_p)/N \ge \delta) \le \exp(((c_{\mathrm{Stage1}}(N) - \beta\delta)/6)|\Gamma|)$,
    all-order joint multi-plaquette Frobenius curvature moment scaling
    $\langle \prod_{p \in \Gamma} \|U_p - I_N\|_F^{2k}\rangle_\beta \le (k!\,e^{c_{\mathrm{Stage1}}(N)/6})^{|\Gamma|}(12N/\beta)^{k|\Gamma|}$,
    the $L$-independent connected polymer growth bound $|\mathcal{P}_{\mathrm{conn}}(p_0, m)| \le 625^{m - 1}$
    (via an explicit `[some c, none]` stack-splicing tree-walk decoder), and 4D-volume-independent
    exponential suppression of macroscopic connected large-field disorder / vortex clusters of size
    $\ge m_0$ touching any plaquette $p_0$ whenever $\beta\delta > c_{\mathrm{Stage1}}(N) + 6\ln 625$.
  - *Pointwise anisotropic $O_N(\beta^{-1})$ plaquette defect, anisotropic even Wilson-loop string
    tension & constructive (`∃ β₀`-free) all-time positive-time correlator survival*
    (`individual_plaquetteDefect_le_inv_beta`, `anisotropic_rectWilsonLoop_logPerArea_le_inv_beta`,
    `constructive_weakCoupling_correlator_poly_survival_all_times`): proves
    $1 - \langle\operatorname{Re}\operatorname{Tr}(U_p)/N\rangle_\beta \le c_{\mathrm{Stage1}}(N)/\beta$
    pointwise for every individual plaquette $p$ on every anisotropic even 4D torus ($\ln\beta \le L_1, L_2, L_3$),
    extends the $O_N(\beta^{-1})$ rectangular Wilson-loop log-per-area upper bound from `isoTorus`
    to arbitrary anisotropic even 4D tori under $\ln\beta \le L_3$ alone, and eliminates
    non-constructive compactness thresholds `∃ β₀` via the explicit closed-form $O(N^2\ln N)$
    threshold `constructiveWeakCouplingThreshold N = max 2 (2 * stage1CancelRate N)`, certifying
    polynomial-in-$\beta^{-1}$ positive-time correlator survival across **all** Euclidean time lags
    $0 \le \tau \le M_0$ for `zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`, and
    `zeroSliceOctahedralScalarPlaquette` (with $2\times$ sharper variance prefactor
    $(N^2 - 1)/(165888 N^2 \beta^2)$).

- **[CombGaugeSmallFieldAndTorellonBridge.lean](CombGaugeSmallFieldAndTorellonBridge.lean)**
  establishes non-Abelian comb-gauge small-field 4D box concentration, constructive two-sided
  $\Theta_N(\beta^{-2})$ glueball variance and $\Theta_N(1)$ 4D specific-heat scaling, the
  non-Abelian periodic cylinder Torellon–Collar confinement bridge, `'t Hooft` vortex-twist
  exponential suppression, and the logarithmic-schedule $A_1^{++}$-certified continuous-time
  continuum mass-gap bridge:
  - *Exact non-Abelian comb-gauge reconstruction & sub-Gaussian small-field 4D box concentration*
    (`axisLineHolonomy`, `combGaugeMap`, `combGaugeFix`, `combSheetPlaquettes`,
    `isInteriorBoxLink`, `combGaugeFix_properties`, `frobNormSq_combGaugeFix_sub_one_le_combSheet`,
    `combGaugeFix_weakCoupling_smallField_box_concentration`; cf. [Chatterjee 2021, `arXiv:2006.16229`](https://arxiv.org/abs/2006.16229)):
    constructs the explicit comb spanning-tree parallel-transport gauge transformation fixing all
    $|\Lambda_L| - 1$ tree links to $I_N$ while collapsing every local gauge transformation $\gamma$ to
    rigid origin conjugation $\gamma(0)(\cdot)\gamma(0)^{-1}$ (making $\|U^{\mathrm{comb}}_e - I_N\|_F^2$
    strictly local-gauge-invariant), bounds every non-wrapping link deviation deterministically by at
    most $(x_1 + x_2 + x_3)$ spatial-descent plaquettes (independent of $x_0$ and $L_0, L_1, L_2, L_3$),
    and proves 4D-volume-independent $O_N(D_{\mathrm{sp}}^2/\beta)$ link fluctuation decay together with
    simultaneous sub-Gaussian small-field concentration across all interior links of any 4D box
    $\Lambda_R = \prod_\mu [0, R_\mu]$.
  - *Constructive two-sided $\Theta_N(\beta^{-2})$ glueball variance & $\Theta_N(1)$ 4D specific-heat
    bounds* (`weakCoupling_glueball_variance_twoSided_inv_beta_sq`,
    `weakCoupling_plaquetteSusceptibility_integral_and_specificHeat_twoSided`): proves the
    volume-independent weak-coupling variance ceiling
    $\operatorname{Var}_\beta(O) \le \mathbb{E}_\beta[(1 - O)^2] \le 2 e^{c_{\mathrm{Stage1}}(N)}/\beta^2$
    across arbitrary normalized plaquette averages (pinning down constructive two-sided
    $\Theta_N(\beta^{-2})$ equal-time variance sandwiches for `zeroSliceSpatialPlaquette`,
    `zeroSliceCubicScalarPlaquette`, and `zeroSliceOctahedralScalarPlaquette`), plus susceptibility
    tail integrability $\int_\beta^u \chi_{\mathrm{plaq}}^{4D}(v)\,dv \le c_{\mathrm{Stage1}}(N)/\beta$ and
    two-sided $\Theta_N(1)$ dyadic window-averaged and pointwise 4D specific-heat bounds
    $(N^2 - 1)/(5184 N^2) \le C_v^{4D} \le 4 c_{\mathrm{Stage1}}(N)$.
  - *Non-Abelian periodic cylinder holonomy calculus, Torellon–Collar confinement bridge &
    exponential `'t Hooft` vortex suppression* (`axisPolyakovLoopC`, `torus2DSheetPlaquettes`,
    `wilsonExpectationC_axisPolyakovLoopC_eq_zero`,
    `spatialPolyakovLoop_timeShift_and_collarVariance_bridge`,
    `torus2D_holonomy_commutator_and_vortex_suppression`): proves unbroken $\mathbb{Z}_N$ center
    symmetry $\langle P_\mu(x)\rangle_\beta = 0$ along all four axes $\mu \in \mathrm{Fin}\,4$, cancels
    temporal parallel-transport lines across periodic spatial wrap by trace cyclicity to bound
    $\mathbb{E}_\beta[\|P_i(\theta_\tau U) - P_i(U)\|^2] \le 2 c_{\mathrm{Stage1}}(N)(\tau L_{i+1})^2/\beta$,
    deduces the **Torellon–Collar Confinement Bridge**
    $\mathbb{E}_\beta[\|P_i(U)\|^2] \le c_{\mathrm{Stage1}}(N)(\ell L_{i+1})^2/((1 - q)\beta)$ whenever
    `HasSpatialCollarConditionalVarianceFloor N L (M 0) 0 ℓ β q` ($0 \le q < 1$) holds, and bounds
    2-torus fundamental-group holonomy commutators $\|\gamma_\mu \gamma_\nu \gamma_\mu^{-1}\gamma_\nu^{-1} - I_N\|_F^2$
    with single-plane Peierls exponential vortex-sector suppression
    $\le \exp(c_{\mathrm{Stage1}}(N) L_\mu L_\nu - \beta\delta / (2 N L_\mu L_\nu))$.
  - *Logarithmic-schedule ($(m_k^2 \ln\beta_k)/M_k \to 0$) $A_1^{++}$-certified continuous-time
    continuum mass-gap bridge*
    (`exists_subseq_spIso_A1ppCertified_continuousTime_massGap_of_singleStep_and_logSchedule`):
    replaces the linear-in-$\beta_k$ temporal schedule $(m_k^2 \beta_k)/M_k \to 0$ on even
    `spIsoTorus (2 * Mseq k) (2 * Ms_seq k)` ($2 \le \mathrm{Ms\_seq}\,k$) by the logarithmic
    schedule $(m_k^2 \ln\beta_k)/M_k \to 0$ while preserving full 96-element
    $O_h \times \mathbb{Z}_2^{(C)}$ ($A_1^{++}$) symmetry certificates and
    $0 < (-\ln q_0)/d_{\mathrm{blk}} \le m_{\mathrm{gap}} \le K$.
- **[ToronModuliObstructionAndMaxwellRGLinearization.lean](ToronModuliObstructionAndMaxwellRGLinearization.lean)**
  establishes the exact periodic-torus flat-connection (`toron`) moduli characterization and
  weak-coupling Bakry–Émery log-concavity obstruction, 4D renormalization-group (`b × b`) coarse
  block-plaquette and 7-path Balaban / APE block-averaged link small-field stability, and
  non-perturbative weak-coupling convergence of the `β`-scaled 4D `SU(N)` Wilson action density to
  the quadratic Maxwell gauge action in comb gauge:
  - *Exact periodic-torus flat-connection (`toron`) moduli & weak-coupling Bakry–Émery obstruction*
    (`toronFlatConfig`, `cartanDiagSUN`, `toronFlatConfig_combGauge_and_flatness_iff`,
    `combGauge_toronModuli_and_bakryEmery_obstruction`; cf. [Shen, Zhu, and Zhu 2023, `arXiv:2204.12737`](https://arxiv.org/abs/2204.12737)):
    proves that `toronFlatConfig W` ($W : \mathrm{Fin}\,4 \to SU(N)$) is an exact fixed point of
    `combGaugeFix` carrying winding-1 holonomy `axisPolyakovLoopC μ x = Tr(W μ)/N` and satisfying
    $S_W(\beta, \mathrm{toronFlatConfig}\,W) = 0 \iff \forall \mu < \nu,\; W_\mu W_\nu = W_\nu W_\mu$
    ($\beta > 0$); constructs a continuous 4-parameter zero-action Cartan toron valley inside
    `combGaugeFix U = U` (macroscopic wrapping-link deviation $\|U_e - I_N\|_F^2 = 8$ at $\theta = \pi$
    with zero action cost); and proves that even after freezing all comb-tree and wrapping toron
    links to $I_N$, varying an interior non-tree link along `cartanDiagSUN` gives exact second
    derivative $-12\beta/N < 0$ at $\theta = \pi$, so $\operatorname{Hess}(S_W(\beta)) + \operatorname{Ric}_{SU(N)}$
    attains $-(12\beta/N) + N < 0$ for all $\beta > N^2/12$ (ruling out global single-scale
    Bakry–Émery / Brascamp–Lieb log-concavity above $\beta = N^2/12$).
  - *4D RG ($b \times b$) coarse block-plaquette scaling & Balaban block-averaged link invertibility*
    (`coarseBlockPlaquetteHolonomy`, `blockSquarePlaquettes`, `rgBlockAveragedMatrix`,
    `stapled7LinkPaths`, `coarseBlockPlaquette_stokes_and_peierls_concentration`,
    `rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration`; cf. [Balaban 1984](https://doi.org/10.1007/BF01215753), [1985](https://doi.org/10.1007/BF01240355)):
    proves local $SU(N)$ gauge covariance and deterministic non-Abelian surface Stokes bounds
    $\|U_{\square, b} - I_N\|_F^2 \le b^2 \sum_{p \in \square_{b\times b}} \|U_p - I_N\|_F^2$,
    deducing $O_N(b^4/\beta)$ variance, $O_N(b^8/\beta^2)$ fourth-moment scaling, and single-plane
    Peierls sub-Gaussian tail decay $\le \exp(c_{\mathrm{Stage1}}(N) b^2 - \beta\delta / (2 N b^2))$
    (isolating the 4D RG small-field scale $b^4 \ll \beta$), together with deterministic invertibility
    (`IsUnit Ū`, `Ū.det ≠ 0`) and near-unitarity $\|Ū^\dagger Ū - I_N\|_F^2 \le 9\varepsilon$ of
    block-averaged parallel-transport families within Frobenius radius $\sqrt{\varepsilon} < 1$ and
    exponential suppression $\le 6 \exp(c_{\mathrm{Stage1}}(N) - \beta\varepsilon/(2N))$ of
    non-invertibility across 7-path 4D stapled block links.
  - *Non-perturbative $\mathfrak{su}(N)$ skew-Hermitian linearization & $O_N(D_p^2/\sqrt{\beta})$
    convergence to the quadratic Maxwell gauge action* (`sunSkewProj`, `combLinearFieldStrength`,
    `unitary_skewHermitian_pythagoras_and_plaquette_linearization`,
    `combGauge_nonAbelian_to_maxwell_action_linearization`; cf. [Chatterjee 2021, `arXiv:2006.16229`](https://arxiv.org/abs/2006.16229)):
    proves exact Frobenius Pythagoras $\|W - I_N\|_F^2 = \|A(W)\|_F^2 + \|(W - I_N) - A(W)\|_F^2$
    with quartic symmetric remainder $\le \frac{1}{4}\|W - I_N\|_F^4$ on $SU(N)$ and deterministic
    4-link curvature linearization $\|(U_p - I_N) - F_{\mathrm{lin}}(V, p)\|_F^2 \le 16 \sum_{k=0}^3 \|V_{e_k} - I_N\|_F^4$,
    establishing 4D-volume-uniform $O_N(D_p^4/\beta^2)$ $L^2(\mu_\beta)$ curvature linearization and
    $O_N(D_p^2/\sqrt{\beta}) + O_N(D_p^4/\beta) \to 0$ $L^1(\mu_\beta)$ convergence of
    $\beta(1 - \operatorname{Re}\operatorname{Tr}(U_p)/N)$ to $(\beta/(2N))\|F_{\mathrm{lin}}(U^{\mathrm{comb}}, p)\|_F^2$
    at every non-wrapping plaquette $p$ of spatial depth $D_p = x_1 + x_2 + x_3 + 1$.
- **[ToronModuliClassificationAndSmallFieldCoercivity.lean](ToronModuliClassificationAndSmallFieldCoercivity.lean)**
  completes the 4D periodic-torus flat-connection moduli classification and Lüscher quartic toron
  action, proves Euclidean-time-uniform (`R_0`-free) 4D box Maxwell Poincaré and constructive
  Balaban small-field non-Abelian Wilson action coercivity, and constructs the exact Newton–Schulz
  unitary polar RG block-link and coarse plaquette projection:
  - *Exact Lüscher quartic toron commutator action, complete 4D flat-connection moduli
    classification, and dynamical weak-coupling localization onto $(SU(N)^4)_{\mathrm{comm}}$*
    (`toronRootLink`, `combToronModes`, `combToronProjection`, `toronModuliSheetPlaquettes`,
    `luscher_toron_commutator_action_and_moduli_classification`,
    `weakCoupling_toron_commutator_and_moduli_localization`; cf. [Lüscher 1983, *Nucl. Phys. B* 219, 233–261](https://doi.org/10.1016/0550-3213(83)90436-4)):
    proves $S_W(\beta, \mathrm{toronFlatConfig}\,W) = (\beta/(2N))\sum_{\mu < \nu} (\prod_\alpha L_\alpha / (L_\mu L_\nu)) \|[W_\mu, W_\nu]\|_F^2$,
    global non-Abelian Poincaré–Stokes reconstruction $\|U^{\mathrm{comb}}_e - \Pi_{\mathrm{toron}}(U)_e\|_F^2 \le |S_{\mathrm{toron}}(e)|\sum_{p \in S_{\mathrm{toron}}(e)} \|U_p - I_N\|_F^2$
    across **all** bulk and wrapping links $e$, complete flat-connection classification
    $S_W(\beta, U) = 0 \iff U^{\mathrm{comb}} = \Pi_{\mathrm{toron}}(U) \land \forall \mu < \nu,\; [W_\mu(U), W_\nu(U)] = 0$,
    and $O_N(1/\beta)$ second-moment plus sub-Gaussian Peierls exponential concentration onto
    $(SU(N)^4)_{\mathrm{comm}}$.
  - *Discrete Maxwell cohomology $H^1(\mathbb{T}^4)$ & Euclidean-time-uniform ($R_0$-free) 4D box
    Maxwell Poincaré and Balaban small-field non-Abelian Wilson action coercivity*
    (`discreteExteriorDeriv`, `linearToron1Form`, `isInteriorBoxPlaquette`,
    `discreteMaxwell_hodgeToron_cohomology_and_poincare`,
    `combGauge_box_timeUniform_maxwell_and_balaban_coercivity`; cf. [Balaban 1984](https://doi.org/10.1007/BF01215753), [1985](https://doi.org/10.1007/BF01240355)):
    proves $\ker(d) = \{\mathrm{linearToron1Form}\,\tau\}$ on comb-tree-vanishing 1-forms on
    $\mathbb{T}^4$, strict $R_0$-independent Maxwell Poincaré coercivity with constant
    $C_{\mathrm{sp}}(R) = (R_1 + R_2 + R_3)(R_1 + 1)(R_2 + 1)(R_3 + 1)$ on proper 4D boxes
    $\Lambda_R$, and constructive non-Abelian Balaban small-field coercivity
    $\sum_{e \in \Lambda_R} \|U^{\mathrm{comb}}_e - I_N\|_F^2 \le 8 N C_{\mathrm{sp}}(R)\sum_{p \in \Lambda_R} (1 - \operatorname{Re}\operatorname{Tr}(U_p)/N)$
    whenever $768 C_{\mathrm{sp}}(R)\varepsilon \le 1$, with $R_0$-free small-field threshold whose
    violation probability under $\mu_\beta$ decays exponentially in $\beta$.
  - *Exact Newton–Schulz unitary polar RG block-link projection & gauge-invariant unitary
    RG-blocked plaquette stability* (`rgPolarUnitaryProj`, `rgPolarBlockedPlaquette`,
    `rgPolarUnitaryProj_exact_unitarity_and_staple_stability`,
    `rgPolarBlockedPlaquette_gaugeInvariance_and_weakCoupling_stability`):
    proves exact unitarity $U_{\mathrm{polar}}(M) \in U(N)$, dimension-free error bound
    $\|U_{\mathrm{polar}}(M) - M\|_F \le q/(\sqrt{2}(1 - q))$ ($q = \|I_N - M^\dagger M\|_F < 1$),
    unconditional two-sided $U(N)$ gauge covariance, unconditional local $SU(N)$ gauge invariance of
    $\operatorname{Tr}(\mathrm{rgPolarBlockedPlaquette}\,U\,p)$, exponential suppression of
    non-unitarity / large-field events, and 4D-volume-uniform $O_N(1/\beta)$ expected RG-blocked
    Wilson plaquette defect.
- **[SpecialUnitaryRGFlowAndGlobalToronCoercivity.lean](SpecialUnitaryRGFlowAndGlobalToronCoercivity.lean)**
  promotes unitary polar RG link blocking to an exact special-unitary ($SU(N)$, $\det = 1$)
  iterated multi-step RG flow on `GaugeConfig N L`, proves perimeter-only rectangular Wilson-loop
  RG renormalization stability, and establishes global periodic-torus non-Abelian Wilson action
  coercivity modulo $(SU(N)^4)_{\mathrm{comm}}$:
  - *Complex Hadamard determinant inequality, sharp unitary determinant Lipschitz bound, and
    dimension-free $SU(N)$ polar-determinant RG projection* (`rgSUNProj`,
    `unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability`):
    proves $\|A.\det\|^2 \le \prod_i \sum_j \|A_{ij}\|^2$ for all $A \in M_N(\mathbb{C})$ and the
    sharp Lipschitz bound $\|U.\det - 1\| \le \sqrt{N}\|U - I_N\|_F$ for all $U \in U(N)$, then
    neutralizes the $U(1)$ determinant phase of `rgPolarUnitaryProj M` via
    $\exp(-i\operatorname{arg}(\det U_{\mathrm{polar}}(M))/N)$ to construct `rgSUNProj` with exact
    $SU(N)$ idempotence, Borel measurability, unconditional two-sided $SU(N) \times SU(N)$ gauge
    equivariance, and **dimension-free** ($N$-independent) Frobenius closeness
    $\|(\mathrm{rgSUNProj}\,M\,W).1 - W.1\|_F \le (1 + \pi/2)\|\mathrm{rgPolarUnitaryProj}\,M - W.1\|_F$
    ($\|(\mathrm{rgSUNProj}\,M\,W).1 - W.1\|_F^2 \le 9\|\mathrm{rgPolarUnitaryProj}\,M - W.1\|_F^2$).
  - *Endomorphic $k$-step 4D $SU(N)$ lattice RG flow, unbroken multi-scale $\mathbb{Z}_N$ center
    symmetry, flat-moduli fixed points, and perimeter-only Wilson-loop RG renormalization*
    (`rgCoarseGaugeConfig`, `rgIteratedGaugeConfig`,
    `rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability`,
    `rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization`):
    constructs `rgCoarseGaugeConfig : GaugeConfig N L → GaugeConfig N L` and
    $\mathrm{rgIteratedGaugeConfig}\,k = (\mathrm{rgCoarseGaugeConfig})^{[k]}$, proving
    unconditional $k$-step local $SU(N)$ gauge equivariance, exact $k$-step $\mathbb{Z}_N$
    center-twist equivariance and $\langle P_\mu(x)(\mathrm{rgIteratedGaugeConfig}\,k\,U)\rangle_\beta = 0$
    across all $k \in \mathbb{N}$, exact fixed-point preservation on the entire flat-connection
    moduli space $S_W(\beta, U) = 0$, global $L^2(\mathbb{T}^4)$ RG link-drift control
    $\sum_e \|U^{(1)}_e - U_e\|_F^2 \le (2016 N^2 / \beta) S_W(\beta, U)$, $k$-fold Wilson action
    stability $S_W(\beta, U^{(k)}) \le (5 + 30240 N)^k S_W(\beta, U)$, and perimeter-only
    rectangular $R \times T$ Wilson-loop RG renormalization
    $\|\langle W_{R\times T}(U^{(1)})\rangle_\beta - \langle W_{R\times T}(U)\rangle_\beta\| \le 110(R + T)\sqrt{N\,c_{\mathrm{Stage1}}(N)/\beta}$
    uniformly in all 4D torus extents $L_0, L_1, L_2, L_3$.
  - *Global 4D periodic-torus non-Abelian Wilson action coercivity modulo $(SU(N)^4)_{\mathrm{comm}}$
    and weak-coupling global moduli localization* (`toronQuotientDefect`,
    `allSliceToronCommutatorEnergy`,
    `global_toronQuotient_and_allSlice_luscher_action_coercivity`,
    `weakCoupling_global_toronQuotient_and_rgIterated_action_localization`):
    proves the variationally sharp all-slice Lüscher commutator lower bound
    $(\beta/(2N))\cdot\mathrm{allSliceToronCommutatorEnergy}(U) \le S_W(\beta, U)$, global
    toron-quotient $L^2(\mathbb{T}^4)$ coercivity across all $4\prod_\alpha L_\alpha$ bulk and
    wrapping links, exact zero-locus characterization
    $\mathrm{toronQuotientDefect}(U) + \mathrm{allSliceToronCommutatorEnergy}(U) = 0 \iff S_W(\beta, U) = 0$,
    and $O_N(1/\beta)$ weak-coupling global expectations under $\mu_\beta$.
- **[DecimatedLatticeRGAndTwistedToronCoercivity.lean](DecimatedLatticeRGAndTwistedToronCoercivity.lean)**
  constructs genuine scale-changing dyadic ($2^k \cdot M \to M$) $SU(N)$ lattice RG decimation
  operators, proves Lüscher's twisted covariant exterior-derivative cohomology, root-mode mass
  lifting, and non-Abelian plaquette linearization around commuting toron backgrounds, and closes
  the Euclidean time circle $\mathbb{Z} / L_0\mathbb{Z}$ with $L_0$-uniform full periodic-cylinder
  Balaban small-field quadratic coercivity:
  - *Genuine $2\times$ and $2^k\times$ dyadic scale-decimated $SU(N)$ lattice RG blocking, unbroken
    all-$N$ $\mathbb{Z}_N$ center symmetry, fundamental-group toron holonomy invariance $W \mapsto W$,
    and rescaled $(R, T)$ vs. $(2R, 2T)$ Wilson-loop RG matching*
    (`rgDecimatedGaugeConfig`, `rgDyadicGaugeConfig`,
    `rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling`,
    `rgDecimatedGaugeConfig_weakCoupling_plaquette_and_rescaled_wilsonLoop_matching`,
    `rgDyadicGaugeConfig_multiscale_tower_symmetry_and_action_scaling`):
    maps `GaugeConfig N (fun α => 2 * M α)` to `GaugeConfig N M` via 2-link path multiplication
    of `rgCoarseGaugeConfig U` along even-sublattice embeddings `embedEvenSite y`, iterating to a
    semigroup tower `rgDyadicGaugeConfig (k + 1) U = rgDecimatedGaugeConfig (rgDyadicGaugeConfig k U)`
    from `dyadicLattice k M` ($2^k M_\alpha$) to $M$ with Borel measurability, unconditional
    coarse-sublattice $SU(N)$ gauge equivariance, single-hyperplane $\mathbb{Z}_N$ center-twist
    pushforward preserving $\langle P_\mu(y)(\mathrm{rgDyadicGaugeConfig}\,k\,U)\rangle_{\beta, 2^k M} = 0$
    for **all** $N \ge 2$ (including $SU(2)$, avoiding naive multi-slice $\omega^{2^k}$ collapse)
    and all $k \in \mathbb{N}$, exact invariance $\mathrm{rgDyadicGaugeConfig}\,k\,(\mathrm{toronFlatConfig}\,W) = \mathrm{toronFlatConfig}\,W$
    for commuting $[W_\mu, W_\nu] = 0$, multi-scale Wilson action stability
    $S_W(\beta, \mathrm{rgDyadicGaugeConfig}\,k\,U) \le (4(5 + 30240 N))^k S_W(\beta, U)$,
    4D-volume-uniform $O_N(1/\beta)$ coarse plaquette defect and sub-Gaussian Peierls tail, and
    rescaled rectangular Wilson-loop RG matching
    $\|\langle W_{R\times T}(\mathrm{rgDecimatedGaugeConfig}\,U)\rangle_{\beta, 2M} - \langle W_{2R\times 2T}(U)\rangle_{\beta, 2M}\| \le 220(R + T)\sqrt{N\,c_{\mathrm{Stage1}}(N)/\beta}$.
  - *Lüscher twisted covariant exterior derivative $d_W$, Zariski-tangent 1st cohomology, non-Cartan
    root zero-mode mass lifting, and quartic non-Abelian curvature linearization*
    (`twistedToronExteriorDeriv`,
    `twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization`):
    defines the adjoint-twisted coboundary $(d_W A)_p$ around any toron background $W_\mu \in SU(N)$,
    proves pointwise equality $(d_W A)_p = (d A)_p$ across all `toronModuliSheetPlaquettes e` for
    comb-tree-vanishing 1-forms, characterizes $\ker(d_W)$ identically as
    $\{\mathrm{linearToron1Form}\,\tau \mid \forall \mu < \nu,\; \operatorname{Ad}_{W_\mu}\tau_\nu - \tau_\nu = \operatorname{Ad}_{W_\nu}\tau_\mu - \tau_\mu\}$,
    establishes a $W$-independent global $\mathbb{T}^4$ Poincaré inequality, proves explicit
    $4(\|\tau_{s+1, i_0 i_1}\|^2 + \|\tau_{s+1, i_1 i_0}\|^2)$ off-diagonal root zero-mode mass
    lifting by a $\theta = \pi / 2$ temporal Cartan toron background ($N \ge 2$), and proves the
    exact quartic remainder bound
    $\|(V_p - I_N) - (d_W A)_p\|_F^2 \le 16 \sum_{k=0}^3 \|V_{e_k} - U_W(e_k)\|_F^4$ around every
    commuting toron background $[W_\mu, W_\nu] = 0$.
  - *Infinite-time-horizon ($L_0$-uniform) full periodic-time cylinder and global $\mathbb{T}^4$
    ($S_{\max}^1$) twisted-toron Balaban small-field quadratic coercivity*
    (`isCylinderBoxLink`, `isCylinderBoxPlaquette`,
    `periodicCylinder_timeUniform_and_global_twistedToron_balaban_coercivity`):
    closes the compact Euclidean time circle $x_0 \in \mathbb{Z} / L_0\mathbb{Z}$ (including the
    periodic wrapping temporal seam $(x_0).\mathrm{val} + 1 = L_0$, with no $R_0 < L_0$ cutoff) on
    $\mathbb{S}^1_{L_0} \times \prod_{s=1}^3 [0, R_s]$ ($R_s < L_s$), proving unconditional
    non-Abelian small-field quadratic coercivity around `combToronProjection U` with spatial-only
    constant $C_{\mathrm{sp}} = (R_1 + R_2 + R_3)(R_1 + 1)(R_2 + 1)(R_3 + 1)$ **100% independent
    of $L_0$** (for $768 C_{\mathrm{sp}}\varepsilon \le 1$), weak-coupling Peierls exponential
    suppression $\le 6 L_0 (R_1 + 1)(R_2 + 1)(R_3 + 1)\exp(c_{\mathrm{Stage1}}(N) - \beta / (1536 N (R_1 + R_2 + R_3)^2 C_{\mathrm{sp}}))$
    of cylinder coercivity failure ($L_0$-independent exponential decay rate), and global $\mathbb{T}^4$
    $S_{\max}^1$-scaled small-field coercivity around commuting toron configurations.
- **[InterScaleRGFluctuationAndTemporalCorrelatorRatio.lean](InterScaleRGFluctuationAndTemporalCorrelatorRatio.lean)**
  establishes Balaban's non-Abelian block-axial inter-scale RG fluctuation decomposition across
  dyadic scales $2^k \cdot M \to M$ with **4D-volume-independent ($M$-free) global UV mass
  coercivity** and proves constructive ($e^{-c\beta}$-free) positive-time temporal correlator
  step-ratio lower bounds and dyadic RG two-point correlator matching:
  - *Balaban $2^4$ block-axial gauge fixing, coarse-to-fine prolongation section, exact $4^k$
    tree-level Wilson action scaling, and non-Abelian inter-scale fluctuation factorization*
    (`blockAxialGaugeFix`, `prolongCoarseConfig`, `prolongDyadicConfig`, `interScaleFluctuation`,
    `blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling`,
    `interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich`):
    trivializes $15 \prod_\alpha M_\alpha$ intra-block spanning-tree links per decimation step,
    collapses fine local $SU(N)$ gauge transformations to piecewise-constant block gauges
    `prolongCoarseGauge`, defines the right-inverse prolongation section
    $\mathrm{rgDyadicGaugeConfig}\,k\,(\mathrm{prolongDyadicConfig}\,k\,V) = V$ (for flat $V$, with
    exact $S_W(\beta, \mathrm{prolongDyadicConfig}\,k\,V) = 4^k S_W(\beta, V)$ scaling), and
    factorizes every block-axial gauge-fixed link into an ultraviolet inter-scale fluctuation times
    the prolonged coarse RG background
    $\mathrm{blockAxialGaugeFix}\,U\,e = \mathrm{interScaleFluctuation}\,U\,e \cdot \mathrm{prolongCoarseConfig}\,(\mathrm{rgDecimatedGaugeConfig}\,U)\,e$,
    proving coarse-block adjoint covariance, flat/toron annihilation, **unconditional $M$-free
    global UV mass coercivity**
    $\sum_{e \in \mathrm{Link4D}(2M)} \|\mathrm{interScaleFluctuation}\,U\,e - I_N\|_F^2 \le \frac{706176\,N^2}{\beta}\,S_W(\beta, U)$,
    and a two-sided effective Wilson action sandwich.
  - *Weak-coupling link-wise sub-Gaussian Peierls concentration and all-scale $k$-step dyadic RG
    fluctuation tower* (`dyadicTotalFluctuationSq`,
    `interScaleFluctuation_weakCoupling_peierls_and_multiscale_dyadic_tower`):
    proves link-wise Peierls tail $\mathbb{P}_\beta(\|\delta U_e - I_N\|_F^2 > 5985\,\delta) \le 33\exp(c_{\mathrm{Stage1}}(N) - \beta\delta / (2N))$
    ($0 < \delta \le 1/36$) and $O_N(1/\beta)$ variance $\le 62370\,N^2 c_{\mathrm{Stage1}}(N)/\beta$,
    extending across arbitrary dyadic hierarchies $k \in \mathbb{N}$ to prove gauge invariance,
    toron annihilation, $M$-free multi-scale UV action coercivity, two-sided $20^k$ / $(4^k, 5^k)$
    action sandwiching, and exact multi-scale vacuum characterization
    $S_W(\beta, U) = 0 \iff S_W(\beta, \mathrm{rgDyadicGaugeConfig}\,k\,U) = 0 \land \mathrm{dyadicTotalFluctuationSq}\,k\,U = 0$.
  - *Periodic-torus turnaround, secant-to-single-step root sharpening, constructive weak-coupling
    polynomial step-ratio lower bounds, and dyadic RG temporal correlator matching*
    (`pureDecimatedGaugeConfig`, `pureDyadicGaugeConfig`,
    `temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds`,
    `dyadicRG_timeShift_equivariance_and_rescaled_temporalCorrelator_matching`):
    proves midpoint turnaround $1 \le C(M_0 + 1)/C(M_0)$, positive-time monotone step-ratio
    ordering $C(1)/C(0) \le C(\tau_1 + 1)/C(\tau_1) \le C(\tau_2 + 1)/C(\tau_2) \le 1$, general
    $(t_0, m)$ secant-to-single-step root sharpening $\exp(-\ln(C(t_0)/C(m))/(m - t_0)) \le C(m + 1)/C(m)$
    with multi-step propagation $(C(m + 1)/C(m))^s \le C(m + s)/C(m)$, constructive ($\exists \beta_0$-free,
    $e^{-c\beta}$-free) polynomial consecutive & multi-step ratio lower bounds across all
    $0 \le \tau < M_0$ for single-plane, $S_3$-cubic, and 48-element $O_h$-octahedral glueball
    observables, exact Euclidean time-translation equivariance ($2^k \tau \mapsto \tau$), all-scale
    4D OS reflection positivity & 3-point coarse-step log-convexity of $O \circ \mathrm{pureDyadicGaugeConfig}\,k$,
    and $3520\sqrt{N c_{\mathrm{Stage1}}(N)/\beta}$ weak-coupling connected two-point temporal
    correlator matching between $O \circ \mathrm{rgDecimatedGaugeConfig}$ and
    $O \circ \mathrm{pureDecimatedGaugeConfig}$ uniformly across all coarse lags $\tau \in \mathbb{N}$
    and all 4D torus volumes.

## Comparison with Prior Literature, Public Benchmarks, and Remaining Continuum Obstacles

| Work | Model & Observable Scope | Volume Quantification | Weak-Coupling ($\beta \to \infty$) Rate Achieved |
| :--- | :--- | :--- | :--- |
| **[Lüscher (1977), Commun. Math. Phys. 54, 283–292](https://doi.org/10.1007/BF01614090)** ([DESY record](https://bib-pubdb1.desy.de/record/396349?ln=en)) | 4D Euclidean `SU(N)` Wilson lattice gauge theory in temporal gauge ($A_0 = 0$); constructs a self-adjoint, **strictly positive** transfer matrix $T > 0$ across all $\beta > 0$ (implying qualitative strict positivity $C_O(\tau) = \langle O_0, T^\tau O_0\rangle_{\Omega^\perp} > 0$ at all $\tau \ge 1$ whenever $P_{\Omega^\perp} O_0 \ne 0$ on a finite spatial torus) | Finite 3D spatial torus $T_{L_1}\times T_{L_2}\times T_{L_3}$ (qualitative spectral positivity $T > 0$; naive global 3D-slice minorization / Doeblin estimates scale exponentially in spatial volume as $e^{-O(\beta L_1 L_2 L_3)}$) | None (qualitative finite-volume positivity $T > 0$; does not establish 4D-volume-independent lower bounds or continuum weak-coupling mass gap) |
| **[Shen, Zhu, and Zhu (2023), `arXiv:2204.12737`](https://arxiv.org/abs/2204.12737)** (paper, Thm 1.2 & Cor 1.6; cf. [Osterwalder–Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8), [ARR-2026-7AMMR2RJT19NSB7N](https://airr.science/papers/ARR-2026-7AMMR2RJT19NSB7N/)) | 4D `SU(N)` Wilson lattice gauge theory; unique $\mathbb{Z}^4$ Gibbs state (Thm 1.2) and exponential covariance *upper* decay (Cor 1.6) for smooth cylinder / gauge-invariant observables via Langevin Ricci curvature | Subsequence-free unique $\mathbb{Z}^4$ thermodynamic limit at fixed lattice spacing | None (strong coupling $\beta < N^2 / 48$, fixed lattice spacing) |
| **[Lee (Nov 12, 2026), `10.5281/zenodo.24150425`](https://doi.org/10.5281/zenodo.24150425)** (paper, extending [`10.5281/zenodo.23855157`](https://doi.org/10.5281/zenodo.23855157)) | 4D `SU(2)` periodic Wilson lattice ($L_\mu \ge 4$); Loewner coercivity lower bound $H(\lambda) \succeq c_*(1 + |\lambda|_\infty)^{-2} I$ on the full static plaquette-coupling covariance Hessian matrix (giving sharp $O(\beta^{-2})$ **equal-time** single-plaquette variance lower bounds) | Volume-uniform on 4D `SU(2)` periodic tori ($L_\mu \ge 4$) across all signed/inhomogeneous real couplings |Sharp $O(\beta^{-2})$ equal-time variance coercivity for `SU(2)` (strictly stronger as $\beta \to \infty$ than our $e^{-12\beta}$ general-`SU(N)` equal-time variance floor; does not bound off-diagonal positive-time $\tau \ge 1$ two-point correlators $\operatorname{Cov}_\beta(P(0), P(\tau)) > 0$ or mass gap) |
| **[Eriksson (Nov 29, 2026), `ARR-2026-7Q0QKC6WC58YMAN6` v1](https://airr.science/papers/ARR-2026-7Q0QKC6WC58YMAN6/)** (paper + discrete combinatorics/22-entry table Lean 4 certs) | Rectangular Wilson-loop plaquette-power lower bound $d_\rho^{-1}\langle\chi_\rho(W_{R,T})\rangle \ge (d_\rho^{-1}\langle\chi_\rho(U_p)\rangle)^{RT}$ (Thm 3.2(1)/Thm 4, overlapping our `rectWilsonLoop_even_pos_all_couplings`) and variational glueball mass ceiling $m_G \le -\ln(\operatorname{Cov}_\beta(O_{p_0}, O_{p_1})/\operatorname{Var}_\beta(O_{p_0}))$ with strong-coupling Kotecký–Preiss 3-cube Haar + polymer lower bound on $\operatorname{Cov}_\beta(O_{p_0}, O_{p_1})$ (Thm 3.2(2)–(3)/Thm 5) | Finite periodic torus $T_L^d$ ($L \ge 2$, $1 \le R, T \le L - 1$); $\operatorname{Cov}_\beta(O_{p_0}, O_{p_1}) > 0$ certified quantitatively only for $\beta \in [10^{-10}, 10^{-4}]$ ($\le 2 \times 10^{-5}$ in 4D, importing companion polymer bounds) | None (loop bound gives string-tension *upper* ceiling; plaquette covariance positivity certified only in deep strong coupling $\beta \le 2 \times 10^{-5}$ in 4D, vs. our all-coupling $\beta > 0$ Haar + mid-plane OS proof) |
| **[Eriksson (Nov 30, 2026), `ARR-2026-7QJ1HPN56J8JN92P`](https://airr.science/papers/ARR-2026-7QJ1HPN56J8JN92P/versions/v1/)** (paper + discrete table `rfl` certs) | Spatially averaged $0^{++}$ slice observable $O_t$ ($D \ge 3$ all-coupling spectral ceiling $M_{0^{++}}(N_s) \le 2\operatorname{arccoth}(\chi_{0^{++}}^{(\infty)}/G_0^{(\infty)})$), 2D `SU(2)`/`SU(3)` character variances, and 4D strong-coupling Bakry–Émery variance ceilings | Fixed finite $N_s$ after $N_\tau \to \infty$ (depends on infinite-time susceptibility ratio $\chi_{0^{++}}^{(\infty)}/G_0^{(\infty)}$); 4D LSI requires $\beta / N^2 < 1/48$ | None (fixed-$N_s$ mass-gap *upper* bound via susceptibility ratio; 4D variance ceilings restricted to $\beta < N^2/48$) |
| **[Eriksson (Nov 30, 2026), `ARR-2026-1EQBV0JWTX83Q8V4`](https://airr.science/papers/ARR-2026-1EQBV0JWTX83Q8V4/)** (`10.5281/zenodo.24731186`) | Spatially averaged $0^{++}$ vs. $2^{++}$ channels on $T_{N_\tau}\times T_{N_s}^3$ ($O_h$ orthogonality, $G_\alpha(T) \ge 0$, log-convexity, $\beta = 0$ Haar variance; Thm 1), isolated 6-face 3D `SU(2)` single-cube Bessel series $\operatorname{Cov}(p_1, p_2) > 0$ (Thm 2), and dynamical 4D LSI ($\kappa_{\mathrm{QCD}} > 0$) variance *upper* ceilings $\le 16/(N\kappa_{\mathrm{QCD}})$ (Thm 3) | 4D spatially averaged non-negativity $G_\alpha(T) \ge 0$ (no strict $> 0$ 4D positive-time lower bound); strict covariance $> 0$ only on an isolated 12-edge 3D `SU(2)` cube; 4D variance ceilings require LSI $\kappa_{\mathrm{QCD}} > 0$ | None (4D ceilings require strong-coupling LSI; 3D single-cube identity has no 4D lattice or continuum limit) |
| **[Eriksson (Nov 30, 2026), `ARR-2026-0S6S760J5H85380B`](https://airr.science/papers/ARR-2026-0S6S760J5H85380B/)** (Lean 4) | Strong-coupling pure `SU(k)` Wilson string tension and plaquette-spectrum decay rates / spectral edges | Strong-coupling 4D Wilson lattice at fixed lattice spacing | None (strong-coupling regime only) |
| **[Eriksson (Dec 11, 2026), `ARR-2026-2MF2AYPVBX9V5T7Y` v2](https://airr.science/papers/ARR-2026-2MF2AYPVBX9V5T7Y/)** (standalone zero-Mathlib `OrdField` Lean 4, retracting v1 4D continuum claim) | Abstract `OrdField` Rothaus linearization, abstract two-window variance inequality (Thm 4) under external cross-angle bound, finite-matrix Dobrushin $\ell^\infty$ power contraction (Thm 6), and Perron–Frobenius Doob $h$-transform on $2\times 2$/$3\times 3$ matrices & $(2+1)$D $\mathbb{Z}_2$ single-plaquette slabs (no continuous `SU(N)` Haar measure or 4D Wilson action) | Finite index sets (`Fin n`) and abstract `OrdField` Archimedean clustering-to-gap hypotheses | None (v2 explicitly retracts v1's 4D continuum Yang–Mills claim; discrete finite-state kernels only) |
| **[Eriksson (Dec 13, 2026), `ARR-2026-3D3MXHMDWF9XV8G8`](https://airr.science/papers/ARR-2026-3D3MXHMDWF9XV8G8/)** (Lean 4; cf. $\mathbb{Z}_2$ cylinder [`ARR-2026-2TTA0WSQBT89X964`](https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/)) | 3+1D normalized `SU(k)` Wilson transfer operator ($k \ge 2$) on $(\mathbb{Z}/N\mathbb{Z})^3$ contracting $\Omega^\perp$ by $1/2$ per step (and discrete spatial $\mathbb{Z}_2$ cylinder boundary-dressed transfer bridge in `ARR-2026-2TTA0WSQBT89X964`) | Spatial-volume-uniform across $(\mathbb{Z}/N\mathbb{Z})^3$ ($N \ge 2$); subsequential discrete-time thermodynamic limit | None (strong coupling $0 < \beta \le \frac{1}{4}\ln(393/392) \approx 6.37 \times 10^{-4}$, fixed lattice spacing) |
| **[Alexander (Dec 12, 2026), Palomar `PALOMAR-2026-12-12-000048`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000048&version=1)** ([Delphi mirror](https://delphi.science/r/palomar/PALOMAR-2026-12-12-000048), `YMCollarReduction`, Lean 4) | Abstract Hilbert-space bounded self-adjoint operator $T$ and abstract trial words reducing two-collar covariance to single-collar norm bounds (no `SU(N)` Haar measure, 4D lattice configs, gauge group action, or Wilson action) | Abstract operator parameters (no 4D lattice torus or spatial volume) | None (abstract operator collar reduction only) |
| **This Draft (`TruthMines.YangMills4DMassGap`, 42 Lean 4 modules)** | Concrete 4D periodic `SU(N)` Haar–Wilson Gibbs measure (`N ≥ 2`), exact `(N² - 1)`-dimensional `SU(N)` Lie-ball Haar sandwich & 4D comb spanning-tree gauge fixing (`SUNLieBallAndExactFreeEnergy`: exact `-((N² - 1)/4) ln β` free-energy slope & log-free `Θ_N(β⁻¹)` plaquette defect), exact 4D periodic reflection-positivity chessboard + multi-plaquette Kotecký–Preiss / Balaban polymer Peierls concentration + 4D large-field percolation suppression + 1D Gaussian Bochner–Fourier elimination of `e^{-cβ}` positive-time correlator collapse + complete 4D toron flat-connection moduli classification / Lüscher quartic commutator action / twisted covariant exterior derivative `d_W` cohomology & root-mode mass lifting / global periodic-torus toron-quotient coercivity / Bakry–Émery obstruction + infinite-time-horizon (`L_0`-uniform) full periodic-time cylinder (`x_0 ∈ ZMod (L 0)` unrestricted) & (`R_0`-free) 4D box Maxwell & Balaban small-field non-Abelian Wilson action coercivity + `b × b` RG block-plaquette & exact Newton–Schulz unitary polar / dimension-free `SU(N)` (`det = 1`) endomorphic & genuine `2^k • M → M` dyadic scale-decimated lattice RG flows, Balaban block-axial inter-scale fluctuation separation with `M`-free global UV mass coercivity, constructive polynomial positive-time correlator step-ratio lower bounds, & rescaled `(R, T)` vs. `(2R, 2T)` perimeter-only `O_N((R + T)/√β)` Wilson-loop / `O_N(1/√β)` temporal correlator RG matching + `O_N(D_p² / √β)` comb-gauge `SU(N)`-to-Maxwell action linearization (`ChessboardPeierlsAndGaussianBochnerCorrelator`, `ExactPeriodicChessboardAndPolymerPeierls`, `CombGaugeSmallFieldAndTorellonBridge`, `ToronModuliObstructionAndMaxwellRGLinearization`, `ToronModuliClassificationAndSmallFieldCoercivity`, `SpecialUnitaryRGFlowAndGlobalToronCoercivity`, `DecimatedLatticeRGAndTwistedToronCoercivity`, `InterScaleRGFluctuationAndTemporalCorrelatorRatio`: exact 4D periodic chessboard without dyadic `2^r` restrictions, `O_N(β^{-k|Γ|})` all-order joint curvature moments, `≤ 625^{m-1}` connected polymer percolation decay, pointwise anisotropic `O_N(β⁻¹)` plaquette defect & Wilson-loop log-per-area bound, constructive `∃ β₀`-free all-time polynomial positive-time correlator survival across `0 ≤ τ ≤ M_0`, `O_N(ln β)` lattice effective-mass ceiling, logarithmic continuum UV contact-horizon schedule `((m_k)² ln β_k)/M_k(0) → 0`, `Hess(S_W(β)) + Ric_{SU(N)} < 0` for `β > N²/12`, `O_N(b⁴/β)` / `O_N(b⁸/β²)` coarse block-plaquette scaling & `IsUnit` block-averaged links, and `O_N(D_p²/√β)` Wilson-to-Maxwell action convergence), all-order site + link + joint multi-channel OS Hankel positivity, complexified null-space quotient `OSQuotientSpace` (exact self-adjoint power law `‖T_n‖_op = ‖T_1‖_op^n`, finite-channel-family quotient spectral gap `0 < (-ln q₀)/d_blk ≤ Δ_OS(2δ) ≤ m_gap ≤ B_step/δ` under single-step `hsingle_step`—with common-subsequence $H_{2\delta}(t) = H_\delta(t+\delta)/H_\delta(\delta)$ and $\exp(-B_{\mathrm{step}}) \le H_\delta(\delta)$ proving $m_{\mathrm{gap}}(2\delta) = m_{\mathrm{gap}}(\delta)$—or `Δ_OS(δ) ≤ m_gap ≤ 2 B_half/δ` under `hlog_step_sum`, subject to auxiliary finite-channel-family hypotheses `hR_phys`, `hos_bd`, `huv_os`), genuine 48-element semidirect-product $O_h \cong S_3 \ltimes (\mathbb{Z}/2\mathbb{Z})^3$ site action (`octahedralToPermHom_injective`) + commuting $\mathbb{Z}_2^{(C)}$ charge conjugation (`OctahedralChargeGroup96`, $|O_h \times \mathbb{Z}_2^{(C)}| = 96$ with $\mathbb{Z}_2^{(C)}$ kernel on $C = +1$; $C = +1$ vs. $C = -1$ `osCrossCorrelator` orthogonality) lattice-$A_1^{++}$ 12-plaquette clover `zeroSliceOctahedralScalarPlaquette` on `spIsoTorus` (subducing continuum $J = 0, 4, 6, \dots$ per [`arXiv:2106.00364`](https://arxiv.org/abs/2106.00364)), explicit $(\beta, N)$-only all-coupling 4D-volume-uniform unaveraged local plaquette / $O_h$-clover unit-step lower bounds, plaquette-disjoint `linkGibbsUpdate` commutativity & deterministic fixed-order variance-normalized two-slice ($1 \le k$) and separated zero-slice ($k = 0$) bilinear clover contractions, conditional consistency check (`hsingle_step` + `htemp_sched`) giving $O(a(\beta_k))$ ceilings for fixed-thickness ($\ell_0 \ge 2$), even-position ($\ell = 1$ / collar-only), and past-algebra per-rung (`∀ m < M_k`) floors + $\ell$-rung interior-slab decomposition (`hrung` `↔` one-step folded-transfer spectral gap) + **unconditional $e^{-12\beta}$-free all-`SU(N)` ($N \ge 2$) $\Omega((1 + \beta)^{-3})$ Dyson–Schwinger conditional-Gibbs and one-/multi-rung linear $O_h$-clover coercivity** ($\gg a(\beta)^p$ for all $p > 0$), exact separation-$\ell$ three-way `↔` equivalence between 4D centered slab covariance, two-collar 3D covariance `HasSpatialBoundarySliceCovarianceDecay`, and single-collar conditional-fluctuation variance floor `HasSpatialCollarConditionalVarianceFloor` (plus $e^{-12\beta}$-free conditional-Gibbs Dirichlet ratio criterion `hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio`), finite/continuum `(q₀, d_blk, c_half, δ)` / `halfIntervalLogStepSum` compatibility gates, and mesh-independent continuous-time limit $H_{\mathrm{cont}} : \mathbb{R} \to \mathbb{R}$ (`huv_log` discharged unconditionally) | Subsequence-free anisotropic $\mathbb{Z}^4$ limit & joint multi-channel quotient contraction at rate $-\ln(72\beta)$ with strict odd-parity non-degeneracy ($0 < \beta < 1/72$); unconditional subsequential fixed-$\delta$ continuum limit (`[0, 1]^ℕ` & Stage 1 OS-norm multi-channel `OSQuotientSpace`); conditional unified `OSQuotientSpace` + $H_{\mathrm{cont}}$ spectral-gap sandwich (requiring `htemp_sched`, `hcollar_floor`, `hsingle_step` or `hlog_step_sum`, and auxiliary `hR_phys`, `hos_bd`, `huv_os`) | Unconditional 4D-volume-uniform all-`SU(N)` ($N \ge 2$) **$e^{-12\beta}$-free $\Omega((1 + \beta)^{-3})$** conditional-Gibbs & one-/multi-rung variance-ratio coercivity ($\gg a(\beta)^p$ $\forall p > 0$) for single plaquettes and single-slice / two-slice ($1 \le k$) / separated zero-slice ($k = 0$) linear $O_h$-clover AND **extensive 3D zero-momentum ($\mathbf{p} = \mathbf{0}$, $(L_1 L_2 L_3)^{-1/2}$-normalized) $A_1^{++}$ slice sums** without $1 / V_3$ loss (**open IR continuum target**: uniform $q_0 < 1$ in `HasSpatialCollarConditionalVarianceFloor`—or $O(a(\beta_k))$ one-step folded-transfer spectral gap on the full past algebra—across extensive/IR glueball states + single-step ceiling $e^{-K a(\beta_k)} C_k(m_k) \le C_k(m_k + 1)$) |

- **Focused Unconditional Quantitative Scope (All $\beta > 0$, Unaveraged Local Observables, Direct Transfer-Matrix Volume/$\beta$ Comparison vs. Lüscher 1977 `10.1007/BF01614090`, `arXiv:2204.12737`, `10.5281/zenodo.24150425`, `ARR-2026-7QJ1HPN56J8JN92P`, & `ARR-2026-1EQBV0JWTX83Q8V4`):**
  Inserting a point-localized zero-slice test function $O = P_{12}(\mathbf{x}_0)$ or
  $P_{\mathrm{oct}}(\mathbf{x}_0)$ into [Lüscher (1977)](https://doi.org/10.1007/BF01614090)'s
  global temporal-gauge transfer matrix $T = e^{-\frac{1}{2}S_{\mathrm{sp}}} K_{\mathrm{kin}} e^{-\frac{1}{2}S_{\mathrm{sp}}}$
  on a 3D spatial torus $\Lambda_3$ ($V_3 = L_1 L_2 L_3$) yields qualitative strict positivity
  $C_O(\tau) > 0$ at fixed finite $V_3$ from $T > 0$, but behaves differently with respect to
  volume $V_3$ and coupling $\beta$ when extracting quantitative lower bounds: spectral
  Cauchy–Schwarz $C_O(1)^2 \le C_O(0) C_O(2)$ bounds $C_O(1)$ from *above* (log-convexity) rather
  than from below, while global operator minorization of $e^{-\frac{1}{2} S_{\mathrm{sp}}}$ across
  all $3 V_3$ spatial plaquettes incurs volume-exponential loss $e^{-O(\beta L_1 L_2 L_3)}$ that
  collapses to $0$ as $L_1, L_2, L_3 \to \infty$ even at fixed $\beta > 0$. By contrast, isolating
  only the $|S| \le 4|\iota|$ mid-plane crossing temporal plaquettes incident to $\operatorname{supp}(O)$
  while leaving the remaining $6 L_1 L_2 L_3 - |S|$ crossing plaquettes inside an untouched
  reflection-positive measure ([Osterwalder–Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8)
  link reflection positivity combined with compact `SU(N)` Haar moments) removes **all**
  $L_0, L_1, L_2, L_3$ dependence across all $\beta > 0$ (preserved along any infinite-volume
  subsequence or thermodynamic limit state on $\mathbb{Z}^4$ on which the local correlators
  converge, and unconditionally on the unique $\mathbb{Z}^4$ limit proved for $0 < \beta < 1/72$
  in `UniqueInfiniteVolumeLimit.lean`),
  with $(\beta, N)$-only per-step factor $e^{-O(\beta)}$ ($e^{-48\beta}$ for $P_{12}$,
  $e^{-156\beta}$ for $P_{\mathrm{oct}}$). Narrowing the external comparison to **explicit
  closed-form $(\beta, N)$-only 4D-volume-independent positive-time ($\tau \ge 1$) lower bounds
  across all $\beta > 0$ for unaveraged local plaquette and 12-plaquette $O_h$-clover correlators**,
  our theorems `plaquetteAvg_correlator_zero_sq_le_one`,
  `zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one`, and
  `zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge` address a quantitative regime
  distinct from
  [Lüscher (1977)](https://doi.org/10.1007/BF01614090) (qualitative finite-torus $T > 0$ with $e^{-O(\beta L_1 L_2 L_3)}$ global slice minorization),
  [Shen–Zhu–Zhu (`arXiv:2204.12737`)](https://arxiv.org/abs/2204.12737) (strong-coupling $\beta < N^2 / 48$ covariance *upper* decay),
  [Lee (`10.5281/zenodo.24150425`)](https://doi.org/10.5281/zenodo.24150425) (4D `SU(2)` volume-uniform Loewner Hessian coercivity $H(\lambda) \succeq c_*(1 + |\lambda|_\infty)^{-2} I$, giving optimal $O(\beta^{-2})$ **equal-time** `SU(2)` plaquette variance lower bounds—strictly stronger as $\beta \to \infty$ than our $e^{-12\beta}$ general-`SU(N)` equal-time floor—but permitting zero off-diagonal covariance and not establishing $\tau \ge 1$ two-point positivity),
  [Eriksson `ARR-2026-7Q0QKC6WC58YMAN6`](https://airr.science/papers/ARR-2026-7Q0QKC6WC58YMAN6/) (4D local plaquette covariance $> 0$ certified only for $\beta \le 2 \times 10^{-5}$ via Kotecký–Preiss polymer remainder),
  [Eriksson `ARR-2026-7QJ1HPN56J8JN92P`](https://airr.science/papers/ARR-2026-7QJ1HPN56J8JN92P/) (spatially averaged fixed-$N_s$ spectral *upper* ceiling via the uncomputed infinite-time susceptibility ratio $\chi_{0^{++}}^{(\infty)} / G_0^{(\infty)}$), and
  [Eriksson `ARR-2026-1EQBV0JWTX83Q8V4`](https://airr.science/papers/ARR-2026-1EQBV0JWTX83Q8V4/) (spatially averaged 4D non-negativity $G_\alpha(T) \ge 0$, isolated 12-edge 3D `SU(2)` single-cube positivity, and strong-coupling LSI variance *upper* ceilings),
  alongside our exact separation-$\ell$ temporal-crown + Markov equivalence
  `hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor`, separated
  `t = 0` multi-clover fluctuation bound
  `wilsonExpectation_blockFoldedTransfer_fluct_sum_octahedralPlaquette_ge`, deterministic
  fixed-order variance-normalized two-slice (`1 ≤ k`) and separated zero-slice (`k = 0`) bilinear
  clover contractions
  `wilsonVariance_blockFoldedTransfer_twoSliceOctahedralClover_le_volumeUniform`,
  `pastLinkGibbsFluctSum_and_blockFoldedTransfer_twoSliceBilinearOctahedralClover_ge_wilsonVariance`,
  and
  `pastLinkGibbsFluctSum_and_blockFoldedTransfer_zeroSliceSeparatedBilinearOctahedralClover_ge_wilsonVariance`,
  the orthogonal thickness-increment / collective slab-residual decomposition
  `collarOnly_pastLinkGibbsFluctSum_ceiling_and_collectiveSlabResidual_ge`, the conditional
  $O(a(\beta_k))$ consistency-ceiling theorems
  `continuum_no_uniform_fixedThickness_or_evenPosition_collarOnly_floor_of_singleStep` and
  `pastPerRungFloor_ceiling_of_singleStep`, the $\ell$-rung interior-slab / one-step
  folded-transfer spectral-gap equivalence theorems
  `blockFoldedTransfer_fluct_eq_sum_unitRungs_and_interiorSlabUpdates`,
  `wilsonVariance_beyondUnitStep_and_slabContraction_of_perRungFloor`,
  `perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction`, and
  `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor`, and the unconditional
  $e^{-12\beta}$-free polynomial $\Omega((1 + \beta)^{-3})$ Dyson–Schwinger conditional-Gibbs and
  extensive 3D zero-momentum $A_1^{++}$ slice coercivity theorems
  `allCoupling_polynomial_coercivity_octahedralClover_and_twoSliceLinear` and
  `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_cube`.
  Concretely, comparing the **best $(\beta, L)$-dependence achievable by existing variational and
  transfer-matrix methods** against this localized mid-plane link-RP lower bound:
  (i) variational spectral ceilings bound $m_G$ from *above* only once a strict positive-time
  correlation input is supplied independently—specifically, $m_G \le -\ln(C_O(1)/C_O(0))$
  ([Eriksson `ARR-2026-7Q0QKC6WC58YMAN6` v1](https://airr.science/papers/ARR-2026-7Q0QKC6WC58YMAN6/versions/v1/)
  Thm 3.2(2)/Thm 5) requires a unit-step ratio lower bound $C_O(1)/C_O(0) \ge r > 0$, whereas
  $M_{0^{++}}(N_s) \le 2\operatorname{arccoth}(\chi_{0^{++}}^{(\infty)}/G_0^{(\infty)})$
  ([`ARR-2026-7QJ1HPN56J8JN92P`](https://airr.science/papers/ARR-2026-7QJ1HPN56J8JN92P/versions/v1/)
  Thm 2.1) requires a non-trivial integrated positive-time susceptibility ratio
  $\chi_{0^{++}}^{(\infty)}/G_0^{(\infty)} = 1 + 2\sum_{\tau \ge 1} G(\tau)/G(0) > 1$ (spectral
  positivity $0 < T \le 1$ alone permits spectral weight accumulating near $0$ and yields no
  explicit $(\beta, L)$ lower bound on either ratio);
  (ii) Kotecký–Preiss polymer expansions ([Osterwalder–Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8);
  `ARR-2026-7Q0QKC6WC58YMAN6` v1 Thm 5) supply rigorous remainder control for
  $C_P(1) = c_N\beta^4 + O(\beta^5) > 0$ **only within an established small-$\beta$ convergence
  regime** (certified for $\beta \le 2 \times 10^{-5}$ in 4D in `ARR-2026-7Q0QKC6WC58YMAN6` v1,
  with no certified bound at larger $\beta$), while global 3D-slice
  minorization of [Lüscher (1977)](https://doi.org/10.1007/BF01614090)'s transfer matrix
  $T = e^{-\frac{1}{2} S_{\mathrm{sp}}} K_{\mathrm{kin}} e^{-\frac{1}{2} S_{\mathrm{sp}}}$ applies
  at all $\beta > 0$ on a fixed spatial torus but decays **exponentially in spatial 3-volume** as
  $e^{-O(\beta L_1 L_2 L_3)} \to 0$ as $L_1 L_2 L_3 \to \infty$;
  (iii) our localized mid-plane link-RP + `SU(N)` Haar moment bound achieves **$O(1)$ 4D-volume
  independence** across all finite tori ($L_0 = 2M \ge 4$ with $M \ge 2$, and $L_1, L_2, L_3 \ge 3$—hence preserved
  along any convergent infinite-volume subsequence on $\mathbb{Z}^4$, and holding unconditionally on
  the unique $\mathbb{Z}^4$ limit for $0 < \beta < 1/72$) and across
  **all couplings $\beta \in (0, \infty)$** with closed-form ratio
  $\ge \frac{v_{\mathrm{Haar}}(N)}{144\,e^{156\beta}(2 + 768 N^6/\beta^4)}$ (yielding a
  polymer-free $\Omega(\beta^4)$ lower-bound scaling $c_N \beta^4$ as $\beta \to 0^+$ without any strong-coupling
  cutoff—without claiming a matching $O(\beta^4)$ upper bound from the lower bound alone—while decaying as $e^{-156\beta}$ as $\beta \to \infty$). Because automated
  prior-art scripts query single-term/phrase keyword endpoints (arXiv, OpenAlex, Palomar, AIRR,
  Zenodo, etc.) rather than full domain-textbook/monograph indexes, external literature novelty of
  our concrete 4D Wilson-measure all-coupling ($\beta > 0$) volume-uniform local quantitative lower
  bound beyond [Lüscher (1977)](https://doi.org/10.1007/BF01614090) ([DESY record](https://bib-pubdb1.desy.de/record/396349?ln=en)),
  [Osterwalder–Seiler (1978)](https://doi.org/10.1016/0003-4916(78)90039-8), and
  [Alexander's abstract operator collar reduction (`PALOMAR-2026-12-12-000048`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000048&version=1)
  ([Delphi mirror](https://delphi.science/r/palomar/PALOMAR-2026-12-12-000048)) remains subject to
  domain-specialist literature verification. Furthermore, because the $e^{-156\beta}$
  per-step factor vanishes as $\beta_k \to \infty$ at fixed physical lag $m_k a(\beta_k) \to \delta > 0$,
  this localized mid-plane RP bound is used in the continuum architecture specifically to guarantee
  all-time strict positivity $C_k(\tau) > 0$ (making `halfIntervalLogStepSum` and $Z_k(\mathrm{none})$
  well-defined) and to **unconditionally discharge the UV contact-term horizon `huv_log`** under
  $(m_k^2 \beta_k) / M_k \to 0$, while fixed-physical-time single-step ratio non-collapse
  $C_k(m_k + 1)/C_k(m_k) \ge \exp(-K a(\beta_k)) \to 1$ (`hsingle_step`) remains open.
- **Role of Group Actions, Glauber Calculus, and Strong-Coupling Witnesses in the Central Continuum Framework:**
  In `exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor_and_logStepSum`:
  (1) the 48-element spatial $O_h$ action (`OctahedralGroup48`) and 96-element $O_h \times \mathbb{Z}_2^{(C)}$
  symmetry (`OctahedralChargeGroup96`) certify that the 12-plaquette clover anchor belongs to the
  lattice $A_1^{++}$ sector and is strictly orthogonal (`osCrossCorrelator = 0`) to every $C = -1$
  channel in `OSQuotientSpace` (formalizing in Lean 4 the $C = \pm 1$ charge-conjugation sector
  orthogonality—trivializing on gauge-invariant loops for $N = 2$ by pseudoreality and splitting
  $N \ge 3$—together with Elitzur gauge-projection annihilation treated analytically in
  [Faria da Veiga and O'Carroll 2025, `arXiv:2509.03513`](https://arxiv.org/abs/2509.03513));
  (2) `SingleLinkDobrushin`'s heat-bath operator `linkGibbsUpdate` and
  oscillation semi-norm `linkOsc` directly power `CenterNeutralClusterGap`'s all-$\beta$ multi-link
  Glauber orthogonal telescope and multi-sweep residual bound; (3) the all-coupling localized
  mid-plane RP bound discharges `huv_log` unconditionally; and (4) the fixed-$\beta$ strong-coupling
  $\mathbb{Z}^4$ theorems ($0 < \beta < 1/72$ in Modules 23–25) operate within classical fixed-spacing
  strong coupling ([Osterwalder–Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8);
  [Shen–Zhu–Zhu 2023, `arXiv:2204.12737`](https://arxiv.org/abs/2204.12737);
  [Shen 2026, `arXiv:2611.39042`](https://arxiv.org/abs/2611.39042) for semi-strong anisotropic lattices;
  [Eriksson `ARR-2026-0S6S760J5H85380B`](https://airr.science/papers/ARR-2026-0S6S760J5H85380B/))
  and serve in this Draft PR strictly as concrete $\mathbb{Z}^4$ non-vacuity witnesses for
  `IsJointMultiChannelOSGramFamily` and `OSQuotientSpace` (not as standalone weak-coupling claims,
  and without importing external unproved renormalization-group axiom packages as in
  [Zeng 2026, `hexagonmath:2611.00543v1`](https://hexagonmath.org/abs/2611.00543v1)).
- **Direct Comparison with Overlapping-Window / Doob-Repair / Dobrushin Transfer Formalization ([Eriksson, Dec 11, 2026, `ARR-2026-2MF2AYPVBX9V5T7Y` v2](https://airr.science/papers/ARR-2026-2MF2AYPVBX9V5T7Y/)):**
  1. *Concrete 4D `SU(N)` Haar–Wilson Gibbs measure vs. abstract `OrdField` / finite-state matrices*: `ARR-2026-2MF2AYPVBX9V5T7Y` v2 works in a zero-Mathlib `OrdField` algebra on finite index sets `Fin n` ($2\times 2$/$3\times 3$ matrices and $(2+1)$D $\mathbb{Z}_2$ single-plaquette slabs, taking analytic/probabilistic steps as external `OrdField` hypotheses and explicitly retracting v1's 4D continuum Yang–Mills claim), whereas our suite constructs the actual continuous 4D periodic `SU(N)` ($N \ge 2$) Haar–Wilson probability measure in Mathlib measure theory, proves the concrete `SU(N)` single-link Dobrushin row-sum bound $\le 72\beta e^\gamma$ (`weighted_dobrushin_row_sum_le`), and passes to the unique $\mathbb{Z}^4$ multi-channel OS quotient contraction (`infiniteVolume_jointMultiChannel_osQuotient_contraction`);
  2. *Exact conditional-Gibbs `foldedTransfer` vs. Perron–Frobenius Doob $h$-transform repair*: `ARR-2026-2MF2AYPVBX9V5T7Y` Section 4 repairs the failure of naive row-normalization on unnormalized slab transfer kernels $K$ via a Perron–Frobenius Doob transform $P_{\mathrm{Doob}} = \lambda_0^{-1}\Psi_0^{-1} K \Psi_0$ (requiring strict ground-state eigenvector control), and Theorem 4 proves an abstract two-window variance inequality $\mathbb{E}_\mu[\operatorname{Var}_A(f)] + \mathbb{E}_\mu[\operatorname{Var}_B(f)] \ge (1 - \varepsilon)\operatorname{Var}_\mu(f)$ assuming an external cross-angle mixing hypothesis $2\langle \mathbb{E}_A f, \mathbb{E}_B f\rangle_\mu \le \varepsilon(\|\mathbb{E}_A f\|^2 + \|\mathbb{E}_B f\|^2)$. By contrast, `foldedTransfer` and `blockFoldedTransfer` in `CenterNeutralClusterGap.lean` are already **exact $L^2(\mu_\beta)$ conditional expectations with respect to the full 4D periodic `SU(N)` Wilson Gibbs measure** (`wilsonExpectation_foldedTransfer_pythagoras`), eliminating row-normalization distortion without needing a Perron–Frobenius eigenvector $\Psi_0$, annihilating all pure-gauge zero modes at $\ell \ge 2$ (`blockFoldedTransfer_sub_pastGaugeProject_eq_zero`), and proving exact equivalence on the 4D `SU(N)` conditional Gibbs kernel between `HasBlockTransferContraction`, centered two-region gauge-invariant maximal correlation `HasCenteredGaugeInvariantSlabCovarianceDecay`, and the interior-slab conditional-variance Poincaré floor `HasGaugeInvariantSlabConditionalVarianceFloor`.
- **Target Open Weak-Coupling Estimate Isolated by Sections 6, 9, 10 & Modules 26–27:**
  Unlike `PALOMAR-2026-12-12-000048` (which works on an abstract Hilbert space without `SU(N)` gauge
  fields), `ARR-2026-2MF2AYPVBX9V5T7Y` v2 (abstract `OrdField` / finite-state matrices), and
  fixed-spacing strong-coupling formalizations (`ARR-2026-3D3MXHMDWF9XV8G8`), Sections 6,
  9, and 10 of `CenterNeutralClusterGap.lean`, `ContinuumMassGapBridge.lean`,
  `VolumeUniformClusterGap.lean`, `MultiTimeOSHilbert.lean`, and
  `ContinuumSpectralAndOctahedral.lean` isolate a concrete, purely gauge-invariant 4D `SU(N)`
  weak-coupling target directly on the Wilson Haar-Gibbs measure with **`huv_log` already
  discharged unconditionally** under $(m_k^2 \beta_k) / M_k \to 0$ (both for
  `zeroSliceCubicScalarPlaquette` and for the 48-element $O_h$-invariant clover
  `zeroSliceOctahedralScalarPlaquette`): proving
  `HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k) ⌈d_blk / a(β_k)⌉ (βseq k) q₀`
  (`hseq_slab` along the target sequence itself, or uniformly across **4D macroscopic physical tori**
  $M' a(\beta) \ge D_{\mathrm{time}} > d_{\mathrm{blk}}$ and
  $L'_1 a(\beta), L'_2 a(\beta), L'_3 a(\beta) \ge D_{\mathrm{phys}} > 0$ in `hmacro_4d_slab`,
  equivalently the interior-slab conditional-variance Poincaré floor
  `HasGaugeInvariantSlabConditionalVarianceFloor`) with a single $q_0 \in (0, 1)$ as $\beta \to \infty$
  (where pure-gauge zero modes are already eliminated at $\ell \ge 2$ by
  `blockFoldedTransfer_sub_pastGaugeProject_eq_zero`, and
  `exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio`
  remains **conditional** on `htemp_sched`, `hseq_slab`, `hhalf_ratio`, and auxiliary `huv_os` to
  extract a single common subsequence realizing a non-trivial continuum `OSQuotientSpace` on
  `Option ι` with `Γ none none 0 = 1`, exact self-adjoint operator-norm power law
  `‖T_n‖_op = ‖T_1‖_op^n`, and—within the quotient subspace `OSQuotientSpace hΓ` generated by the chosen finite channel family `Option ι`—the explicit four-term quotient spectral-gap vs. single-channel
  anchor effective-mass chain
  $0 < (-\ln q_0)/d_{\mathrm{blk}} \le \Delta_{\mathrm{OS}}(\delta) \le m_{\mathrm{gap}} \le 2(-\ln c_{\mathrm{half}})/\delta$),
  paired with a **positive-time single-lattice-step effective-mass ceiling**
  $e^{-K a(\beta_k)} C_k(m_k) \le C_k(m_k + 1)$ ($K \ge 0$, or macroscopic half-interval bound
  $c_{\mathrm{half}}\,C_k(\lfloor m_k / 2\rfloor) \le C_k(m_k)$ with $0 < c_{\mathrm{half}}$) at
  $t = m_k$ ($m_k a(\beta_k) \to \delta > 0$).

- **`BlockAxialHaarIntegrationAndEffectiveRGAction.lean` (Module #43 — Balaban Block-Axial Haar Gauge Elimination, Exact Wilson-Balaban Effective RG Action, Orthogonal UV-IR Conditional Variance Decomposition, and Zero-Momentum Glueball Step-Ratio Positivity)**:
  - Exact `15 + 4 + 45 = 64` block-axial link partition (`blockTreeProject`, `isCoarseBackboneLink`, `isUVChordLink`, `coarseBackboneEmbed`, `spliceCoarseBackbone`, `dressCoarseProlongation`), exact non-perturbative Haar elimination of all `15 prod_alpha M_alpha` intra-block spanning-tree links, and Fubini-Haar coarse-backbone x UV-fiber factorization (`blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination`).
  - Exact non-perturbative Wilson-Balaban effective RG Boltzmann weight and action (`effectiveRGBoltzmannWeight`, `effectiveRGAction`, `effectiveRGExpectation`, `effectiveRGConnectedCorrelator`), coarse `SU(N)^M` gauge & Euclidean time-shift symmetry, unbroken `Z_N` Polyakov confinement, and an explicit 45-stage translation-invariant block-axial plaquette DAG peeling all `45 prod_alpha M_alpha` UV chord links with zero periodic boundary surface loss to yield the two-sided `45(N^2 - 1)` Lie-dimensional coercive sandwich `(1/8) S_W(beta, V) + ((45(N^2 - 1)/2) ln beta - C_low(N)) |M| <= S_eff(beta, V) <= 4(1 + eta) S_W(beta, V) + ((45(N^2 - 1)/2) ln beta + C_up(N, eta)) |M|` (`effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich`).
  - Exact conditional RG fiber expectation & variance (`condRGExpectation`, `condRGVariance`), `L^2(mu_beta)` UV-IR orthogonality, non-perturbative UV-IR Law of Total Variance, and orthogonal even-time two-point correlator decomposition (`condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition`).
  - Multi-scale `k`-step `3(16^k - 1)` dyadic UV degree-of-freedom cascade eliminating comb-tree `O((ln beta)/L_3)` boundary surface loss down to the `k`-independent `3(N^2 - 1)` global toron topological count, exact periodic 3D clover-to-cubic zero-momentum identity, coarse effective-RG Osterwalder-Schrader spectral positivity & log-convexity inheritance, unconditional all-coupling (`beta > 0`) all-time strict positivity & monotone step-ratio hierarchy of `sliceZeroMomentumOctahedralClover 0`, and 576x-sharpened constructive (`exists beta_0`-free) `1 / (2592 N^2 beta^2)` susceptibility & `1 / (5184 N^2 beta^2)` positive-time correlator drop bounds (`dyadicEffectiveRGTower_degreeOfFreedom_cascade_and_zeroMomentum_glueball_positivity`).
- **`MultiscaleConditionalRGVarianceAndUVFiberCoercivity.lean` (Module #44 — Multi-Scale Conditional RG Variance Cascade, UV-Chord Glauber Coercivity & Two-Sided Glueball Sandwiches, and 4D-Volume-Uniform `O_{N, k}(1 / beta)` Macroscopic-Lag Correlator Approximation)**:
  - Exact non-Abelian backbone bridge `pureDecimatedGaugeConfig U ec = interScaleFluctuation U (coarseBackboneEmbed ec) * rgDecimatedGaugeConfig U ec` with quadratic `L^2(mu_beta)` decimation matching `<= (62370 N^2 stage1CancelRate N) / beta`, pure `45`-chord inter-scale fluctuation field `pureInterScaleFluctuation` reconstructing `blockAxialGaugeFix U` identically via `dressCoarseProlongation`, fiberwise & global `L^2(mu_beta)` Pythagorean variational principles, and constructive `O_N(1 / beta)` bounds `(C_F |S| 249480 N^2 stage1CancelRate N) / beta` on `effectiveRGExpectation beta (condRGVariance beta F)`, prolongation discrepancy, and even-time correlator error (`pureInterScaleFluctuation_backbone_bridge_and_condRGVariance_inv_beta_upper`).
  - Pointwise UV-chord invariance of `pureDecimatedGaugeConfig`, multi-link UV-chord Glauber orthogonal conditional-variance floor, universal UV-chord boundary coverage (`exists e in boundaryFinset p, isUVChordLink e = true` for every `p : Plaquette4D (2 * M)`), and constructive (`exists beta_0`-free) two-sided polynomial sandwiches for single `1 x 1` plaquettes (`(N^2 - 1) / (1152 N^2 beta^2) <= ... <= (3991680 N stage1CancelRate N) / beta`), `S_3`-cubic clovers (`(N^2 - 1) / (10368 N^2 beta^2)`), `O_h`-octahedral clovers (`(N^2 - 1) / (165888 N^2 beta^2)`), and the **4D-volume-uniform (`M`-independent)** floor `(N^2 - 1) / (2592 N^2 beta^2)` on `effectiveRGExpectation beta (condRGVariance beta (sliceZeroMomentumOctahedralClover 0))` (`condRGVariance_uvChord_glauber_coercivity_and_twoSided_glueball_sandwich`).
  - Arbitrary-depth `k`-scale cast-free Wilson-Balaban effective-RG martingale tower (`rgScaleLattice`, `instNeZeroRGScaleLattice`, `pureRGDecimate`, `prolongRGScale`, `weightedExpectation`, `weightedVariance`, `weightedConnectedCorrelator`, `rgPushWeight`, `rgWeightedCondExpectation`, `rgWeightedCondVariance`, `iteratedPushWeight`, `iteratedCondExpectation`, `iteratedExpectedUVVarianceSum`), `k`-scale Tower Law, `L^2(mu_w)` orthogonality, `k`-scale Martingale Law of Total Variance, `k`-scale Pythagorean Variational Identity, and macroscopic-lag (`2^k * tau`) orthogonal temporal correlator split & UV bound (`multiscaleEffectiveRG_martingale_variance_and_correlator_cascade`).
  - Color-independent `4^k` pure-decimation Wilson action stability `wilsonAction beta (pureRGDecimate k U) <= 4^k * wilsonAction beta U` via `2 x 2` non-Abelian surface-lasso tile factorization, multi-scale block-axial gauge telescope `multiscaleBlockAxialGaugeFix k` (`embedRGScaleSite`, `multiscaleCornerHolonomy`), all-coupling (`beta > 0`) global `((64^k - 1) / 63)` & `2^k`-sublattice `((8^k - 1) / 7)` UV coercivity, and **4D-volume-uniform (`M`-independent)** constructive `O_{N, k}(1 / beta)` bound `B_k = (C_F |S| 152534016 * 16^k * ((8^k - 1) / 7) N^2 stage1CancelRate N) / beta` on `iteratedExpectedUVVarianceSum k (boltzmannWeight beta) F`, `k`-scale prolongation discrepancy, and `|sliceConnectedCorrelator N (rgScaleLattice k M) beta F (2^k * tau) - weightedConnectedCorrelator ... tau|` uniformly across all `k : Nat` and all `tau : Nat` (`multiscaleCondRGVariance_volumeFree_inv_beta_decay_and_correlator_approximation`).
- **`QuadraticRGVarianceAndEffectiveOSCorrelator.lean` (Module #45 — Quadratic Plaquette Curvature RG Scaling `Theta_{N, k}(1 / beta^2)`, All-Scale Effective-RG Osterwalder-Schrader Spectral Positivity & Perimeter Variance Growth, and Macroscopic-Slab Collar / Step-Ratio Bridges)**:
  - Rung-by-rung non-negative UV variance cascade (`rgRungUVVariance`, `sum_{r < k} rgRungUVVariance k r w F = iteratedExpectedUVVarianceSum k w F`, `effectiveRGExpectation beta (condRGVariance beta F) <= iteratedExpectedUVVarianceSum (k + 1) (boltzmannWeight beta) F`), exact quadratic unitary trace curvature `Re Tr(g) / N = 1 - ||g - I_N||_F^2 / (2 N)` (`(Re Tr(g_1)/N - Re Tr(g_2)/N)^2 <= (||g_1 - I_N||_F^4 + ||g_2 - I_N||_F^4) / (4 N^2)`), `k`-scale prolongation plaquette dichotomy & `4^k` action scaling, and **sharp 4D-volume-uniform (`M`-independent) `Theta_{N, k}(1 / beta^2)`** two-sided sandwiches across all `k >= 1` (`U2_k = (72 (1 + 256^k) exp(c_1(N)/6)) / beta^2`, cancelling `N^2` completely!) matching the `Omega_N(1 / beta^2)` UV-chord Glauber floors for single `1 x 1` plaquettes, `zeroSliceSpatialPlaquette x`, `zeroSliceCubicScalarPlaquette x`, `zeroSliceOctahedralScalarPlaquette x`, and `sliceZeroMomentumOctahedralClover 0`, plus `|C_F(2^k * tau) - C^{w_k}_{E_k}(tau)| <= U2_k` across all `tau : Nat` (`quadraticPlaquetteCurvature_and_sharp_inv_beta_sq_multiscale_condRGVariance`).
  - All-scale (`forall k : Nat`) zero-slice spatial decimation pullback (`IsZeroSliceSpatialObservable (O o pureRGDecimate k)`) and exact non-Abelian `2^k x 2^k` rectangular Wilson-loop identity `Re Tr(plaquetteHolonomy (pureRGDecimate k U) pc) / N = planarRectWilsonLoopRe (embedRGScaleSite k pc.1.1) pc.1.2.1 pc.1.2.2 (2^k) (2^k) U`, all-scale coarse effective-RG OS spectral positivity, periodic mirror symmetry, unit-coarse-step (`Delta tau = 1`, fine lag `2^k`) three-point log-convexity, half-torus monotonicity, midpoint turnaround, and consecutive step-ratio hierarchy on `iteratedPushWeight k (boltzmannWeight beta)`, plus constructive (`beta >= constructiveMultiscaleThreshold N k`) coarse alignment `1 / 2 <= <P_y>_{w_k}`, positive-time drop `((2^k + (2^k - 1)) : Real) * ((N^2 - 1) / (2304 N^2 beta^2)) <= C^{w_k}_{P_y}(0) - C^{w_k}_{P_y}(tau)`, and perimeter-growing two-sided variance sandwich `... <= Var_{w_k}(P_y) <= (72 * 256^k exp(c_1(N)/6)) / beta^2` (`multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth`).
  - Quarter-torus (`M 0 = 4`, `rgScaleLattice k M 0 = 4 * 2^k`, `1 <= k`) macroscopic `2^k`-rung `blockFoldedTransfer (2 * 2^k) 0 beta r F` 3D spatial collar UV-IR variance-loss decomposition into `(Var_{w_k}(E_k) - C^{w_k}_{E_k}(2)) + (iteratedExpectedUVVarianceSum k w0 F - C_{F_UV}(2^k * 2))` (`0 <= UV term <= 2 * iteratedExpectedUVVarianceSum k w0 F`) and constructive `Omega_N(2^k / beta^2)` `2^k`-rung collar fluctuation for `P_y o pureRGDecimate k`, together with equal-time `O_N(1 / beta^2)` variance ceilings `C_F(0) <= (72 exp(c_1(N)/6)) / beta^2` and exact `beta^2`-cancelled **`beta`-independent** macroscopic-lag single-step & `s`-step effective-mass floors `exp(-ln(C_var_ub / c_IR) / (2^k tau)) <= C_F(2^k tau + 1) / C_F(2^k tau) <= 1` whenever `C_uv_ub + c_IR <= beta^2 C^{w_k}_{E_k}(tau)` (`1 <= tau < M_0`, `0 < c_IR`), instantiated unconditionally for `zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`, `zeroSliceOctahedralScalarPlaquette`, and `sliceZeroMomentumOctahedralClover 0` (`multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge`).
- **`CoarseEffectiveRGCorrelatorFloorAndStepRatioBridge.lean` (Module #46 — Direct Coarse-Scale Effective-RG Temporal Correlator Polynomial Lower Bounds, Arbitrary-Size Rectangular Wilson-Loop Sharp Perimeter Bochner Survival, and `L^2(w_k)` Covariance Projection)**:
  - Arbitrary-size `R x T` spatial rectangular Wilson loop sharp `2 N^2 (R + T)`-degree Bochner-Fourier inequality `(C_{W_{R x T}}(0))^2 <= rectLoopSharpPolyConst N R T * beta ^ (2 N^2 (R + T)) * C_{W_{R x T}}(1)` (`rectLoopRestConst`, `rectLoopSharpPolyConst`, `2 <= beta`, `Real.log beta <= L 3`), expanding `W_{R x T}` along its `2(R + T)` pairwise-distinct `t = 0` spatial perimeter links into distinct-crossing-plaquette `SU(N)` matrix-entry monomials and bounding `restPair S beta 1 1` by `exp((21(4R + 3)(4T + 3)/16) stage1CancelRate N)` via 4D chessboard Peierls concentration on box `![2, R + 1, T + 1, 1]`, paired with constructive all-time (`0 <= tau <= M 0`) polynomial correlator survival and consecutive step-ratio floors (`planarRectWilsonLoopRe_sharp_perimeter_bochner_and_allTime_correlator_survival`).
  - Direct **4D-volume-uniform (`M`-independent)** constructive (`exists beta_0`-free) polynomial lower bounds on the coarse effective-RG temporal correlators `weightedConnectedCorrelator (iteratedPushWeight k (boltzmannWeight beta)) (zeroSliceSpatialPlaquette y) tau` (`coarsePlaqSharpPolyConst`, `coarsePlaqVarianceConst`) across **all** dyadic scale depths `k : Nat` and **all** coarse Euclidean times `0 <= tau <= M 0` (via coarse periodic reflection `min tau (M 0 - tau) <= M_half 0`), strict all-time positivity `0 < C_c tau` (`forall tau : Nat`), consecutive coarse step-ratio sandwiches `r_coarse <= C_c(tau + 1) / C_c(tau) <= 1` (`0 <= tau < M_half 0`), logarithmic coarse effective-mass ceilings, and **unconditional closed-loop macroscopic-lag (`2^k * tau`) single-step & `s`-step fine ratio lower bounds** discharging `c_IR` directly inside Module #45's `beta^2`-cancelled step-ratio bridge (`coarseEffectiveRG_correlator_allTime_poly_lower_and_stepRatio_bounds`).
  - Exact `k`-scale `L^2(w_k)` fine-to-coarse covariance projection identity `weightedExpectation wk ((E_k - <E_k>_{w_k}) (G - <G>_{w_k})) = wilsonCovariance N (rgScaleLattice k M) beta F (G o pureRGDecimate k)`, Cauchy-Schwarz coarse variance projection floor `(Cov_beta(F, G o pureRGDecimate k))^2 <= Var_{w_k}(E_k) * Var_{w_k}(G)`, and quantitative `O_{N, k}(1 / beta^2)` (`U2_k = (72(1 + 256^k) exp(c_1(N)/6)) / beta^2`) two-sided coarse temporal correlator envelopes across arbitrary fine plaquettes and all four canonical `0^{++}` glueball channels (`iteratedCondExpectation_covariance_projection_and_coarseCorrelator_floors`).
- **`CoarseZeroMomentumGlueballSusceptibilityAndCollarCoercivity.lean` (Module #47 — 4D-Volume-Uniform `Omega_N(2^k / beta^2)` Coarse Zero-Momentum `0^{++}` Glueball Susceptibility, Four-Edge Rectangular Wilson-Loop Casimir Covariance, Quarter-Torus `2^k`-Rung 3D Collar Coercivity, and All-Scale Weak-Coupling All-Time Strict Positivity)**:
  - Orientation-reversal holonomy inversion `planarRectLoopHolonomy x_0 nu mu T R U = (planarRectLoopHolonomy x_0 mu nu R T U)^{-1}`, symmetric all-four-edge `HasSingleLinkCasimirEigen` (`-((N^2 - 1) / N)`) on `planarRectWilsonLoopRe x_0 mu nu R T`, general `C^2` Dyson-Schwinger Casimir-kernel covariance `wilsonCovariance N L beta F (dsCasimirKernel beta e_0) = c * wilsonExpectation N L beta F`, and constructive all-plane (`mu < nu`) `2^k x 2^k` alignment `1 / 2 <= <W>_{beta}` & quadratic concentration `<(W - 1)^2>_{beta} <= (2 * 256^k * exp(stage1CancelRate N)) / beta^2` (`planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance`).
  - Exact axis-`1` coarse-backbone 4-plaquette Dyson-Schwinger Casimir covariance of `O_zm o pureRGDecimate k` (`O_zm := sliceZeroMomentumOctahedralClover 0`), mod-`2` sublattice plaquette disjointness across all `2^k (M_1 M_2 M_3)` fine backbone links (`1 <= k`, plus even-`(x_2, x_3)` checkerboard at `k = 0`), **4D-volume-uniform (`M`-independent) `Omega_N(2^k / beta^2)`** positive-time correlator drops `((2 : Real)^k) ((N^2 - 1) / (1296 N^2 beta^2)) <= C^{w_k}_{O_zm}(0) - C^{w_k}_{O_zm}(tau)` (`1 <= k`, `1 / 5184` across all `k : Nat`), equal-time variance & susceptibility lower bounds, finite-volume `O_N((M_1 M_2 M_3) 256^k / beta^2)` variance ceiling, `chi_max`-conditional **`beta^2`-cancelled** (`beta`-independent) multiplicative contraction, and quarter-torus (`M 0 = 4`, `1 <= k`) `2^k`-rung 3D slab collar fluctuation bounds (`coarseZeroMomentumGlueball_2pow_susceptibility_and_collarCoercivity`).
  - All-scale (`forall k : Nat`), all-coupling (`forall beta : Real`) non-constancy & equal-time variance positivity of `O_zm o pureRGDecimate k`, weak-coupling (`2 <= beta`) square-free `SU(N)` matrix-entry monomial Bochner proof of `0 < sliceConnectedCorrelator N (rgScaleLattice k M) beta (O_zm o pureRGDecimate k) 1` and **all-time strict positivity `0 < weightedConnectedCorrelator wk O_zm tau` (`forall k, tau : Nat`)**, unconditional OS midpoint turnaround & consecutive step-ratio monotonicity, and strict coarse effective-RG `0^{++}` glueball mass `0 < -Real.log (C_c 1 / C_c 0)` (`0 < C_c 1 / C_c 0 < 1`: `coarseZeroMomentumGlueball_allScale_weakCoupling_allTime_positivity_and_hierarchy`).
- **`OctahedralRGSymmetryAndMultiscaleContinuumBridge.lean` (Module #48 — Full 96-Element `O_h x Z_2^{(C)}` (`A_1^{++}`) & 4D Hypercubic `S_4` Multi-Scale RG Equivariance, Coarse Octahedral `0^{++}` Glueball `Omega_N(2^k / beta^2)` Coercivity & All-Time Polynomial Survival, and `huv_log`-Free Dyadic Effective-RG Continuum Mass-Gap Bridge)**:
  - Cast-free 4D torus reindexing isomorphism `reindexSite` / `reindexGaugeConfig` (`spIsoTorus_eq_rgScaleLattice`, `spIsoPureRGDecimate k`, `permuteDim_rgScaleLattice`), exact all-scale (`forall k : Nat`) equivariance of `pureRGDecimate k`, `iteratedPushWeight k (boltzmannWeight beta)`, and `iteratedCondExpectation k (boltzmannWeight beta)` under charge conjugation `chargeConjConfig` (with `prolongRGScale k`), all three spatial coordinate reflections `spatialReflectConfig i` (`i : Fin 3`, via non-Abelian link-order reversal `(U_0 U_1)^{-1} = U_1^{-1} U_0^{-1}`), all `24` 4D hypercubic permutations `pullPermute N _ sigma`, and all `96` elements of `OctahedralChargeGroup96 = O_h x Z_2^{(C)}` on `spIsoTorus` (**exact `A_1^{++}` (`0^{++}`) quantum-number preservation along the `k`-step conditional RG projection `F |-> E_k`**), plus strict `L^2(w_k)` superselection orthogonality `weightedExpectation wk G = 0` and `weightedCovariance wk F (G o timeShiftConfig tau) = 0` (`weightedCovariance`) between `C = +1` and `C = -1` coarse sectors across all `k, tau : Nat` (`multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry`).
  - Exact axis-`1` coarse-backbone Dyson-Schwinger Casimir covariance for `zeroSliceCubicScalarPlaquette y o pureRGDecimate k` (`2` incident `2^k x 2^k` loops) and 96-element `A_1^{++}` `zeroSliceOctahedralScalarPlaquette y o pureRGDecimate k` (`4` incident `2^k x 2^k` loops) across `2^k` pairwise plaquette-disjoint collinear fine links (**zero checkerboard loss for all `k : Nat`**), 4D-volume-uniform (`M`-independent) `Omega_N(2^k / beta^2)` positive-time correlator drops & two-sided perimeter-vs-surface variance sandwiches (`coarseCubicGlueballVarianceConst`, `coarseOctahedralGlueballVarianceConst`; `8x` sharper at `k = 0` than single-link clover bounds), **`Real.log beta <= L`-free** multi-loop localized spatial-box Bochner-Fourier polynomial transfer (`coarseCubicGlueballPolyConst`, `coarseCubicGlueballPolyDeg`, `coarseOctahedralGlueballPolyConst`, `coarseOctahedralGlueballPolyDeg`), all-time (`0 <= tau <= M_half 0`, `0 <= tau <= M 0`, and `forall tau : Nat`) polynomial survival & strict positivity (`2 <= beta`), and closed-loop unconditional macroscopic-lag (`2^k * tau`) fine step-ratio bounds (`coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival`).
  - Computable binary floor logarithm `dyadicFloorLog2` and canonical physical dyadic RG scale selector `dyadicPhysicalRGScale d_RG a = dyadicFloorLog2 (Nat.floor (d_RG / a))` (`d_RG / 2 < (2^k : Real) * a <= d_RG` for `0 < a <= d_RG`, `dyadicPhysicalRGScale d_RG a_n -> +infty` as `beta_n -> +infty`), coarse effective-RG 3-point OS log-convex midpoint-to-all-time exponential upgrade (`C^{w_k}_O(M_0) <= q_RG^{M_0} Var_{w_k}(O) => forall tau <= M_0, C^{w_k}_O(tau) <= q_RG^tau Var_{w_k}(O)`), and **`huv_log`-free, `htemp_log_sched`-free, `hsingle_step`-free Multi-Scale Effective-RG to `A_1^{++}`-Certified Continuous-Time Continuum Mass-Gap Bridge** with sharp factor-2-free Lipschitz constant `(-ln c_step) / delta_RG` and mesh-independent physical mass gap `0 < (-ln q_RG) / d_RG <= (-ln q_RG) / delta_RG <= m_gap <= (-ln c_step) / delta_RG <= (2 (-ln c_step)) / d_RG` for both macroscopic physical-scale `O_oct o spIsoPureRGDecimate k_n` (requiring only coarse unit-step survival `c_RG` and single-point coarse midpoint decay `q_RG^{M0_n}`) and microscopic `1 x 1` `zeroSliceOctahedralScalarPlaquette 0` via `E_eff n` (`dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge`).
- **`CoarseEffectiveRGSusceptibilityAndOSQuotientBridge.lean` (Module #49 — Coarse Effective-RG 4D/3D Spacetime Susceptibility, Mass-Tilted Susceptibility `<->` Exponential Clustering Equivalence, Spatial-Direction Coarse OS Positivity, `V3_c`-Free Zero-Momentum `0^{++}` Glueball Contraction, and Unshifted-`delta_RG` Multi-Channel `OSQuotientSpace` Continuum Mass-Gap Bridge)**:
  - Exact all-scale (`forall k : Nat`) 4D periodic lattice translation (`configTranslate z`, `z : Site4D M`) equivariance of `pureRGDecimate k`, `iteratedPushWeight k (boltzmannWeight beta)`, and `iteratedCondExpectation k (boltzmannWeight beta)`, exact 4D-to-3D coarse temporal susceptibility identity `coarseTemporalSusceptibility wk O = sum_{tau < M 0} C^{w_k}_O(tau)` (`coarseTimeSumObservable`) and reflection-folded decomposition `C_c 0 + C_c M_0 + 2 sum_{1 <= tau < M_0} C_c tau`, sharp periodic Cosh/Sinh ceiling `<= ((1 + q_RG)/(1 - q_RG)) Var_{w_k}(O)` from single-point midpoint decay, converse Markov-OS algebraic decay `C_c tau <= (Xi_RG / (2 tau)) Var_{w_k}(O)` (`1 <= tau <= M_0`), **exact two-way (`<->`) equivalence** along `M_{0,n} -> +infty` between uniform exponential coarse midpoint decay and uniform finite mass-tilted coarse RG susceptibility (`coarseMassTiltedSusceptibility`), and spatial-direction (`mu : Fin 4`) coarse effective-RG OS reflection positivity, 3-point spatial log-convexity, and 4D hypercubic isotropy (`weightedAxisConnectedCorrelator`, `coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence`).
  - Universal (`m`- and `M`-independent) periodic 1D and 3D `L^1` torus geometric-sum inequalities `sum_u q^{torusAxisDist u} <= (1 + q)/(1 - q)` and `sum_z q^{torusSpatialL1Dist z} <= ((1 + q)/(1 - q))^3` (`torusAxisDist`, `torusSpatialL1Dist`, `0 <= q < 1`), exact all-scale (`forall k, tau : Nat`) 3D spatial and 4D spacetime two-point covariance decompositions for `sliceZeroMomentumOctahedralClover 0`, unconditional constructive `Omega_N(2^k / beta^2)` 4D-volume-uniform lower bounds on both 3D spatial and 4D spacetime coarse `0^{++}` susceptibilities, and **closed-form `V3_c`-free (`M`-independent), `beta`-independent multiplicative positive-time contraction** and positive unit-step logarithmic decay floor under equal-time spatial clustering (`coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction`).
  - **Unshifted-`delta_RG in [d_RG / 2, d_RG]`, factor-2-free, `huv_log`-free, `htemp_sched`-free, `hsingle_step`-free, `huv_os`-free Multi-Channel `OSQuotientSpace hGamma` + Continuous-Time `H_cont` Physical-Scale RG Continuum Mass-Gap Bridge**: shifts arbitrary finite families `iota` of zero-slice gauge-invariant coarse RG channels into positive Euclidean time by `2^{k_n - 1}` (`2 * 2^{k_n - 1} = 2^{k_n}` for `k_n >= 1`, cancelling `2^{k_n}` identically in `huv_os`), proving exact continuous-time-to-Hilbert-space unification `Gamma none none r = H_cont (r * delta_RG)` (`Gamma none none 0 = 1`, `c_RG <= Gamma none none 1`), unit-prefactor multi-channel decay `|Gamma o1 o2 r| <= q_RG^r`, exact `C = +1` vs. `C = -1` Hilbert-space superselection orthogonality in `OSQuotientSpace hGamma`, `c_RG <= osQuotientShiftOpNorm hGamma hbd 1 <= q_RG < 1`, and unified spectral-gap sandwich `0 < (-ln q_RG) / d_RG <= (-ln q_RG) / delta_RG <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= (-ln c_RG) / delta_RG`, together with the **lossless `Xi_exp`-free mass-tilted coarse RG susceptibility master corollary** `0 < mu_RG / d_RG <= mu_RG / delta_RG <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= (-ln c_RG) / delta_RG` (`dyadicPhysicalRGScale_susceptibility_and_osQuotient_continuum_massGap_bridge`).
- **`PhysicalScaleRGCollarContractionAndDimensionalTransmutation.lean` (Module #50 — Two-Loop Asymptotic-Freedom RG Scale-Depth & Perturbative Anti-Screening, Physical-Block 3D Collar-to-Coarse Contraction & Transverse Spacetime Isotropy, and `c_RG`-Free Multi-Channel `OSQuotientSpace` Continuum Mass-Gap & Non-Triviality Equivalence)**:
  - Exact dyadic physical-scale additivity `dyadicPhysicalRGScale (2^m * d_RG) a = dyadicPhysicalRGScale d_RG a + m` (`0 < a <= d_RG`), closed-form logarithm of `twoLoopLatticeSpacing N Lambda_L beta`, non-asymptotic two-sided two-loop RG running-step & dimensional-transmutation exponential block-factor sandwiches, asymptotic-freedom linear RG running slope `lim_{beta -> +infty} k_phys(beta) / beta = 12 pi^2 / (11 N^2 ln 2) > 0`, computable UV perturbative RG horizon `uvPerturbativeRGScale N beta` (`forall r <= r_UV, constructiveMultiscaleThreshold N r <= beta`, logarithmic growth `1 / (4 ln 2)`, dimensional-transmutation scale separation `r_UV(beta) / k_phys(beta) -> 0`), and **unconditional (`beta`-only, 4D-volume-uniform) `Omega_N(beta^{-7/4})` variance, positive-time drop, and 4D temporal susceptibility lower bounds** for `zeroSliceOctahedralScalarPlaquette` and `sliceZeroMomentumOctahedralClover 0` (`beta^2 Var_{w_{r_UV(beta)}}(O_{0^{++}}) >= c_anti(N) beta^{1/4} -> +infty`: `asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening`).
  - Coarse effective-RG spatial-boundary-collar covariance contraction `HasCoarseSpatialBoundaryCovarianceDecay` and planar spatial clover `zeroSlicePlanarSpatialClover`, exact coarse-to-fine collar & folded-past link support pullback along `pureRGDecimate k`, equivalence/implication from physical-block (`2^k`) `HasSpatialCollarConditionalVarianceFloor` (`1 <= k`, `0 < q_RG < 1`) to step-by-step & antipodal `(0, M_0)` coarse collar contraction, universal all-channel coarse exponential clustering `C^{w_k}_O(tau) <= q_RG^tau Var_{w_k}(O)` & finite temporal/mass-tilted susceptibilities, and simultaneous microscopic `1 x 1` fine-lattice even-time exponential clustering (plus converse sufficiency of single-pair antipodal `(0, M_0)` coarse collar contraction), together with all-lag (`forall k, tau : Nat`) coarse OS positive-semidefinite bilinear Cauchy-Schwarz, unit-prefactor planar dominance `C^{w_k}_{O_oct(0)}(tau) <= C^{w_k}_{O23(0)}(tau)`, and 4D-symmetric `Equiv.swap 0 1` equal-time 3D spatial dominance of `O_oct(0)` by `weightedAxisConnectedCorrelator wk 1 (O23 0)` (`coarseEffectiveRG_physicalBlockCollar_and_transverseIsotropy_reduction`).
  - **Single-input (`c_RG`-free & per-channel-hypothesis-free) variance-normalized multi-channel `OSQuotientSpace hGamma` construction** (`Z_var n o = (Var_{w_{k_n}}(O_ext n o))^{-1/2}`) from physical-block 3D spatial-collar contraction alone (`|Gamma o1 o2 r| <= q_RG^(r + 1)`, `(Gamma o o 0)^(r + 1) <= Gamma o o r`, `osQuotientNormSq hGamma (osChannelClass hGamma o) = Gamma o o 0`, `C = +1` vs. `C = -1` superselection orthogonality, `osQuotientShiftOpNorm hGamma hbd 1 <= q_RG < 1`, and simultaneous physical-unit microscopic `1 x 1` fine-lattice exponential decay at rate `(-ln q_RG) / d_RG > 0`), **exact 3-way continuum `0^{++}` non-triviality equivalence (`<->`)** `osChannelClass hGamma none != 0 <-> 0 < Gamma none none 0 <-> exists c_RG > 0, eventually c_RG Var_{w_{k_{phi(j)}}}(O_oct) <= C^{w_{k_{phi(j)}}}_{O_oct}(1)`, automatic all-sector spectral-gap sandwich `0 < (-ln q_RG) / d_RG <= (-ln q_RG) / delta_RG <= osQuotientSpectralGap hGamma hbd delta_RG <= (-ln (Gamma o o 0)) / delta_RG <= (2 (-ln (Gamma o o 0))) / d_RG` whenever any channel `osChannelClass hGamma o != 0` survives, and per-channel-hypothesis-free continuous-time `H_cont` + `OSQuotientSpace` unification (`physicalScaleCollar_varianceNormalized_osQuotient_and_nontriviality_iff`).
- **`MultiscaleRGSemigroupAndCylinderWallSmoothness.lean` (Module #51 — Multi-Scale RG Semigroup Composition, Sub-Horizon UV Convergence & Anti-Screening, Non-Abelian 3D Cylinder-Wall Loop Smoothness, and Inter-Scale Collar Continuum Mass-Gap Bridge)**:
  - Exact `(m + r)` multi-scale Wilson-Balaban RG semigroup composition (`rgScaleLattice_add`, `pureRGDecimate`, `prolongRGScale`, `iteratedPushWeight`), zero-loss UV pushforward of physical-scale observables, and sub-horizon UV convergence (`6 / beta -> 0`) + simultaneous `Omega_N(beta^{-15/8})` anti-screening at `halfUVPerturbativeRGScale` (`multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence`).
  - Non-Abelian 3D cylinder-wall Wilson-loop curvature bound (`temporalWallPlaquette`), `4^k`-sharpened `N^2`-cancelled `4608 * 64^k * exp(c_1(N) / 6) / beta^2` single-fine-step `L^2(mu_beta)` loop smoothness, exact coarse temporal Dirichlet identity (`coarseUnitStepDirichletEnergy`), and two-sided dyadic subdivision survival sandwich (`cylinderWall_loopSmoothness_and_dyadicSubdivision_survival_sandwich`).
  - Inter-scale coarse collar pushforward & exponential amplification (`r_n -> k_n`) and unified intermediate-scale collar + Dirichlet-smoothness continuum mass-gap bridge closing the factor-2-free, `d_RG`-free, `delta_RG`-free sandwich `0 < gamma_phys <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= K_phys` (`interScale_collarAmplification_and_dirichletSmoothness_continuum_massGap_bridge`).
- **`ConstructiveIntermediateDirichletAndCollarCoercivity.lean` (Module #52 — Constructive Intermediate-Scale Coarse Temporal Dirichlet Smoothness, Fine-Collar Amplification, `beta`-Free Conditional-Variance Ratio Coercivity, and Static-Variance Continuum Mass-Gap Bridge)**:
  - Multi-step `L^2(mu_beta)` Euclidean temporal telescoping `E_beta[(F - F o timeShiftConfig T)^2] <= T^2 * E_beta[(F - F o timeShiftConfig 1)^2]`, constructive `4^m`-sharpened (`(4608 * 64^m * 256^r * exp(c_1(N)/6)) / beta^2`) intermediate-scale coarse Dirichlet energy ceiling across all `(m, r : Nat)`, unconditional two-sided `Omega_N(2^r / beta^2) <= coarseUnitStepDirichletEnergy w_r O <= O_N(256^r / beta^2)` sandwiches across all four canonical `0^{++}` observables, and **color-free (`N`-independent)** `384 / beta -> 0` (`(384 * 64^m) / beta`) sub-horizon ceiling + simultaneous `Omega_N(beta^{-15/8})` floor at `halfUVPerturbativeRGScale` (`constructiveIntermediateScale_dirichletSmoothness_and_subHorizon_sandwich`).
  - Exact `w_0 = boltzmannWeight beta` boundary-covariance equivalence, upward `q`-monotonicity, zero-loss amplification of **fine-lattice** `HasSpatialCollarConditionalVarianceFloor` from intermediate dyadic thickness `2^r` (`1 <= r <= k`) to physical thickness `2^k` (`q_r |-> q_r^{2^{k - r}}`) yielding simultaneous factor-2-free, `d_RG`-free physical-rate `gamma_phys` clustering on both coarse `(M, w_k)` and microscopic `1 x 1` fine-lattice `(rgScaleLattice k M, beta)` observables, Pythagorean `ell`-monotonicity across all collar thicknesses `1 <= ell <= Mfine`, and unconditional **`beta`-independent (`e^{-12 beta}`-free, `beta^{-2}`-cancelled), 4D-volume-uniform** conditional-variance ratio floors `(1 - q(N, k)^2) Var_beta(F) <= E_beta[(F - blockFoldedTransfer (2^k M_half 0) 0 beta ell F)^2]` (`0 < q(N, k) < 1`) across all `1 <= ell <= 2^k M_half 0` for pulled-back `P_sp`, `O_cub`, and `O_oct` (`spatialPlaquetteCollarContractionFactor`, `cubicGlueballCollarContractionFactor`, `octahedralGlueballCollarContractionFactor`, `intermediateScale_fineCollar_amplification_and_betaFree_varianceRatio_coercivity`).
  - Automatic 2-loop asymptotic-freedom discharges (`M0_seq -> +infty`, `Ms_seq -> +infty`, `ln beta_n <= L_{k_n, i}`) and **complete elimination of dynamic/time-shifted correlator hypotheses** (`coarseUnitStepDirichletEnergy`, `c_RG`, `hsingle_step`) in favor of intermediate-scale fine-lattice `HasSpatialCollarConditionalVarianceFloor` (`1 <= r_n <= k_n`) and a **purely static equal-time (`t = 0`) coarse `0^{++}` variance floor** `staticGlueballVarianceDirichletFloor N k_n 0 K_phys a_n beta_n <= Var_{w_{k_n}}(O_{0^{++}})` sitting exponentially (`O_N(128^{k_n} / beta_n^2) << O_N(256^{k_n} / beta_n^2)`, headroom ratio `((K_phys d_RG exp((5/6) c_1(N))) / 2304) * 2^{k_n} -> +infty`) inside the constructive variance envelope, closing `osChannelClass hGamma none != 0` and `0 < gamma_phys <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= K_phys` (`staticVarianceAndIntermediateFineCollar_continuum_massGap_bridge`).
- **`MultiSiteCollarCoercivityAndStaticVarianceAmplification.lean` (Module #53 — Direct-Trace Stokes-Area-Free Loop Smoothness, Multi-Spoke Static Coarse Variance Amplification, Multi-Site & Joint Two-Slice `beta`-Free Collar Coercivity with Schur `|S|`-Free Spatial Clustering, and Sharpened `8^k / beta` Static-Variance Continuum Mass-Gap Bridge)**:
  - Universal matrix trace-Frobenius inequality `(X.trace.re / N - Y.trace.re / N)^2 <= frobNormSq (X - Y) / N` (bypassing temporal-wall Stokes area factors at physical IR block scales), Stokes-area-free `N`-cancelled `(96 * (R^2 + S^2) * exp(c_1(N)/6)) / beta` single-fine-step loop smoothness and unified UV-IR `min ((4608 * 64^m * 256^r * exp(c_1(N)/6)) / beta^2) ((192 * 4^m * 16^r * exp(c_1(N)/6)) / beta)` intermediate-scale coarse temporal Dirichlet envelope, arbitrary-torus (`forall alpha, 2 <= M alpha`) structural 4-edge static variance floor, and full 4-edge (`4 * (2^k - 2)` disjoint links), 3-spoke cubic (`3 * (2^k - 1)` disjoint links), and 6-spoke 3D octahedral (`6 * (2^k - 1)` disjoint links) **`2x`, `3x`, and `6x` sharpened static coarse variance floors and `beta`-independent `blockFoldedTransfer` contraction factors** across all `1 <= ell <= 2^k M_half 0` (`sharpenedSpatialPlaquetteCollarContractionFactor`, `sharpenedCubicGlueballCollarContractionFactor`, `sharpenedOctahedralGlueballCollarContractionFactor`, `directTraceCylinderWall_and_multiSpoke_staticVariance_amplification`).
  - Periodic `L^infty`-separated coarse sublattices (`IsCoarseLInfSeparated d S`, explicit `d`-spaced sublattice witness of cardinality `(M 1 / d) * (M 2 / d) * (M 3 / d)`), sign-cancellation-free **arbitrary-coefficient (`forall c_0`, `forall c_plus c_minus`) multi-site single-slice (`k_0 = 0`) and joint two-slice (`1 <= k_0 < Mfine`, `{x_0 = k_0, x_0 = 2 Mfine - k_0}` inside `IsFoldedBoundarySpatialLink Mfine k_0`)** orthogonal sum-of-squares `blockFoldedTransfer` fluctuation lower bounds and `(M, beta, k_0, ell, c_plus, c_minus)`-independent variance-ratio floor `multiSiteTwoSliceCollarContractionFactor N r S.card`, plus the **`|S|`-independent, 4D-volume-uniform Schur `ell^2 -> ell^2` spatial-clustering upgrade** replacing `S.card` by the finite 3D geometric factor `((1 + q_sp) / (1 - q_sp))^3` (`schurClusteredTwoSliceCollarContractionFactor`, `multiSiteAndTwoSliceCollar_betaFree_varianceRatio_and_schurClustering`).
  - **Unified UV-IR equal-time (`t = 0`) static variance threshold `sharpenedStaticGlueballVarianceFloor`** (`min` of the Stokes-curvature `O_N(128^{k_n} / beta_n^2)` and direct-trace `O_N(8^{k_n} / beta_n)` floors, bounded at `r' = 0` by `V_sharp_floor n = (192 * 8^{k_n} * exp(c_1(N)/6)) / (K_phys * d_RG * beta_n)`), proving an exponential **`24 * 16^{k_n} / beta_n -> +infty` reduction** relative to Module #52's threshold (`~ beta_n^3 e^{c beta_n}`) and an exponential **`Omega_N(32^{k_n} / beta_n) -> +infty` headroom** (`~ beta_n^4 e^{2 c beta_n}`) beneath the constructive variance ceiling `V_ceil n`, while closing `osChannelClass hGamma none != 0` and the full 96-element `O_h x Z_2^C`-invariant `H_cont` + multi-channel `OSQuotientSpace hGamma` continuum mass-gap sandwich `0 < gamma_phys <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= K_phys` (`sharpened8PowStaticVariance_and_fineCollar_continuum_massGap_bridge`).

**Independent Open Obstacles Remaining for the 4D Yang–Mills Continuum Millennium Problem:**
While `exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes` proves **unconditional
subsequential existence** of a normalized Stieltjes/double-Hankel-positive fixed-$\delta$
positive-time single-observable continuum correlator $H : \mathbb{N} \to [0, 1]$ ($H(0) = 1$,
`Antitone H`) along every scaling sequence $\beta_k \to \infty$, and
`tendsto_cubicPlaquette_uvContactHorizon_zero` / `tendsto_octahedralPlaquette_uvContactHorizon_zero`
**unconditionally discharge the UV contact-term horizon `huv_log`** under the geometric
temporal-extent choice $(m_k^2 \beta_k) / M_k \to 0$, constructing quantum Yang–Mills theory on
$\mathbb{R}^4$ with a finite positive mass gap requires resolving four open steps:
1. **Weak-coupling ($\beta_k \to \infty$) fixed-physical-thickness 3D collar variance-ratio floor (`HasSpatialCollarConditionalVarianceFloor` / `hseq_slab` / `hmacro_4d_slab`, extending $e^{-12\beta}$-free coercivity from UV equal-time slice operators to IR time-evolved states across $\ell_k = \lceil d_{\mathrm{blk}} / a(\beta_k)\rceil$ rungs)**: proving the single-observable 3D spatial-collar conditional-fluctuation floor $(1 - q_0^2)\operatorname{Var}_{\beta_k}(h) \le \langle (h - \mathrm{blockFoldedTransfer}_{M_k, s\ell_k, \beta_k, \ell_k}(h))^2\rangle_{\beta_k}$ across **arbitrary** multi-site/overlapping nonlinear joint two-slice 3D collar gauge-invariant observables $h$ on `IsFoldedBoundarySpatialLink M_k (s * ℓ_k)` at physical block thickness $\ell(\beta_k) = \lceil d_{\mathrm{blk}} / a(N, \Lambda_L, \beta_k)\rceil$ with a uniform $q_0 \in (0, 1)$ along $(L_k, M_k)$. By `perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction` and `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor`, a sufficient (stronger per-step) route is establishing a one-step folded-transfer spectral gap $\operatorname{Var}_{\beta_k}(\mathrm{foldedTransfer}_{M_k, m, \beta_k}(g)) \le (1 - 2\gamma_{\mathrm{phys}} a(\beta_k))\operatorname{Var}_{\beta_k}(g)$ across the past algebra `IsPastFoldedLink M_k m`, which algebraically compounds across $\ell_k$ rungs into $q_0 = \exp(-\gamma_{\mathrm{phys}} d_{\mathrm{blk}}) \in (0, 1)$ and obeys the conditional consistency ceiling $\gamma_{\mathrm{phys}} \le B_{\mathrm{step}} / \delta$ under `hsingle_step` and `htemp_sched` (`pastPerRungFloor_ceiling_of_singleStep`). While our fourth-moment Dyson–Schwinger theorems (`weakCoupling_inv_beta_sq_coercivity_singlePlaquette`, `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq`, `positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq`) unconditionally eliminate $e^{-12\beta_k}$ local-Haar decay at sharp, $N$-uniform $\Omega(\beta_k^{-2})$—giving unconditional $1 / (L_1 L_2 L_3)$-free absolute conditional-Gibbs and positive-time correlator drops $C_{O_{\mathrm{zm}}}(0) - C_{O_{\mathrm{zm}}}(\tau) \ge (N^2 - 1) / (2985984 N^2 \beta_k^2)$ across all $1 \le \tau \le 2M_k - 1$ ($\chi_{\max}$-conditional for the multiplicative ratio $C_{O_{\mathrm{zm}}}(\tau) / C_{O_{\mathrm{zm}}}(0)$) and unconditional multiplicative positive-time contraction $C_{P_{\mathrm{oct}}}(\tau) \le (1 - (N^2 - 1)/(331776 N^2 \beta_k^2)) C_{P_{\mathrm{oct}}}(0)$ for local $O_h$-clovers—and while `wilsonVariance_blockFoldedTransfer_ge_correlator_ratio`, `wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator` ($\operatorname{Var}_\beta(T_j O) = C_O(2j)$ on $L_0 = 4j$, $j \ge 2$), and `quarterTorus_uvIr_rungLoss_balance` establish strict variance retention $0 < \operatorname{Var}_\beta(T_j P_{\mathrm{oct}})$ at every rung $1 \le j < M_k$ alongside the exact Hankel-defect balance $\delta_{\mathrm{UV}} \le 2(C_O(0) - C_O(2j)) + 4\sqrt{\Delta_j \delta_{\mathrm{UV}}}$, and while `GeneralObservableCoercivity.lean` extends sharp $e^{-12\beta_k}$-free $\Omega(\beta_k^{-2})$ conditional-Gibbs coercivity to **arbitrary $C^2$ lattice observables** (`wilsonExpectation_sq_dsCasimirKernel_le`, `dysonSchwinger_general_C2_secondVar`, `linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq`), **nonlinear / degree-$n$ separated plaquette monomials** (`nonlinear_plaquette_mul_indep_inv_beta_sq`, `separatedPlaquetteProduct_inv_beta_sq`), and **arbitrary-size planar rectangular Wilson loops $W_{R \times T}$ with perimeter scaling $\Omega((R + T - 1)/\beta_k^2)$** via `linkGibbsUpdate` commutation with plaquette-disjoint Casimir eigenfunctions (`hasSingleLinkCasimirEigen_linkGibbsUpdate`, `pastLinkGibbsFluctSum_ge_length_mul_of_casimirEigen`, `planarRectWilsonLoopRe_perimeter_pastLinkGibbsFluctSum_ge_inv_beta_sq`, `spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq`), and while `HypercubicSymmetryAndRungCoercivity.lean` establishes full 4D hypercubic $S_4$ axis-permutation symmetry (`wilsonExpectation_pullPermute`, `wilsonCovariance_pullPermute`, `wilsonVariance_pullPermute`), spatial-direction OS reflection positivity along every axis $\mu \in \mathrm{Fin}\,4$ (`axisConnectedCorrelator_nonneg_and_unit_logConvex`) and the 4D-to-3D susceptibility bridge (`hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds`: $\chi_{4D} = \sum_{r < 2M} C^{(0)}(r) \le C^{(0)}(0)/(1 - q)$ under exponential decay), and **universal $C^2$-free multi-link Casimir-kernel covariance coercivity for arbitrary continuous observables and IR time-evolved states $T_j h$** (`linkGibbsUpdate_fluct_ge_dsCasimirKernel_cov_sq_div`, `blockFoldedTransfer_rungFluct_ge_sum_dsCasimirKernel_cov_sq_div`, `foldedTransfer_configTranslate_spatial`, `blockFoldedTransfer_rungFluct_extensive_inv_beta_sq_of_spatialInvariant`: $((L_1 L_2 L_3)/9)\,\operatorname{Cov}_\beta(T_j h, K_{\mathrm{DS}}(e_j))^2 / (288(N^2 - 1)\beta^2) \le \Delta_j$ for every spatially translation-invariant continuous $h$ and every rung $j < M$), extending $e^{-12\beta_k}$-free variance-ratio floors (and bounding $\chi_{A_1^{++}} \le \chi_{\max}$) from equal-time UV slice operators across the multi-state Hankel log-convexity excess to arbitrary macroscopic-time-evolved IR states $T_j h$ across all $\ell_k$ rungs remains open;
2. **Positive-time single-step reference-time effective-mass ceiling $e^{-K a(\beta_k)} C_k(m_k) \le C_k(m_k + 1)$ (bypassing the strictly stronger half-interval bound `halfIntervalLogStepSum ≤ B_half` to rule out infinite-mass collapse $H = \mathbf{1}_{n=0}$)**:
   Because `posTimeStepCorrelator` normalizes directly by $C_k(m_k)$ (so $C_k(\lfloor m_k/2\rfloor)$
   never enters its definition), Section 14 of `ContinuumSpectralAndOctahedral.lean` and
   `TwoSliceAndReferenceScaleBridge.lean` prove that the **single-step effective-mass ceiling at
   $t = m_k$ alone** ($C_k(m_k + 1)/C_k(m_k) \ge \exp(-K a(\beta_k)) \to 1$, in sharp contrast to our
   unconditional localized mid-plane RP base $\asymp c'_N e^{-156\beta_k} \to 0$) suffices for both
   the continuous-time limit and the doubled-reference `OSQuotientSpace` bridge:
   - *Direct unshifted-$\delta$ single-channel continuous-time bridge*
     (`sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep`,
     `exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_singleStep`,
     `exists_subseq_continuousTime_octahedralPlaquette_massGap_of_spatialCollarVarianceFloor_and_singleStep`):
     inputting $e^{-K a_k} C_k(m_k) \le C_k(m_k + 1)$ ($K \ge 0$) directly propagates forward via
     OS log-convexity to bound `posTimeStepCorrelator` variation by $K((t - s) + a_k)$ and yields
     the factor-2-free single-channel continuous-time sandwich
     $0 < (-\ln q_0)/d_{\mathrm{blk}} \le m_{\mathrm{gap}}(\delta) \le K$ at reference scale $\delta$
     with **zero** $[\lfloor m_k/2\rfloor, m_k]$ half-interval hypothesis (not involving
     `OSQuotientSpace`).
   - *Doubled-reference ($2\delta$, $2 m_k$) unified finite-channel-family `OSQuotientSpace` + $H_{\mathrm{cont}}$ bridge and common-subsequence $m_{\mathrm{gap}}(2\delta) = m_{\mathrm{gap}}(\delta)$ coincidence*
     (`halfIntervalLogStepSum_two_mul_le_of_singleStep`,
     `exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_at_twoDelta_of_singleStep`,
     `exists_subseq_spIso_singleStep_delta_and_twoDelta_shiftIdentity_and_same_massGap`):
     applying `halfIntervalLogStepSum_sandwich_of_logConvex` at $2 m_k$ upgrades
     $m_k \ln(C_k(m_k)/C_k(m_k + 1)) \le B_{\mathrm{step}}$ into
     `halfIntervalLogStepSum` $C_k (2 m_k) \le B_{\mathrm{step}}$ while preserving
     $((2 m_k)^2 \beta_k)/M_k = 4(m_k^2 \beta_k)/M_k \to 0$; combined with the **auxiliary
     finite-channel-family hypotheses `hR_phys`, `hos_bd`, and `huv_os`** on $i \in \iota$, this
     yields a common subsequence along which $0 < \exp(-B_{\mathrm{step}}) \le H_\delta(\delta)$,
     $H_{2\delta}(t) = H_\delta(t + \delta)/H_\delta(\delta)$ for all $t \ge 0$, the single-channel
     asymptotic physical masses at $\delta$ and $2\delta$ coincide identically
     ($m_{\mathrm{gap}}(2\delta) = m_{\mathrm{gap}}(\delta) = m_{\mathrm{gap}}$), and
     $0 < (-\ln q_0)/d_{\mathrm{blk}} \le \Delta_{\mathrm{OS}}(2\delta) \le m_{\mathrm{gap}} \le B_{\mathrm{step}}/\delta$
     holds within the finite-channel-family quotient `OSQuotientSpace hΓ`.
   - *Relation to `halfIntervalLogStepSum ≤ B_half` and abstract log-convex separation*:
     `halfIntervalLogStepSum C_k m_k ≤ B_half` ($\iff e^{-B_{\mathrm{half}}} C_k(\lfloor m_k/2\rfloor) \le C_k(m_k)$)
     implies the $t = m_k$ single-step bound one-way (`halfIntervalLogStepSum_sandwich_of_logConvex`),
     whereas the converse fails for *abstract* positive log-convex sequences—witnessed by
     $C_m(n) = e^{-n} + e^{-3m/4 - n/m}$ (`twoExpLogConvexProfile_rightStepBounded_but_halfIntervalLogStepSum_atTop`,
     an abstract log-convex profile not claimed to arise from a 4D Wilson measure), which nevertheless
     satisfies `halfIntervalLogStepSum` $C_{2k}(4k) \le 17$ and converges under $C_{2k}(2k)$-normalization
     to $e^{-t}$ (`twoExpLogConvexProfile_doubledHalfInterval_and_normalizedStep_tendsto_exp`);
3. **Subsequence and regularization uniqueness of the continuum scaling limit**: while `exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon` eliminates discrete mesh-$\Delta t$ dependence along an extracted continuous-time limit $H_{\mathrm{cont}} : \mathbb{R} \to \mathbb{R}$ (proving $(-\ln H_{\mathrm{cont}}(t))/t \to m_{\mathrm{gap}}$ and `continuumEffectiveMass Δt (fun n => H_cont (n * Δt)) → m_gap` for every $\Delta t > 0$ under `hhalf_ratio` and `hseq_slab`), upgrading subsequential compactness convergence (`StrictMono φ`) to a unique continuum limit independent of the chosen subsequence $\varphi$ and lattice regularization remains open;
4. **Full $\mathbb{R}^4$ Osterwalder–Schrader reconstruction, continuum $SO(4)$ rotational restoration, and $J = 0^{++}$ spin isolation**: establishing full $SO(4)$ Euclidean invariance, decoupling continuum spin $J^{PC} = 0^{++}$ from higher spins $J = 4, 6, \dots$ subduced into the lattice $A_1^{++}$ representation ([Athenodorou and Teper 2021, `arXiv:2106.00364`](https://arxiv.org/abs/2106.00364)), and verifying the Wightman/OS Schwinger-function axioms on $\mathbb{R}^4$ ([Jaffe and Witten, p. 6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6)).
