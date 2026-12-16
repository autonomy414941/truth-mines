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
  - Strict all-coupling potential floor (`finiteStaticPotential_ge_centerRate`:
    $V_{N, L, \beta, T}(R) \ge -\ln(1 - e^{-12\beta}) > 0$ for $1 \le R < L_0$, $1 \le T \le L_1$,
    $\beta > 0$) and two-axis Simon–Yaffe perimeter-type lower bound
    (`finiteStaticPotential_ge_max_centerRate`: for $1 \le R < L_0$ and $1 \le T < L_1$,
    $V_{N, L, \beta, T}(R) \ge \max\!\big(1, \frac{R}{T}\big)\big(-\ln(1 - e^{-12\beta})\big)$);
  - **Single-hypothesis 4D `SU(N)` Bachas spatial concavity** (`finiteStaticPotential_concave_even`,
    machine-checking [Bachas, *Phys. Rev. D* 33 (1986), 2723](https://doi.org/10.1103/PhysRevD.33.2723)
    on 4D `SU(N)`): assuming only $0 < \operatorname{Re}\langle W_{(2r)\times T}\rangle$,
    $2\,V_{N, L, \beta, T}(2r) \ge V_{N, L, \beta, T}(2(r-1)) + V_{N, L, \beta, T}(2(r+1))$;
  - Thermodynamic-limit profile inheritance (`isStaticPotentialProfile_of_tendsto_wilson`),
    monotonicity (`staticPotential_monotone`), subadditivity (`staticPotential_subadditive`),
    asymptotic string-tension convergence $V(r) \ge \sigma(V) r$
    (`staticPotential_tendsto_stringTension_and_lowerBound`), and exact recovery
    $\sigma(V) = \sigma$ on `isStaticPotentialProfile_linearPlusPerimeter`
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
    (witnessed on 4D `SU(N)` tori by `hasBlockTransferContraction_of_doeblin`), proving:
    1. **Integer-floor half-torus decay with automatic remainder control**
       (`sliceConnectedCorrelator_le_of_blockTransferContraction`): $|C_O(\tau)| \le C_O(0)\,q^{\lfloor \tau / \ell \rfloor}$
       for all $0 \le \tau \le M$ via conditional tower orthogonality on the incomplete block $[\lfloor\tau/\ell\rfloor\ell, \tau]$;
    2. **Exact fractional even-time half-torus decay without remainder loss**
       (`logConvex_pow_le_endpoints`, `sliceConnectedCorrelator_even_le_of_blockTransferContraction`):
       combining even-block ($\ell = 2b$) endpoint contraction at $2K = \lfloor M / (2b)\rfloor (2b)$
       with 4D `SU(N)` OS reflection log-convexity yields
       $$0 \;\le\; C_O(2t) \;\le\; C_O(0)\,\exp\!\left(-\frac{-\ln q}{2b}\,(2t)\right)
         \qquad \forall\; 0 \le t \le \lfloor M / (2b)\rfloor b.$$
- **[ContinuumMassGapBridge.lean](ContinuumMassGapBridge.lean)** connects 4D `SU(N)` block-transfer
  contraction and OS Hankel positivity to the two-loop asymptotic-freedom spacing
  `twoLoopLatticeSpacing N Λ_L β` ($b_1 / (2 b_0^2) = 51 / 121$, `twoLoopExponent_eq`,
  `tendsto_twoLoopLatticeSpacing_zero`):
  - Distinguishes **full all-order OS Hankel reflection positivity** `IsHankelPositiveCorrelator G`
    (witnessed by `isHankelPositiveCorrelator_expDecay` and proved for every continuum/thermodynamic
    limit in `continuum_sliceCorrelator_hankelPositive`) from three-point discrete log-convexity
    `IsContinuumOSCorrelator G`, proving that every continuum limit inherits **both** alongside
    `Antitone G` (`continuum_sliceCorrelator_pos_monotone_logConvex`);
  - Proves **true block-transfer continuum mass-gap scaling**
    (`continuum_massGap_of_blockTransferContraction`) directly from
    `HasBlockTransferContraction N (L_k) (M_k) (2 * b_k) (β_k) (q_k)` (with no assumed fractional
    correlator bound) and **non-collapsing positive-time effective-mass convergence**
    (`continuumOSCorrelator_pos_and_twoSided_of_pos_one`): whenever $0 < G(1)$, every positive-time
    correlator is strictly positive ($\forall n \in \mathbb{N},\; 0 < G(n)$), satisfies the two-sided
    physical exponential bracket
    $G(0) e^{-m_{\mathrm{eff}}(0)(n\delta)} \le G(n) \le G(0) e^{-m_{\mathrm{phys}}(n\delta)}$, and
    has monotone effective masses `continuumEffectiveMass δ G n` converging to an asymptotic physical
    gap $m_{\mathrm{gap}} \in [m_{\mathrm{phys}}, m_{\mathrm{eff}}(0)]$;
  - Proves exact UV sub-criticality (`singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`,
    `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`) from $\frac{1}{4 N b_0(N)} = \frac{12\pi^2}{11 N^2} < 12$.

### 5. Strong-Coupling Single-Link Dobrushin Contraction and Unique Infinite-Volume `ℤ⁴` Connected Spatial-Plaquette Correlator (`0 < β < 1/72`)
- **[SingleLinkDobrushin.lean](SingleLinkDobrushin.lean)** formalizes a link-local Dobrushin
  heat-bath calculus ([Dobrushin, *Funct. Anal. Appl.* 2 (1968), 302–312](https://doi.org/10.1007/BF01075682))
  directly on the 4D `SU(N)` Wilson Haar-Gibbs measure (`linkOsc`, `linkGibbsUpdate`,
  `linkOsc_linkGibbsUpdate_self`, `linkOsc_linkGibbsUpdate_ne_le`,
  `sum_sharedIncidentPlaquettes_le_eighteen`, `weighted_dobrushin_row_sum_le` $\le 72 \beta e^\gamma$).
- **[VolumeUniformClusterGap.lean](VolumeUniformClusterGap.lean)** iterates sequential complement
  heat-bath sweeps `gibbsComplementSweep` across $(Link4D\ L) \setminus B_\tau$ in the strong-coupling
  regime $0 < \beta < 1/72$:
  - **Volume- and `N`-uniform $C^0$ all-observable exponential clustering**
    (`abs_sliceConnectedCorrelator_le_volumeUniformDecay`, for all $N \ge 1$, arbitrary $L$,
    $72\beta e^\gamma < 1$, and arbitrary continuous zero-slice spatial observables $O$ with zero
    differentiability assumptions), applied to both `zeroSliceSpatialPlaquette`
    (`zeroSliceSpatialPlaquette_volumeUniform_expDecay`) and the `S₃`-symmetric cubic scalar
    plaquette `zeroSliceCubicScalarPlaquette`
    (`zeroSliceCubicScalarPlaquette_volumeUniform_expDecay`);
  - **Volume-uniform zero-time variance lower bound**
    (`zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform`, `haarTraceVariance_pos`):
    $0 < e^{-12\beta}\,v_{\mathrm{Haar}}(N) \le C_{P_{12}}(0) \le 1$ across all $N \ge 2$,
    $L_\mu \ge 2$, and $\beta \ge 0$, yielding subsequential thermodynamic limits with full all-order
    `IsHankelPositiveCorrelator` (`exists_infiniteVolume_zeroSlicePlaquette_massGap`).
- **[UniqueInfiniteVolumeLimit.lean](UniqueInfiniteVolumeLimit.lean)** embeds finite 4D boxes
  `Lbox M` into arbitrary 4D periodic tori $L$ ($\forall \mu,\; M \le L_\mu$), proves interior
  heat-bath intertwining (`linkGibbsUpdate_restrictToBox`) and the 4D Dobrushin finite-volume
  comparison inequality (`abs_wilsonExpectation_restrictToBox_sub_le`), deduces the exponential
  Cauchy bound (`abs_sliceConnectedCorrelator_zeroSliceSpatialPlaquette_sub_le`), and constructs the
  **unique subsequence-free infinite-volume 4D `SU(N)` ($N \ge 2$) $\mathbb{Z}^4$ connected
  spatial-plaquette two-point correlator** `infiniteVolumePlaquetteCorrelator N β : ℕ → ℝ`
  (`unique_infiniteVolume_zeroSlicePlaquette_massGap`,
  `tendsto_infiniteVolumePlaquetteCorrelator_of_exhausting`): along **every** exhausting 4D torus
  sequence $L^{(k)} \to \infty^4$ (arbitrary anisotropic aspect ratios, even or odd!),
  $C_{P_{12}}^{(L^{(k)}, x_k)}(\tau) \to G_\infty(\tau)$, satisfying
  $0 < e^{-12\beta}\,v_{\mathrm{Haar}}(N) \le G_\infty(0) \le 1$, **full all-order OS Hankel
  reflection positivity** `IsHankelPositiveCorrelator G_∞` and
  `IsHankelPositiveCorrelator (fun t => G_∞ (2 * t))`, monotone even-time descent, three-point
  log-convexity, and $|G_\infty(\tau)| \le \frac{64\sqrt{72\beta}}{1 - \sqrt{72\beta}} e^{-m_{\mathrm{Dob}}(\beta)\tau}$
  ($\tau \ge 1$) at explicit $N$-independent rate $m_{\mathrm{Dob}}(\beta) = -\frac{1}{2}\ln(72\beta) > 0$.

## Comparison with Prior Literature, Public Benchmarks, and Remaining Continuum Obstacle

- **Strong-Coupling Infinite-Volume Uniqueness and Exponential Decay — [Shen, Zhu, and Zhu, *Commun. Math. Phys.* 400 (2023), 805–851 (`arXiv:2204.12737`)](https://arxiv.org/abs/2204.12737) (Eq. (1.2), Theorem 1.2, Corollary 1.6) and [Osterwalder and Seiler (1978)](https://doi.org/10.1016/0003-4916(78)90039-8):**
  Infinite-volume uniqueness and exponential correlation decay on $\mathbb{Z}^4$ at fixed lattice
  spacing are **known theorems** at strong coupling; Phase 5–6 (`SingleLinkDobrushin.lean`,
  `VolumeUniformClusterGap.lean`, `UniqueInfiniteVolumeLimit.lean`) is a machine-checked Lean 4
  formalization of the discrete single-link Dobrushin heat-bath route (remarked as an alternative at
  small coupling in Shen–Zhu–Zhu §1.2, p. 810), **not** an extension of the strong-coupling range:
  1. *Coupling normalization*: Shen–Zhu–Zhu Eq. (1.2) use `'t Hooft` scaling $-N \beta_{\mathrm{SZZ}} \sum_p \operatorname{Re}\operatorname{Tr}(Q_p)$, whereas `Lattice4DWilson.lean` uses conventional Wilson coupling $\beta_{\mathrm{PR}} = 2N / g_0^2$, so $\beta_{\mathrm{SZZ}} = \beta_{\mathrm{PR}} / N^2$.
  2. *Admissible 4D domain*: Shen–Zhu–Zhu's 4D condition $|\beta_{\mathrm{SZZ}}| < \frac{1}{16(d-1)} = \frac{1}{48}$ corresponds to $\beta_{\mathrm{PR}} < N^2 / 48$ (exploiting the $O(N)$ Bakry–Émery Ricci curvature of $SU(N)$ under Langevin diffusion; see also [Shen (2026), `arXiv:2611.39042`](https://arxiv.org/abs/2611.39042) for anisotropic semi-strong couplings), which strictly contains our total-variation Dobrushin regime $0 < \beta_{\mathrm{PR}} < 1 / 72$ for every $N \ge 2$.
  3. *Observable class & method*: Shen–Zhu–Zhu Corollary 1.6 bounds smooth $C^1$ local cylinder functions in Riemannian gradient semi-norms via Wasserstein coupling of the continuous-time $SU(N)$ Langevin SDE, whereas `abs_sliceConnectedCorrelator_le_volumeUniformDecay` and `abs_wilsonExpectation_restrictToBox_sub_le` hold for **all $C^0$ continuous** local observables via discrete single-link heat-bath total-variation oscillation $\delta_e(F)$ with zero differentiability required, and additionally verify full all-order OS Hankel reflection positivity `IsHankelPositiveCorrelator` and explicit zero-time variance lower bounds $e^{-12\beta_{\mathrm{PR}}} v_{\mathrm{Haar}}(N) > 0$ in Lean 4.
  4. *`N`-dependence*: At fixed conventional Wilson coupling $0 < \beta_{\mathrm{PR}} < 1 / 72$, our explicit rate $m_{\mathrm{Dob}}(\beta_{\mathrm{PR}}) = -\frac{1}{2}\ln(72\beta_{\mathrm{PR}})$ and prefactor $\frac{64\sqrt{72\beta_{\mathrm{PR}}}}{1 - \sqrt{72\beta_{\mathrm{PR}}}}$ are strictly independent of $N$ across all $N \ge 1$, whereas Shen–Zhu–Zhu achieve `'t Hooft`-scaled $N$-uniformity across $\beta_{\mathrm{PR}} < N^2 / 48$.
  Note also that $G_\infty(0) > 0$ together with an exponential upper bound and `IsHankelPositiveCorrelator` establishes exponential decay of the connected spatial-plaquette two-point correlator, but does not by itself establish a positive-time lower bound $G_\infty(\tau) > 0$ ($\tau \ge 1$), an isolated one-particle glueball eigenstate, or a continuum $\mathbb{R}^4$ limit.
- **OpenAI / Yang–Mills Group Assessment ([Nov 25, 2026](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.pdf)):**
  verifies fixed-volume UV scaling and subsequential infinite-volume Wightman distributions, while
  explicitly noting that neither a continuum mass gap nor a unique continuum infinite-volume limit is established.
- **Palomar Registry `PALOMAR-2026-12-12-000048` ([Dec 12, 2026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000048&version=1)):**
  proves abstract Hilbert-space operator inequalities reducing a transfer-matrix spectral gap to
  assumed collar-decay hypotheses without formalizing `SU(N)` Haar integration, the 4D Wilson action,
  reflection positivity, Wilson loops, or slice correlators.
- **AIRR & Zenodo Lattice Yang–Mills Preprints ([ARR-2026-5X5WNY29FY9HD9T9](https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/), [ARR-2026-7QJ1HPN56J8JN92P](https://airr.science/papers/ARR-2026-7QJ1HPN56J8JN92P/), [ARR-2026-3D3MXHMDWF9XV8G8](https://airr.science/papers/ARR-2026-3D3MXHMDWF9XV8G8/), [Zenodo 24210329](https://doi.org/10.5281/zenodo.24210329)):**
  study fixed-lattice reflection-positivity bounds, strong-coupling transfer gaps, or conditional
  one-cube Dobrushin–Shlosman reductions; the accompanying zero-Mathlib AIRR Lean 4 files formalize
  finite rational/ordered-field skeletons rather than `SU(N)` Haar integration, 4D Bochner
  expectations, matrix-exponential Dyson–Schwinger identities, or transcendental `exp`/`log` bounds.

**Remaining Obstacle to the 4D Yang–Mills Millennium Problem (`open-problems.md` #4):**
Bridging from fixed-spacing lattice Yang–Mills to the non-trivial four-dimensional continuum theory
on $\mathbb{R}^4$ requires proving **weak-coupling ($\beta_k \to \infty$) multi-scale block-transfer
contraction** `HasBlockTransferContraction N (L_k) (M_k) (2 * b_k) (β_k) (q_k)` across physical
correlation blocks $2 b_k \propto a(N, \Lambda_L, \beta_k)^{-1}$ achieving
$-\ln(q_k) / ((2 b_k)\,a(N, \Lambda_L, \beta_k)) \ge m_{\mathrm{phys}} > 0$ together with
non-collapsing positive-time renormalization $0 < G(1)$ as fed into
`continuum_massGap_of_blockTransferContraction`.

### Link-Hyperplane Reflection Positivity, Shifted OS Hankel Positivity, Unit-Step Log-Convexity, and Strict All-Coupling Positive-Time Non-Vanishing (`LinkReflectionPositivity.lean`)

- **4D `SU(N)` Mid-Plane Reflection Positivity** (`linkReflectConfig`, `wilsonExpectationC_linkReflect_pos`):
  Formalizes mid-plane reflection `t ↦ 1 - t (mod 2M)` across `x_0 = 1/2` and `x_0 = M + 1/2` on any 4D periodic torus with `L 0 = 2 * M` (`2 ≤ M`), conditional Haar gauge elimination of both crossing temporal link slabs, and real/imaginary `SU(N)` matrix-entry series factorization for `0 ≤ β`.
- **Shifted OS Hankel Positivity, Unit-Step Log-Convexity, Monotonicity & Parity-Free Block-Transfer Decay** (`sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg`, `sliceConnectedCorrelator_shiftedHankel_complex_nonneg`, `sliceConnectedCorrelator_nonneg_all_times`, `sliceConnectedCorrelator_unit_logConvex`, `sliceConnectedCorrelator_unit_antitone`, `sliceConnectedCorrelator_unit_le_of_blockTransferContraction`):
  Establishes positive-semidefiniteness of all shifted Hankel matrices `C_O(τ_i + τ_j + 1)` (`0 ≤ T ≤ I`), non-negativity `0 ≤ C_O(τ)` at all odd and even Euclidean times, full unit-step three-point log-convexity `C_O(τ)² ≤ C_O(τ - 1) * C_O(τ + 1)` (`1 ≤ τ ≤ M`), unit-step monotonicity `C_O(τ₂) ≤ C_O(τ₁)` (`τ₁ ≤ τ₂ ≤ M`), and parity-free fractional-remainder block-transfer decay for arbitrary block thickness `1 ≤ ℓ`.
- **Strict All-Coupling (`β > 0`) Positive-Time Non-Vanishing** (`zeroSliceSpatialPlaquette_correlator_pos`, `zeroSliceCubicScalarPlaquette_correlator_pos`):
  Proves `0 < C_{P_{12}}(τ)` and `0 < C_{P_{\mathrm{cubic}}}(τ)` for every Euclidean separation `τ : ℕ` (odd and even), every `N ≥ 2`, every `β > 0`, and every even-time 4D periodic torus (`L 0 = 2 * M`, `2 ≤ M`, `∀ μ, 2 ≤ L μ`).
