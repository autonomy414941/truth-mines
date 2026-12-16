# Four-Dimensional `SU(N)` Lattice Yang–Mills Theory: Non-Perturbative Bounds, Reflection Positivity, and Continuum Mass-Gap Bridge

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
- **[SUNCasimir.lean](SUNCasimir.lean)** constructs an explicit $N^2$-element skew-Hermitian
  traceless generator family `suGenerator N α` of $\mathfrak{su}(N)$ whose left-invariant matrix
  exponential paths `expPath` stay inside `SUN N` and satisfy the exact quadratic Casimir identity
  (`sum_suGenerator_sq`, $N \ge 1$):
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
  translations $U \mapsto \exp(t T_\alpha)_e U$ under the 4D `SU(N)` integral to prove the exact
  single-link Schwinger–Dyson identity (`dysonSchwinger_link`):
  $$\left\langle \big(D_{e, X} S_W(\beta, U)\big)^2 \right\rangle_{N, L, \beta}
    \;=\; \left\langle D^2_{e, X} S_W(\beta, U) \right\rangle_{N, L, \beta}.$$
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

### 3. Multi-Slab `ℤ_N^R` Center-Vortex Decay, 4D OS Reflection Positivity, and Bachas Static-Potential Concavity
- **[WilsonLoopDefs.lean](WilsonLoopDefs.lean)**, **[CenterVortexDecay.lean](CenterVortexDecay.lean)**,
  and **[HypercubicAxisSwap.lean](HypercubicAxisSwap.lean)** define gauge-invariant $R \times T$
  rectangular Wilson loops `rectWilsonLoop` ($|W_{R\times T}(U)| \le 1$) and prove an exact
  multi-slab $\mathbb{Z}_N^R$ conditional Haar factorization identity
  (`wilsonExpectationC_rectWilsonLoop_centerFactorization`) together with `(0 ↔ 1)` hypercubic
  axis-swap symmetry (`wilsonExpectationC_rectWilsonLoop_swap01`), yielding the **all-coupling
  isotropic non-Abelian exponential decay bound** (`norm_wilsonExpectationC_rectWilsonLoop_le_min`)
  for all $N \ge 2$, $\beta \ge 0$, $1 \le R < L_0$, and $1 \le T < L_1$:
  $$\left\|\langle W_{R\times T}\rangle_{N, L, \beta}\right\|
    \;\le\; \min\!\left((1 - e^{-12\beta})^R,\; (1 - e^{-12\beta})^T\right).$$
- **[TimeReflectionAction.lean](TimeReflectionAction.lean)**,
  **[OSReflectionPositivity.lean](OSReflectionPositivity.lean)**, and
  **[WilsonLoopLogConvexity.lean](WilsonLoopLogConvexity.lean)** construct involutive 4D Euclidean
  site reflection `siteReflectConfig` on even-period tori $L_0 = 2M$ (`M ≥ 1`), prove exact three-way
  Wilson action splitting across `IsPosHalfPlaquette`, `IsNegHalfPlaquette`, and
  `IsBoundaryPlaquette`, and apply Fubini factorization over `IsPosNonBoundary` vs. non-positive
  link fibers to prove **full 4D Osterwalder–Seiler reflection positivity**
  ([Osterwalder and Seiler, *Ann. Physics* 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8))
  (`wilsonExpectationC_mul_conj_siteReflect_re_nonneg`,
  `wilsonExpectationC_sum_mul_conj_siteReflect_re_nonneg`), even-width Wilson-loop positivity,
  reflection-positivity Cauchy–Schwarz, and three-point log-convexity along both loop axes.
- **[StaticPotentialConfinement.lean](StaticPotentialConfinement.lean)** defines the finite-$T$
  static quark–antiquark potential $V_{N, L, \beta, T}(R) = -\frac{1}{T}\ln\operatorname{Re}\langle W_{R\times T}\rangle$
  and proves:
  - Strict all-coupling confinement floor (`finiteStaticPotential_ge_centerRate`): for all $N \ge 2$,
    $\beta > 0$, $1 \le R < L_0$, $1 \le T \le L_1$,
    $V_{N, L, \beta, T}(R) \ge -\frac{R}{T}\ln(1 - e^{-12\beta}) > 0$;
  - **Single-hypothesis 4D `SU(N)` Bachas spatial concavity** (`finiteStaticPotential_concave_even`,
    extending [Bachas, *Phys. Rev. D* 33 (1986), 2723](https://doi.org/10.1103/PhysRevD.33.2723)
    to machine-checked 4D `SU(N)`): assuming only $0 < \operatorname{Re}\langle W_{(2r)\times T}\rangle$,
    strict positivity of both neighbor loops $(2(r-1))\times T$ and $(2(r+1))\times T$ is derived
    automatically via OS Cauchy–Schwarz and $|W| \le 1$, giving
    $2\,V_{N, L, \beta, T}(2r) \ge V_{N, L, \beta, T}(2(r-1)) + V_{N, L, \beta, T}(2(r+1))$;
  - Thermodynamic-limit profile inheritance (`isStaticPotentialProfile_of_tendsto_wilson`),
    non-vacuous witness (`isStaticPotentialProfile_linearPlusPerimeter`), everywhere-attractive
    monotonicity (`staticPotential_monotone`), subadditivity (`staticPotential_subadditive`), and
    asymptotic string-tension convergence with global non-screening bound $V(r) \ge \sigma(V) r$
    (`staticPotential_tendsto_stringTension_and_lowerBound`).
- **[UnconditionalLoopConfinement.lean](UnconditionalLoopConfinement.lean)** proves two-axis OS
  plaquette-to-loop domination $\|\langle W_{1\times 1}\rangle_\beta\|^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$
  (`rectWilsonLoop_even_ge_plaquette_pow`) and hypercubic plaquette equidistribution on isotropic
  even tori `isoTorus (2 * M)`, eliminating **all** loop-positivity hypotheses across every
  $N \ge 2$, $M \ge 1$, and $\beta > 0$:
  - **Unconditional all-coupling Wilson-loop positivity** (`rectWilsonLoop_even_pos_all_couplings`):
    $0 < u_p(\beta)^{4 r t} \le \operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta$;
  - **Unconditional all-coupling 4D `SU(N)` Bachas spatial concavity**
    (`finiteStaticPotential_concave_unconditional`, zero positivity hypotheses);
  - **Unconditional all-coupling two-sided per-area lattice string-tension enclosure**
    (`rectWilsonLoop_areaTension_twoSided_bounds`, for $1 \le r, t < M$):
    $$0 \;<\; \frac{-\ln(1 - e^{-12\beta})}{\min(2r, 2t)}
      \;\le\; \frac{-\ln\operatorname{Re}\langle W_{(2r)\times (2t)}\rangle_\beta}{(2r)(2t)}
      \;\le\; -\ln u_p(\beta);$$
  - **Self-contained volume- and loop-size-uniform weak-coupling UV string-tension vanishing**
    (`exists_beta_areaTension_le`) as $\beta \to \infty$, without external companion preprints.

### 4. Glueball Slice-Correlator OS Hankel Positivity and Two-Loop RG Continuum Bridge
- **[TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean)** and
  **[SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean)** prove the dihedral reflection–shift
  relation `siteReflectConfig (timeShiftConfig τ U) = timeShiftConfig (-τ) (siteReflectConfig U)`
  (`siteReflectConfig_timeShiftConfig`) and establish **all-$\beta$ 4D `SU(N)` OS Hankel matrix
  positive-semidefiniteness** (`sliceConnectedCorrelator_hankel_complex_nonneg`,
  `sliceConnectedCorrelator_hankel_real_nonneg`) for the connected two-point correlator
  $C_O(\tau) = \langle O(0) O(\tau)\rangle_\beta - \langle O\rangle_\beta^2$ of any zero-slice
  spatial observable:
  $$\sum_{j=0}^K \sum_{k=0}^K c_j c_k \, C_O(j + k) \;\ge\; 0 \qquad (j, k \le M = L_0 / 2),$$
  together with the uniform variance ceiling $|C_O(\tau)| \le C_O(0)$ (`abs_sliceConnectedCorrelator_le_zero`),
  even-time log-convexity (`sliceConnectedCorrelator_even_logConvex`), and **strict zero-time
  positivity** $0 < C_{P_{12}}(0)$ (`zeroSliceSpatialPlaquette_correlator_zero_pos`) for the
  concrete local gauge-invariant $0^{++}$ spatial-plaquette observable `zeroSliceSpatialPlaquette`.
- **[ContinuumMassGapBridge.lean](ContinuumMassGapBridge.lean)** formalizes the two-loop `SU(N)`
  asymptotic-freedom spacing $a(\beta)$ with universal exponent $b_1 / (2 b_0^2) = 51 / 121$
  (`twoLoopExponent_eq`, `tendsto_twoLoopLatticeSpacing_zero`), continuum OS correlators
  `IsContinuumOSCorrelator` (witnessed by `isContinuumOSCorrelator_expDecay`), unconditional
  monotone Euclidean-time decay (`continuumOSCorrelator_antitone`), monotone effective-mass descent
  (`continuumEffectiveMass_nonneg_and_antitone`), RG-scaled continuum physical mass-gap transfer
  (`continuum_sliceCorrelator_exponential_massGap`), and the exact UV limit
  (`singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`, for all $N \ge 2$ and $\Lambda_L > 0$):
  $$\lim_{\beta \to \infty} \frac{-\ln(1 - e^{-12\beta})}{a(N, \Lambda_L, \beta)} \;=\; 0,$$
  stemming from the strict sub-criticality $\frac{1}{4 b_0(N)} = \frac{12\pi^2}{11 N^2} < 12$
  (`inv_four_mul_betaCoeff0_lt_twelve`).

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

Our modules supply the full all-$\beta$ 4D `SU(N)` Haar-measure, Dyson–Schwinger, center-vortex,
link-reflection-positivity, Bachas-concavity, and glueball Hankel-spectral foundation, and pinpoint
the exact weak-coupling gap remaining toward the Millennium Problem: upgrading single-link
$O(e^{-12\beta})$ center-disorder rates (which decay faster than $a(\beta) \propto \beta^{-51/121} e^{-\frac{12\pi^2}{11 N^2}\beta}$)
to multi-scale thick-vortex / block-spin RG disorder bounds achieving $\Delta_{\mathrm{lat}}(\beta) \gtrsim c\,a(\beta)$ as $\beta \to \infty$.
