# Four-Dimensional `SU(N)` Lattice Yang–Mills Theory: Active Two-Scale `(J)_{d_{\mathrm{blk}}} + (U)_\delta` Constructive Architecture (Draft)

This package develops a machine-checked Lean 4 formalization (`21` modules + `Main.lean`, `0 sorry`,
`0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) toward the Clay
Mathematics Institute Millennium Problem on **four-dimensional quantum Yang–Mills existence and mass
gap** ([Jaffe and Witten, *Quantum Yang–Mills Theory*](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf))
for compact non-Abelian gauge groups $SU(N)$ ($N \ge 2$).

Every finite-volume definition and theorem is formulated directly on the four-dimensional periodic
hypercubic torus $\Lambda_L = \prod_{\mu=0}^3 (\mathbb{Z} / L_\mu \mathbb{Z})$ over the true compact
Lie group `SUN N = Matrix.specialUnitaryGroup (Fin N) ℂ` equipped with its normalized Haar
probability measure `configHaar N L` and the unmodified 4D Wilson lattice gauge action
([Wilson, *Phys. Rev. D* 10 (1974), 2445](https://doi.org/10.1103/PhysRevD.10.2445)):

$$
S_W(\beta, U) \;=\; \beta \sum_{p \in \mathrm{Plaquette4D}(L)}
  \left(1 - \frac{1}{N} \operatorname{Re}\operatorname{Tr}(U_p)\right),
\qquad \beta = \frac{2N}{g_0^2}.
$$

> **Draft Status & Audit Scope:** This pull request is an **exploratory Draft** stripped strictly to
> the minimal surviving Direct `(J)_{d_{\mathrm{blk}}} + (U)_\delta` route (all abandoned 1D-wire RG,
> strong-coupling Dobrushin, and obstructed one-sweep Kaczmarz / flat-bisection linear-gap wrapper
> modules have been removed from the PR diff). Sections 1–2 below list what is **unconditionally
> machine-checked** in Lean 4; Section 3 states plainly and quantitatively the **exact remaining
> unproved gaps** and specification boundaries that still separate the conditional continuum master
> bridges from an unconditional solution of the Millennium Problem.

---

## 1. Unconditional 4D `SU(N)` Wilson & Osterwalder–Schrader Hilbert Foundations (`13` Modules)

- **[SUNHaar.lean](SUNHaar.lean)** & **[SUNCasimir.lean](SUNCasimir.lean)**: Compactness and
  bi-invariant Borel Haar probability measure `sunHaar N` on `SUN N`, cyclic center embedding
  `centerPhase N k`, and an explicit $N^2$-element Hermitian traceless generator family
  `suGenerator N α` satisfying `sunExp B hB htr t ∈ SUN N` *(note: standalone auxiliary identities
  `sum_suGenerator_sq` in `SUNCasimir.lean` and `wilsonExpectationC_polyakovLoop_eq_zero` in
  `Lattice4DWilson.lean` are flagged for pruning when carving out a minimal Ready theorem)*.
- **[Lattice4DWilson.lean](Lattice4DWilson.lean)** & **[PlaquetteIncidence.lean](PlaquetteIncidence.lean)**:
  4D periodic lattice sites `Site4D L`, links `Link4D L`, plaquettes `Plaquette4D L`, partition
  function positivity `partitionFunction_pos`, local $SU(N)^{\Lambda_L}$ gauge invariance, and 4D
  plaquette-link incidence geometry (`rootedIncidentHolonomy`).
- **[TimeReflectionAction.lean](TimeReflectionAction.lean)**,
  **[OSReflectionPositivity.lean](OSReflectionPositivity.lean)**,
  **[TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean)**,
  **[SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean)**, &
  **[LinkReflectionPositivity.lean](LinkReflectionPositivity.lean)**:
  Exact 4D Osterwalder–Seiler reflection positivity ([Osterwalder & Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8))
  across **both** site hyperplanes (`wilsonExpectationC_siteReflect_pos` across $x_0 = 0, M$) and
  mid-plane link hyperplanes (`wilsonExpectationC_linkReflect_pos` across $x_0 = 1/2, M + 1/2$) on
  even-time tori $L_0 = 2M$, yielding all-order unshifted and shifted Hankel matrix
  positive-semidefiniteness for connected gauge-invariant correlators at all couplings $\beta \ge 0$,
  together with zero-slice spatial observables (`IsZeroSliceSpatialObservable`).
- **[FoldedSliceDecomposition.lean](FoldedSliceDecomposition.lean)** &
  **[CenterNeutralClusterGap.lean](CenterNeutralClusterGap.lean)**:
  Folded-slice conditional Gibbs transfer operators `foldedTransfer` and `blockFoldedTransfer`,
  Elitzur pure-gauge zero-mode annihilation across thickness $\ell \ge 2$ at all $\beta \in \mathbb{R}$,
  and exact equivalence (`hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices`)
  between 4D bulk centered gauge-invariant slab covariance decay
  `HasCenteredGaugeInvariantSlabCovarianceDecay` and pure 3D spatial-collar covariance decay.
- **[ContinuumMassGapBridge.lean](ContinuumMassGapBridge.lean)** &
  **[MultiTimeOSHilbert.lean](MultiTimeOSHilbert.lean)**:
  Two-loop pure $SU(N)$ asymptotic-freedom spacing `twoLoopLatticeSpacing`
  ($a(\beta) = C_N \beta^{51/121} \exp\!\left(-12\pi^2 \beta / (11 N^2)\right)$ at fixed $\Lambda_L$),
  all-order Stieltjes double-Hankel positivity (`IsStieltjesHankelPositiveCorrelator`), multi-time
  positive-window gauge-invariant observables (`IsMultiTimePosWindowObservable`, `osCorrelator`),
  construction of the complexified null-space quotient pre-Hilbert space `OSQuotientSpace hΓ` with
  self-adjoint time-shift semigroup `osQuotientShift`, and the renormalization-free ($Z \equiv 1$)
  OS-norm-bounded common-subsequence continuum semigroup contraction theorem
  `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`.

---

## 2. Active Two-Scale `(J)_{d_{\mathrm{blk}}} + (U)_\delta` Reduction (`8` Modules)

The active constructive architecture decouples the continuum mass-gap sandwich on the unmodified 4D
Wilson measure into two physical-scale mechanisms:
1. **Direct Overlapping-Block Joint Patch-Shell Coercivity `(J)_{d_{\mathrm{blk}}}`** at physical
   block scale $d_{\mathrm{blk}} > 0$ (with lattice half-block step
   $b(\beta) = \lfloor \lceil d_{\mathrm{blk}} / a(\beta) \rceil / 2 \rfloor$, noting that this
   integer rounding is not monotone in $d_{\mathrm{blk}} / a$), forcing an exponential **upper**
   bound on all centered gauge-invariant OS correlators at rate
   $m_{\mathrm{phys}} = (-\ln q_J) / d_{\mathrm{blk}} > 0$ with
   $-\ln q_J \approx 9.85346 \times 10^{-7}$; and
2. **Unit-Variance Zero-Slice / Two-Sample Smoothed Marginal-Rank Non-Collapse `(U)_\delta`** at
   physical time step $\delta > 0$ ($m(\beta) \sim \delta / a(\beta)$), providing a bounded
   ($|F_\varepsilon| \le \sqrt{3}$), centered positive-window gauge-invariant witness (using either
   a unit-variance zero-slice spatial observable or a two-sample scalar rank kernel antisymmetric
   under exchange of its two scalar samples—not $F \circ \Theta = -F$, which would force $C(0) = 0$
   under reflection positivity) with $Z_k \equiv 1$ that prevents continuum Hilbert-space collapse
   (`osChannelClass hΓ none ≠ 0`).

### Unconditionally Proved Components of Direct `(J)_{d_{\mathrm{blk}}}`
- **[JointPatchShellDetectabilityAndBoxFlowContinuumBridge.lean](JointPatchShellDetectabilityAndBoxFlowContinuumBridge.lean)** &
  **[OverlappingBlockJointPatchShellAndContinuumBridge.lean](OverlappingBlockJointPatchShellAndContinuumBridge.lean)**:
  Arbitrary-order overlapping-projector detectability lemma (`WilsonOverlappingProjectorFamily`),
  unit-variance continuum bridge
  `exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness`,
  4D periodic range-metric $9/10$ overlapping link blocks `overlapBlockLinks` ($\Delta = 30$ nearest
  neighbors, plaquette-disjoint commutation `regionGibbsProject_comm_of_plaquetteDisjoint` for
  `gridRangeDist ≥ 2` when $20 k_\mu \le L_\mu$), kernel-verified `996`-tuple radius-6
  positive-square operator identity (`rad6WeightW`, `rad6WeightY`,
  $d_0 = 44455583 / 788232500 \approx 0.05639907$), and proof that `HasJointPatchShellCoercivity` at
  $\theta = 57/1000$ implies 4D bulk slab contraction
  (`hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell`) with certified factor
  $q_J = \sqrt{480713295600 / 480714242939} < 1$.
- **[PositiveCouplingPatchShellPerturbationAndUnifiedBridge.lean](PositiveCouplingPatchShellPerturbationAndUnifiedBridge.lean)** &
  **[PositiveLyapunovAndArbitraryDensityPatchShellBridge.lean](PositiveLyapunovAndArbitraryDensityPatchShellBridge.lean)**:
  4D-volume-independent `9,031`-block patch+shell plaquette count ($\le 280{,}900{,}224\,b^4$),
  Holley–Stroock two-coupling transfer (`hasJointPatchShellCoercivity_target_of_abs_beta_le`,
  proving `(J)` **unconditionally** across all 4D tori for $|\beta| \le \beta_J(b)$ in the regime
  $b \ge 24, L_\nu \ge 40 b$), unified continuum bridge
  `exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank`, Doob–Lyapunov
  shell-healing criterion (`hasJointPatchShellCoercivity_of_positive_lyapunov`), weighted-density
  variational enclosure (`weightedRegionProject`), and positive shifted-plaquette Taylor polynomials
  (`truncExpPoly`).
- **[BoundaryInterfaceReductionAndFiniteTensorEnclosure.lean](BoundaryInterfaceReductionAndFiniteTensorEnclosure.lean)**:
  Exact non-perturbative **4D-to-3D block-boundary interface equivalence**
  (`hasJointPatchShellCoercivity_iff_boundaryReduced`), single-vertex star Haar gauge absorption,
  strict $O(b^3)$ 3D surface-area bound on retained interface links
  (`card_patchRetainedBoundaryLinks_canonical_le_cubic`), and compact `SU(N)` finite-anchor
  partition-of-unity Taylor enclosure *(note: because `weightedRegionProject` divides by a
  configuration-dependent normalizer, a finite polynomial basis for the density alone still
  quantifies over the infinite-dimensional space of continuous gauge-invariant retained/exterior
  tests and does not reduce `(J)` to a finite matrix check)*.

### Unconditionally Proved Components of `(U)_\delta`
- **[OpenBoxSmoothedFlowAndRankWitnessContinuumBridge.lean](OpenBoxSmoothedFlowAndRankWitnessContinuumBridge.lean)**:
  Exact $\mathfrak{su}(N)$ traceless Hermitian force projection `suForceProj`, multi-step open-box
  Lie-exponential 4D Wilson flow `openBoxLieFlow` (strictly preserving positive-time half-torus
  support and 1-step OS reflection positivity on the unmodified Wilson measure), and the bounded
  ($|F_\varepsilon| \le \sqrt{3}$) centered two-sample smoothed marginal-rank witness
  `smoothedMarginalRankWitness` *(standalone single-link derivative helper
  `hasDerivAt_boxWilsonAction_singleLink_flow_zero` flagged for pruning upon Ready carve-out)*.
- **[RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge.lean](RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge.lean)**:
  Width-rescaling relation of `smoothedMarginalRankWitness` under positive affine transformations
  $Y \mapsto s Y + c$ (which rescales the smoothing width rather than leaving fixed-width ranks
  invariant), quantitative $L^1$-coupling stability
  `osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling`, and sharp latent-factor
  positive regression lower bound `twoBoxSmoothedRankFunctional_latentFactor_ge_regression_sq`.
- **[ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean](ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean)**:
  **Unconditional positivity of the concrete unscaled correlated $\chi^2_D$ Gaussian two-box
  smoothed-rank functional** (`twoBoxSmoothedRankFunctional_chiSqCorrelated_ge`) for every $D \ge 1$,
  correlation $|\rho| \le 1$, and smoothing width
  $0 < \varepsilon_0 \le \frac{8 D}{\sqrt{3(D + 2)}}$ on unscaled squared Euclidean norms
  $\|G_\pm\|_2^2 = \sum_{a=1}^D G_{\pm, a}^2$:
  $$C_{\varepsilon_0}\!\left(\|G_-\|_2^2,\; \|G_+\|_2^2;\; \|G_-\|_2^2\right)
    \;\ge\; \frac{3\,\rho^2}{8 D}
      \left(\frac{2 D}{\sqrt{3(D + 2)}} - \frac{\varepsilon_0}{4}\right)^2$$
  (which vanishes at the upper width endpoint and achieves the strictly positive margin
  `canonicalChiSqRankLowerBound D ρ = (D / (8 (D + 2))) * ρ² > 0` for $\rho \ne 0$ on the canonical
  smaller width), together with the non-asymptotic fourth-order $\mathfrak{su}(N)$ Lie-exponential
  plaquette-defect quadratic approximation `abs_unitaryExp_plaquetteDefect_sub_quadratic_le`.

### Unconditionally Proved Boundary-Pin-Free Single-Torus Partition-Defect & Multi-Octave Balanced-Tube Components
- **[SingleTorusPartitionDefectAndHolonomyContraction.lean](SingleTorusPartitionDefectAndHolonomyContraction.lean)** through
  **[SingleTorusBalancedTubeUrsellAndBesselBridge.lean](SingleTorusBalancedTubeUrsellAndBesselBridge.lean)**:
  Boundary-pin-free periodic single-torus Rényi-2 partition defect
  $a_N(L; \beta) = \log Z_N(L, 2L, 2L, 2L; \beta) - \frac{1}{2}\log Z_N([2L]^4; \beta)$, four-axis
  quadratic doubling cascade $a_N(2L; \beta) \le 88\,a_N(L; \beta)^2$ once $a_N(L; \beta) \le 1/100$,
  everywhere inversion equivariance `su2GeodesicMidpoint_inv` on `SUN 2`, weight-inductive
  $K$-octave four-axis balanced-tube coarsening `iterFourAxisOctaveWeight` preserving positivity,
  measurability, local `SU(N)` gauge invariance, and exact product-Haar integrals with zero bulk
  free-energy shift (`singleTorusPartitionDefect_su2_pow_two_mul_eq_iterFourAxisOctave`), exact
  $8 b_0^4 - \frac{1}{2}\cdot 16 b_0^4 = 0$ cancellation of arbitrary signed translation-invariant
  non-wrapping multi-plaquette Ursell clusters (`nonWrappingUrsell_singleTorus_cancel`), and the
  universal rational modified-Bessel bound
  $I_2(\beta)/I_1(\beta) \le \frac{\beta(12 + \beta^2)}{6(8 + \beta^2)}$ for all $\beta > 0$
  (`modifiedBesselRatio_su2_le_rational`).

---

## 3. Explicit Specification of Remaining Unproved Gaps

The active conditional continuum master theorems—
`exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness` (in
[JointPatchShellDetectabilityAndBoxFlowContinuumBridge.lean](JointPatchShellDetectabilityAndBoxFlowContinuumBridge.lean)),
`exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank` (in
[PositiveCouplingPatchShellPerturbationAndUnifiedBridge.lean](PositiveCouplingPatchShellPerturbationAndUnifiedBridge.lean)),
and `exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling` (in
[ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean](ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean))—do
**not** yet resolve the unconditional 4D Yang–Mills Millennium Problem. Specifically, three
substantive mathematical gaps remain open:

### Unproved Gap 1 — Physical-Scale All-Exterior, All-Direction Closure of Direct `(J)_{d_{\mathrm{blk}}}` as $\beta \to \infty$
In conditional $L^2(P_{R_z})$ on a fixed frozen exterior outside the `9,031`-block radius-6 patch
$R_z$, let $X = \sum_{r_i \le 5} w_i Q_i$, $Y = \sum_{r_i \le 4} y_i Q_i$,
$H = \sum_{r_j = 6} Q_j$, $\eta = 10^{-3}$, $\alpha_s = 5922871 / 8682000$, and
$\mathcal{A} = X^2 + \eta X$ (with $[Y, H] = 0$ by plaquette disjointness and $\ker Y = \operatorname{Ran} P_C$
where $C = \bigcup_{r_i \le 4} B_i$). Direct `(J)` at $\theta = 0.057$ is **equivalent** to the
variational $Y$-null Schur-complement / shell-spectrum split
$$Y (\theta - \alpha_s H)_+ \;\preceq\; \mathcal{A} + Y (\alpha_s H - \theta)_+$$
(and **implied** by the smooth heat-semigroup bound
$\theta \|e^{-\tau H} Y^{1/2} f\|^2 \le \langle f, \mathcal{A} f\rangle$ at
$\tau = \alpha_s / (2\theta) \approx 5.984221$) uniformly over **all** frozen exteriors $U$ and
**all** continuous gauge-invariant observables $f$ at physical block scale
$b(\beta_k) = \lfloor \lceil d_{\mathrm{blk}} / a(\beta_k) \rceil / 2 \rfloor \to \infty$.

- **What is obstructed vs. what remains to prove**:
  Single-pass one-sweep Kaczmarz contraction (`0.30590 < 21/65`, continuum corner limit $1/7$) and
  flat 16-color / bisection active-gap relaxations (`w_5 / 4 = 0.01625 < 0.019`) fail even at
  physical scale and have been retired. Furthermore, Direct `(J)` fails in 4D Free Maxwell along any
  perturbative sequence $b^8 \log \beta / \sqrt{\beta} \to 0$ (where long-wavelength
  Bloch-homogenized modes of span $> 10 b$ reach `0.037329 < 0.057` and nonlocal two-photon
  bilinears $|u_*\rangle\langle u_*| \in \mathcal{H}_2^{\mathrm{nonloc}}$ reach `0.031452 < 0.057`,
  whereas local color-singlet plaquette energies $\mathcal{H}_2^{\mathrm{loc}}$ satisfy
  $\ge 0.251000 \gg 0.057$). Closing Direct `(J)` requires a non-perturbative all-exterior proof of
  $\ge 5.7056\%$ inter-block non-Abelian holonomy decoherence (or an equivalent heat-response bound
  on $\int_0^\infty \frac{1 - e^{-\eta t}}{\eta}\langle u, e^{-t X} u\rangle\,dt \le \theta^{-1}\|v\|^2$
  for $u = Y^{1/2} e^{-\tau H} v$) at physical block scale $d_{\mathrm{blk}}$.

### Unproved Gap 2 — Simultaneous Physical-Scale Positive Lower Bound on `(U)_\delta` as $\beta \to \infty$
Preventing continuum Hilbert-space collapse simultaneously with Direct `(J)` requires a uniform
positive correlation lower bound at physical time separation $\delta > 0$ ($m(\beta_k) \sim \delta / a(\beta_k) \to \infty$)
along the **same** lattice spacing sequence $a(\beta_k) \to 0$ (either $C_{F_{\beta_k}}(m(\beta_k)) \ge c_0 > 0$
for a unit-variance zero-slice 3D-spatially-flowed witness via the chord bound $C(m) \ge C(1)^m$ /
transfer-matrix upper mass ratio $-\ln(\lambda_1 / \lambda_0) \le C a(\beta_k)$, or an independent-marginal
pair-law coupling for `smoothedMarginalRankWitness`; note that the symmetric separated-window
three-cost coupling requires $|\rho| \ge 0.99896$ at $D = 3$). Unconditional tile-entropy Gaussian
coupling currently controls polynomial growing windows ($m = \lfloor \beta^{1/72}\rfloor$ for the
zero-slice 3D-flow chord and $m = \lfloor \beta^{1/60}\rfloor$ for direct two-box rank), where
comparable block sizes $b$ remain too small for Direct `(J)`; extending `(U)_\delta` to the common
physical scale $m \sim \delta / a(\beta)$ remains open.

### Unproved Gap 3 — Zero-Atom Exclusion (`ker T = {0}`) & Full Continuum $\mathbb{R}^4$ OS / Wightman Reconstruction
Even assuming Gaps 1 and 2 at a fixed discrete time mesh $t = n\delta$, a Stieltjes-Hankel-positive
moment sequence such as $C(n) = \frac{1}{2}(1/2)^n + \frac{1}{2}\mathbf{1}_{n=0}$ satisfies all
discrete-mesh sandwich bounds while carrying a nontrivial zero atom ($v - 2 T v \in \ker T \ne \{0\}$),
so $T$ is not $e^{-\delta H}$ for a self-adjoint Hamiltonian on the whole cyclic space unless
continuous-time sub-mesh consistency $\lim_{t \to 0^+} C_{\mathrm{cont}}(t) = 1$ excludes the zero
atom ($w_0 \le 1 - C(\Delta t) \to 0$). Completing the full Clay Millennium specification
additionally requires continuum $\mathbb{R}^4$ Schwinger distribution construction, Euclidean $SO(4)$
rotational invariance, locality, Osterwalder–Schrader / Wightman reconstruction on $\mathbb{R}^{1,3}$,
and coverage of every compact simple gauge group beyond $SU(N)$.

---

## Verification Commands

```bash
lake build TruthMines.YangMills4DMassGap.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/YangMills4DMassGap/*.lean
python3 tools/check_submission.py --diff upstream/main
```
