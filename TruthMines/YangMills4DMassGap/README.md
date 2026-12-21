# Four-Dimensional `SU(N)` Lattice Yang–Mills Theory: Active Two-Scale `(J)_{d_{\mathrm{blk}}} + (U)_\delta` Constructive Architecture (Draft)

This package develops a machine-checked Lean 4 formalization (`23` modules + `Main.lean`, `0 sorry`,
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
> the minimal active two-scale `(J)_{d_{\mathrm{blk}}} + (U)_\delta` route (all abandoned 1D-wire RG,
> strong-coupling Dobrushin, and superseded conditional-wrapper modules have been removed from the
> PR diff). Sections 1–2 below list what is **unconditionally machine-checked** in Lean 4; Section 3
> states plainly and quantitatively the **exact remaining unproved gaps** that still separate the
> conditional continuum master bridges from an unconditional solution of the Millennium Problem.

---

## 1. Unconditional 4D `SU(N)` Wilson & Osterwalder–Schrader Hilbert Foundations (`13` Modules)

- **[SUNHaar.lean](SUNHaar.lean)** & **[SUNCasimir.lean](SUNCasimir.lean)**: Compactness and
  bi-invariant Borel Haar probability measure `sunHaar N` on `SUN N`, cyclic center embedding
  `centerPhase N k` with character orthogonality `sum_centerScalar_eq_zero` ($N \ge 2$), and an
  explicit $N^2$-element Hermitian traceless generator family `suGenerator N α` satisfying
  `sunExp B hB htr t ∈ SUN N` and the exact quadratic Casimir identity `sum_suGenerator_sq`:
  $$\sum_{\alpha \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N} (T_\alpha)^2 \;=\; \left(N - \frac{1}{N}\right) I_N.$$
- **[Lattice4DWilson.lean](Lattice4DWilson.lean)** & **[PlaquetteIncidence.lean](PlaquetteIncidence.lean)**:
  4D periodic lattice sites `Site4D L`, links `Link4D L`, plaquettes `Plaquette4D L`, partition
  function positivity `partitionFunction_pos`, local $SU(N)^{\Lambda_L}$ gauge invariance, unbroken
  temporal $\mathbb{Z}_N$ center symmetry (`wilsonExpectationC_polyakovLoop_eq_zero` for all
  $N \ge 2$, $\beta \in \mathbb{R}$), and 4D plaquette-link incidence geometry (`rootedIncidentHolonomy`).
- **[TimeReflectionAction.lean](TimeReflectionAction.lean)**,
  **[OSReflectionPositivity.lean](OSReflectionPositivity.lean)**,
  **[TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean)**,
  **[SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean)**, &
  **[LinkReflectionPositivity.lean](LinkReflectionPositivity.lean)**:
  Exact 4D Osterwalder–Seiler reflection positivity ([Osterwalder & Seiler 1978](https://doi.org/10.1016/0003-4916(78)90039-8))
  across **both** site hyperplanes (`wilsonExpectationC_siteReflect_pos` across $x_0 = 0, M$) and
  mid-plane link hyperplanes (`wilsonExpectationC_linkReflect_pos` across $x_0 = 1/2, M + 1/2$) on
  even-time tori $L_0 = 2M$, yielding all-order unshifted and shifted Hankel matrix
  positive-semidefiniteness for connected gauge-invariant correlators at all couplings $\beta \ge 0$.
- **[FoldedSliceDecomposition.lean](FoldedSliceDecomposition.lean)** &
  **[CenterNeutralClusterGap.lean](CenterNeutralClusterGap.lean)**:
  Folded-slice conditional Gibbs transfer operators `foldedTransfer` and `blockFoldedTransfer`,
  Elitzur pure-gauge zero-mode annihilation across thickness $\ell \ge 2$ at all $\beta \in \mathbb{R}$,
  and exact equivalence (`hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices`)
  between 4D bulk centered gauge-invariant slab covariance decay
  `HasCenteredGaugeInvariantSlabCovarianceDecay` and pure 3D spatial-collar covariance decay.
- **[ContinuumMassGapBridge.lean](ContinuumMassGapBridge.lean)** &
  **[MultiTimeOSHilbert.lean](MultiTimeOSHilbert.lean)**:
  Two-loop pure $SU(N)$ asymptotic-freedom spacing `twoLoopLatticeSpacing`, all-order Stieltjes
  double-Hankel positivity (`IsStieltjesHankelPositiveCorrelator`), multi-time positive-window
  gauge-invariant observables (`IsMultiTimePosWindowObservable`, `osCorrelator`), construction of the
  complexified null-space quotient pre-Hilbert space `OSQuotientSpace hΓ` with self-adjoint
  time-shift semigroup `osQuotientShift`, and the renormalization-free ($Z \equiv 1$)
  OS-norm-bounded common-subsequence continuum semigroup contraction theorem
  `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`.

---

## 2. Active Two-Scale `(J)_{d_{\mathrm{blk}}} + (U)_\delta` Reduction (`10` Modules)

The active constructive architecture decouples the continuum mass-gap sandwich on the unmodified 4D
Wilson measure into two physical-scale mechanisms:
1. **Macroscopic Overlapping-Block Contraction `(J)_{d_{\mathrm{blk}}}`** at physical block scale
   $d_{\mathrm{blk}} > 0$ ($b(\beta) = \lceil d_{\mathrm{blk}} / (2 a(\beta))\rceil$), forcing an
   exponential **upper** bound on all centered gauge-invariant OS correlators at rate
   $m_{\mathrm{phys}} = (-\ln q_J) / d_{\mathrm{blk}} > 0$; and
2. **Smoothed Open-Box Marginal-Rank Non-Collapse `(U)_\delta`** at physical UV smoothing scale
   $\delta > 0$ ($m(\beta) \sim \delta / a(\beta)$), providing a bounded ($|F_\varepsilon| \le \sqrt{3}$),
   mean-zero, reflection-antisymmetric gauge-invariant witness with $Z_k \equiv 1$ that prevents
   continuum Hilbert-space collapse (`osChannelClass hΓ none ≠ 0`).

### Unconditionally Proved Components of `(J)_{d_{\mathrm{blk}}}`
- **[JointPatchShellDetectabilityAndBoxFlowContinuumBridge.lean](JointPatchShellDetectabilityAndBoxFlowContinuumBridge.lean)** &
  **[OverlappingBlockJointPatchShellAndContinuumBridge.lean](OverlappingBlockJointPatchShellAndContinuumBridge.lean)**:
  Arbitrary-order overlapping-projector detectability lemma (`WilsonOverlappingProjectorFamily`),
  4D periodic range-metric $9/10$ overlapping link blocks `overlapBlockLinks` ($\Delta = 30$ nearest
  neighbors, plaquette-disjoint commutation `regionGibbsProject_comm_of_plaquetteDisjoint` for
  `gridRangeDist ≥ 2`), kernel-verified `996`-tuple radius-6 positive-square operator identity
  (`rad6WeightW`, `rad6WeightY`, $d_0 = 44455583 / 788232500$), and proof that
  `HasJointPatchShellCoercivity` at $\theta = 57/1000$ implies 4D bulk slab contraction
  (`hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell`) with certified factor
  $q_J = \sqrt{480713295600 / 480714242939} < 1$.
- **[PositiveCouplingPatchShellPerturbationAndUnifiedBridge.lean](PositiveCouplingPatchShellPerturbationAndUnifiedBridge.lean)** &
  **[PositiveLyapunovAndArbitraryDensityPatchShellBridge.lean](PositiveLyapunovAndArbitraryDensityPatchShellBridge.lean)**:
  4D-volume-independent `9,031`-block patch+shell plaquette count ($\le 280{,}900{,}224\,b^4$),
  Holley–Stroock two-coupling transfer (`hasJointPatchShellCoercivity_target_of_abs_beta_le`,
  proving `(J)` **unconditionally** across all 4D tori for $|\beta| \le \beta_J(b)$),
  Doob–Lyapunov positive ground-state shell-healing drift (`hasJointPatchShellCoercivity_of_positive_lyapunov`),
  sweep-free weighted-density variational enclosure (`weightedRegionProject`), and positive shifted-plaquette
  Taylor polynomials (`truncExpPoly`).
- **[BoundaryInterfaceReductionAndFiniteTensorEnclosure.lean](BoundaryInterfaceReductionAndFiniteTensorEnclosure.lean)**:
  Exact non-perturbative **4D-to-3D block-boundary interface equivalence**
  (`hasJointPatchShellCoercivity_iff_boundaryReduced`), single-vertex star Haar gauge absorption,
  strict $O(b^3)$ 3D surface-area bound on retained interface links
  (`card_patchRetainedBoundaryLinks_canonical_le_cubic`), and compact `SU(N)` finite-anchor
  partition-of-unity Taylor enclosure.
- **[HybridShellHealingLinearGapAndQuadrantDependenceBridge.lean](HybridShellHealingLinearGapAndQuadrantDependenceBridge.lean)** &
  **[KaczmarzBlockSweepContractionAndPatchPoincareBridge.lean](KaczmarzBlockSweepContractionAndPatchPoincareBridge.lean)**:
  Globally bounded smooth-hinge sigmoid Lyapunov family `boundedHingeLyapunov ∈ [1, M]` (eliminating
  clean-exterior exponential Jensen drag while healing vortex-obstructed shell seams), first-order
  completing-the-square linear-gap relaxation (`hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov`,
  removing all $4{,}651^2$ off-diagonal residual cross-terms), and the **exact constant-1 Kaczmarz
  alternating-projection Pythagorean inequality** `regionGibbsProject_sq_sub_foldBlockSweep_le_sum_residual_sq`
  (zero block-count or color-count factor loss at any $\beta \in \mathbb{R}$), proving that any
  one-sweep centered $L^2(P_{A_z})$ contraction $\rho_z(U) \le 43/100$ on 3D-boundary-reduced
  observables over good shells (with $\rho_z(U) = 1$ permitted on vortex shells healed by
  `boundedHingeLyapunov`) implies `(J)` at $\theta = 57/1000$
  (`hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov`).

### Unconditionally Proved Components of `(U)_\delta`
- **[OpenBoxSmoothedFlowAndRankWitnessContinuumBridge.lean](OpenBoxSmoothedFlowAndRankWitnessContinuumBridge.lean)**:
  Exact $\mathfrak{su}(N)$ traceless Hermitian force projection `suForceProj`, multi-step open-box
  Lie-exponential 4D Wilson flow `openBoxLieFlow` (strictly preserving positive-time half-torus
  support and 1-step OS reflection positivity on the unmodified Wilson measure), and the bounded
  ($|F_\varepsilon| \le \sqrt{3}$) reflection-antisymmetric smoothed marginal-rank witness
  `smoothedMarginalRankWitness`.
- **[RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge.lean](RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge.lean)**:
  Scale/shift invariance of `smoothedMarginalRankWitness` under affine rescalings $Y \mapsto s Y + c$,
  quantitative $L^1$-coupling / Kantorovich stability
  `osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling`, sharp latent-factor positive
  regression lower bound `twoBoxSmoothedRankFunctional_latentFactor_ge_regression_sq`, and
  sweep-free 3D finite-anchor interface reduction.
- **[ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean](ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean)**:
  **Unconditional positivity of the concrete correlated $\chi^2_D$ Gaussian two-box smoothed-rank
  functional** (`twoBoxSmoothedRankFunctional_chiSqCorrelated_ge`) on `MeasureTheory.gaussianReal 0 1`
  for every $D \ge 1$, correlation $\rho \in (0, 1)$, and smoothing width $\varepsilon > 0$:
  $$\mathcal{R}_\varepsilon\!\left(\tfrac{1}{2D}\sum_{a=1}^D U_a^2,\; \tfrac{1}{2D}\sum_{a=1}^D V_a^2\right)
    \;\ge\; 3\,\frac{\min(1, \varepsilon)^2}{(2 + \varepsilon)^4}
      \left(\frac{D}{8(D + 2)}\,\rho^2\right)^2 \;>\; 0,$$
  together with the non-asymptotic fourth-order $\mathfrak{su}(N)$ Lie-exponential plaquette-defect
  quadratic approximation `abs_unitaryExp_plaquetteDefect_sub_quadratic_le`.

---

## 3. Explicit Specification of Remaining Unproved Gaps

The two active conditional master theorems at the top of the dependency DAG—
`exists_continuum_osQuotient_massGap_of_oneSweepContraction_and_rescaledCoupling` (in
[KaczmarzBlockSweepContractionAndPatchPoincareBridge.lean](KaczmarzBlockSweepContractionAndPatchPoincareBridge.lean))
and `exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling` (in
[ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean](ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization.lean))—do
**not** yet resolve the unconditional 4D Yang–Mills Millennium Problem. Specifically, three
substantive mathematical gaps remain open:

### Unproved Gap 1 — Non-Perturbative UV-to-IR Crossover Closure of `(J)_{d_{\mathrm{blk}}}` as $\beta \to \infty$
In the continuum master theorems, uniform macroscopic slab contraction along a weak-coupling sequence
$\beta_k \to \infty$ requires `(J)_{d_{\mathrm{blk}}}` (for instance, via the one-sweep 3D-boundary
contraction bound `h_sweep_heal` with $\rho_z(U) \le 43/100$ on clean shells plus positive
`boundedHingeLyapunov` drift on obstructed shells, or via the 3D finite-anchor Taylor interface
inequality `hJ_anchor`) at lattice block size $b(\beta_k) = \lceil d_{\mathrm{blk}} / (2 a(\beta_k))\rceil \to \infty$.

- **Why perturbative small-field or fixed-$b$ arguments cannot close `(J)_{d_{\mathrm{blk}}}`**:
  Because `(J)_{d_{\mathrm{blk}}}` rigorously implies a physical mass gap
  $m_{\mathrm{gap}} \ge (-\ln q_J) / d_{\mathrm{blk}} > 0$, `(J)_{d_{\mathrm{blk}}}` is **strictly
  false** whenever the physical block size $d_{\mathrm{blk}}$ is much smaller than the physical
  correlation length $\xi_{\mathrm{phys}}$ (in the free massless limit $\kappa = 0$, the exact
  4D grid Rayleigh infimum is $c_z(0) \approx 0.03666 < 0.057$; in 4D $SU(2)$ Monte Carlo checks at
  fixed small block size $b = 4$, the two-slab spatial-Polyakov Friedrichs cosine reaches
  $\kappa_{\mathrm{1D}} = 0.6718$ at $\beta = 2.30$ and $\kappa_{\mathrm{1D}} = 0.5049$ at
  $\beta = 14.00$, violating the $\kappa_{\mathrm{1D}} \le 0.2647$ threshold).
- **What actually holds numerically vs. what remains unproved**:
  Once $d_{\mathrm{blk}}$ reaches the physical IR confinement scale ($d_{\mathrm{blk}} \gtrsim 2.6\,\xi_{\mathrm{phys}}$),
  4D $SU(2)$ simulations on $13\times 6^3$ and $12\times 6^3$ confirm strong clean-shell two-slab
  contraction ($\kappa_{\mathrm{1D}} = 0.0554, 0.0392, 0.0119 \ll 0.2647$ at $\beta = 2.50, 2.77378, 4.00$)
  and outer-collar `boundedHingeLyapunov` vortex healing even against adversarial random-Haar or
  antipodal inner boundaries (`w_shell * D_heal ≈ +0.50 >> +0.057`). Proving this **unconditionally**
  as $\beta \to \infty$ requires non-perturbative analytical control of the UV-to-IR crossover from
  bare scale $a(\beta)$ across $b(\beta) \sim d_{\mathrm{blk}} / a(\beta) \to \infty$ into the
  strong effective coupling regime $g_{\mathrm{eff}}^2(d_{\mathrm{blk}}) = O(1)$ (whereas finite
  3D-interface anchor nets scale super-exponentially in $b(\beta)^3$ and are non-constructive as
  $b(\beta) \to \infty$).

### Unproved Gap 2 — Multi-Scale UV Renormalization & Running-Coupling Control of `(U)_\delta` as $\beta \to \infty$
While `twoBoxSmoothedRankFunctional_chiSqCorrelated_ge` proves unconditional positivity of the
correlated $\chi^2_D$ Gaussian two-box rank functional, transferring that positivity to the 4D
$SU(N)$ Wilson measure in `exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling`
requires the quantitative $L^1$-coupling hypothesis `hcoup`:
$$\mathbb{E}_{\mathrm{joint}}\!\left[|s_k Y_-(U) - G_-(\omega)| + |s_k Y_+(U) - G_+(\omega)|\right] \;\le\; \eta$$
with $\eta$ smaller than the correlated-$\chi^2_D$ margin along $m(\beta_k) \sim \delta / a(\beta_k) \to \infty$.

- **Why single-step $U \equiv I$ linearization does not close `hcoup` in the continuum limit**:
  Single-step perturbative expansion (`abs_unitaryExp_plaquetteDefect_sub_quadratic_le`) converges to
  the bare tree-level Gaussian $\chi^2_D$ model at **fixed** lattice box size $m$ as $\beta \to \infty$.
  Along the physical continuum trajectory $m(\beta) \sim \delta / a(\beta) \to \infty$ at fixed
  physical flow scale $\delta > 0$, however, (a) Lüscher gradient-flow running-coupling
  renormalization drives $m(\beta)^4 \langle Y_{m(\beta)}\rangle_\beta \to C_{\mathrm{L\ddot{u}scher}}\,g_{\mathrm{ren}}^2(\delta) = \Theta(1)$
  rather than bare $O(1/\beta)$ (already `3.92x–4.39x` above bare tree level at $m = 2, 3$,
  $\beta = 2.51, 2.64$ in 4D $SU(2)$), and (b) the open box $|B_\pm| \sim m(\beta)^4$ contains
  exponentially many UV large-field fluctuations over $S \sim m(\beta)^2$ flow steps. Discharging
  `hcoup` (or an equivalent positive-time lower bound on `osCorrelator ... (smoothedMarginalRankWitness ...)`)
  as $\beta \to \infty$ requires multi-scale UV renormalization across $\log_2 m(\beta)$ scales.

### Unproved Gap 3 — Full Continuum $\mathbb{R}^4$ Osterwalder–Schrader / Wightman Reconstruction
Even assuming Gaps 1 and 2, the formal continuum conclusion constructs a subsequential discrete-mesh
($t = n\delta$) self-adjoint contraction semigroup on the multi-channel null-space quotient
pre-Hilbert space `OSQuotientSpace hΓ` under two-loop asymptotic-freedom lattice spacing
`twoLoopLatticeSpacing`. Completing the full Clay Millennium specification additionally requires
subsequence uniqueness / continuum $\delta \to 0$ Schwinger distribution construction on $\mathbb{R}^4$,
recovery of full $SO(4)$ Euclidean rotational invariance (decoupling higher spins subduced into
lattice hypercubic channels), and full Osterwalder–Schrader reconstruction of a Poincaré-invariant
Wightman quantum field theory on $\mathbb{R}^{1,3}$.

---

## Verification Commands

```bash
lake build TruthMines.YangMills4DMassGap.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/YangMills4DMassGap/*.lean
python3 tools/check_submission.py --diff upstream/main
```
