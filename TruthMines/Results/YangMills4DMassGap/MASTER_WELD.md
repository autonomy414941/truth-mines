# Conditional continuum master weld

This internal harvest retains the original frozen specification in
[Statement.lean](Statement.lean). It is not a completed Solution to the
Yang–Mills mass gap problem and is not submitted as a separate Result or
Foundation pull request.

## Terminal crossover and common local gas

The precise conditional two-box theorem in [TwoBoxDyadicTail.lean](TwoBoxDyadicTail.lean)
uses the actual positive Wilson transfer on each spatial box. The true
excited heat-trace tail contracts by its square after temporal doubling.
The three spatial extensions use the periodic partition-function
submultiplicativity and exact axis permutations. The small-root map and
its positive fixed point are proved by rational bounds, continuity, and
monotonicity in [TwoBoxScalarContraction.lean](TwoBoxScalarContraction.lean).
Entry at log purity at most 0.023 forces a uniform exponentially decaying
dyadic tail; entry itself is not proved.

[RetainedDefectCrossover.lean](RetainedDefectCrossover.lean) formalizes the
five equivalent crossover conditions from Theorem 5 of *Rigorous UV-to-IR
handover for the retained-density trajectory*. Subsequence extraction and
limsup use extended nonnegative reals, allowing infinite coordinate limits.
[TwoBoxRetainedBridge.lean](TwoBoxRetainedBridge.lean) proves the exact common
extensive-factor cancellation, the actual dyadic retained-family
equivalence under the two partition identities, and finite-box identification
with the native continuum package's logarithmic purity.

Theorem 1 of *Terminal handover: precompactness, isolation of the forced gas,
and the crossover condition* is formalized in [TerminalPrecompactness.lean](TerminalPrecompactness.lean).
The true compact kernel bank and fixed measurable covering map yield a
common subsequence, uniform and L1 density convergence, strictly positive
limit partitions under the original good-neighborhood and KP hypotheses,
and finite limiting defects. Large-field non-compensation and the required
geometric good-neighborhood implication are data, not conclusions.

Theorem 2(a,c) is encoded in the
[ForcedGasIsolation](ForcedGasIsolation/) modules. The actual finite forced
cover splits into the polymers meeting bad sites and a residual ordinary
polymer partition. Native Ursell coefficients and Kotecký–Preiss give the
deleted-cluster exponential, a real quasilocal envelope, and the bounds on
the isolated bad factor, including its winding-core contribution.
[ForcedGasLocalMatching.lean](ForcedGasLocalMatching.lean) preserves the literal original real Ursell coefficient under the common rooted lift.
[ForcedGasWindingLog.lean](ForcedGasWindingLog.lean) treats the distinct
winding remainder of the unconstrained cluster logarithm. The genuine
weighted site estimate gives the volume factor times
epsilon exp(-kappa T) for total diameter at least T.

Theorem 4 uses marked singleton monomers of activity minus one on the bad
set, without applying KP to those signed monomers.
[TerminalSignedGas.lean](TerminalSignedGas.lean) proves the actual finite
partition derivative. [TerminalInterpolation.lean](TerminalInterpolation.lean)
differentiates the complex integral using bounded measurable parameters and
dominated differentiation. [TerminalLogPath.lean](TerminalLogPath.lean)
uses the logarithmic modulus along paths avoiding zeros. In
[TerminalInsertionDensity.lean](TerminalInsertionDensity.lean) the derivative
is the sum of the actual normalized action and polymer insertions, marked
at every site of their support with reciprocal support cardinality.
[TerminalCrossoverResponse.lean](TerminalCrossoverResponse.lean) proves the
exact two-box response and the strict 0.023 criterion under the actual
translation equalities and positive endpoint identities. This proves an
identity, not a uniform finite-size clustering estimate.

Theorems 10–11 of the retained-density handover use the explicit common
local law. [CommonLocalGasKP.lean](CommonLocalGasKP.lean) derives native
weighted KP from the actual sitewise condition (M), using zero-activity
singleton probes. [CommonLocalGasRooted.lean](CommonLocalGasRooted.lean)
counts each connected cluster once by distributing its weight over its
actual site union; the high-order tail is bounded by the inverse power of q.
[CommonLocalGasMatching.lean](CommonLocalGasMatching.lean) expresses local
consistency as actual bijections of short rooted occurrence configurations,
preserving their site incidence, root, overlap graph, weights and integer
orders. It proves equality of the short contributions, not by presuming
equal pressure coefficients. The source's winding bound follows in
[CommonLocalGasCrossover.lean](CommonLocalGasCrossover.lean).
[CommonLocalGasRetained.lean](CommonLocalGasRetained.lean) specializes to
the literal periodic coarse tori of shapes (ell,2ell,2ell,2ell) and
(2ell,2ell,2ell,2ell), with their exact cardinalities. Under the stated
actual polymer representations, common local matching, and common vacuum
factor, the uniform crossover threshold follows at one available scale.
Independent unrelated finite-volume gases need not satisfy the matching.
The existence of the additional-blocking representations is not proved.

## Other verified internal components

- [MandatoryCoverPolynomial.lean](MandatoryCoverPolynomial.lean): the
  exact finite unforced polynomial for a mandatory site cover.
- [RainbowBessel](RainbowBessel/): actual even-torus rainbow classes, the
  normalized Bessel integral identity and its first-zero and positivity
  bounds, and exact single-star adjoint mean and derivative.
- [PhaseBlindCubes](PhaseBlindCubes/): exact native open-cube activities
  and obstruction implications with independently checked finite integer
  certificates. No statement about arbitrary small periodic boxes is made.
- [AxialHaarRatio.lean](AxialHaarRatio.lean) and the axial sweep modules:
  genuine tree-coordinate Haar changes and volume-independent ratio bound
  with the stated geometric chart inputs. [SU2WilsonEnergyBound.lean](SU2WilsonEnergyBound.lean) adds the actual finite SU(2) Wilson energy bound, normalized trace equality and explicit volume-independent correction.
- [PolyakovCeiling/CylinderCeiling.lean](PolyakovCeiling/CylinderCeiling.lean)
  proves the actual SU(2) fixed-box ceiling via spin-one site reflection
  positivity, center-sheet cancellation, wrapping rectangle and finite
  Wilson energy estimates, and the true fixed-box vacuum-word limit.
  For L≥4, 4 dividing L, and β≥51·L³, it proves the literal
  `ContinuumBridge.boxLogPurity` on the periodic (L,2L,2L,2L)
  cylinder with entry L is strictly greater than 3/50.
  This is not uniform UV scale transport or a continuum limit.
- The RenyiAngle modules give exact native star b/18, slab bounds, finite
  Gibbs derivatives, insertion contrast, and five-window inequalities.
  [RenyiAngleActualWilson.lean](RenyiAngleActualWilson.lean) now proves
  the exact finite Wilson log-purity derivative and the covariance,
  angle, and half-period heat-bath inequalities via actual one- and
  two-energy-kernel insertions, identified with the original signed
  Wilson score. No analytic trace-norm derivative is assumed or claimed.
  The ordinary angle derivative is for positive angle, with the zero
  angle statement using Lean's total derivative and its local minimum.
- The normalized plaquette, double-surface and bond/site comparison modules
  establish true finite RP patch identities and replica cancellation.
  Full run-doubling, global weakening, and wedge-Schatten logarithmic
  convexity are not established.
- [PositiveHeatFilter.lean](PositiveHeatFilter.lean) and
  [DyadicHeatFilter.lean](DyadicHeatFilter.lean): the corrected positive
  Chebyshev filter and its finite propagation/approximation bounds.
  Construction of the required physical parallel layer operator and its
  full slow-mode/H-minus-one estimate remains separate.

## Exact coupled-boundary continuation and growing-box components

- [TwoSeamReplica.lean](TwoSeamReplica.lean) identifies the two actual
  short-torus replicas with the doubled temporal cylinder by a link
  reindexing preserving product Haar. The alternative seam is the
  partial replica exchange at floor(L/2). The bounded measurable
  endpoint actions have the exact four partition values
  Zs², Zd, Zd, Zs², and [TwoSeamDifferentiation.lean](TwoSeamDifferentiation.lean)
  proves the actual integrated mixed covariance minus mixed-action
  expectation equals twice the signed log defect. For densities with
  zeros, [TwoSeamRegularization.lean](TwoSeamRegularization.lean) adds
  epsilon to the four actual endpoint densities themselves and proves
  convergence of the integrated response; no uniform termwise
  derivative bound is asserted as epsilon tends to zero.
- [TerminalWeldBankResponse.lean](TerminalWeldBankResponse.lean) applies
  the native common compact kernel bank to every subsequence.
  Every resulting positive L¹ limit has bounded nonnegative
  representatives a.e. equal to its actual densities.
  [TerminalWeldResponse.lean](TerminalWeldResponse.lean) proves
  the signed integrated response is twice the defect, independent of
  such a representative. The real limsup attains its maximum over
  all simultaneous limits, and eventual terminal sup below 0.060 is
  equivalent to the attained maximum response below 0.120. The
  starting index is existential, not arbitrarily prescribed.
- [TwoSeamBoundaryEstimate.lean](TwoSeamBoundaryEstimate.lean) proves
  the boundary-area estimate from actual row-integrated covariance
  and mixed-error bounds. [TwoSeamInteractionTail.lean](TwoSeamInteractionTail.lean)
  gives the weighted site-counting bound for the common quasilocal
  action with explicitly specified nonempty interaction supports and
  seam-locality. [TwoSeamOvershoot.lean](TwoSeamOvershoot.lean)
  proves the exact logarithmic sufficient threshold, zero-power
  case, dyadic rounding and O(b xi(b)) scale from the stated log
  prefactor/correlation-length premises. None supplies the required
  interpolating-state covariance decay by itself.
- [CommonLatticeMatching.lean](CommonLatticeMatching.lean) constructs
  the actual rooted occurrence bijection for two periodic quotients
  of one finite translation-invariant Z^4 template family. Incremental
  connected overlap lifting, the sum of template diameters, projection
  injectivity and rooted uniqueness give the full site incidence,
  overlap graph, order and activity matching. Repeated diameter-zero
  physical singleton labels remain allowed at every order.
  [CommonLatticeAggregation.lean](CommonLatticeAggregation.lean)
  proves exact activity summation for colliding nonempty projected
  supports using the native partition recursion.
  [CommonLatticeWindingBound.lean](CommonLatticeWindingBound.lean)
  obtains the native total-diameter tail 32 ell^4 q^(-ell) under
  the explicit weighted KP and partition representation premises.
  This does not establish that a terminal Yang–Mills trajectory has
  the common representation or quantify method-of-images perturbations.
- [FiniteRGContinuation.lean](FiniteRGContinuation.lean) proves the
  exact J-step partition-preserving identity and error telescope,
  including compatible integer blocking side lengths. The literal
  extensive factors cancel. [ClusterDiameterBudget.lean](ClusterDiameterBudget.lean)
  gives the source's more general conditional exponential cluster-norm
  bound 32 ell^4 B exp(-mu ell/2) and accumulated absolute RG errors,
  with actual convergent cluster expansion and genuine short-rooted
  matching for the specified diameter. This general diameter
  hypothesis is not conflated with the stronger concrete template
  total-order cutoff. The true quotient construction supplies that
  latter case, not an uncontrolled shape-dependent action.
- [GrowingCube](GrowingCube/) identifies the genuine growing-spatial
  cube transfer with the native two-box entry. From alpha≤0.023 it
  proves a uniform positive spectral gap on the actual vacuum
  complement. The stronger log 72 + 0.845·2^j estimate uses the
  separately stated smaller first-step alpha/excited-tail hypotheses;
  the stronger Theorem A was not derived in GrowingCube itself;
  the later SubboxThreshold section gives the verified stronger
  first step and the corrected conservative five-step bound. Actual finite energy variance hierarchy and
  numerical window bounds are established; the score-window mean
  retains its explicit interval-integrability premise. The growing
  spatial geometry is not the frozen fixed-spatial realization.
- [HighMomentDerivative.lean](HighMomentDerivative.lean) and the
  HighMoment modules give true even signed-kernel trace estimates via
  the actual operator absolute value and full basis/diagonal
  integrals, noncommuting Jensen, and the explicit normalized K_m
  chord/Hölder formula. The physical finite log-purity derivative
  uses the actual Wilson energy insertion and the stated normalized
  slab mean realization, reflection/self-adjointness, and endpoint
  interval conditions. The necessary small-interval estimate is not
  established, and no fixed-m linear small-angle asymptotic is
  inferred.

## Summable two-trajectory ultraviolet bridge

The source's fixed-coupling Hypothesis W, marginal/irrelevant
two-trajectory estimates, and volume-uniform intensive response are
distinct hypotheses. Their logical consequences are now verified
without assuming terminal crossover.

- [TwoTrajectoryContraction.lean](TwoTrajectoryContraction.lean)
  proves the exact Theorem 9.1 constants
  A = c + bK/(1-rho),
  C_u = exp(A)(D0 + bD1(1+rho)/(1-rho)^3), and
  C_* = (1+K/(1-rho)) C_u.
  The running maximum along decreasing remaining depth and the
  actual geometric square moment give
  eta_n ≤ C_* /(n+1)^2 + D1 rho^n; the reciprocal telescope gives
  the true summable tail C_*/m + D1 rho^m/(1-rho).
- [TwoTrajectoryWilson.lean](TwoTrajectoryWilson.lean) uses the
  original finite SU(2) partitions at bare dyadic side
  2^N L_p = L_(N+p), with the actual common extensive normalization.
  The fixed-coupling witness k_N gives q_N = k_N-N truncated at zero,
  and the exact exponential Wilson envelope. A separate deterministic
  volume-weighted comparison cancels the common counterterm to yield
  8192·16^p eps_m. Its rate-compatible budget at p=q_m is
  explicitly required; it is not inferred from asymptotic freedom.
- [TwoTrajectoryResponse.lean](TwoTrajectoryResponse.lean) defines
  the actual short/double Gibbs action interpolations on product
  Haar, with ordinary integral and normalized score
  expectations. The volumes are the genuine site-cardinalities.
  Differentiation under the integral is an explicit source condition,
  not a claim of arbitrary nonsmooth differentiability. The
  logarithmic derivative is then 16 L_p^4 (D_d-D_s).
  The independent response estimate H eta_n/L_p^4 gives the uniform
  increment 16 H eta_n, its full summable telescope, and the strict
  nested tail supremum below 0.059 with budget 0.047.
  Theorem twoTrajectory_Wilson_terminal_bridge combines the exact two-loop
  defect-to-coordinate matching, coupled recursion, actual response,
  and simultaneous L¹ density precompactness to obtain (9.10)
  and the vanishing attained terminal maxima (9.11).
- [TwoTrajectoryCrossover.lean](TwoTrajectoryCrossover.lean) proves
  the exact rational c_W < 0.012, the finite-prefix argument
  for every prescribed N0, and Theorem 10.1's uniform Cauchy
  bridge. Its actual compactified absolute supremum over all
  N≥m and p avoids treating an unbounded real supremum as zero.
  A summable uniform increment gives this uniform Cauchy condition,
  and the individually vanishing rows then imply a true uniform
  infrared tail limit.

The physical two-trajectory norm estimates, fixed-coupling strong
Wilson crossover input at the relevant bare sequence, and
volume-uniform difference of intensive Gibbs expectations are not
proved here. The fixed-spatial realization and continuum/Wightman
inputs still remain separate as before.

## Native spectral excess, conditional UV convexity and new dyadic rules

- [BareSpectralExcess.lean](BareSpectralExcess.lean) proves the actual
  infinite-sum Cauchy comparison with the leading unit mode included,
  the exact scalar purity/trace inequalities and inverse threshold,
  and the sharp one-sided spectral excess bound under its stated
  small-defect condition. The condition follows from the strict
  sufficient spectral budget at the relevant Wilson threshold.
  The exact analytic thresholds are retained. For finite decimal
  comparisons the sufficient excited mass 0.0304545339 and necessary
  bound 0.0309478860 use safe directions of rounding. The source's
  0.0102531939 sufficient excess budget at defect at most 0.040
  is verified by rational exponential estimates.
- [BareSpectralWilson.lean](BareSpectralWilson.lean) obtains the
  normalized excited weights by padding actual thermal eigenbasis
  labels with zeros along injective embeddings. Both trace powers
  are equal to the genuine Wilson transfer sums. The identity
  with the actual retained defect follows from the exact bare
  partition identities; no eigenvector comparison is needed.
  The one-sided comparison of the two true spectra is an
  independent input. [BareSpectralWeld.lean](BareSpectralWeld.lean)
  uses the same actual response maximum under the L¹ compactness
  and representative premises and transports the last-box bound
  through the exact finite RG identity when both actual endpoint
  partitions and step errors are specified.
- [UVHessianRemainder.lean](UVHessianRemainder.lean) proves the
  actual local C³ row-summability-to-Hessian bound by segment FTC
  on the open chart, and the dimension-free squared Euclidean
  operator and quadratic-form Schur bounds for the real symmetric
  Hessian matrix. [UVHighFrequencyConvexity.lean](UVHighFrequencyConvexity.lean)
  obtains the genuine second Fréchet derivative of the coordinate
  action with constant, linear, quadratic and remainder terms.
  The true high-frequency subspace is defined by transverse
  membership and vanishing Fourier coefficients below the prescribed
  momentum threshold; the source's Fourier/curvature identities
  are explicit assumptions. Actual curvature domination gives
  the floor c*rho²-eta. [UVRemainderScale.lean](UVRemainderScale.lean)
  proves the actual M=exp((log log b)^2) scaled remainder tends
  to zero at the source rate and gives the dimension-independent
  onset and exact half-curvature floor. No zero momentum, holonomy,
  physical bare UV estimates or general hard-domain correlation
  bound is inferred; the other sections of the source are not
  claimed formalized.
- [SubboxThreshold](SubboxThreshold/) verifies the new stronger
  actual Wilson subbox steps. In particular the native weak
  seed 0.023 gives alpha at the next doubled box at most 0.00511,
  and hence the actual strong physical growing-box gap rate
  log 72 + 0.845·2^j. The independently checked five-step
  implication uses the mathematically valid conservative 0.01541
  bound, not the original rounded-down 0.0154 (the latter is
  not certified by the displayed recurrence). This gives the
  actual threshold characterization under the specified divisible
  spatial sizes. It does not supply an unconditional crossover
  index for each changing bare coupling.
- [TwoShiftHeatOperator.lean](TwoShiftHeatOperator.lean) proves
  the actual averaged positive contraction, unit-translation and
  reflection commutation under the genuine two-shift and dihedral
  assumptions. [DyadicCascadeChebyshev.lean](DyadicCascadeChebyshev.lean)
  proves the normalized polynomial cascade, degree and norm
  bounds and the true shell estimate. [DyadicCascadeWeight.lean](DyadicCascadeWeight.lean)
  integrates against the actual finite spectral measure with
  explicit cumulative bound C L³ s² sqrt(s), giving the
  uniform weighted upper estimate. Actual simultaneous
  heat-bath cover invariance, propagation radius, physical
  spectral measure mass and covariance realization remain required;
  no full physical K_L estimate is asserted.

The old standalone SU(2) to SO(3) Foundation PR was closed at
the owner direction on the independent significance review.
The exact proof branch is preserved. Existing actual cover
homomorphism/surjectivity/kernel and compact-simple group results
in AllSimpleBridge and Witness continue to be used directly;
no unused duplicate cover module was added.

## Repaired interpolated response and selected terminal tails

Source-only verified handoff `57545c83c7aa42f461dc8073a684704ba3c15dba`
adds six modules, following the explicit hypotheses of the repaired
interpolated-response proof.

- [RelativeGapContinuation.lean](RelativeGapContinuation.lean) proves
  the positive absolutely continuous relative-gap continuation under
  the specified almost-everywhere flow inequality and integrated
  budget. It derives the individual exponential comparisons and the
  two optimised scalar moment factors.
- [RelativeSpectrumResponse.lean](RelativeSpectrumResponse.lean)
  proves the response of the convergent excited spectral sums, the
  cancellation of the common vacuum factor, and the resulting trace
  log-purity Lipschitz estimate. The spectral counting and relative
  flow inputs are explicit conditions on the genuine representation.
- [MacroscopicClusterResponse.lean](MacroscopicClusterResponse.lean)
  uses exact root incidences and a finite site sum. Its common-block
  matching requires both the short cluster weights and the actual
  rates to agree, with the short-cluster indexing equivalence.
  Sitewise summability and the weighted large-cluster rate bounds
  give the physical box response with the explicit scale ratio.
  [MacroscopicClusterAnalyticResponse.lean](MacroscopicClusterAnalyticResponse.lean)
  obtains the rate estimates from actual analytic disk families
  through finite phase-aligned Cauchy bounds and summation.
- [ActualInterpolatedResponse.lean](ActualInterpolatedResponse.lean)
  connects each of those representations to actual finite Haar
  partition action paths, deriving the signed score response, its
  ordinary interval integrability and endpoint bound.
- [InterpolatedResponseWeld.lean](InterpolatedResponseWeld.lean)
  gives distinct exact routes: all-step/all-box representations
  yield the existing global uniform response; direct endpoint paths
  at the selected pairs `N ≥ m, p ≥ k m − m` suffice for the
  repaired selected-tail conclusion. The latter uses the summable
  two-trajectory estimate and obtains the strict 0.059 tail budget
  without any upper bound on the crossover index. The actual
  spectral or analytic cluster representation, contraction bounds,
  pure-Wilson seed and endpoint identities remain necessary
  hypotheses. A restricted selected-tail comparison is not
  represented as the older stronger global response premise.

## Fixed ultraviolet endpoint, diffusive cascade, and central cover

- [FixedUVStability.lean](FixedUVStability.lean) proves the source
  weighted marginal/irrelevant difference estimate, the summable
  inverse-square product, the logarithmic rate, and the separate
  cone argument under literal exact matching at the fixed endpoint.
  [FixedUVEndpoint.lean](FixedUVEndpoint.lean) proves the actual
  finite Haar partition comparison with common-volume cancellation,
  exact integer dyadic compatibility, and the single-depth fixed
  physical radius threshold. [FixedUVEndpointWeld.lean](FixedUVEndpointWeld.lean)
  uses real marginal coordinates, actual normed irrelevant
  differences, and the explicit global effective-action norm
  realization. Under the original two-trajectory recurrence and
  bounded endpoint geometry this gives the actual paired Wilson
  defect rate and the separate exact-matched endpoint bound.
  The finite-size spectral criterion, when supplied, gives the
  source physical lower bound. No individual trajectory estimates
  are substituted for the genuine coupled stability; no retuning
  is assumed. Source-only handoff e9f23969c37b2917357771524e36e4311b878459.
- [DyadicCascadeEnvelope.lean](DyadicCascadeEnvelope.lean),
  [DyadicCascadeLocalWindow.lean](DyadicCascadeLocalWindow.lean),
  and [DyadicCascadeDiffusiveWindow.lean](DyadicCascadeDiffusiveWindow.lean)
  are the exact three-file checkpoint from
  615a6ae938301a8a6885cee483fa6b31d54bb473. They prove the repaired
  conditional diffusive-window spectral integral and dyadic
  reciprocal nonsummability bound. The actual Wilson local
  spectral-measure input, not merely positivity of the cascade,
  remains required. No physical unconditional K estimate.
- The nineteen CenterCover modules from exact handoff
  cb2c39a9a4e21305bc33f901f4d3bf8699eef2a3 use genuine finite
  signed central-cover groups, cochain and torus periods, exact
  Haar sector decomposition and monopole fibers. The actual
  signed-cube and monopole action floor, orientation Peierls
  estimates, connected animals, and conditional dressed defect
  comparison and vacuum lift are proved under their stated
  geometric, measurable lift, reflection-positive denominator,
  and actual physical trace realization hypotheses. The safe
  corrected numerical bound for the source intermediate threshold
  is 0.04353, not an unsupported rounded-down 0.0435. These
  modules do not assert all-sector physical clustering, a full
  universality theorem, or the stage-2 continuum Claim.

## Exact finite ring reflection and supplied sweep comparison

- [EvenRingDiameter.lean](EvenRingDiameter.lean),
  [EvenRingReflection.lean](EvenRingReflection.lean),
  [EvenRingUnitaryRemoval.lean](EvenRingUnitaryRemoval.lean), and
  [ExteriorSquareTrace.lean](ExteriorSquareTrace.lean) are the four
  exact finite modules from 15794d07d74d7ebb82e4e31cd48bfa0689e2f273.
  They prove the balanced even-ring diameter, actual finite
  Hilbert-Schmidt reflection inequality for absolute complex trace,
  the finite local commuting-unitary removal with real target score,
  and the same-period native exterior-square trace identity.
  This is not the full interacting continuum convexity statement or
  Claim 33. The actual Gauss/Hopf/Peter-Weyl convergence and the all-twist
  Maxwell bound remain unproved here; the source intermediate bounds
  with an invalid complex ordering and incorrect local adjacent
  comparison are not adopted.
- The exact thirteen-file completion of the separate sweep scope
  05e6ef5ef05cf9ce3aa14bdb1d4bb87db9615190 adds
  [OriginalFourierVariance.lean](OriginalFourierVariance.lean)
  and the native thermal/temporal geometric chord identities,
  [FourteenColorSweepComparison.lean](FourteenColorSweepComparison.lean)
  and its ordered orthogonal projection layers, bounded-transform
  and neighbor comparison, actual Wilson neighbor geometry and
  pointwise nonneighbor commutation,
  [StapleNormalizedAction.lean](StapleNormalizedAction.lean),
  [StapleVarianceEnergy.lean](StapleVarianceEnergy.lean) and the
  [StapleSpectralProjectionBound.lean](StapleSpectralProjectionBound.lean).
  The actual centered Wilson action and covariance are connected
  to the finite static variance identity. The ordered supplied
  fourteen-color projections yield their bounded-transform estimate;
  the actual conditional staple and low projection bounds retain
  the genuine Hilbert projection and color-additive assumptions.
  [DiffusiveWindowReduction.lean](DiffusiveWindowReduction.lean)
  gives the conditional physical reduction using positive K,
  the actual specified inequality and the local spectral measure.
  Neither the full interacting fourteen-color L² schedule nor the
  required interacting spectral-measure bound (12.1) is proved.
  The earlier three-file diffusive checkpoint is reused unchanged.

## Sharp finite transfer gap, logarithmic-frequency criterion, and stage-2 sectors

- [SharpArcoshGap.lean](SharpArcoshGap.lean) proves the sharp
  arcosh spectral lower bound for the actual positive excited Wilson
  vacuum-restriction eigenvalues. The certified lower decimals at
  0.060, 0.040, and 0.0232 are respectively 3.4754505885,
  3.8915396995, and 4.4449900013 (the latter corrects an upward
  rounding in the source). [NeutralRenyiAngle.lean](NeutralRenyiAngle.lean)
  uses an actual sector spectral injection and score realization,
  and [NeutralCrossing.lean](NeutralCrossing.lean) proves the exact
  weighted neutral-angle separation and response integral criterion.
- The LogFrequency modules and
  [ThermalHalfMinimum.lean](ThermalHalfMinimum.lean) from the exact
  fourteen-file handoff 3ad83bed8ce1b11f28d48a9838a93a79417d23ba
  use the true finite Wilson half-period score covariance minimum,
  the actual repeated boxcar distribution and its finite Fourier
  coefficients, Fejer and Chebyshev polynomials, genuine finite
  spectral measures, the real polynomial propagation comparison,
  and exact filtered Fourier orthogonality. Their integer and
  real-exponent criteria bound the covariance by the local
  projection mass for folded frequencies at most 704 log L and
  t at most A log^2 L. The actual interacting sweep's
  spectral-measure/projection identities, full propagation and
  commutation, physical covariance realization and uniform low-mode
  mass estimate remain explicit premises. No N2 exclusion is
  asserted from charged-sector suppression alone.
- The ten verified DressedFlux modules from
  929a872a79e5e00ad463d1a1771a7963bb14a041 establish the finite
  three-page moment error, four-cycle bound, native summable
  spectral bounds, actual finite Fourier inversion and conditional
  defect iterations, finite-law variance and the volume-dependent
  Hilbert compressed-trace limit. The actual glued graph and
  filling, three-page bad law, physical sector comparison and
  reflection positivity, certified uniform seeds, and physical
  covariance realization remain needed. This is not the full
  dressed-flux theorems A or B.
- The ten verified Stage2 modules from
  8ffc341580719444588fa2e12d1d91b6c3e6d7fe prove the genuine
  finite-dimensional continuous unitary SO(3) representation
  cost ratio by actual SU(2) pullback, character decomposition
  and axial trace derivative, with the strict spin-one and
  trivial-copy equality case. The actual cube graph and joint
  cochain Peierls events give the conditional 238 in-probability
  cluster bound when m >= 1.933 and the supplied joint Peierls,
  loop and volume premises hold. The matched-endpoint stability
  and strict 0.0019 seed limit retain the actual marginal and
  irrelevant recursions and the true U comparison hypothesis.
  No unconditional physical Peierls law, U stability input or
  Stage-2 mass gap is asserted.

## Continuum moving tests, conditional global transfer gap, and free Gaussian witnesses

- The exact 23-file source handoff
  2023312b7b3053a907eb80e7110c2855540f3317 supplies
  [SchwartzFrechet.lean](SchwartzFrechet.lean),
  [FloorSiteReflection.lean](FloorSiteReflection.lean), and
  [SeparatedMovingTests.lean](SeparatedMovingTests.lean):
  actual Schwartz completeness and uniform boundedness for moving
  tests, with the native lattice floor and reflected translations.
  [ThermalGlobalVacuumDominance.lean](ThermalGlobalVacuumDominance.lean)
  gives the conditional global transfer gap, retaining the actual
  vacuum-dominance, rest, derivative and convergence hypotheses.
- The ConnectedWick and ConnectedGaussian modules and
  [FreeCurvatureCovarianceNormalization.lean](FreeCurvatureCovarianceNormalization.lean),
  [FreeCurvatureCycles.lean](FreeCurvatureCycles.lean), and
  [FreeGaussianConnectedWitness.lean](FreeGaussianConnectedWitness.lean)
  establish genuine connected native free quadratic Gaussian
  curvature moments, with exact third cumulant zero and fourth
  cumulant 169/(36 pi^8 r^16) under the actual stated cross
  covariance. The finite matching certificates are split into
  independently checked first-partner rows. The proof is not
  a separate assertion of a scalar normal-order shift.
- [TimeBoundaryUniqueness.lean](TimeBoundaryUniqueness.lean) and
  [DisjointTimeTestWitness.lean](DisjointTimeTestWitness.lean)
  connect actual analytic time-slice data to the frozen disjoint
  NotWick predicate under the stated interacting nonzero and
  analyticity premises. None of these modules supplies that
  interacting nonzero premise or unconditional physical thermal
  matching. The frozen Result Claim remains unproved.

## January 2 research-weld source reconciliation

The user-selected thirteen independent research branch commits are now
available through the single private import boundary
[ResearchWeld.lean](ResearchWeld.lean). Each is placed under
`ResearchWeld/` inside this Result, rather than advertised as a new
unconditional Core foundation. The proofs, definitions and hypotheses
are preserved; only the old GaugeTheory namespace is translated
mechanically to this Result's ResearchWeld namespace (two original
trailing-whitespace-only blank lines in the parity module are normalized).
Original fork branches remain unchanged. These are not independent public
PRs. The theorem types, not broad claims in the source commentary, govern
their mathematical scope.

| Exact source commit | Internal chapter and scope |
| --- | --- |
| 3794245ebb23cf4203c8ed31609f154bc1ad4237 | [ConformalCrossRatioTwoFrameRGAndJosephsonExclusion](ResearchWeld/ConformalCrossRatioTwoFrameRGAndJosephsonExclusion.lean): actual finite exterior trace and Ptolemy relations, 4D cross-ratio/Wick witnesses, negative sharp witness, sharp variance persistence and conditional reference/tangent two-frame recursion. |
| 3943e91b35aef9695591e2cdf7c9f2dc2bfbd293 | [ConformalCrossRatioTwoFrameRGAndEndpointSpeedLimit](ResearchWeld/ConformalCrossRatioTwoFrameRGAndEndpointSpeedLimit.lean): distinct bivector encoding, multicycle positivity and all-dimension/subthreshold conclusions, conditional two-frame mixing and convex secant endpoint estimates. |
| 7ca8765abb7d834042a72c882ce64f33f6d4240d | [TwoLoopScheduleCentralConeAndPosteriorTransfer](ResearchWeld/TwoLoopScheduleCentralConeAndPosteriorTransfer.lean): scalar/coexact symbol bounds, finite chord cone, explicit two-loop schedule estimates, conditional covariance and posterior gap transfer; not an actual all-G RG construction. |
| 129360ca32d575b91976b8c492030b8696375431 | [ParityHeightSlicePosteriorAndPeriodicOSBridge](ResearchWeld/ParityHeightSlicePosteriorAndPeriodicOSBridge.lean): finite parity-height lattice coercivity, conditional posterior SNR and actual formal finite-thermal/periodic bounds under their stated spectral and covariance inputs. |
| bfbeabaafb3fe099ef90f9891a5d3278db513877 | [DispersionTightnessAndVacuumPressureSlope](ResearchWeld/DispersionTightnessAndVacuumPressureSlope.lean): finite spectral windows, pressure-eigenstate-slope identities under their original data, finite F2 cochain obstruction and separated-slab budgets. |
| 26bd52b1bae143d1637a070e860096b5a1d3484c | [StoppingCouplingSusceptibilityAndZeroFreeStrip](ResearchWeld/StoppingCouplingSusceptibilityAndZeroFreeStrip.lean): scalar doubling and finite partition bounds, integrated susceptibility crossing and conditional ring/variance Fisher-zero estimates. |
| 74907f8787ce3569f3471f575cadbbdc1bbba9f9 | [HolomorphicCoerciveExclusionAndCauchyPolymerBridge](ResearchWeld/HolomorphicCoerciveExclusionAndCauchyPolymerBridge.lean): finite incidence/Ising and partition-ratio bounds, complex ray and strip estimates, scalar wrap cancellation and tail budgets under explicit holomorphic/coercivity/wrapping premises. |
| a7bd17c76ca3a668b39f7b99460a98c4b8605ebb | [ElectricMagneticDoublingAndTerminalTightness](ResearchWeld/ElectricMagneticDoublingAndTerminalTightness.lean): four-star finite form inclusion-exclusion, nonnegative twist bound and signed Pfaffian foil, conditional scalar doubling and spectral moment estimates. |
| 81f3eb79ed79bde67db3cee29a839114fba26ac1 | [OddSiteSymmetricExtensionAndPyramidGlobalMinimizer](ResearchWeld/OddSiteSymmetricExtensionAndPyramidGlobalMinimizer.lean): distinct actual finite odd-cube Dirichlet form floor/witness and hypercubic parity, then conditional full-link coercivity and collar inequalities. |
| 3a5e7a7dfdd49a4334d19fd7a5911fa4de507744 | [ReverseMartingaleIRAndTerminalClusterBridge](ResearchWeld/ReverseMartingaleIRAndTerminalClusterBridge.lean): real telescoping and norm bounds under supplied reverse-martingale estimates, quantitative cross-cumulant and coexistence formulas, finite exterior-square identities and conditional positivity. |
| 933f08e9adbe0c00727a140bfc969b86ea876714 | [TwoFramePalindromicEntryAndTwoStageCumulantRG](ResearchWeld/TwoFramePalindromicEntryAndTwoStageCumulantRG.lean): genuine finite-list group-word palindrome classification, explicit staircase comparison, conditional small-ball/two-frame/source-RG and stopping-scale cumulant estimates. |
| 4d2bc07c0be0237492cec5d061d667818eac343a | [Stage2QuotientFineLandingAndObstructions](ResearchWeld/Stage2QuotientFineLandingAndObstructions.lean): true periodic cochain and cellular blocking period identities, scalar quotient cancellation/defect/landing and non-RP/toron foils under explicit hypotheses. |
| 20270753b983b5bcc77bc04a7b63edebee6da1d6 | [UVPuncturedTubeAndSkeletonPersistence](ResearchWeld/UVPuncturedTubeAndSkeletonPersistence.lean): quantitative adapted-tube, multi-history, coercivity and skeleton persistence estimates with the supplied local holomorphic and derivative data. |

The overlapping 379/394 cross-ratio and two-frame themes are not counted as
two resolutions of the physical issue. The 394 chapter is the reference for
its multicycle/all-dimension and endpoint statements; 379 retains its
complementary actual finite matrix exterior trace, negative witness, sharp
variance persistence and reference/tangent formulations. No duplicate named
declaration, duplicate original Core file, or repeated copy of the already
integrated Batch3–8 sources is introduced. These complementary verified
encodings are not assumed interchangeable without a model identification.
The analogous newer scalar conditional cumulative error bounds and older
actual finite Gaussian witness remain distinct. No uniform physical
interpolated response, full nonperturbative UV transport, interacting
covariance dominance, all-G crossover or continuum restoration is inferred
from the conditional theorem names.

The separate older native decimation/flux handoff
2c333fb6a68a489faecdeb46276d86272a154d15 is also imported in its eight exact
original Result files. [PhysicalVacuumDecimation.lean](PhysicalVacuumDecimation.lean)
constructs the genuine positive physical fine Wilson vacuum and its
pushed-law weighted isometry with W*W=I, exact coarse constant mapping and
actual gauge/electric seam intertwining. [SpatialElectricWalsh.lean](SpatialElectricWalsh.lean)
provides the actual full eight-electric-sector decomposition, and
[SpatialMagneticSectors.lean](SpatialMagneticSectors.lean) gives the eight
separate twisted blocks and their own normalized contractions. The latter
are not electric sectors of one untwisted operator. These actual objects
supply a reusable native representation for future physical scale
comparison, but the identification of the pushed law with a particular
coarse Wilson law, cross-sector strict common gap, relative-density bounds
and the 0.864 anchor are not proved. The old audit explicitly rejects
unfiltered Radon–Nikodym comparison.

The other earlier verified branches remain exact separately preserved:
dyadic cochain/Bianchi and actual Hessian/frame handoff
4160c80579ea09cfea54dc56aa23603edc672ee3 (103 Core modules) and UVS
invariant algebra/balanced Haar/blocked Hessian handoff
ec5328fd6949003cfaf9adb6021ce1cb8f87a879 (30 Core modules). The present
thirteen scalar/finite research chapters do not import them. No verified
identification of their different actual lattice/fiber/Hessian types
with the present continuum master assumptions was supplied, and the
previous decision not to bulk import the 103-file chapter without a
consumer remains in force. The existing adopted StationaryGap package
is already in upstream; its small-curvature stationary theorem is not
a continuum all-sector mass gap, and is not duplicated here.

## Complementary exterior-square speed limit and orthogonal-seam landing

The two newly anchored, originally verified source commits are included once
in the internal ResearchWeld namespace, in the same joint import boundary:

- 863fe0d0f2d94dec49cae5f8fb6e3c4569a10341,
  [SchattenSpeedLimitSliceMutualInfoAndOrthogonalSeamLanding](ResearchWeld/SchattenSpeedLimitSliceMutualInfoAndOrthogonalSeamLanding.lean):
  actual finite symmetric nonnegative matrix slice mutual-information
  identity and bound under its stated quadratic/spectral hypotheses,
  genuine six-staple finite quaternion-coordinate identities, finite
  ground-isolated excited-weight speed limit with its required derivative
  data, actual ZMod seam sums, and explicit conditional total-variation,
  Wasserstein influence and Dobrushin estimates.
- 75eedef8c2f938a632cb60e53f0068db3f006a1c,
  [ExteriorSquareSpeedLimitAndOrthogonalSeamLanding](ResearchWeld/ExteriorSquareSpeedLimitAndOrthogonalSeamLanding.lean):
  finite off-diagonal spectrum square identity, the
  13/(1000 V) exterior-square step under its precise supplied convex
  secant and path-comparison premises, fixed numerical impurity
  certificate, actual Fin periodic seam sums, total-variation tilt
  and conditional landing estimates, the cubic slab gap criterion, and
  exact ordered-spectrum initial-segment excess counting/half-time tail.

Both source files retain their original definitions, hypotheses and proof
bodies via reversible namespace relocation. Their shared speed-limit
constant and related scalar consequences are not counted twice as distinct
physical advances. The same short names for torus norm, distance and
seam factorization denote explicitly different source encodings: the
ZMod version gives equality for all real m, a raw coth fourth-power bound
and thickened upper estimate; the Fin version supplies exact thickened
eightfold factorization, a sharper finite geometric sum and the
small-m 81 q(a)^2/m^4 bound. The canonical finite equivalence is not
substituted as an unproved model-identification step. The cusp foils in
the two files use distinct quantified global signed-moment versus
existential finite absolute-quotient estimates. The Finset TV theorem
also proves the stronger tanh(a/2) bound; the other chapter retains the
actual mixed-tilt influence coefficient and slice information inequality.
The finite ordered-energy count and half-time tail are distinct from the
previous summable-weight BareSpectralExcess comparison; the new finite
off-diagonal formula does not replace the actual compound-matrix
ExteriorSquareTrace proof.

These are useful conditional quantitative refinements and exact finite
identities/foils, not a derivation of the true Wilson path convexity or
its listed comparison assumptions, of an actual interpolating-field
covariance bound on the physical seam, of the KP/Wasserstein/TV influence
hypotheses, or of universal transfer or mass-gap discharge. The original
master geometry and physical limits remain required.

## The remaining actual master inputs

The conditional [ContinuumMasterBridge.lean](ContinuumMasterBridge.lean)
is not weakened. Its WilsonBoxApproximation bare entry is for the specified
spatial transfer at a time period whose physical length is bounded by a
fixed radius. The two-box theorem instead uses spatial sides equal to
twice the entry time period. Equating those sides throughout an actual
scaling trajectory would force bounded physical spatial volume, contrary
to the frozen trajectory's divergence conditions. A genuine quantitative
transfer to the required spatial trace realization remains necessary.
The input UV scale transport, actual terminal entry or common-local-gas
representation, fixed-stencil continuum limit, independent Cell-3 survival,
non-Wick cumulants, massive Wightman continuation and reflected-double
identification cannot be obtained merely from the finite identities above.
In particular no new kernel-checked theorem of either frozen Claim is
asserted by this internal module collection.
