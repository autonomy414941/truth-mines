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
