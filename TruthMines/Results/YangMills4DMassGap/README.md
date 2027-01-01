# Yang--Mills continuum reduction: conditional handoff

This branch contains **conditional checked reductions**, not a solution of
Jaffe--Witten's Yang--Mills existence and mass-gap problem and not a Ready
submission. The two argument-free claims in [Statement.lean](Statement.lean)
are unchanged, including their hypotheses and the required one-loop slope.
There is intentionally no unconditional Solution.lean.

The actual setting is the four-dimensional periodic Wilson law for a
continuous unitary representation of a compact group. As in the existing
statement, the scalar continuum sector must come from fixed finite link
stencils, with both Euclidean and Minkowski non-Wick off-diagonal cumulants;
the positive OS-time gap is required on every specified reflected-double
subsequential limit. This is a narrower scalar-sector formulation than the
full family of Yang--Mills observables, with additional requirements on the
chosen lattice scaling limit.

## Checked components

* [ContinuumBarePartitions](ContinuumBarePartitions.lean) uses the literal
  product-Haar Wilson weight, rather than the normalized probability measure,
  and identifies its mass with the partition function. Stochastic Markov
  blocking preserves the unnormalized masses, hence their purity ratio. The
  half/full time boxes have the same spatial sides. Given an actual
  trace-power realization, the bare logarithmic partition ratio is the
  logarithm of one plus the transfer purity defect.
* [ContinuumBoxPath](ContinuumBoxPath.lean) proves preservation of the
  logarithmic purity and twisted/untwisted mass ratios under normalized
  blocking, and iteration of a **supplied** uniform contraction of the actual
  bare logarithmic purity along a path of boxes. A uniform initial bound
  and contraction factor give a common finite number of steps. The final
  spatial box and physical length still have to be identified with the
  continuum sequence.
* [ContinuumBoxContraction](ContinuumBoxContraction.lean) proves the actual
  Schatten trace-tail to reciprocal-purity bound and the log-ratio version.
  An entry period p0 with physical length a*p0 at most R and defect at most
  exp(-2*m*R) forces a unique positive top mode, all other eigenvalues
  suppressed by exp(-2*m*a), and a long-period defect at most
  3*exp(-2*m*a*p). For growing physical time extent the existing native
  thermal gap criterion then applies to the continuum covariance on dense
  states with vanishing fourth-moment remainder. The extension is on the
  **same spatial box**, not a spatial-volume amplification.
* [ContinuumNoncollapse](ContinuumNoncollapse.lean) proves, for actual
  centered normalized transfer vectors and a positive normalized cross
  covariance, a quantitative lower bound on both Hilbert-basis low-energy
  weights when the explicit high-energy tail is small. A nonzero limit of
  actual connected covariances yields a nontrivial intrinsic vacuum
  complement. A finite-link nonzero polynomial is not such a limit.
* [ContinuumUpperEnergy](ContinuumUpperEnergy.lean) gives a finite upper
  energy bound from the UV logarithmic trace-ratio bound and a sign-sector
  twist ratio strictly below one, **provided** the twist is represented by
  the actual sign-sector trace identity with an even vacuum. It also
  connects positive local low-energy weight to an actual excited mode
  without a center sector.
* [ContinuumRotationRestoration](ContinuumRotationRestoration.lean) uses
  the existing Pythagorean Circle infinite-order and plane-generation
  theorems. The genuine coordinate permutations conjugate the rotation
  with cosine 3/5 and sine 4/5 to every plane. On actual tempered
  Schwinger tests, pointwise limit, continuous limit orbit, and the
  permutation and single-angle cutoff defects tending to zero give
  the full determinant-one rotation identity.
* [ContinuumMasterBridge](ContinuumMasterBridge.lean) is the combined entry
  point. `WilsonBoxApproximation` requires literal bare trace realizations
  for all positive time extents on each spatial box, the terminal
  logarithmic entry bound, bounded physical slab widths, and the native
  insertion covariance and fourth-moment limits. Its limit state is the
  quantization of an actual Schwinger test polynomial. It derives
  `HasOSTimeMassGap`, not assuming it, and derives noncollapse from a
  positive actual cutoff covariance limit. For each reflected-double
  limit the very same construction applies at the same rate.
  `ContinuumCellInputs` collects the independent inputs; the conditional
  exports `continuumMaster_SU2` and `continuumMaster_allSimple` conclude
  the exact two frozen claims only if those inputs are supplied.

## What is not established

Uniform ultraviolet scale transport (UVS) concerns bare partition ratios
and gives no local observable correlation estimates by itself. The
finite-coupling Rényi-2 or Schatten step-contraction estimates must actually
hold on a path of the true boxes and reach every relevant spatial
refinement. Neither that entry nor the UV transport is proved here.
A bound on the log of the twist ratio alone is not a strict upper bound
on the ratio away from one. The latter, and the sign-trace identification,
are separate hypotheses for the upper energy result.

Additional independent Cell-3 requirements remain:

1. Construct true fixed-stencil curvature families and off-diagonal limits,
   including uniform estimates giving the requisite reflected OS-time
   data and full scalar OS data. The single-angle symmetry reduction does
   not establish the single-angle defect or the continuum limit.
2. Supply actual transfer and insertion realizations for general compact
   simple groups, the fourth-moment control, and the dense-state covariance
   identification, including the running test combinations for reflected
   doubles. Trace compatibility of a class of partition functions alone
   is not that identification.
3. Prove the local RG/readout overlap and normalization estimates yielding
   the positive covariance of the same renormalized observable at fixed
   physical separation. The SU(2) and SO(3) finite-link witnesses in
   AllSimpleBridge establish only finite configurations. A center-twist
   bound or an excited mode does not establish the overlap for a
   fixed-stencil local field, especially for centerless groups.
4. Supply actual all-arity scalar Wightman continuation (Laplace match,
   Wick and translation compatibility, and the Minkowski massive
   forward-cone support). The time-only OS spectrum theorem does not
   reconstruct that joint spacetime spectrum in the existing Core.
5. Establish the two non-Wick off-diagonal cumulant witnesses in the
   continuum. The finite plaquette algebra is not a proof of nonzero
   continuum cumulants.
6. For Stage 2, give the compatible faithful unitary representation and
   one-loop slope and the data above for every compact simple group.
   SU(2) and SO(3) representation and slope witnesses do not establish
   the universal existence assertion.

## Sources and scope

Jaffe and Witten, *Quantum Yang--Mills Theory* (Clay Mathematics Institute,
2000), Section 4, is the external existence and gap problem. For the
existing native transfer limit machinery see
Bhattacharjee et al., *The Yang--Mills Mass Gap from One Bound at One
Scale*, version 1, Section 7.7, Lemma 14 and Proposition 4, as cited in
the Core thermal modules. Existing native Givens generation and the
integral-trace proof of the Pythagorean circle density are reused. This
handoff formalizes the conditional partition, overlap, and rotation steps
of the UVS/BR and continuum construction; it makes no claim of new external
unconditional mathematics or of establishing a numerical contraction
threshold.
