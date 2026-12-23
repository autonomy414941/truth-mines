# Corrected neutral-scalar OS II reconstruction

This source-only preservation branch is not a pull request. It preserves the
proof as normal project modules instead of a separate replay overlay or patches
embedded in the project. Its materialized project build and verification are
separate from earlier author replay of the proof sources.

## Statements and scope

- **OSWOriginalRelativeTesting.original_relative_OSII_theorem_4_1** gives the
  exact difference-coordinate chronological Schwartz formula and real growth
  estimate in Theorem 4.1 of
  [Osterwalder–Schrader II, §IV](https://scispace.com/pdf/axioms-for-euclidean-green-s-functions-ii-with-an-appendix-4g1guiqrrx.pdf#page=8),
  under E0′, E1, and E2 alone. No permutation or cluster axiom is used there.
- **OSWPointJetsComplex.corrected_OSII_tempered_time_tube_with_real_trace**
  proves Theorem 4.3: all complex time differences in the right half-plane,
  continuous spatial gaps, the polynomial estimate (4.6), and the real trace
  of the original ordered Schwinger data.
- **OSWOriginalFlatInput.original_scalar_OSII_reconstruction** states the
  distributional E′→R′ theorem on the original collision-flat tests. It gives
  the full neutral-scalar Wightman conditions and linear arity growth, an
  actual jointly holomorphic forward-tube Wick kernel with integrable strict
  ray pairings and rotation/permutation charts for the Euclidean values, and
  uniqueness even against arbitrary competing full-test assignments. It does
  not identify two independent choices of ambient contact counterterms. The
  original flat distributions determine the same intrinsic positive-time
  Hilbert space, vacuum and semigroup up to a specified isometric intertwiner.
- The [model consumer](../../../../YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/ContinuumWightman/OSWWilsonFlatSchwingerBridgeProbe.lean)
  uses the original IsEvenTimePeriodicLimit, positive-time physical
  quantization, genuine reflected Gram and rounded moving moments. Under the
  stated flat convergence, proper covariance, clustering and same physical
  connected bound, the non-vacuum Wightman matrix coefficients have support in
  the inherited invariant mass region. It does not prove that any nontrivial
  Wilson continuum limit, proper rotation recovery, or uniform positive
  physical gap exists.

The complex continuation, positive-time Hilbert data, and model comparisons
reuse the repository’s Schwinger tests, intrinsic OS quotient and semigroup.
In particular, no parallel Wilson law or abstract test-space surrogate is
introduced. The shared smooth cutoff proof was contributed by w-0a71 and now
used by a single module rather than duplicated.

## External comparison

The independent
[OSreconstruction endpoint](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/Reconstruction/WickRotation/OSIIQuantitativeEndpoint.lean)
already proves the original quantitative E′→R′ theorem for all positive
spatial dimensions in its own specification. This branch does not claim a
first formalization and imports no code from that project. Its purpose is to
integrate the four-dimensional scalar reconstruction directly with the
adopted native OS Hilbert/semigroup and Wilson scaling types. The manual
pre-submission review and formal submission limits still apply.
