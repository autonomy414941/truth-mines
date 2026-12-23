# OS/Wightman native integration: review follow-up

Source-only follow-up to the immutable author checkpoints
b1f727b19719cdd9e60f0172f9bfd18b2865b438 and
ac0e84ee3c5d601446bdc978b67ab842abb0b10f. This is not a formal review
diff and does not change the existing Draft PR.

## Public conclusions

- `OSWForwardTubeCoreSpec.corrected_OSII_scalar_Wightman_public_spec`:
  under the original collision-flat assumptions in three space
  dimensions, genuine Wightman positivity, proper Poincare covariance,
  locality, full forward-cone spectrum, spacelike clustering, and R0-prime.
- `ConstructedWickPair`: actual integrability for every original
  Euclidean test and all full joint Schwartz tests on every strict
  forward approach ray, with distributional convergence. At every
  noncoincident Euclidean tuple a rotated ordered chart evaluates the
  same forward holomorphic kernel. No holomorphy off the forward tube
  is asserted. The distinct weaker `RawFullWickPair` is enough for
  uniqueness of an arbitrary competing assignment of test values.
- `corrected_OSII_scalar_Wightman_inherits_OS_massRegion`:
  a time-one norm bound on the actual intrinsic OS vacuum complement
  implies the invariant **closed mass region** for all nonvacuum
  Minkowski translation coefficients. The statement uses the same
  Wightman positivity and covariance proofs. It asserts a lower
  threshold, not equality at the spectral edge.
- `wilson_lattice_scaling_to_scalar_Wightman_and_same_massRegion`:
  the existing periodic Wilson model supplies the time-one bound by
  the actual physical-scale comparison, under the stated scale-limit,
  approximation, covariance and decay premises. This checked version
  still takes the existing full-test convergence and bound package.
  The generic Core input does not require contact-term estimates.
  No Wilson continuum existence, nontriviality, rotation recovery, or
  new mass-gap result is claimed.

The separate first-stage reconstruction gives the conclusions of OS II
Theorem 4.1 from the stronger full corrected scalar axiom record:
a complex neighborhood of the real chronological relative chamber,
the integral of the real relative kernel in the original absolute
test coordinates, and the all-arity factorial real growth bound.
The original theorem only needs E0-prime, E1 and E2.

## Replay

Start from canonical main
`1f18c5ed6f6d2fc92de4a41c7a2b5038ec7aefe4` and apply
`current-main-native-integration.diff` with `git apply --unidiff-zero` in a clean checkout.
The diff contains the actual changes and prerequisite sources; there
is no replacement of an imported compiled module by a hidden object.
`CURRENT-NATIVE-TARGETS` names the fifteen audited targets and the
existing Wick-energy module needed by the overlay. Build them with
the repository's toolchain. From the overlay replay directory, first
copy the Lean sources from `research/osw-corrected-scalar` at
`fad6bdc44710d36bde2a2d4bbd3a440ee9729dce`, apply the Lean overlay
in `research/osw-full-joint-wick` at
`b1f727b19719cdd9e60f0172f9bfd18b2865b438`, then apply the Lean
overlay in this directory. Verify `REPLAY-SHA256` before
building the hundred sources in `REPLAY-ORDER`, with the project's
compiled Lean path and the replay directory on the import path.

For this exact checkpoint the native build completed 3,945 jobs, the
compiled audit passed all fifteen selected targets, and the author
replayed 100/100 hash-checked overlay sources. The core and Wilson
endpoint dependencies are the standard three axioms only. The later
canonical main b278bf32008bf90cc9bd7c0634106db8dd4c745c differs here only
by unrelated elliptic arithmetic; the replay is pinned to its exact
tested base, not claimed as a build of the later release.

See `TYPE-CROSSWALK.md` for the mathematical comparison and claimed
integration value. The checks are author checks; the complete
assembled proof still needs source consolidation within the formal
review size ceiling and independent verification.
