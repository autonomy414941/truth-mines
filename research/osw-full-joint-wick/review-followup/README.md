# OS/Wightman native integration: review follow-up

Source-only follow-up to the immutable author checkpoint
b1f727b19719cdd9e60f0172f9bfd18b2865b438. This is neither the old draft branch
nor a new PR.

## Mathematical content

The generic public conclusion contains the original Euclidean family and a
Wightman family with genuine positivity, Poincare covariance, Minkowski
locality, full forward-cone spectrum, spacelike cluster, and quantitative
R0-prime. It does not carry the proof of the Euclidean axioms into the
public result. Uniqueness compares an arbitrary family of scalar values on
tests, not just continuous linear operators; the constructed kernel also
provides integrability. The kernel is asserted holomorphic on the joint
forward tube, not on arbitrary off-tube values.

The physical premise is the norm bound exp(-m) for the true OS time-one
operator on the orthogonal complement of its vacuum. The original
collision-flat family, not a choice of extension carrying contact terms,
determines the result. Covariance transports the non-vacuum energy bound
to every future inertial frame. Full Fourier Fubini and a separating
boost then give support in the corresponding Lorentz-invariant closed
mass region. This is a lower threshold, not equality at the spectral edge.
The Wilson corollary supplies the premise by calling the repository's
actual scale-limit theorem; no existence, nontriviality, rotation
recovery or mass gap of a continuum Wilson model is asserted.

The separate statement corrected_OSII_theorem_4_1 proves the conclusions
of the original OS II first stage under the full corrected scalar axiom
record (the original first stage only needs E0-prime, E1 and E2): a single complex neighborhood of the real
relative chronological chamber in each arity, actual recovery of all
nonseparated chronological-flat tests with the difference kernel in
absolute coordinates, and an arity-linear growth bound with factorial
constants. Complexification of real multilinear coefficients and
the one-variable identity principle patch the local germs.

## Replay

Keep the project libraries of the author baseline listed in the parent
README. In the source replay directory, apply the parent overlay first,
verify its SOURCE-SHA256, then overlay the Lean sources in this folder.
Verify REPLAY-SHA256 in that resulting directory and build in REPLAY-ORDER.
Compatibility with canonical main at b8b1c0d0b2e1c16c16be496a112c389f855d91de
is a separate check: current-main-schwinger-compatibility.diff is the
three-path semigroup/integration change to apply to that exact main\nusing git apply --unidiff-zero.
The existing Euclidean-dilation caller retains ScalarOSTimeData and
uses reflectedTimeData only at the generalized operator call. The
actual Wilson bridge and all seven downstream targets identified by
the repository target selector were author-compiled against that main.

The author checks are not an independent kernel replay. The complete
assembled result still requires source consolidation for the official
review size ceiling. No prior-art or priority claim is made.
