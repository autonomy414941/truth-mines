# Pole cancellation in the symmetric-power Beyond Endoscopy trace formula

## Main theorem

The exact closed claim is
`Claim.symPower_beyondEndoscopy_pole_dichotomy` in
[`Statement.lean`](Statement.lean), proved by
`symPower_beyondEndoscopy_pole_dichotomy` in
[`Solution.lean`](Solution.lean).

For every symmetric power of degree \(k\ge1\) and holomorphic discrete-series
weight \(2\kappa\), with \(\kappa\ge2\), the genuine unit-split dominant
zero-Poisson-frequency elliptic, hyperbolic, unipotent and identity
geometric Dirichlet series are absolutely convergent in \(\operatorname{Re} s>1\)
and have the continuations specified in the claim. The elliptic continuation
is meromorphic in \(\operatorname{Re} s>-1\), the identity series analytic in
\(\operatorname{Re} s>1/2\), the unipotent series meromorphic there (analytic
for odd degree and a negative simple pole for even degree), and the
hyperbolic series meromorphic across \(s=1\).

The elliptic and hyperbolic-plus-unipotent series have opposite nonzero
leading poles of order \(k\) at \(s=1\). For the sum of these terms and the
identity contribution, the exact conclusion is:

* \(k=1\): analytic at \(s=1\);
* \(k=2\): a simple pole with strictly negative real residue;
* \(k\ge3\): exact pole order \(k-2\), with strictly negative real leading
  singular coefficient.

All finite primes, including 2, and all weights in the specified range
are included. The finite-place test functions use the intrinsic inverse
normalized Satake isomorphism, and the zero-mode character sums are
defined at the full modulus.

## Shared analytic infrastructure

The general Euler–Maclaurin zeta bounds, right-half-plane Dirichlet bound, two-sided
Gamma bounds and polynomial (inverse) zeta vertical estimates now have their single
canonical home in `TruthMines.Core.NumberTheory.Analytic`. The generic vertical
contour-shift theorem lives in `TruthMines.Core.Analysis.ContourShift.Vertical`.
This package consumes those APIs; its symmetric-power-specific kernels, statements
and exact pole-dichotomy proof are unchanged.

## Relation to the literature

Warade, [*Jacquet–Zagier treatment of the beyond endoscopy trace formula for
GL₂*](https://arxiv.org/abs/2609.01990v1), §1, Theorems 1.1 and 10.2,
proves an order-\(k\) pole of the dominant elliptic zero mode and proposes
cancellation of that pole against unipotent and hyperbolic contributions.
The present result **confirms the cancellation of the order-\(k\) pole**,
rather than contradicting that literal proposition. It resolves the sharper
question of complete cancellation among these terms: complete cancellation
fails in every degree at least two. It is not a claim that the full
geometric trace or the spectral sum has a pole.

The nearest level-one symmetric-power spectral result is Newton–Thorne,
[*Symmetric power functoriality for holomorphic modular forms*](https://arxiv.org/abs/1912.11261),
Theorem A. In the external level-one holomorphic trace formula this means
the spectral sum is entire. Thus the omitted terms must compensate the
surviving principal part if one identifies the full geometric trace with
that spectral sum. That identification and the resulting nonzero-mode
statement are not formal conclusions of this package. The theorem does
not claim new symmetric-power functoriality. See also Altuğ,
[arXiv:1512.09249](https://arxiv.org/abs/1512.09249) (degree one),
[arXiv:1506.02218](https://arxiv.org/abs/1506.02218), Corollary 5.4
(full-modulus character identity, including the dyadic calculation), and
Cheng [arXiv:2607.25383](https://arxiv.org/abs/2607.25383) (the symmetric-square
trace and further summation). The contribution here is the sharp
uniform-in-degree and uniform-in-weight Laurent dichotomy of the stated
geometric partial sum, not a claim of priority for its classical inputs.

The statement concerns the unit theta split used by Warade. It does not
assert a statement about all possible angle-dependent or constant split
profiles, nor the complete trace with nonzero Poisson frequencies.

## Proof structure

* `BasicFunction.lean` identifies the true spherical shell coefficients
  from normalized Satake inversion.
* `CharacterSeries.lean` and `GlobalCollapse.lean` prove the full-modulus
  character and Dirichlet series identities and the unipotent/identity
  continuation, including the dyadic component.
* `ZetaVerticalBounds.lean`, `ContourContinuation.lean`,
  `MellinVerticalDecay.lean`, and `MellinSplitKernel.lean` establish
  the genuine Mellin contour representations, continuation, shell
  summability and bounds, not an assumed representation of the series.
* `LaurentDichotomy.lean` proves the meromorphic Laurent-limit bridges and
  Mellin asymptotics. `ArchimedeanBounds.lean` proves the actual even
  kernel's quadratic vanishing with strictly negative second coefficient
  and global decay for every admissible weight.
* The degree-two residue is a genuine zeta-weighted integral, not just the
  sign of the quadratic coefficient. `ArchimedeanResidue.lean` proves
  the estimates near zero and for the infinite tail using the completed
  zeta identity. `ResidueFiniteBounds.lean` bounds the whole compact
  interval between them using exact rational Taylor enclosures, a
  rigorously bounded Euler–Maclaurin remainder and a uniform quadratic
  interpolation error. Every enclosure and the full rational sum are
  checked by ordinary Lean-kernel reduction. No floating-point computation
  or external proof certificate is assumed by the theorem.
* `PoleAssembly.lean` connects the actual continuations and the three
  degree ranges to the precise public claim. The solution provides the
  proven degree-two sign to this assembly.

## Scope and provenance

The proof uses the existing standard Mathlib and Truth Mines Core definitions
and the usual Lean axioms. The exact external comparison is the geometric
partial sum treated in Warade's unit-split setting; the paper proves the
dominant elliptic pole, and the present result adds the other geometric
continuations and the nonvanishing residual principal part. The external
spectral entire statement is explanatory context only.
