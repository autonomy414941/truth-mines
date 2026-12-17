# Candidate one-primary boundary theorem and audit map

**Target.** There is an epsilon>0 such that every six-element
positive mass vector satisfying sum_(i!=j) m_i < epsilon m_j
for some label j has finitely many physical planar central
configurations modulo translations, direct rotations and positive
rescaling. The same epsilon must work for all five normalized
satellite ratios and all choices of j; no symmetry, convexity,
genericity, or uniform numerical count is asserted. This is the
proposed conclusion of the assembled author argument, not a
machine-verified result.

## Why the target differs from existing results

[Tomar's Lean-checked generic six-body theorem](https://hexagonmath.org/pdf/2611.00377v1)
excludes a proper algebraic set; its stated excluded set includes
mass triples with three equal masses or with one mass equal to
the sum of two others. The proposed open cone would contain
`(1,t,t,t,2t,3t)` for all sufficiently small t>0, hence reaches
both stated exclusions simultaneously. This comparison does not
claim those configurations actually have infinite fibres or that
every other theorem fails on that ray. [Liu–Liu](https://arxiv.org/abs/2612.21783)
prove generic finiteness on the full mass space and generically
on positive homogeneous hyperplanes; non-identical vanishing
after fixing two masses also leaves exceptional points. These
quantifiers do not imply an all-ratios uniform cone. The
[Chen–Tong first-limit paper](https://arxiv.org/abs/2610.23329)
restricts exceptional masses for specified diagram obligations
but leaves their fibre finiteness open.

[Deng–Hampton–Wang](https://arxiv.org/abs/2203.00163) treat
symmetry and particular convex 1+5 angular classes, not arbitrary
physical six-body configurations at positive satellite masses.
[Xiao](https://arxiv.org/abs/2610.04563) obtains a ratio-independent
threshold for the strictly convex 1+4 problem with one fewer
satellite. Our threshold has the same type of quantification but
its intended conclusion and configuration class are different.
This is a comparison with these closest checked statements, not
an exhaustive novelty or priority claim.

## Logical assembly

Normalize the dominant mass and multiplier to one. If no common
epsilon exists, choose S_n->0 and a mass vector with an infinite
fibre at each n. In the normalized gauge, the physical fibre is
semialgebraic, using positive auxiliary distances; choose a
nonisolated physical point of it. One relative position suffices
to fix direct rotation locally because the compactness bounds
keep all satellites separated from the primary. Take a subsequence
in the compact normalized weight simplex and take convergent
physical positions. The primary compactness audit gives
nonzero unit-circle limiting sites and permits arbitrary zero
weight fractions. Pass to fixed label allocations and to the
subsequences needed for the finite-depth node choices. There is
no assumption that masses lying in an infinite fibre are generic.

If all limiting weight fractions are positive, coalescing groups
use the radial chart and the angular base with at most four
sites. When all five sites are distinct, the signed coorbital
pole exhaustion supplies the isolated angular germ and the exact
radial/tangential transfer supplies a finite nearby germ. If
the weight support has size two, three, or four, use the
proper-face audit and its dependencies. Support one uses the
vertex scale selection and relative-row audits. These cover all
limit supports, conditional on their hypotheses and certificates.
In each case the chosen physical points eventually lie in
a chart that forces local isolation, contradicting their choice.
The varying chart lengths are functions of the masses and fixed
label groups except the explicit weak-pair gap, which the
proper-projection argument treats separately as a variable.

## Independent verification order

1. Check the normalization and the above quantifiers, then the
   compactness and distinct-site transfer notes. For collision
   charts check center constraints, exact weighted cancellation,
   zero-weight test diagonals, inherited stiffness, and exhaustion
   of node trees. For a multiple test root use the weak-pair
   holomorphic projection, not an assumption of simple roots.
2. Audit the reduction from a positive angular germ to a
   projective extreme pole and the signed critical-value constancy.
   Check all edge and cross signs, rank-one exclusion and the
   second coefficient; include x=1, equal triplets and conjugation.
3. Verify the computational obligations separately. The exact
   equal-triplet and two-equal checks, common-phase simplex,
   modulus entrance, all quotient and reciprocal charts, and the
   real trace must replay. The corrected real-trace and secondary
   tests independently vary pair and triplet orientation. The
   exact rectangle union checker certifies joins only, not the
   root enclosures or the physical reduction.
4. A mergeable proof needs independent certificate checking or
   a machine proof for the substantive computations and the
   connection to this theorem. The author scripts and geometric
   checks do not constitute that assurance.

A proof of this boundary theorem would not rule out an exceptional
positive-dimensional mass stratum confined to the interior of
the positive simplex. In particular it is not a proof of Smale's
sixth problem for all six positive masses.

A reproducible author differential check of the ordinary
continuation's binary64 primitives is
`node verify-coorbital-binary64-primitives.js`. It decodes
binary64 endpoints as exact rational numbers with BigInt;
1,027,628 seeded comparisons of real and complex enclosures
passed. This is a regression and implementation cross-check:
samples of complex division do not prove interval containment
over all rectangles, and the script does not check the
Rouché leaves or the physical theorem. Division containment
instead follows from the enclosing numerator and norm-square
denominator intervals, with strictly positive denominator.

The root-count layer has a second arithmetic path in
`verify-coorbital-mixed-rouche-dyadic.js --positive-collar`.
The old verifier proposes affine centres and radii; the new
path translates the exact two polynomials in dyadic arithmetic
in parameter displacement and independent root errors. It
checks domination of the single error-linear term over
all other coefficients after scaling their variables to
unit disks. It independently checks containment of the
parameter rectangles in those disks and verifies root-tube
disjointness at every fixed parameter by exact rectangular
bounds on the differences of affine predictors. In this
replay 7,797 quotient and 13,938 reconstruction root
inequalities passed, with 22,413 disjointness comparisons
and no failures. Some successful root stages of rejected
subdivision cells are also counted; no leaf is justified
by their counts alone. This is a separate exact check of the
root-count arithmetic on these panels, not yet of their
physical interval tests or of other panels.

For the same positive collar, pass `--exact-physics` to the
dyadic witness checker. The new path encloses the moment and
phase polynomials as exact affine forms in the two real
parameter displacements, with an exact modulus bound for
the error. For the ordinary real-energy test it multiplies
by the product of the three squared denominator magnitudes
and checks the resulting real polynomial without division.
On a noncolliding pole those denominator factors are positive.
The small-k transfers are checked against the explicit
rational thresholds of their Rouché argument. The few
real-base derivative tests are separately enclosed using
implicit differentiation and directed 160-bit dyadic
reciprocals computed by integer division. All of these
checks use exact bounds on the original parameter rectangles,
not the generator's floating-point interval endpoints for
the physical functions.

The positive-collar audit checked 3,721 ordinary physical
test calls, 206 small-k calls, and three real-base derivative
calls. These are calls rather than distinct leaves; the
numerical roadmap can try several stages before accepting one
leaf. Every accepted ordinary decision has an exact check.
The previous local chart transfers, real-axis exclusion and
global modulus cutoff remain separate prerequisites. The
two implementations have the same author and this is not a
second person's independent review.

Exact author replay of the central join: 67,758 quotient and 171,522
reconstruction tube checks and 239,541 separation checks, all passing.
Of 48,391 proposed ordinary exclusions, the exact checker rejected five
coarse energy proposals. Each rectangle was bisected once and all ten child
rectangles passed. The sole real-axis anchored derivative check also passed.
The scanner may accept ordinary exclusions only after the exact check.
The twelve transfers to prior local charts remain separate dependencies.
The positive side replay likewise passed (55,941 quotient, 128,277
reconstruction, 184,218 separation, and 35,575 ordinary exclusion checks;
nine transfers). These are author replays, not independent review.
