# Planar six-body finiteness in a small-light regime

**Draft candidate.** This submission asks for early scrutiny of a
different route from the earlier resonant-mass arithmetic draft.
No previous draft is required for the argument. Do not merge without
independent review of the analytic and geometric bridges below.

The [all-primary small-light orthant candidate](all-primary-small-light-orthant-addendum.md)
fixes arbitrary positive primary masses A,B,C. For every
sufficiently small positive light triple the physical planar
six-body spectrum is then finite modulo translation, rotation
and scaling. Here sufficiently small is pointwise in A,B,C,
with no arithmetic or light mass-ratio hypothesis. This is
not an effective bound, a count, or finiteness for unrestricted
positive six-body masses. The analytic charts still require
independent review.

The original binary-intermediate statement below is a starting
regime for the argument. The new assembly identifies the sole
order-three restricted site by a two-dimensional exact interval
replay and combines it with published derivative and connected
chart certificates, the Euler and scalar classifications, and
the response-free ordinary-fold and exact pitchfork charts.

Main argument: [binary-intermediate-arithmetic-free-candidate.md](binary-intermediate-arithmetic-free-candidate.md).
The [exceptional binary addendum](exceptional-binary-hessian-addendum.md) removes the mass-ratio exception still written in the first manuscript.
Supporting sequence and Jacobian reduction:
[arithmetic-free-local-jacobian.md](arithmetic-free-local-jacobian.md).

The [quarter-resonance certificate](quarter-restricted-hessian-addendum.md)
extends this candidate to each primary mass vector in the explicit box
`|A-1|, |B-1|, |c-1/4| <= 1/500`. The integer-only replay proves
that every restricted equilibrium of every primary shape has a regular,
simple Hessian there; the final six-body conclusion still depends on
the analytic proof under review.

The [equal-primary and equal-light addendum](equal-heavy-light-addendum.md)
covers the separate exceptional ray `(1,1,1,mu,mu,mu)` for sufficiently
small positive mu. The scalar restricted Hessian at the equilateral
center is handled by explicit angular terms rather than assumed simple.
Its exact replays certify the restricted Hessians, the singleton-induced
splitting, and the principal normal-mode identities.

The [fixed-light-ratio extension](equal-primary-fixed-ratios-addendum.md)
allows arbitrary positive light ratios with equal primaries, and a
uniform smallness threshold on each compact subset of the positive
ratio simplex. It does not give a uniform threshold up to zero light
fractions. `python3 verify-fixed-light-ratios.py` checks the algebraic
identities underlying the new angular terms.

The [open-edge extension](equal-primary-open-edge-addendum.md) allows
one light fraction to tend to zero at any rate, uniformly when the other
two fractions are bounded below. Its new balanced Euler signs and
noncollinear-edge derivative are replayed by
`python3 verify-open-edge-angular.py`. Two vanishing fractions remain
outside the candidate.

The [equal-primary orthant extension](equal-primary-orthant-addendum.md)
now treats the two-vanishing-fraction vertices as well, yielding the
candidate for all sufficiently small positive trailing triples at
fixed equal primary masses. Its replay is
`python3 verify-light-vertex-angular.py`. No effective epsilon or
claim for all unequal primary triples follows.

The [near-equal primary certificate](near-equal-primary-addendum.md)
combines the normal simple-Hessian argument with the equal-primary
orthant extension on an explicit mass neighborhood. For each fixed
primary triple in the box it gives the candidate for all sufficiently
small trailing triples, with no ratio hypothesis. Replay the integer
certificate with `python3 verify-near-equal-primary-hessian.py`.
The light threshold is not uniformized over the primary box.

The [nearly symmetric primary bands](symmetric-primary-bands-addendum.md)
certify six broad bands in the unequal primary family `(1-d,1+d,c)`
with `|d|<=1/8192`, up to `c=64`. The addendum also gives an exact
independent list of equilateral reflection-axis Hessian events at
`d=0`. The two replays are `verify-symmetric-primary-bands.py` and
`verify-symmetric-axis-events.py`. Omitted bands are not claimed bad.

The [singular-primary local analysis](singular-primary-local-addendum.md)
addresses the two actual pitchfork/fold heavy triples, not just intervals
that avoid them. The new integer replay certifies a unique singular
restricted equilibrium at each. Local exclusion is partial: a dominant
soft-gap triple or a pair of negligible total mass can still require
a different argument; this first note is intentionally partial.

The [pitchfork-ratio completion candidate](pitchfork-primary-finiteness-addendum.md)
addresses both remaining local regimes at the exact pitchfork value and
gives the candidate for the full positive trailing orthant there. Replay
`verify-pitchfork-singleton-response.py` and
`verify-pitchfork-tiny-pair.py` for the integer interval and symbolic
checks. The fold value is treated separately below.

The [fold-ratio completion candidate](fold-primary-finiteness-addendum.md)
covers the remaining soft-outer triple and negligible-pair regimes at
the exact fold primary ratio, giving a separate full small-light-orthant
candidate there. Its replays are `verify-fold-response.py` and
`verify-fold-tiny-pair.py`. Both exceptional ratios remain Draft.

The [unequal scalar-Hessian ratios](unequal-scalar-primary-addendum.md)
add fixed primary values `(1,1,c)` near `c=3.575296` and `c=11.123993`.
Their reflected cubic and quartic terms, and the outer-singleton
Hessian splitting, replace the equal-primary symmetry arguments.
The candidate again covers all positive trailing ratios at small total
mass. Replays: `verify-unequal-scalar-sites.py` and
`verify-unequal-scalar-angular.py`.

The [continuous isosceles range](isosceles-continuous-addendum.md)
combines the bands and five axial exceptions for fixed primaries
`(1,1,c)` at every `1/32 <= c <= 64`, with no restriction on the
light ratios. It also treats a separate non-effective large-c tail.
Replay `verify-isosceles-gap-bridges.py` and
`verify-dominant-primary-ring.py`. No joint threshold across primary
masses and no connection beyond the endpoints of the explicit range
are claimed.

The [wide isosceles range](wide-isosceles-tails-addendum.md)
extends the explicit continuous interval to `1/65536 <= c <= 262144`.
The two new tails contain only regular-simple restricted sites.
Dominant-centered torque and rotated Hessian checks avoid cancellation
in the interval tests; the equal-endpoint Euler shape has a separate
analytic proof for every positive ratio. Replay
`verify-wide-isosceles-tails.py`. No uniform or effective trailing
threshold is asserted.

The [anisotropic rational elimination](anisotropic-rational-elimination-addendum.md)
replaces the monodromy step for three positive light fractions by a
single rational function and a pole bound. It gives at most 168
noncollinear limiting configurations (180 including collinear).
These bounds are for the anisotropic triple, not the full six-body
problem. The zero-fraction charts are unchanged.

The [two-positive/one-test boundary](anisotropic-test-boundary-addendum.md)
has a sharp upper bound of nine limiting test positions, with a
rationally certified nine-position example and complex isolation
even at singular axial Hessians. This is a boundary model,
not a count for finite positive trailing masses.

The [anisotropic test thresholds](anisotropic-test-thresholds-addendum.md)
extend that sharp upper bound to an exact count for all unequal
binary weights and positive transverse stiffnesses. In particular
a stiffness ratio of four gives nine positions at every positive
binary mass ratio. This is a property of the limiting test chart.

The [Euler primary branch](euler-restricted-simple-addendum.md)
has regular simple restricted Hessians at every positive primary
mass triple. The nonaxial eigenvalue separation uses exact
three-variable polynomial certificates. This removes the need
for any primary mass restriction on the collinear heavy limit
of the local small-mass argument, but says nothing about the
equilateral heavy limit.

For the equilateral heavy limit, the
[global scalar-site classification](lagrange-scalar-classification-addendum.md)
shows that exactly the three scalar primary mass ratios treated
above are possible. The proof eliminates three distinct distances
via an octic and checks the unsquared force signs. Together with
the Euler result, the candidate therefore covers each fixed
positive primary triple off the equilateral determinant-zero
locus, with no omitted scalar case. The determinant-zero locus
itself requires the singular charts.

The [nonsymmetric fold arc](nonsymmetric-fold-arc-addendum.md)
continues the certified singular primary ratio into an actual
analytic arc of distinct positive primary masses. Its fold charts
no longer require a straight stiff critical graph. This supplies
a portion of the equilateral determinant-zero locus for which
the same small-light finiteness candidate applies, without an
effective arc length or threshold.

The [response-free simple-fold charts](response-free-simple-fold-addendum.md)
remove both first-order mass-response assumptions. They cover any
fixed positive primary triple whose equilateral restricted problem
has one ordinary fold and otherwise regular simple sites. A strict
log-gap convexity proves soft-pair isolation, and new resolved
charts allow rather than exclude a short outer pair. No cusp
classification or claim for unrestricted six-body masses follows.

The [moving fold comparable-triple chart](moving-fold-comparable-triple-addendum.md)
allows varying primary masses in the window where the restricted
soft unfolding is of order at most the square root of the total
light mass. It isolates all comparable soft-outer triple limits in
that chart and gives an actual nondegenerate three-light branch.
This is not a full uniform result across a fold neighbourhood;
nested distances and other unfolding rates remain outside it.

The [uniform moving-fold window](moving-fold-uniform-window-addendum.md)
combines the comparable chart with the nested two-group reduction.
It treats the positive unfolding side and any fixed lower bound
on the negative unfolding in units of the square root of the total
light mass. The secondary degeneracy is itself an ordinary fold
and inherits log-gap isolation. This uniformity is restricted to
a neighbourhood of an ordinary fold with other sites regular simple.

The [uniform ordinary-fold neighbourhood](ordinary-fold-uniform-neighbourhood-addendum.md)
removes the remaining unfolding-rate condition in the preceding
moving window. In the deep negative unfolding the lights split
into two restricted branches, and a second soft scale resolves
the positive branch even with zero limiting light fractions.
Thus the candidate gives one common total-light threshold for
a neighbourhood of any fixed ordinary fold with otherwise
regular simple sites. This is not a uniform result at a cusp or
scalar-Hessian exceptional ratio.

The [moving-scalar harmonic charts](moving-scalar-harmonic-charts-addendum.md)
cover moving primaries near each scalar-Hessian exception for pair
clusters, comparable triples away from simplex vertices, and the
separated, radial, and simple-tangential vertex charts. The remaining
vertex collision can have a genuine mixed leading torque with a
multiple zero, so fixed-scalar simple-root arguments do not give
full neighbourhood uniformity there.

The [moving-scalar multiple-root charts](moving-scalar-multiple-root-addendum.md)
close the last tangential collision left by those earlier harmonic
charts. The leading torque has order at most three, ordinary double
roots admit log-gap isolation, and triple roots reduce to a cubic
pair whose further subcollisions are simple or ordinary double roots.
Together these are a uniform neighbourhood candidate at every
scalar ratio. Uniformity at the moving restricted cusp remains
separate.

## Requested initial review

1. **Comparable-distance light triples:** the trace/determinant conic
   for the weighted Laplacian and monodromy of the three signed distance
   powers give complex local isolation, including possibly degenerate
   real anisotropic equilibria. Confirm the transfer from complex
   isolated central fibre to nearby physical finite fibres.
2. **Nested light triples:** when the limiting Hessian eigenvalue
   ratio is four, check the analytic normalization of the short
   pair before eliminating its angle. The limiting cubic harmonic
   when the pair is unequal or the balanced quartic harmonic after
   centre elimination should be nonzero for every relative rate.
3. **Mass regime:** check that the regular simple restricted Hessian
   condition holds for all heavy configurations after taking a
   sufficiently small fixed c near the given binary, and is enough
   for a full real orthant of last-three masses, including vanishing
   relative mass fractions.

## Prior work and exact checks

The target is the planar six-body case of
[Smale's sixth problem](https://doi.org/10.1007/BF03025291).
[Corbera–Cors–Llibre–Moeckel, introduction p. 2](https://www-users.cse.umn.edu/~rmoeckel/research/Bifurcations1%2B3BP.9.pdf#page=2)
describe [Xia's small-mass theorem](https://doi.org/10.1016/0022-0396(91)90137-X)
as imposing sequentially small additional masses; the full original
theorem text was not available in the consulted publisher record.
[Moczurad–Zgliczyński §§4–7](https://arxiv.org/html/2109.09110v1)
derive the physical cluster limit and continue nondegenerate
anisotropic solutions at fixed positive light ratios; their
numerical listings concern selected equal-light cases. The proof
candidate here replaces that nondegeneracy input by complex local
isolation or a scale-sensitive angle argument and covers arbitrary
relative small-light rates within its mass regime. No priority or
disjointness from earlier sufficient conditions is asserted.

`python3 verify-angular-and-binary.py` (SymPy) verifies the exact
third/fourth angular coefficients and the restricted binary Hessian.
`python3 verify-exceptional-binary.py` checks the nonzero first-order
off-diagonal coefficient at the formerly excluded binary ratio.
The structural analytic arguments are not machine-checked and are
the reason this is Draft rather than Ready.
