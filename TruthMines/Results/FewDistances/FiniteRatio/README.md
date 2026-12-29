# A 30-point bound for two-distance sets in dimension three

The headline Lean theorem is
`TruthMines.FewDistances.FiniteRatio.SWSixFiniteFM.two_distance_finset_ratio_above_two_le_thirty`.
In any real three-dimensional normed space, a finite set whose distinct
points have only the two positive distances `short` and `long`, with
`long > 2 * short`, has at most 30 points. There is no restriction on the
unit ball. For ratios at most two, Swanepoel's classical volume argument
already gives at most 27 (Lemma 3 of the original paper). Together these
give an upper bound of 30 without any ratio restriction. The Lean
statement here covers the new ratio-above-two range, not the classical
volume argument.

The new geometric branch result is `six_class_finset_le_twenty_six`:
if there are exactly six short-distance classes in this range, there are
at most 26 points. It uses a surjective labeling of the finite set by six
labels and requires the corresponding actual pair distances.

This advances [Swanepoel's conjecture, Conjecture 1](https://arxiv.org/abs/0712.0953).
It removes six short-distance classes as a possible source of a 27-point
equality configuration or a larger counterexample in the intermediate
range. Only five classes remain there; the full 27-point bound and
equality condition are not proved. The uniform large-ratio 25-point
theorem in the parent package remains stronger in its own range.

## Closest work

[Correia's preprint](https://doi.org/10.5281/zenodo.24998761) proves a
37-point bound in all three-dimensional norms and 27 for ratios at
most three or for a polytopal unit ball with at most four pairs of
opposite facets. Its six-or-fewer-class volume estimate does not
yield 26 throughout the full range above two.

[Csikós, Kiss, Swanepoel and de Wet, *Large antipodal families*, Theorem 4](https://personal.lse.ac.uk/SWANEPOE/antipodal-revised.pdf#page=7)
also applies the parallel-layer classification to every six-point
transversal. Their Ramsey argument excludes six arbitrarily large
antipodal classes; it does not give this finite metric bound. The
new ingredients use the common long distance and the shorter
equilateral classes to constrain the exact endpoints of a small
family of supporting slabs.

## Proof and verification

The previously proved seven-point exclusion gives at most six
points per class. A total of at least 27 then requires two classes
with at least five points. From the other four classes choose
affinely independent representatives; if no such transversal
exists, these four classes lie in a common plane and each has at
most three points. If there is a reflected six-point transversal,
its octahedral coordinates exclude a five-point class by confining
its points to the representative and four signed diagonals, of
which opposite diagonals cannot both occur.

In the remaining case every transversal has a supporting
parallel-triangle partition. In the fixed tetrahedral coordinates
this gives seven possible width-one slabs. Each point of the two
variable classes has a mask of active slab endpoints. The two colors
of masks must cross-intersect, but each color must have empty total
intersection. For each mask, the available points lie on a line
or at a single point. The proof accounts for point strata on a
line and the stricter one-point limit when another point is on an
endpoint of an active slab detecting the line direction.

`Certificate` verifies the mask exclusion in Lean: 726 systems with
integer linear contradiction certificates cover the impossible endpoint
patterns; the bit-set lookup is proved sound for real coordinates.
The remaining mask families are checked by kernel reduction over
all 431 nonempty activity and orientation choices.
`SlabGeometry` proves the geometric input and the exact mask capacities,
`Octahedral` handles reflected transversals, and `Assembly` joins the
cases and the finite-set statement. No unverified side calculation
enters the theorem.

The general assembly retains the earlier cases and now uses the finite
six-class bound; the five-class branch contributes at most five times
six points. The existing large-ratio assembly lemma retains its original
statement as a specialization.

Build `TruthMines.Results.FewDistances.FiniteRatio.Assembly` (or [`../Solution.lean`](../Solution.lean) for `Claim.two_distance_finset_ratio_above_two_le_thirty` and `Claim.six_class_finset_le_twenty_six`, stated in [`../Statement.lean`](../Statement.lean)) and run the
standard compiled axiom audit.
