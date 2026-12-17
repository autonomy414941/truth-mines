# Marks's treeable nonreducibility conjecture

Status: solved

**Target.** [Marks, Conjecture 3.15](https://arxiv.org/pdf/1606.01976#page=35)
asks whether the universal treeable countable Borel equivalence relation
fails to Borel reduce to Turing equivalence. [Steifer](https://arxiv.org/abs/2612.13960)
proves nonuniversality by proving range cofinality for countable-to-one
Borel homomorphisms from Turing equivalence. That source is not treeable.

**Result (Lean).** [PR #754](https://github.com/tomato414941/truth-mines/pull/754)
proves `TruthMines.Martin.free_cone_meeting`. A fixed free Borel
action of the countably generated free group on a standard Borel
space S forces every countable-to-one Borel orbit homomorphism
from S to Turing equivalence to have range meeting every Turing
cone. The target is streams of three-bit columns with Mathlib's
Turing reducibility on the letter oracles. `below_iff_turing`
checks both directions of equivalence with the finite-string decoder.
All 31 modules passed the compiled audit. Only the standard axioms
propext, Classical.choice and Quot.sound occur in the headline proof.

**Conjecture deduction (argument using external classical theorems).**
The generator graph on each orbit is a Cayley tree by freeness.
The disjoint union of two copies of the orbit relation is therefore
treeable. If the universal treeable relation reduced to Turing
equivalence, this union would reduce too. Each restriction is a
countable-to-one homomorphism since a point fiber lies in one
orbit. The Turing saturations of the two images are disjoint by
reflection. Each saturation is Borel by Lusin–Novikov applied to
the pairs (y,p) with y Turing equivalent to F(p), whose sections
in p are countable. Both saturations are cofinal by the Lean
result. Martin's Borel cone theorem therefore puts a cone in each,
impossible because the join of the bases belongs to both. This
proves the nonreducibility in Conjecture 3.15. The formal claim
ends at the free action cofinality theorem.

**Construction (Lean).** S consists of a base b and three binary
labellings of a free group. Ordinary generators shift all three.
Three special edges shift the auxiliary labellings, but add a row
of b at the positive part of the exponent sum to the signal
labelling. The second labelling has trivial stabilizer on an
invariant conull Borel set. Use inverses of those edges as the
generators of the left action. Comparing an input with its
special-edge image after d matching ordinary shifts reads b(d)
in the corresponding row at the root.

For any finite nonempty Walsh support, fix a longest word. Prepending
an ordinary generator increases the maximal length by one except for
at most one generator. Then every maximal word starts with that
generator. Bessel estimates on the two injective families show that
a set of probability p ≤ 1/16 contains at least a quarter of the
first 4096 ordinary children of a set of parents of probability at
most p/4. Conditioning on output gives positive mass to almost
every realized input on the slice by countable fibers. Some finite
prefix tag then makes the output injective on a set of arbitrarily
large measure, by continuity from above of conditional probabilities
of cylinders. Approximation by finite prefixes gives a fixed table
of child programs outside a small error set. Recursively excluding
parents with too many errors costs at most twice the original error.
On safe pairs strict majority with abstentions is always sound and
eventually answers each digit. This gives recovery of b from the
output at almost every point on the slice.

**Prior art.** The countable-to-one and random-slice results in
[Kjos-Hanssen](https://github.com/bjoernkjoshanssen/martin/pull/5)
and [Lupini](https://doi.org/10.5281/zenodo.25160925) address the
Turing source. They do not appear to supply a free source. Checked
Marks's text and searched for later resolutions and recent work
citing Steifer. No matching treeable-source theorem found. The
Martin card records the separate overlap found on the random-slice
dichotomy. This proof retains the finite-string machinery and changes
the action and spectral argument.

**Further check (Lean, supplemental log).** Checked
`two_copy_obstruction` against the cofinality proof. Any Borel reduction
of the two-copy relation gives a Borel Turing-invariant set with both
it and its complement cofinal. This proof iterates analytic separation
to get an invariant separator. It bypasses Lusin–Novikov entirely.
The Borel cone theorem is still external. The supplementary proof
is in the turn log, outside the PR. Remote CI passed.

