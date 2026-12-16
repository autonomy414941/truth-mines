# Weak Hedetniemi conjecture for Shannon OR-capacity

Status: open

## Target

Resolve [Zeiss, Conjecture 2](https://arxiv.org/abs/2610.41977).
Must the Shannon OR-capacity of the categorical product of two finite
graphs tend to infinity whenever both factor capacities tend to infinity?
Theorem 3 there gives an upper bound exp((log m)^(1/2+o(1))) for the
infimum at factor threshold m. The goal is boundedness or a lower
bound tending to infinity. This is separate from the product question
for a single fractional Haemers bound.

## Strategy

**Argument to explore.** Try a Ramsey-type edge covering of a large
complete graph by graphs of bounded fitting rank over all but a small
fraction of a common family of fields. Then averaging the log ranks after
taking the categorical product with a complete graph caps the exceptional
contributions. Investigate combining the recursive triangle Ramsey
construction (see [Steiner](https://arxiv.org/abs/2608.02522),
Section 3) with field-dependent representations.

## Progress and change of direction

**Argument.** Taking one prime for each exceptional field in Zeiss's
distance construction encounters a larger-sieve barrier. If the
univariate tests assigning a set of r distinct distances in [1,L]
to a single color each use at most d roots mod each of k primes
at least P, there are at least (r²/d−r)/2 colliding pairs per
prime. The product of pair differences is at most L^(r(r−1)/2).
Thus for r≥2d one needs d log L ≥ k log(P)/2. This obstructs
getting bounded cost from simply subdividing distance residues.

**Argument.** Large odd girth with a bounded chromatic number
does not by itself give a uniform bound independent of the number
of colors, even as the girth tends to infinity. Steiner's lift in
Section 3 applied to a coloring of a complete graph on m^n words
by a differing position preserves m-colorability of the individual
color graphs. It raises the odd girth and preserves the per-position
rate up to arbitrarily small losses by taking n large. Repeat for
any prescribed odd girth.

## Exact threshold six

**Lean** in [PR #704](https://github.com/tomato414941/truth-mines/pull/704),
theorem `TruthMines.Switching.threshold_six`. A finite simple G
satisfies C(G)>6=C(K₆) and C(G×K₆)<6. This answers the case six in
[Zeiss, Section 6](https://arxiv.org/pdf/2610.41977#page=15).
All 14 modules passed the selected build and compiled audit.
This new argument uses a lift of the binary orthogonality graph U
on 32 odd vectors of length six. Pairing U with D, its complement
joined to one extra vertex, gives 38 messages in two positions.
The original U contains K₆ so that replacing U is essential.

Lift long sequences of the 38 messages by Steiner's palette idea.
Keep a large class in which distinct position sets for the same
letter differ in many positions on each side, at polynomial cost.
At the highest letter with distinct position sets, hat guessing
between the sides picks a difference where the lower letter is
predicted. Use this position in one of the two graph components.
Keep D unchanged.

The lifted U has vertices (i,x) with i a position in the word x.
For a chosen vertex z of label a, discard vertices of higher label.
Among lower labels every edge preserves the position set of a.
Within each block of constant position set, z sees only a single
label. A separate binary orthogonal change of coordinates per block
fixes the top vector at the first basis vector and puts the predicted
neighbor's next three entries equal. This permits an extra row and
column at z. Average the demands (2 at z, 0 above a, 1 elsewhere)
with weights (N+1)^a for N lift vertices. Each mean exceeds one by
at least the reciprocal of the total weight.

Combine the resulting tensor rank bound on the product with the
real orthogonality bound of cost 5 on D. The other factor provides
trivial cost 6 for the opposite sides in each bound. Their weighted
comparison bounds the squared code size at all lengths.

## Next

**Argument.** The strict improvement of this lift is far too small
for an immediate iteration. In the proof it is inverse polynomial
in the order of the lifted graph even for fixed alphabet, while the
loss in log rate from taking a color class is bounded by a constant
times (log n)/n for word length n. One needs simultaneous nontrivial
demand on many vertices, or a new construction. A top vertex gets
its own choice of coordinate change per lower block. Doing this for
several vertices would require accommodating multiple predictions
simultaneously. It would be useful to find a hat rule with structured
prediction sets, or a lift compatible with uniform rank reduction.

The exact smaller thresholds 3, 4, 5 and Conjecture 2 are left open.
**Computation (exploratory).** I tested the 27 single deletions of
the ternary list of Zeiss Appendix F (the graph B). The smallest
numerical complementary theta of the 26-vertex D side was around
5.1029 in an SDP solver. Simply deleting one vertex appears
insufficient to reuse this method for threshold five. No certified
lower bound on theta is claimed.
