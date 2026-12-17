# Shorter runs using a symmetric mixed gate

The two distinct-mark winding-two/winding-three factor words share
a common exact joint gate with two extra symmetries. In both modes
it is invariant under arbitrary independent endpoint interchanges
of each mark on either side. In the two-subset mode it is also
invariant under complement on the four-label side. This table has
222 nonzero states across both factor laws. The checker compares
the entire joint table and checks these invariances exactly,
including zero entries, in addition to checking connectivity,
parities, marginals and edge caps. This is a stronger gate than
the earlier one requiring exact transport of every endpoint label.

A pure run now only needs a mark-preserving terminal permutation:
any residual within-mark flips, and any even-side complement on
the four-label domain, can be absorbed by the gate without changing
its law. The relevant normalization at an open pure run uses the
state (a,b) of two consecutive marks. At the start a is the
external source mark, and at the finish the second coordinate B
is the terminal mark. Every target mark permutation pi requires
B=pi(a), with the association of the two endpoint labels otherwise
unconstrained.

In the winding-two domain the attainable steps are
 (a,b)->(b,a+epsilon*b+d) over F2.
For every pi, lengths one and two contain a product with
B=pi(a), as checked on the four states; all lengths at least three
already permit every affine map. Carry the pair subsets by the
induced local singleton maps, with complements whenever required
by a reverse local map. A net complement does not need cancelling
because of the gate symmetry.

In the winding-three domain the eight earlier six-state steps
apply. Exact products of lengths three and four both realize any
terminal mark permutation pi, and the length-two identity extends
these to all lengths at least three. At length one only the
identity target mark permutation is possible in the normalized
labels; at length two exactly identity and transpositions work for
these steps. The two-element-subset map is induced with no
complement. Actual cable ordering only changes pi and the endpoint
label choices.

Thus any mixed ring with no repeated marks whose maximal runs
have at least TWO winding-two bundles and FOUR winding-three
bundles is covered (the pure factor counts inside a run are one
and three, respectively). More generally one may use the allowed
shorter winding-three runs whenever their normalized target mark
permutation is in the tested set. Choose canonical maps up to the
gate symmetries, then use the common gate distribution to sample
the entire ring, as in the earlier exact-map proof. All instances
retain coordinate 4/3. No claim is made for alternating individual
bundles with no intervening pure factor.

## Obstruction to universal invariance

One cannot simply ask this gate to be invariant under a transverse
four-label cable in addition to its independent within-mark flips.
Conjugating the within-mark transpositions by a transverse
permutation adds transpositions across the two marks. Their
transposition graph is connected, generating the full symmetric
group on four labels. The singleton joint law would then have to
be independent between the two sides (uniform marginals are fixed).

For the grouped mixed word RRRLL, an exact dual gives lower bound
27/20 with product singleton labels, allowing any joint pair-mode
law with the correct uniform marginals, while all unmarked gaps
are compulsory. Its independent checker enumerates 798 normalized
internally connected states. This refutes that strong invariance
strategy, not the existence of other local gates depending on
the wiring, not unrestricted global Eulerian rounding, and not
the general metric conjecture.
