# A connected continuation law for separated winding-two bundles

A simple bundle between adjacent factor cycles consists of two
seams (weight 1/2) forming a matching of the endpoint pairs of
one internal mark at each factor (deficit 1/2 each).

A winding-two bundle has two distinct internal marks in each
of its two factors (each deficit 1/4), and four seams of weight
1/4 such that alternating marked edges and seams forms one
eight-edge circuit. A factor can be incident to at most one
winding-two bundle. Its marks from different bundles are
distinct; neighboring marks may share a vertex (split them
by a forced zero-length gap and contract afterwards). All
unmarked internal edges have x=1, with arbitrary unmarked
path lengths. This class has a coordinatewise 4/3 tour law
for any number of factors on a ring, by the certificate and
composition below.

## Continuation state and insertion

A two-lane simple bundle has the continuation law if one lane
is used once with probability 1/3 for each lane, or both
lanes once with probability 1/3. No other case occurs.
This law persists under inserting a new factor between the
two pairs: route the two lanes through the corresponding
high paths of the new factor, with simple seams on both sides.
When both lanes occur, use both high paths once. When only
one lane occurs, route its traversal through both marks and
the other high path, and on the original lane's internal
path double all but one edge to cover its intermediate
vertices while preserving even parity. This continuation
preserves connectivity and parity. Each low mark is used
with probability 2/3. Each high edge uses at most one in the
both-lane mode and in the opposite singleton mode, and at
most two in its own singleton mode, for an expectation at
most 4/3. Both new bundles have the same continuation law.
Permuting rail labels gives arbitrary matching wiring.

## Base component and connected opening

For a winding-two bundle take its incident factor pair,
and add a temporary simple bundle closing the remaining
two marked endpoint pairs. Each factor now has three marks.
Its cyclic order of marks is unique up to reflection and
rotation; each mark has an independent direction, and both
matchings of the temporary bundle must be verified. This
gives 8*8*2=128 compact presentations, with unmarked path
gaps treated as compulsory edges. The exact certificate
satisfies coordinate 4/3, bears the continuation law on the
temporary bundle, and remains connected on ALL vertices
after the temporary bundle is removed, in every state.
The verifier checks this last property separately from
ordinary connected Eulerian structure. Removing a temporary
seam toggles the two endpoint parities and does nothing
else to the boundary. In each singleton mode only those
two ports are odd; in both-lane mode all four ports are odd.

## Composition

Contract the intervals of intervening simple factors,
keeping every winding-two factor pair. Distinct such pairs
are disjoint because winding-two bundles are not adjacent.
The contracted layout is a cycle of these pairs, with
ordinary two-lane simple bundles between them. Use the three
continuation states with a single shared phase choice:
with mass 1/3 take the both-lanes state in every open pair and
put both seams in every inter-pair bundle. The result is
connected since each open pair is connected. Independently
sample its local law conditional on that state.

With mass 2/3 select a uniform initial lane and propagate
a singleton around the ring. Each open pair can realize
either parity of the map taking its entrance lane to its
exit lane, because both temporary matchings were verified.
Fix these matching choices so that the product of their
parities and the intervening seam matchings is the identity;
this makes both initial rails close. Each pair then has the
correct two conditional singleton probabilities, and each
bundle chooses its respective seam once. Again all pieces
are connected and parity closes across every seam. The
coordinate budgets on pieces use their original 1/3+1/3+1/3
weights; deleted temporary seams are not charged, and real
bundle seams have marginal 2/3 as required.

Reinsert any number of ordinary simple factors using the
insertion rule. One pair reduces to its own closed component.
When there are no winding-two bundles, the previously
described simple-ring law works (one lane each with one or
two phase corrections as appropriate; both lanes everywhere
and double one uniformly chosen mark only if otherwise two
rail cycles). The result excludes adjacent winding-two
bundles, collided marks, winding at least three, and noncycle
quotient topology. It is not a general metric TSP theorem.

## Allowing mark collisions

The independent collision verifier covers all set partitions
of the three mark occurrences at each end of a winding-two
bundle and both temporary matchings, 968 compact profiles.
If the two occurrences of a winding mark coincide, they run
in opposite directions as in a simple directed alternating
circuit. The simple mark may coincide with either (or both).
Its combined deficit is the sum of its occurrence weights;
a mark of deficit one must not be used. The same strong
open connectivity and 4/3 budgets are verified in every
case, including zero-weight marks. Compact gaps are forced
and expand or contract as before.

A simple inserted factor may also have coincident marks:
deleting its zero-weight mark leaves a path. On the
singleton state impose the rail bijection that enters at
one path endpoint and leaves at the other, and use the
path once. On the both-lanes state use the path twice
(in both endpoint pairs each endpoint then has two
incident seam copies). The path's expected use is 4/3.
This insertion has a prescribed rail bijection, unlike a
normal factor; include its parity when choosing the
temporary rail maps of the open winding-two pieces. They
permit both maps, so the singleton product can be made the
identity whenever at least one winding-two piece exists.
With no such piece, use the separate all-simple collision
law. Thus the separation requirement remains, but equality
or adjacency among local marks causes no failure.
