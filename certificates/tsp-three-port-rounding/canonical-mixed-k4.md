# Canonical mixed path laws on a K4 core with one fractional arm

A canonical mixed law is the narrow-cut law from the cactus/theta
result: its terminal odd set is {s,t} with probability 2/3 and
empty otherwise, it covers its path subtour vector x edgewise at
factor 4/3, and each terminal selects one incident label with its
fractional marginal in each mode, using that edge once or doubled.
This is a stronger local property than the mixed-path reformulation
of the general tour conjecture.

This note extends the canonical class to cores (the support after
deleting the two terminals) that are subdivisions of K4, provided
at most one subdivided arm has any nonunit edge. The distinguished
arm can have arbitrary length and arbitrary real admissible
weights; all fully unit arms can have arbitrary lengths as well.
Every unit core edge can be used in every rounded state, so the
fully unit arms can be shortened first. This covers a cycle-rank
three kernel and removes the need for a Hamilton-path convex
decomposition of the core in this case. Multiple nonunit
subdivided arms and arbitrary kernels are not concluded here.

## Unsubdivided K4

The core vector is in the spanning-tree polytope and has
degree at most two. The only spanning trees of K4 violating
those degree bounds are its four stars. In the spanning-tree
polytope adjacent trees differ by one edge swap. Distinct
stars are not adjacent, and at the center of a star every
adjacent path has degree exactly two. Cutting the stars off
with these inequalities creates no new vertices: a cut is
strictly inactive at any of the other stars, so their local
edge directions and original path neighbors are unchanged
until each such star is removed. Thus the degree-constrained
core is a convex combination of Hamilton paths.

Colour sampled endpoints S or T as in the theta proof, using
the given marginal assignment among the total deficit at each
vertex. The total S-mass-one section reduces to full paths
with one endpoint of each colour or half-and-half mixtures
of an all-S path and an all-T path. If the two paths share
any edge, the union has cactus or theta core. Their canonical laws follow from the cactus/theta result.
If a unit core edge in an unsubdivided point is required in
every state, first subdivide it once, use the unit-retaining
one-arm theorem below, and then suppress the extra vertex.
The positive multiplicities on its two sides agree by parity
and the cap of two on individual states. If the two paths are complementary, recolour
the K4 vertices as two red (S) and two blue (T) endpoints.
Each edge is half weight. In odd mode use a red-red-blue-blue
Hamilton path, independently randomizing the order within
each colour; attach the terminals to its endpoints. In even
mode use the alternating red-blue cycle and double the two
terminal edges chosen uniformly within their colour pairs.
Each same-colour edge has expected load 2/3 and each cross
edge 1/2. The terminal loads have the required labels in
each mode and respect the half-edge budgets. The independent
checker audits this explicit complementary case as well.

## One subdivided arm

After shortening any other fully unit arms, let the
distinguished arm be the path from junction A to junction B.
Write d_e=1-w_e for the core deficits. On that arm group
them as its first-edge deficit, its last-edge deficit, and
its total internal deficit. The other five variables are
the deficits of the other five direct K4 edges. The eight
variables are nonnegative, sum to three, each arm's total
is at most one, each K4 triangle's total arm deficit is at
least one, and the sum of the actual incident deficits at
each junction is at least one (at A and B the subdivided
arm contributes only its corresponding endpoint variable).

These conditions are sufficient. The complement of the
arm deficit vector is in the spanning-tree polytope of
K4: its total is three, single-edge bounds hold, and the
only further subsets to check are its triangles. For a
sampled kernel tree keep all its arms intact and omit one
edge from each non-tree arm, sampled proportionally to
its per-edge deficit. The resulting subdivision tree has
the proposed core marginals. The junction deficit inequalities
give degree at most two in expectation, and internal vertices
have it automatically. These core conditions and the
terminal degree deficits imply path feasibility as in the
core-material lemma of the theta proof.

The checker enumerates all active bases of this aggregate
system by fraction-free integer elimination (26,496
nonsingular bases; 24 distinct vertices, 16 integral and
8 half-integral). Where an internal group is empty impose
its nonnegativity facet at equality. Disaggregate each
base's internal deficit by choosing one internal edge
according to the original relative deficits; its expected
marginals are unchanged. Then assign each sampled vertex
deficit wholly to one terminal, conditionally with the
original relative terminal profile. Intersecting the
elementary mixing simplex with total S mass one leaves
atoms with one or two elementary configurations, exactly
as in the theta case.

Each resulting arm has at most two nonunit internal edges.
Collapse every maximal internal unit run to one mandatory
unit edge; its length is at most seven after shortening.
The verifier regenerates and checks 6,596 shortened
weighted cases. Every state in each checked law retains
**every** unit core edge, not just the representative
run edges. Re-expansion preserves the parity, connectivity,
terminal labels, and edge budgets, including arbitrary
unit subdivisions on the other arms.

## A decomposition obstruction, not a rounding obstruction

A positive core for the once-subdivided K4 on labels
2,3,4,5,6 (subdivision index 6) has the following weights
in the order 24,25,26,34,35,36,45:

    (1/8, 7/8, 9/16, 1/2, 1/2, 15/16, 1/2).

Its terminal incidence profiles on indices 2,3,4,5,6 are
(1,1,14,2,14)/32 and (13,1,14,2,2)/32, respectively.
The entries form a feasible path subtour point. The core
is not a convex combination of Hamilton paths: prices
(1,-1,0,0,-1,-1,0) have minimum -2 on its 14 Hamilton
paths up to reversal, whereas the fractional core has
price -35/16. Thus the unsubdivided proof cannot simply
be reused for this family. The general finite reduction
above nevertheless rounds it.

The codes and certificate laws are exact arithmetic plus
written structural proofs, not Lean. No arbitrary-kernel
law or improvement on the unrestricted four-thirds gap
is claimed.
