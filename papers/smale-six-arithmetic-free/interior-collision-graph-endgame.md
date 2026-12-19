# A physical fibre curve needs a collision component on at least five labels

Author proof, not independently reviewed. This is a necessary
condition on the *union over all places* of one fixed physical
curve, not a per-place assertion.

## Unbalanced bipartite fixed distances

In the normalized planar Newtonian problem with multiplier one and
any fixed positive masses, prescribe all distances from a two-point
part {A,B} to its complement. There are finitely many physical shapes.
Place A=(0,0), B=(D,0), D>0, using direct isometries. Write masses
m_A,m_B,m_i and total M. The complement has fixed radii r_Ai,r_Bi
from the two anchors. Its horizontal position is

    X_i = (D^2 + delta_i)/(2D),    delta_i = r_Ai^2 - r_Bi^2.

The horizontal Newton equation at A, after subtracting the
centre-of-mass term, is

    m_B D (D^(-3)-1/M) + sum_i m_i X_i (r_Ai^(-3)-1/M) = 0.

Multiply by 2D^2 to obtain

    C_3 D^3 + C_1 D + 2m_B = 0,
    C_3 = -2m_B/M + sum_i m_i (r_Ai^(-3)-1/M),
    C_1 = sum_i m_i delta_i (r_Ai^(-3)-1/M).

Since the constant term is nonzero, D has at most three possible
values. For each, every complement position is one of at most two
intersections of circles about A and B; collisions or failure of the
other force equations only deletes candidates. In particular with
four complement bodies there are at most 48 direct-isometry shapes
(possibly fewer), no assumptions on unconstrained internal distances.

## Collision graph criterion

On the complete normalization of an irreducible distance curve
carrying a nonconstant physical arc, put edge ij in G precisely
when the signed distance r_ij vanishes at some place. A meromorphic
function on a connected compact Riemann surface is nonconstant
if and only if it has a zero, provided it is not identically zero
and the constant functions in question are nonzero. Hence G is
exactly the graph of the varying mutual distances. No physical
collision is asserted: the places are on the complex curve.

If all connected components of G have size at most four, some
union of components has size two or three. Indeed a component of
size two or three already works; a component of size four leaves
a complement of size two; and otherwise all six are singletons.
For that cut every cross distance is constant. A 2+4 cut contradicts
the anchor argument above; a 3+3 cut contradicts
interior-fixed-bipartite-distances.md. Thus any putative infinite
fixed positive-mass six-body shape fibre has a curve whose
collision graph has a component on at least five labels, and in
particular at least four distinct varying distances forming a
tree. The same statement holds for every such nonconstant physical
curve, regardless of the conormal rank.

This strengthens the endgame for intersections: a global
restriction of the union of pole supports to components of size
at most four suffices; the components need not coincide with one
chosen strongest pole's ordinary clusters. Conversely, identifying
one fixed split at a single pole, or controlling only the strongest
edges, does not give the claim. Across every allowed pole one must
also bound weak-distance zeros, including those at auxiliary-led
poles. No claim on which exceptional loci satisfy that requirement
is made here.
