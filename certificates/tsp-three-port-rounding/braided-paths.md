# Braided three-port blocks with arbitrarily long crossing paths

For k>=3 start from the cyclic word

    a1, a2, b1, a3, b2, a4, b3, ..., a_k, b_(k-1), b_k.

The matching consists of prescribed unit chords a_i b_i. Insert port p
in either gap of a1,a2,b1, port q in either gap of a_k,b_(k-1),b_k,
and port r between b_k and a1. These give four families of blocks.
The residual support is the resulting cycle at weight one half.
Every block has a robust three-state four-thirds law.

The chord intersection graph is exactly the path on the indices
1,...,k: endpoints interleave precisely for consecutive indices.
Each interior chord skips two intervening slots before port insertion.
Each end chord skips one, and its inserted port makes two. Therefore
none of the chords can start the inverse operation of single-slot
insertion. These unbounded-size crossing families are not obtained by
the noncrossing construction in [port insertion](port-insertion.md).

## Feasibility

Contract every prescribed pair and disregard the subdivisions by
ports on the residual cycle. The multigraph on pair indices is the
union of the two Hamilton cycles

    1,2,...,k,1
    1,3,5,..., (odd indices increasing), ...,4,2,1

where the second cycle goes up the odds, crosses to the largest even
index, and descends the evens. Parallel edges are counted separately.
Indeed the projected word has the ordinary consecutive links and
closing link, all distance-two links, and the additional links
1--2 and (k-1)--k. Thus each proper nonempty set of pair indices has
at least four crossing lanes. Restoring port subdivisions cannot
decrease that number for a union of pairs: each old crossing still
crosses a half segment, and a port between two selected endpoints
creates two further crossings. If all pair indices are selected,
there are six half edges leaving that union, two per port.
The [union-of-pairs cut criterion](nine-full-proof.md) proves local
feasibility.

## Fixed tail transfers

Use states in order of designated even port p,q,r. The bases k=3
have the following three multiplicity rows, in the order of nine
half-edges around the cycle beginning at a1, then unit edges
a1b1,a2b2,a3b3. The position of p does not change the appropriate
table.

    q after b2:    111100101221  010101101111  101021020112
    q before b2:   111110001222  101011010111  010101211111

For a right port after b_(k-1), put L=b_(k-1), B=b_k and R=r.
Replace the old half-path L-q-B-R by L-X-B-q-Y-R and add the
prescribed link XY, where X=a_(k+1), Y=b_(k+1). The invariant
old path loads and new fragment loads (five half-edges in path order,
then XY) are:

    old     new
    010     010101
    110     101101
    102     111022

For a right port before b_(k-1), put A=a_k and keep L,B,R as above.
Replace A-q-L-B-R by A-L-X-q-B-Y-R and add prescribed XY. The
invariant and replacement (six half-edges in path order, then XY)
are:

    old      new
    1000     1110002
    1101     1011011
    0121     0101211

In the first case the new tail B-q-Y-R has precisely the old
profile. In the second case the new tail X-q-B-Y-R has the old
profile. In both cases all old boundary parities are preserved, the
two new slots have even degrees, the old connections among the
retained boundary vertices hold in each state, and each inserted
slot and the relocated q attach to some retained boundary vertex.
These local assertions follow by the three small row checks in
[the verifier](verify_braided_paths.py); it also checks the bases.
Every half-edge has aggregate load at most two, and XY is odd in
two states and doubled in the other, for aggregate four. Older unit
edges are unchanged. Thus the printed tables give an induction proof
for every k, not a finite extrapolation. The verifier additionally
replays k=3 through 30 for each choice of the two end gaps.

This is a special crossing path placement with the third port in
the closing gap. It does not classify all chord diagrams with
path intersection graph, all port placements on this word, or
arbitrary crossing blocks.

## A strict-metric witness outside two earlier subclasses

Put the k=3 block with both end ports in their first gaps on every
vertex of K4. There are 36 cities. The specified point is feasible by
the local theorem and the cubic-quotient construction. Define strict
metric costs by 8+[x_e=0]-[x_e=1]. Equality at the LP optimum fixes all
zero and unit entries; the remaining residual support in each block
is an odd nine-cycle, whose degree-one equations fix all the halves.
Thus this is the unique optimal LP point. Its half edges do not form
disjoint triangles.

The verifier finds that the doubled support has only the 36 singleton
cuts and the 18 prescribed or outer unit-pair cuts of lane count 4
(up to complementation). To obtain the list it removes all possible
support edge sets of total lane count four, recovers sides, and
filters for actual cut capacity four. A minimum cut has connected
sides since otherwise two components on the same side would together
contribute at least eight lanes. For any root, the complement of the
unit pair containing the root is therefore a critical cut whose
children are the 17 other unit pairs. Contracting the children and
the exterior gives a simple 4-regular graph on 18 vertices rather
than a cycle with parallel pairs, a degree cut in
[Jin–Klein–Williamson, Definition 6 and Fact 4](https://arxiv.org/pdf/2211.04639).
This excludes the unique optimum from their cycle-cut subclass and
from [Boyd–Carr's triangle-point subclass](https://doi.org/10.1016/j.disopt.2011.05.002).
It is not a claim about possible overlap with other published classes.
