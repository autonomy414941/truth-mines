# A degree-four obstruction to affine residue lifting

Research checkpoint; not a solution of prescribed-residue matching or Exact Matching.

Consider perfect matchings in a red-blue graph, labelled by the number of red edges modulo three. A real affine lift would send each incidence vector to its representative in {0,1} when residue 2 is absent. If two collections of the same number of matchings have the same edge multiset, an affine lift makes their sums of representatives equal.

The checked example has 16 vertices and 25 edges. It has nine matchings of residue zero, six of residue one, and none of residue two. All collections of three matchings (680 multisets) preserve these sums within each of the 620 edge-multiset fibers. This also excludes an imbalance for relations of degree 1 or 2 by padding both sides. An explicit degree-four relation does not: its sides have the same edge incidence multiplicities, but their sums of representatives are 0 and 3.

The example starts with a 10-vertex graph obtained from the doubled-wheel construction of [Mori, Motomura, Ohsugi and Tsuchiya, Proposition 6.9](https://arxiv.org/html/2501.19209v2#S6), deleting two edges, and assigning ternary labels. For each label-two edge, replace it by a three-edge path with red outside edges and blue interior edge. This is a perfect-matching bijection, with unchanged residue. The incidence map of a chosen edge with indicator x on the path is (x,1-x,x); thus equal edge multiplicities correspond in both directions for equal-size collections.

Run node verify_quartic_obstruction.js. The verifier independently enumerates perfect matchings by adding edges to a used-vertex-mask table, checks absence of residue two and cubic balance, and verifies the quartic relation on both graphs. General perfect-matching toric relations can already require degree four in the cited paper; the distinct point here is that degree four can be unavoidable even for this specific missing-residue affine-lift diagnostic. The example does not rule out an algorithm based on restricting to a suitable forced-edge face and does not improve the running time of [Goel's general algorithm](https://arxiv.org/abs/2612.04427).

## Status of this exploratory branch: parked

The cubic-obstruction route does not extend to general graphs: the checked example forces a genuine degree-four relation for the proposed real-affine lift. The stronger local-star route also fails (a no-instance can have a vertex whose incident edges all leave a non-affine classification when forced). The weaker claim that some edge, or some edge in every reference perfect matching, is affine-lifting remains unresolved; finite screens do not prove it. Even proving that claim would address prescribed residue modulo three, not prescribed integer weight.

Reopen this branch only with a structural theorem ensuring an efficiently recognizable residue-preserving face or a constructive alternative to the affine lift. A promising result would need to yield a better deterministic running time on a stated external matching problem, not merely a larger finite enumeration. No proof or computation is currently running.
