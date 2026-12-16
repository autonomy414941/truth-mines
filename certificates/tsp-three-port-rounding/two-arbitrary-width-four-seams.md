# Two arbitrary active seams on four unit rails

Consider a capless balanced four-rail ring. There are four disjoint
positive-length unit paths per block, and nonnegative doubly stochastic
4-by-4 matrices on the seams. If at most two seams are not permutation
matrices, the point admits a connected Eulerian distribution with
edgewise loads at most four-thirds. Rail lengths are unbounded.
We also give exact examples where the restricted method of choosing
a full matching per seam and doubling a component tree is insufficient.

Absorb pure seams into rails. One pure effective permutation cycle is
already Hamiltonian if feasible. With two remaining layers let A and B
denote their matrices in the same row/column orientation (so B is the
transpose of the backward seam). A cut splitting at least two unit
edges is automatic. A single unit edge split needs another unit of
seam traffic by balance; if no unit edges are split then changing
cardinalities also pays at least two. For equal cardinalities the
remaining conditions on L=A+B are exactly L_ij<=1 and
L(S,T)<=3 for every pair of two-element sets S,T. The three-label
case is the complement of a singleton.

## Exhaustive support and vertex reduction

The unexpanded description with positive-length unit rails is a face
of the symmetric subtour polytope. Indeed all unused edges are fixed
to zero and unit rails to one, both valid coordinate-face operations.
Use a laminar tight-cut basis of an extreme point, oriented away
from a root in one rail; see Boyd–Elliott-Magwood,
https://www.site.uottawa.ca/~sylvia/publications/CobasisSEP.pdf,
and the standard subtour uncrossing theorem. When restricted to the
product of the seam support faces, only cuts choosing the same
number of complete rails in every layer can have nonzero direction:
all other cuts meet the bound just from unit weights and seam balance,
so if tight at this relative interior point they are constant on the
face. Restrict the remaining laminar sets to the root layer. These
are nonempty subsets of its three remaining rails. The map is
injective: any two with the same restriction are nested, have the
same cardinality on every layer, and thus are equal. A laminar family
on three elements contains at most five nonempty sets. Consequently
the sum of the two support-face dimensions is at most five.

For each seam support use the reduction that a support contains every
edge of at least one supported perfect matching through that edge.
Its dimension is the bipartite support cycle rank. Also the intersection
of the two same-orientation supports must be a forest: otherwise
alternating on a cycle of the intersection in A and the negative
direction in B preserves separate doubly stochastic constraints and
keeps all cut values in L fixed, contradicting extremality. Enumerate
all sixteen-bit support masks meeting these conditions. Swap the
matrices if necessary to put the smaller support dimension first,
use independent row and column permutations to normalize the first
mask, and normalize the second mask under its stabilizer. There are
6,759 representative pairs of positive-dimensional faces. A pure seam
is absorbed rather than included in this pair enumeration.

The first implementation enumerated eligible aligned laminar active
systems. The committed independent checker instead works directly
within each pair of faces: a supported permutation gives an integral
base and the alternating fundamental cycles of a spanning forest
give its coordinates. Homogenize the nonnegativity and cut bounds and
the inequality t>=0. Exact double description generates all rays;
for each new halfspace combine the opposite-sign pairs whose common
tight set cuts out a face with just those two current extreme rays.
The initial cone has independent rows and starts simplicial. This
test is exact for a pointed cone even when later cuts reduce its
dimension. Rays at t>0 give the vertices; keep those with exactly the
specified positive supports. A ray at t=0 would contradict bounded
matrices and independent coordinates. Independent enumeration and
canonicalization produce 109 distinct orbits, 27 with denominator
two, 58 with denominator three and 24 with denominator four.

## Certificates and a restricted rounding obstruction

Each orbit has a rational mixture of connected Euler states on the
eight contracted rails, with budgets on each original seam edge.
Incoming and outgoing parity agree at a rail in an Euler state.
Expand every rail to its original path, using it once for odd
outgoing count and twice otherwise; this preserves connectivity
and even degrees, and the same expected budget applies to every
edge of the path. The checker independently checks all these
statements, including positive state mass and a corrupted negative
control.

For 106 orbits a full matching on each seam gives a cycle cover and
doubling a tree of its components suffices, with each rail used once.
Three orbits have nonnegative price certificates separating **all**
such restricted states from the four-thirds seam-edge budgets:
their minimum restricted cost is 3/4 and the budget is 2/3.
The replay enumerates every full matching pair and every component
tree for this comparison. These are not TSP counterexamples.
The corresponding unrestricted Eulerian mixtures pass the budget
test, using the parity-aware expansion.

Compare Cook, Hougardy and Petrich, https://arxiv.org/abs/2603.12995v5,
for general finite-size integrality-gap verification. The specific
claims here are the arbitrary-length rail budgets, the small
support-pair exhaustion, and separation of the restricted family.
We do not infer arbitrary rail expansion from a small-city bound
or claim four-thirds for all four-rail rings.
