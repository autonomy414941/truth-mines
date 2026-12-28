# Integer certificate for the five-candidate mixed systems

This family discharges [`Five.Certificate`](../../TruthMines/Results/MetricVoting/Five/Certificate.lean).
The [proof guide](../../TruthMines/Results/MetricVoting/Five/README.md) gives the
theorem and the reduction to this finite statement. All steps from a cover
to a lottery on an arbitrary electorate are proved in Lean. The check here
constructs such covers for every required profile and omitted singleton.

Run from the repository root with

```sh
python3 -E -B -O tools/verify_certificates.py certificates/randomized-metric-distortion-five --tier heavy
```

[run.py](run.py) pipes a proof from [search.cpp](search.cpp) into
[verify.cpp](verify.cpp). This avoids storing a multi-gigabyte file.
The search uses floating-point simplex and rounding to propose tickets,
and picks edges heuristically. The independent verifier uses only integer
arithmetic. Both executables run the domain enumeration in
[catalogue.hpp](catalogue.hpp) from scratch. In particular a missing
instance, row or branch cannot be excused by the proposal generator.
The manifest pins all four source files. The negative controls change a
winner, stop at a premature leaf, give a midpoint the index of a different
vertex and truncate a tree. Each failure must give the expected diagnostic.

## Ranking supports

Identify the five candidates with $0,1,2,3,4$ in any fixed order.
The 120 permutations, lexicographically sorted, list candidates best to
worst. The Lean profile gives the inverse permutations (positions).
The five slots of the profile are distinct. Their order is irrelevant
because one can permute both the five frequency coordinates and the five
generators of the root. Apply the same permutations throughout the tree.
Relabeling candidates permutes the omission, the cofactor rows, and the
coordinates of every ticket. It preserves all comparisons and sums.

Sort the five ranking indices and make one ranking the identity by
relabeling. The verifier loops over **all** increasing lists starting at
zero. It discards a list if any pair lacks a reversal of the identity
order. It retains the lexicographically first list of each orbit.
Indeed any relabeling making the identity occur sends some ranking $a$
to the identity, so acts on every $b$ as $a^{-1}\circ b$.
This gives 980,508 supports. [Bridge.lean](../../TruthMines/Results/MetricVoting/Five/Bridge.lean)
already handles any smaller support, including the zero frequencies.

## Reconstructing the tests

[`Required`](../../TruthMines/Results/MetricVoting/Five/Rays.lean) asks for a
nonnegative bias with one zero determined by three independent active
equations in the other four coordinates. An equation is either a tie
between two coordinates or a tie between two ordered pairs attaining
the maximum drop on one of the five ballots.

1. Temporarily sort the coordinates $0=x_0<x_1\le x_2\le x_3\le x_4$.
   Use the 11 forms consisting of zero and $x_i-x_j$ for $i>j$.
   A tie with positive maximum compares two of these forms. A zero
   maximum can only tie pairs whose own two coordinates are equal,
   so those equations follow from coordinate ties. Replacing redundant
   equations by the underlying coordinate ties preserves full rank.
   There are 55 unordered pairs of forms. For every choice of three,
   delete the zero coordinate and compute the four alternating signed
   $3\times3$ minors. A rank-three system gives a nonzero vector
   spanning its kernel. A relevant vector has nonzero first positive
   coordinate. Orient by that coordinate, divide by the gcd and check
   the order. Reordering unknowns or equations can only change the
   common sign before orientation. Dividing by the sum of the resulting
   vector recovers the normalized Lean row.
2. For a given vector, put one permanent equation between each
   coordinate and the first representative of its value, omitting
   trivial equalities. On each ranking compute the suffix minima and
   the largest drop, then scan **all pairs** attaining a positive
   maximum. Use the representatives of their values. Comparing each
   distinct difference with the first spans all the comparisons modulo
   the permanent equations. Store a bit mask of these equations for
   each ranking. For every triple of stored equations (including
   permanent ones), mark its mask if some signed minor is nonzero.
   Permanent bits are free. Closing upwards gives a lookup for whether
   the union of any collection of ranking masks supplies rank three.
   Every equation used in this test annihilates the given vector.
3. Discard sorted vectors that fail even on the union of all rankings.
   The surviving shapes are $01111,01112,01122,01123,01223,01234$ in
   primitive integer notation. Taking all distinct permutations gives
   295 vectors. Recompute the masks for each permutation. On each
   support require every vector whose five masks together give rank
   three. This gives 28,038,973 tests across the supports before
   omissions, with at most 40 on any one. To omit candidate $a$'s
   singleton, remove only the vector with zero at $a$ and ones elsewhere.

The regression case $x=(0,1,1,2,2)$ on orders $10234,43201,20341,40123$
illustrates the role of the coordinate ties. The suffix beginning with
candidate 1 in the last order ties 1 and 2. Maximal-drop comparisons
alone can miss this row.

## Cross-checking the counts

Here is another way to reproduce the two counts, independent of the
choice of canonical representative. For any set $A$ of rankings containing
the identity, write $N(A)$ for the number of five-element subsets containing
the identity with no unanimous comparison. For $E$ a subset of the ten
comparisons in the identity order, let $A_E$ contain the orders in $A$
respecting all of $E$. Use inclusion–exclusion

$$N(A)=\sum_E(-1)^{|E|}\binom{|A_E|-1}{4}.$$

On all 120 rankings this gives 4,902,516. An orbit usually has five
representatives containing the identity. A nontrivial stabilizer acts
freely on the five rankings, so has order five. Its representative
containing the identity is the subgroup itself. All six subgroups generated
by five-cycles give admissible sets. Thus the count is
$(4902516-6)/5+6=980508$.

For a fixed labeled vector $x$, take the tie equations modulo the permanent
ones and those from the identity. For subsets $T$ of the remaining possible
equations write $h(T)$ for the indicator of full rank after adjoining $T$.
Let $A(T)$ consist of rankings contributing only equations from $T$.
The support count for $x$ is
$\sum_T N(A(T))\sum_{B\supseteq T}(-1)^{|B|-|T|}h(B)$ by inversion on
subsets. Summing over the labelings of each shape in the order listed
above gives 24,512,580, 55,425,720, 43,752,265, 8,064,365, 8,064,365 and
374,810. Divide the sum by five, then add four fifths of the counts
for the six exceptional representatives (two with 25 and four with 35).
This gives 28,038,973. These count checks are optional and are separate
from the exhaustive proof.

## Checking a tree

For each support, either check one tree for **all** its tests or check five
trees in order of omitted singleton. A tree begins with the five rays
$R_i=2^{19}e_i$ in frequency space. Its vertices have nonnegative nonzero
integer tickets $Q_i$ with sum at most 200,000. The verifier reconstructs
the frequency coordinates. A split of an edge $i,j$ requires an exact
integer midpoint $m$ with $2m=R_i+R_j$. The two children replace $i$
and $j$ respectively by $m$. Both subtrees must parse and pass. The
child with $i$ replaced covers combinations with $\alpha_i\le\alpha_j$
by changing these coefficients to $2\alpha_i,\alpha_j-\alpha_i$.

For a primitive row $x$, let $l_t(c)$ be its suffix minimum on ballot
$t$ and $d_t$ the maximum drop. Compute

$$U_{ij} = \sum_t R_i(t) \sum_c Q_j(c) (2500 l_t(c)-1329 d_t).$$

This is [`cross`](../../TruthMines/Results/MetricVoting/Five/Certificate.lean)
for the normalized row multiplied by $2500\sum_c x_c>0$.
Check every diagonal on first binding a vertex to its frequency vector.
Each must be nonpositive. At a leaf check every unordered pair. With
$b=U_{ij}+U_{ji}$ require $b\le 0$ or $4b^2\le U_{ii}U_{jj}$.
A cache hit requires equality of the entire key containing both indices
and the unique number of this system. An index reused anywhere in the
tree must still denote the same vertex.

For nonnegative coefficients $\alpha_i$ the unnormalized response is
$\sum_i\alpha_i Q_i$. Its test at $\sum_i\alpha_i R_i$ is the quadratic
form in $U$. Each cross term satisfies

$$4\alpha_i\alpha_j b\le -\alpha_i^2 U_{ii}-\alpha_j^2 U_{jj}.$$

Summing over the ten pairs uses each diagonal four times. Thus the
quadratic form is nonpositive. For nonzero frequencies the response can
be normalized. This calculation, the bisection argument and the treatment
of zero weights are in [Cone.lean](../../TruthMines/Results/MetricVoting/Five/Cone.lean).

## Encoding and bounds

All multibyte integers are unsigned little-endian. There is one record
per canonical support in increasing order.

* Five bytes give the support indices. One byte selects a common tree
  (0) or all five separate trees (1).
* Each tree starts with a two-byte table size $n$ from 5 through 16,384,
  then $n$ tickets of five four-byte integers each. The first five
  indices belong to the root, in order. All entries must be used.
* Read the tree in preorder. Byte 0 ends a leaf. Byte $1+5i+j$ with
  $0\le i<j<5$ introduces a split, followed by a two-byte midpoint
  index, the child replacing $i$ and the child replacing $j$.
  The verifier limits depth to 80 and splits to 40,000 per system.
  It requires exact end of input after the final tree.

All minor entries have magnitude at most two, giving determinants of
magnitude at most 48. The catalogue checks that the primitive vectors
used in payoffs have maximum at most four. Each per-ballot score and
its partial sums have magnitude at most $200000\cdot2500\cdot4=2\cdot10^9$,
within signed 32 bits. The frequency sum stays $2^{19}$ at each vertex.
Both the mixed coefficient and all partial sums for it are bounded in
magnitude by $2^{20}\cdot 2\cdot10^9$, within signed 64 bits. Squaring
and multiplying by four uses signed 128-bit arithmetic and is bounded by
$2\cdot 10^{31}$. Hashing uses unsigned wraparound. The build also
enables undefined-behavior checks and standard-library assertions.
