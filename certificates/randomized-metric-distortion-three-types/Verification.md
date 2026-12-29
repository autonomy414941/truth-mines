# Checking the quadratic certificate

The verifier establishes exactly the localization implication
[ThreeTypes.Certificate](../../TruthMines/Results/MetricVoting/ThreeTypes/Checks.lean).
The numerical implication and the correspondence below are outside the
Lean kernel. All subsequent use of the neighborhood belongs to the
[distortion proof](../../TruthMines/Results/MetricVoting/ThreeTypes/README.md).

From the repository root run

```sh
python3 -E -B -O tools/verify_certificates.py certificates/randomized-metric-distortion-three-types --tier standard
```

The check takes a tree with integer witnesses as input. The optimization
that found them plays no role in verification. The checker uses signed
128-bit integers with undefined-behavior sanitization and abort on the
first error. Three separate tests erase the first vertex's product
weights, assert a leader bound on the entire simplex, and omit a subtree.

## Indices and variables

The three ballots have positive shares a summing to one. Each row of O
is a permutation of the ranks 0,1,2 with the diagonal entry 0. Of the
eight possible O, every one is equivalent by a common relabeling to
exactly one of the following orders, as checked by `checkOrders`.

| Ballot | Reciprocal | Cyclic |
| --- | --- | --- |
| 0 | 012 | 012 |
| 1 | 102 | 120 |
| 2 | 201 | 201 |

To see why the common relabeling suffices, take the permutation p in
`matches`. Set O′[p(v),p(i)] = O[v,i] and s′[p(v),p(i)] = s[v,i].
This transports each vector by a′[p(i)] = a[i] and similarly for x,h,b.
The slot map is bijective, so set u′[s′] = u[s]. It preserves the
diagonal, order comparisons and equality of indices. Hence `Valid`,
`Allowed`, `place`, `past`, `outPair` and `front` transport with their
indices. Changing variables in each sum then preserves all signs,
shares, weights, the leader comparisons and the surplus. For
`PrefixCheck` use the triple p(v),p(w),p(d) and the original c. Each
scalar in the formula, including both minima and E, is unchanged.
Finally apply the inverse permutation to the three witnesses in `Near`.

For a slot s satisfying `Allowed`, each row is a nonempty prefix of the
leaders, with length one more than a digit in 0,1,2. Enumerate triples
of digits in lexicographic order, discarding those having any leader
in all three prefixes. The other slots have zero weight by hypothesis.
This leaves 12 or 14 variables u, respectively.

Set y = (x,h,b,u) with each triple in index order. Write t for the sum
of u, n for t plus the sum of x, and H for the sum of b and h.
Use the exact multiplier 111263537/200000000 in `target`. All matrices
in `Forms` are constructed from scratch. L has the following rows.

1. The identity matrix, so y is nonnegative.
2. The three leader values minus the target. For leader i use the slot
   of all strictly earlier leaders and add the u mass preceding i
   averaged over ballots. The strict inequalities imply y is nonzero.
3. The row t minus the sum of b.
4. For each d the u mass outside the event `outPair s d` minus b[d].
5. In a prefix case there are two more rows, as detailed below.

The function `income` in the checker directly accumulates the coefficients
of x, b and h for each slot and ballot. The quadratic form F is
`surplus`, obtained by summing u[s] times income plus t/2 minus the
target, for each slot s. For all cases we derive

    Ly ≥ 0,    yᵀFy ≥ 0,    yᵀFy ≥ yᵀGy.

Here and below matrix inequalities on vectors are componentwise. G
is zero except in the prefix cases. For the near cases the definition
of F is augmented under a contrary assumption.

## Subdivision and leaf cases

There are two trees, in table order, each rooted at the unit simplex.
`S` at triangle (a,b,c) recurses on (a,x,z), (b,y,x), (c,z,y), (x,y,z)
in that order, using the midpoints x of ab, y of bc, z of ac.
These four triangles cover their parent. Coordinates use denominator
4096 and at most twelve subdivisions on any path. The parser needs every
child and rejects trailing data.

* `L` uses the tangent below the convex function t/(1−t) at each
  coordinate of the centroid. At a corner with coordinate u and centroid
  coordinate c this is (u−c²)/(1−c)². The sum of the three tangents
  times the reference multiplier is at least one at every corner,
  hence throughout. This contradicts the strict hypothesis on shares.
  Only the affine tangents are evaluated at the corners, so vertices
  with a coordinate one cause no singularity.
* `B` uses just the basic L and F above.
* `P` gives d, v and 8c, with w the remaining label. The checker
  verifies the leader order and all affine hypotheses in `PrefixCheck`
  at the three corners. Use its notation. The first additional row of L
  branches on which argument gives the minimum U. The second branches on
  whether m+kU ≤ cap−kU. Both signs of each comparison are covered.
  For each of the four branches G is the chosen quadratic on the left
  minus 3E and minus the last term on the right. For every eligible slot
  the checker constructs an affine coefficient vector for the error
  and tests at all three vertices that this vector dominates both zero
  and the coefficients inside the positive part. Since y is nonnegative,
  this can only increase E, giving a valid lower bound G in each branch.
* `N` occurs only in the reciprocal pattern. Check the three frequency
  bounds of `Near` at all vertices for (i,j,k) = (0,1,2). With
  x₀ = (.12085,.20147,.21094), add the following form to F under
  the assumption that its value is nonnegative.

      (‖x−n x₀‖² + n H / 80 − n² / 250000) / 50

  The matrix tests below contradict this assumption. Strict negativity
  implies n>0, H ≤ .00032 n and |x[i]/n−x₀[i]| ≤ .002 for all i.
  These give the remaining requirements of `Near`.

## Vertex data and interpolation

At each vertex the witness gives a mixing coefficient p in [0,1] and
a symmetric entrywise nonnegative matrix W indexed by rows of L. The
first time a vertex is used in a given pattern, mode and branch, read
a precision e in 0 through 7 followed by p and the upper triangle of W
in row order, all with denominator 10ᵉ. The key includes the two free
coordinates of the vertex, the leaf kind, d, v, 8c and branch flags.
The cache is cleared between patterns. No indices into an unchecked
table are supplied by the witness.

Interpolate p and W affinely on the triangle. Because L, F and G are
affine there too, the matrix

    −F + p G − Lᵀ W L

is a polynomial of degree at most three in the barycentric coordinates.
For each multiset of three corners, sum the six matrices

    −Fᵢ + pⱼ Gᵢ − Lᵢᵀ Wⱼ Lₖ

over the permutations of those corners, retaining repetitions, then add
the transpose. These ten matrices are the symmetric Bernstein coefficients
times a common positive constant. Indeed for three independent draws with
the specified barycentric probabilities, the expected ordered matrix is
the desired matrix, and conditional on a multiset the draws have the
uniform ordering. Positive definiteness of all ten gives a strictly
positive quadratic form on y throughout the triangle. Yet the three
displayed inequalities on y give a nonpositive value since 0 ≤ p ≤ 1
and every entry of W is nonnegative. This is the contradiction.

## Integer arithmetic

Linear forms have denominator q = 3 × 200000000 × 4096. All indicated
divisions of coefficients are exact, including the near penalty after
the outer products. Quadratics have denominator q². The verifier puts
the multipliers over 10000000 and accumulates the above ordered matrices
over 10000000 q². Entrywise bounds on W and its total are checked before
the products. The largest linear coefficients in absolute value are
below 10q. Even the product contribution to a symmetrized sum has
absolute value at most 12 × 200 × 100 × 10000000 q².

The test `positive` uses a conservative integer Schur complement. Divide
the symmetric sum by 10¹⁹, truncating each entry toward zero and subtracting
the matrix dimension from the diagonal. A symmetric error smaller than
one in every entry has quadratic form bounded in absolute value by the
dimension times the squared norm. Hence the new matrix is a lower bound
in positive semidefinite order. Require a positive first pivot. In the
Schur complement truncate the quotient in each entry toward zero, again
subtracting the dimension of the remaining matrix on the diagonal. The
same lower bound argument applies. Before multiplying two pivot-row entries
the code checks each has absolute value at most 10¹⁸. All pivots must pass.
By induction the original symmetric sum is positive definite.

This verifies 4,316 triangles, of which 204 use the tangent test, 462
use the four prefix branches, and 21 use the near penalty. The remaining
triangles use the basic form. The number of matrix checks is therefore
10 × (4316−204+3×462) = 54,980.
