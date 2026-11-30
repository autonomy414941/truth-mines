# Log-concavity under edge subdivision

Every tree of maximum degree at most three with at most seven vertices of
degree three has a log-concave partial Petrial polynomial. The number of
vertices of degree two is unrestricted. The proof reduces all subdivision
lengths to finitely many integer inequalities. `subdivision_certificate.py`
checks those inequalities with exact arithmetic.

The least number of degree-three vertices in a counterexample is between
eight and ten. The upper bound comes from the [AFTD tree on 31 vertices][aftd],
which has ten degree-three vertices.

## Subdividing one edge

For a simple graph $G$, use the corank polynomial
$C_G(t)=\sum_d t^{\operatorname{corank}(A_G+\operatorname{diag}(d))}$,
where $d$ ranges over all binary diagonals. Reversing the coefficients
gives the rank polynomial and preserves log-concavity.

Fix an edge $uv$ of $G$. Write $C_r$ for the corank polynomial after
inserting $r$ vertices on the edge and leaving the rest of $G$ fixed.
For every $r\ge 0$,

$$C_{r+2}=C_{r+1}+2C_r.$$

In the graph for $C_{r+2}$, let $a,b$ be the first two inserted vertices
from $u$, and let $c$ be the next vertex after $b$. Eliminate principal
blocks over $\mathbb F_2$ by Schur complement, which preserves corank
when the eliminated block is invertible.

- If $d_a=1$, eliminate $a$. This joins $u$ to $b$ and toggles both
  diagonals there. As the remaining diagonals vary, this contributes
  $C_{r+1}$.
- If $d_a=0$, eliminate $a,b$. Their block has rows $(0,1)$ and
  $(1,d_b)$ and its inverse has rows $(d_b,1)$ and $(1,0)$. The
  complement joins $u$ to $c$ and adds $d_b$ to the diagonal of $u$.
  For each choice of $d_b$, the remaining diagonals range over all
  diagonals of the graph for $C_r$. These choices contribute $2C_r$.

[Lean](../../TruthMines/PartialPetrial/SchurCorank.lean) verifies corank
preservation and both block elimination formulas. The argument above
identifies the graph blocks and counts the diagonal assignments.

The argument specializes the edge reductions of [Feng, Guo, and Yan,
arXiv:2606.03166v1][edge-recurrence] to a path of inserted vertices.
[Deng and Zhang, arXiv:2608.01748v1][trinomials] give explicit formulas for
paths attached to trees with one degree-three vertex or two adjacent
degree-three vertices. Here the recurrence also varies the lengths of
paths joining two degree-three vertices.

## A finite certificate for every length

Remove degree-two vertices by contracting their incident paths to single
edges. Call the resulting tree $S$. For each subset $A$ of the edges of
$S$, let $c_{A,k}$ be the corank-$k$ coefficient of the tree that inserts
one vertex on each edge of $A$. Coefficients beyond the degree are zero.

The recurrence writes any $C_r$ as $p_r C_0+q_r C_1$ with nonnegative
integer weights. The pairs $(p_0,q_0)=(1,0)$ and $(p_1,q_1)=(0,1)$
generate the remaining pairs by the same recurrence. Apply the recurrence
independently on each edge. With $p_e,q_e$ the weights for the number of
vertices inserted on edge $e$, the resulting coefficient $c_k$ is

$$
c_k=\sum_{A\subseteq E(S)} c_{A,k}
    \prod_{e\notin A}p_e\prod_{e\in A}q_e.
$$

Expand $c_k^2-c_{k-1}c_{k+1}$. An ordered pair $(A,B)$ contributes to
the same monomial as any other pair with intersection $I=A\cap B$ and
symmetric difference $D=A\mathbin{\triangle}B$. Its weight uses $q_e^2$
on $I$, $p_e q_e$ on $D$, and $p_e^2$ on the remaining edges. The
coefficient of that monomial is

$$
\sum_{X\subseteq D}
\bigl(c_{I\cup X,k}\,c_{I\cup(D\setminus X),k}
     -c_{I\cup X,k-1}\,c_{I\cup(D\setminus X),k+1}\bigr).
$$

If all these integers are nonnegative, the inequalities hold for every
subdivision of $S$. The check includes the cross products among the
polynomials for different subsets of edges.

## Restricting the weights to actual subdivisions

Some integers in the expansion are negative when $S$ has six vertices
of degree three. The length of one edge gives three cases. For $r=0$
the weights are $(1,0)$. For $r=1$ they are $(0,1)$. For $r\ge 2$ the
initial pairs $(p_2,q_2)=(2,1)$ and $(p_3,q_3)=(2,3)$ generate every
pair by nonnegative integer combinations. Thus in this third case the
weights are $(p,q)=(2s+2t,s+3t)$ for some $s,t\ge0$.

Fix all exponents on the other edges. Write the three coefficients for
the chosen edge as $a,b,c$ in the order $p^2,pq,q^2$. The cases $r=0$
and $r=1$ select $a$ and $c$. Substitution for $r\ge2$ gives coefficients
$4a+2b+c$, $8a+8b+6c$, and $4a+6b+9c$ at $s^2,st,t^2$. Each is a
nonnegative linear combination of the original coefficients. A new
negative coefficient can therefore occur only on a line that contained
a negative entry. The checker tests those lines, chooses the edge
leaving the fewest groups with a negative entry, and repeats for the
other edges. For a substitution case it suffices to certify each of the three
coefficients as a polynomial in the remaining edge weights.

## Exhaustive set of trees to check

Trees with no degree-three vertex are paths, whose partial Petrial
polynomials have [two consecutive nonzero coefficients][binomials]. For a tree with
at least one degree-three vertex, the degree-three vertices of $S$ induce
a connected subcubic tree $H$. Recover $S$ by attaching $3-\deg_H(v)$
leaves to each vertex $v$ of $H$.

Generate the possible trees $H$ by adding a leaf at each vertex of degree
less than three, starting with a single vertex. Deleting a leaf from any
tree $H$ of size at least two gives a smaller tree in the same class, so
this generation covers every $H$. The code groups isomorphic trees by
their least nested-tuple encoding over all choices of root.

For $b$ degree-three vertices, $S$ has $b+2$ leaves by the degree sum
formula. Its $2b+1$ edges give $2^{2b+1}$ polynomials for each $S$.

| Degree-three vertices | Trees $S$ | Subdivision polynomials checked |
| ---: | ---: | ---: |
| 1 | 1 | 8 |
| 2 | 1 | 32 |
| 3 | 1 | 128 |
| 4 | 2 | 1,024 |
| 5 | 2 | 4,096 |
| 6 | 4 | 32,768 |
| 7 | 6 | 196,608 |

## Reproduce the integer checks

From the repository root, compile the checker with a C++20 compiler and
64-bit GMP development libraries, then run the certificate through seven
degree-three vertices.

```sh
g++ -std=c++20 -O3 experiments/partial-petrial-trees/packed_subdivision_margins.cpp \
  -lgmpxx -lgmp -o /tmp/petrial-packed-margins
python3 -B experiments/partial-petrial-trees/subdivision_certificate.py \
  --max-branches 7 --packed-margins /tmp/petrial-packed-margins
```

The checker writes a temporary table with $3^{2b+1}$ signed 64-bit
integers per tested corank for each skeleton. It deletes the table after
checking that skeleton. The coefficient vectors use the [rooted-tree
recurrence](MINIMUM.md#exhaustive-classification-through-order-32) and
reuse the results for each subtree and choice of subdivided edges.

For a Python-only check, omit the executable and pass the same branch
limit. This version computes the coefficient vectors by the leaf-deletion
recurrence in [Feng and Yan, arXiv:2611.07503v1][problem] and sums the
products for each monomial directly.

```sh
python3 -B experiments/partial-petrial-trees/subdivision_certificate.py --max-branches 7
```

The check prints the number of trees $S$ for each number of degree-three
vertices and exits with an error if an inequality fails. The argument
uses a graph proof and a finite integer certificate. The [minimum-order
result](MINIMUM.md) covers the remaining branch counts below order 31 by
exhaustive enumeration of trees.

### Why the packed products are exact

Number the $m$ edges from zero. For each corank $k$, put the coefficient
$c_{A,k}$ in base-$2^{64}$ digit $e(A)=\sum_{i\in A}3^i$ of an integer.
In a product, the ternary digits of $e(A)+e(B)$ are zero outside $A\cup B$,
one on $A\mathbin{\triangle} B$, and two on $A\cap B$. Thus each digit
accumulates the products for one monomial.

A digit with $s$ edges of exponent two and $d$ of exponent one collects
$2^d$ ordered pairs. The two trees in each pair have
$2(m+1)+2s+d$ vertices in total. Each product is at most
$2^{2(m+1)+2s+d}$ by counting diagonal assignments. The whole digit is
therefore at most $2^{2(m+1)+2s+2d}\le 2^{4m+2}$. The checker verifies
the diagonal counts before packing. For $m\le15$ each coefficient of a
packed product fits in its digit without carries. The checker reads the
two digits separately and subtracts them as signed integers.

[edge-recurrence]: https://arxiv.org/html/2606.03166v1#S3
[trinomials]: https://arxiv.org/html/2608.01748v1#S3.SS2
[binomials]: https://arxiv.org/html/2608.01748v1#S3.SS1
[problem]: https://arxiv.org/html/2611.07503v1
[aftd]: https://github.com/rainwangphy/aftd-platform/blob/cbd5dd269d/lean/AFTD/Kb/Tcs/Op1239SubcubicTreeCounterexample31.lean
