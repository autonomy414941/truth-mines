# Log-concavity under edge subdivision

Every tree of maximum degree at most three with at most nine vertices of
degree three has a log-concave partial Petrial polynomial. The number of
vertices of degree two is unrestricted. The proof reduces all subdivision
lengths to finitely many integer inequalities. `subdivision_certificate.py`
checks those inequalities with exact arithmetic.

The minimum number of degree-three vertices in a counterexample is ten.
The [AFTD tree on 31 vertices][aftd] attains this bound with ten
degree-three vertices in its [edge list][aftd-edges].

## Subdividing one edge

For a simple graph $G$, use the corank polynomial
$C_G(t)=\sum_d t^{\operatorname{corank}(A_G+\operatorname{diag}(d))}$,
where $d$ ranges over all binary diagonals. Reverse the coefficient
sequence through degree $|V(G)|$ to obtain the rank counts, which for a
tree are the coefficients of its [partial Petrial polynomial][problem].
This reversal preserves log-concavity. The nonzero coefficients occupy
an interval because changing one diagonal entry changes the rank by
at most one, and any two diagonals are connected by such changes.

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
| 8 | 11 | 1,441,792 |
| 9 | 18 | 9,437,184 |

## Reproduce the integer checks

From the repository root, compile the tensor checker with GCC or Clang.
Use Python 3.10 or later and a 64-bit compiler with support for signed
128-bit integers.

```sh
g++ -std=c++20 -O3 experiments/partial-petrial-trees/tensor_subdivision_margins.cpp \
  -o /tmp/petrial-tensor-margins
python3 -B experiments/partial-petrial-trees/subdivision_certificate.py \
  --max-branches 9 --tensor-margins /tmp/petrial-tensor-margins
```

The command reports `9 degree-three vertices: certified 18 trees` at
the end of the full sweep. The recorded nine-branch checks ran one
skeleton at a time across two machines, using the same checker on all
18 skeletons. The checker processes one corank at a time. Allow 10 GiB
of available memory for a nine-branch skeleton and its Python input
generator.

The packed product checker reproduces the result through seven
degree-three vertices. It requires 64-bit GMP development libraries.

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
vertices and exits with an error if it cannot certify an inequality. The argument
uses a graph proof and a finite integer certificate. The [minimum-order
result](MINIMUM.md) covers the remaining branch counts below order 31 by
exhaustive enumeration of trees.

To compare the two-edge split with the dense tensor, use the same C++
executable. The comparison checks every margin coefficient on the seven
skeletons with at most five degree-three vertices and on a six-branch
skeleton with negative coefficients after the two-edge split. It also
checks that both modes reject a corner with a negative log-concavity
margin. Both modes use the same corner coefficients and interpolation
routine, so this comparison tests how the split assembles the margin
coefficients.

```sh
python3 -B experiments/partial-petrial-trees/check_split_subdivision_margins.py \
  /tmp/petrial-tensor-margins
```

### Three evaluations per edge

For a fixed corank $k$, let $M_k=c_k^2-c_{k-1}c_{k+1}$. Each $c_k$ is
linear in the pair $(p_e,q_e)$ for each edge. Evaluate the three
coefficient polynomials on the grid obtained by choosing
$(p_e,q_e)$ from $(1,0),(1,1),(0,1)$ independently for each edge.
On one edge the evaluation maps the coefficient pair $(a,b)$ to
$(a,a+b,b)$. Apply this map along each coordinate, then compute $M_k$
pointwise.

The degree-two homogeneous polynomial $a p_e^2+b p_e q_e+c q_e^2$
has values $(a,a+b+c,c)$ at those three points. Along each coordinate
recover its coefficients by mapping $(u,v,w)$ to $(u,v-u-w,w)$.
The resulting table contains the monomial coefficients computed by the
ordered-pair sum above. Scan one such table per corank and certify it
using the same nonnegative substitutions. The check scans all entries
for negative coefficients before restricting any edge. After a
restriction, it only searches lines containing a previous negative
coefficient.

For $m$ edges, the sum of the corner coefficients at $(p_e,q_e)=(1,1)$
is bounded by $\sum_A 2^{m+1+|A|}=2^{m+1}3^m<2^{45}$ when $m\le17$.
Both products in $M_k$ have nonnegative coefficients and sum to less
than $2^{90}$ there. During interpolation, each intermediate entry of
either product is a sum of some of its coefficients, with each included
at most once. The difference therefore has magnitude less than $2^{90}$,
and the temporary sum of two entries has magnitude less than $2^{91}$.
The program uses signed 128-bit integers and checks for overflow in
the later restrictions, which can increase the entries.

### Restrict two edges before building a full table

A skeleton with nine degree-three vertices has 19 edges. The checker
chooses one leaf edge at each end of a diameter of $H$. For each of the
two edges it must check all five linear functionals from the subdivision
cases above. Together these give 25 pairs of restrictions.

To find the negative coefficients for each pair, partition the table
along a third edge. Each of its three coefficient positions has a
block of $3^{16}$ positions on the free edges. Within one block, build
a $3^{16}$-entry table for each of the nine pairs of evaluation points
on the two chosen edges. For the middle block,
subtract the two endpoint evaluations from the middle evaluation on the
third edge. Interpolate on the remaining 16 axes. For each entry,
interpolate the nine values on the two chosen edges and apply the 25
pairs of restrictions. A group whose nine coefficients are all
nonnegative passes all 25 restrictions.

If any restriction has negative entries, build its 17-edge table and
apply the same recursive check. For weights $(a,b,c)$ on the coefficients,
use weights $(a-b,b,c-b)$ on the evaluation values. Thus the checker can
construct the restricted table directly and verify that it has the same
negative entries as the block scan.

For 19 edges the sum of corner counts is less than $2^{51}$. The sum of
each product's coefficients is less than $2^{102}$. The coefficient
weights sum to at most 22 on each edge, so applying both restrictions
to the coefficients gives magnitudes below $22^2\cdot 2^{102}<2^{111}$.
The absolute evaluation weights sum to at most 11 per edge. Applying
both restrictions to the evaluations and interpolating gives magnitudes
below $11^2\cdot 2^{102}<2^{109}$. These bounds fit in signed 128-bit
integers. The recursive check tests each later multiplication and
addition for overflow.

To reproduce a single skeleton, pass its nested-tuple encoding with
`--skeleton` in the command above. For example, the branch tree that is a
path has encoding `((), (((((((),),),),),),))`. Check that the command
prints `Certified skeleton` followed by the encoding and exits with
status zero.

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
[aftd-edges]: https://github.com/rainwangphy/aftd-platform/blob/82a31943662cb4f0379326c3aef0b9e4d0fd929d/lean/AFTD/Kb/Tcs/Op1239Candidate31.lean
