# Seven points in a disk with an interior point

Let $m$ be the smallest of the 35 triangle areas of seven distinct points
in the closed disk of **radius one**. Suppose at most six of the points are
vertices of their convex hull.

**The sharp maximum is $1/4$.** Up to an isometry of the disk, the unique
maximizer consists of the center and the six points on the circle at angles
$0°,30°,120°,150°,240°,270°$. These are two equilateral triangles offset by
$30°$. Collinear triples give $m=0$.

There is also a quantitative statement. If $m\ge 25/101$, then the hull is
a hexagon. Label its vertices $a,b,c,d,e,f$ counterclockwise, starting at a
suitable vertex, and call the remaining point $p$. All 35 orientation signs
are then the same as in the maximizer. In addition,

$$
3\sum_{v\in\{a,b,c,d,e,f\}}(1-\|v\|^2)
  +\|a+c+e\|^2+\|b+d+f\|^2 \le 18(1-4m).
$$

Thus the bound controls both the distances of the six vertices from the
circle and the distances of the two centroids from the center. We make
no claim that the cutoff $25/101$ is optimal.

## Context

The [Yang–Zeng seven-point bound](https://doi.org/10.1007/978-1-4613-3557-3_14)
gives $m\le |\mathrm{hull}|/9$. A hexagon in the disk can have area
$3\sqrt3/2$, so combining those two bounds gives only $m\le\sqrt3/6$ in
the case studied here. The equal-radius construction belongs to the family
of examples for the hull-normalized problem described by
[Stead](https://math.tejstead.com/heilbronn/convex/7/). The contribution
here is the sharp disk bound for configurations with a nonvertex, its
rigidity, and the estimate near equality.

For unrestricted seven-point sets, the regular heptagon value
$2\sin(2\pi/7)\sin^2(\pi/7)$ already follows from the older bound and
the convex-position theory, as noted in
[Hendren, Figure 2](https://doi.org/10.5281/zenodo.24616992) and
[Stead's disk entry](https://math.tejstead.com/heilbronn/circle/7/).
The result here gives another derivation via
`quarter_lt_diskConvexPositionValue_seven` and the existing
[`diskConvexHeilbronnNumber_eq`](../../TruthMines/HeilbronnTriangle/UnitDiskExactValues.lean).
No priority claim is made for the unrestricted value or the construction.

## Proof and verification boundary

There are two parts. A standalone exact certificate checker handles the
finite orientation reduction. Lean proves the analytic bounds including the
remaining orientation, classifies equality, and checks attainment. In
particular, `disk_alternating_bound` has **fifteen signed area hypotheses**.
The certificate supplies those hypotheses after relabeling. The combined
theorem is a computer-assisted proof with this explicit interface.

### 1. Reduction to one orientation

Write $[ijk]$ for signed area, and fix $t=25/101$. It suffices to consider
$m\ge t$. Every orientation is strict. Number the $h$ hull vertices from
zero counterclockwise, then number the other points. The signs of increasing
hull triples are positive, and each other point lies to the left of each
directed hull edge. These are precisely the initial conditions used below,
also available from
[`planar_hull_decomposition`](../../TruthMines/HeilbronnTriangle/PlanarHullTriangulation.lean).

* For $h=3$, retain just two of the interior points.
* For $h=4$, cut along diagonal $02$. Two of the three interior points
  lie in the same triangular half. The checker verifies this reduction to
  the preceding five-point case for all eight choices of diagonal signs.
* For $h=5,6$, use all seven points.

The checker enumerates **all** assignments of the free signs. It uses
cyclic shifts of the hull and permutations of the other points when
matching a certificate. A Plücker rejection means that the three summands in
$[oij][okl]-[oik][ojl]+[oil][ojk]=0$ all have the same strict sign
(`grassmann_plucker_five`).

| Hull | Points used | Free signs | Assignments | Definite form | Plücker | Remaining |
|---|---|---|---|---|---|---|
| 3 | 5 | 3 | 8 | 6 | 2 | 0 |
| 5 | 7 | 15 | 32,768 | 20,480 | 12,288 | 0 |
| 6 | 7 | 9 | 512 | 24 | 486 | 2 |

The two remaining assignments differ by a cyclic shift. Taking $p=6$ and
$a,\ldots,f=0,\ldots,5$, the pairs $ij$ with $[pij]>0$ are exactly

$$
ab, eb, ef, cf, cd, ad,\quad ea, fb, ce, df, ac, bd,\quad fa, bc, de.
$$

This is `ALTERNATING` in the checker and the argument order of
`alternating_triangle_product` and `disk_alternating_bound` in Lean.
Each listed signed area is at least $m$.

### 2. How a definite form excludes a case

[`orientations.json`](orientations.json) contains ten certificates.
The entries of `triangles` are ordered triples assumed positive. With $o$
the last point, use homogeneous coordinates $z=(1,(x_{ij})_{i<j<o})$,
where $x_{ij}=[oij]/t$. Extend by antisymmetry and $x_{io}=0$.
Then $A_{ijk}=[ijk]/t=x_{ij}+x_{jk}+x_{ki}$ by `signedArea_four_point`.

For each listed triple $1\le A\le 21/4$. The upper bound follows from
$[ijk]^2\le27/16$ (`disk_triangle_sq_bound`) and
$27\cdot101^2\le21^2\cdot25^2$. Form a list of linear polynomials in $z$
in this order, with the first coordinate representing the constant one,

$$
1,\qquad (A-1)_{\text{listed triples}},\qquad
(21-4A)_{\text{listed triples}}.
$$

An entry $[i,j,c]$ of `products` adds $c$ times the product of the
zero-based entries $i,j$, with $c\ge0$. Entries of `plucker` are unrestricted
multipliers of $x_{ij}x_{kl}-x_{ik}x_{jl}+x_{il}x_{jk}$ for increasing
quadruples below $o$ in lexicographic order.

The coefficient `covariance` is a nonnegative multiplier of

$$
101^2 W^3-16\cdot25^2\sum_{i<j<k<h} w_i w_j w_k A_{ijk}^2,
\qquad W=\sum_{i<h} w_i.
$$

Here $w_i$ are positive integer hull weights. To see the sign, set
$s=\sum_i w_i v_i$ and $C=W\sum_i w_i v_i v_i^T-ss^T$. Both diagonal
entries are weighted sums of squared coordinate differences over pairs.
Also $W^2-\operatorname{tr} C=W\sum_i w_i(1-\|v_i\|^2)+\|s\|^2$.
Thus

$$
16W\sum_{i<j<k<h} w_i w_j w_k [ijk]^2
 = 4\det C \le (\operatorname{tr}C)^2 \le W^4.
$$

The checker verifies the polynomial identities in independent point
coordinates. One hexagon case uses weights $(5,5,6,7,7,6)$.

Write twice the resulting sum as $z^T M z$ for a symmetric integer matrix
$M$ of size 7 or 16. The checker independently substitutes the original
coordinates into this matrix, clearing denominators by using $50z$, and
checks the entire polynomial against the slack products and covariance
term. Finally it verifies that $-M$ is positive definite by exact
fraction-free elimination with positive pivots. This contradicts
$z^TMz\ge0$ since $z_0=1$.

The search used numerical semidefinite optimization to find multipliers,
then integer rounding and deletion of unnecessary terms. Only the integer
certificates enter the proof. The external checker keeps the 33,288 sign
cases, 693 product terms, polynomial expansions and large integer
eliminations out of kernel reduction.

### 3. Alternating triangles

In [`AlternatingTriangles.lean`](../../TruthMines/HeilbronnTriangle/AlternatingTriangles.lean)
normalize the fifteen areas in the displayed order by **$m$**. Write $D$
for the first six, $E$ for the next six, and $F$ for the final three, with
indices starting at zero. These are the consecutive, skip-one, and opposite
minors in the projective order $a,b,-e,-f,c,d$ about $p$. For background
on geometric means of cyclic minors see
[Ogranovich](https://arxiv.org/abs/2005.00185).

Plücker identities and $D_i\ge1$ give

$$
E_0 E_1\ge1+F_0,\quad E_2 E_3\ge1+F_2,\quad E_4 E_5\ge1+F_1,
$$

$$
F_0 F_1\ge1+E_1 E_4,\quad F_1 F_2\ge1+E_2 E_5,\quad
F_2 F_0\ge1+E_0 E_3.
$$

Put $x=(\prod E_i)^{1/3}$ and $y=(\prod F_i)^{1/3}$. Multiplying each
row and applying AM–GM gives $x\ge1+y$ and $y^2\ge1+x$, hence
$y\ge2$ and $x\ge3$. The sums of the even and odd $E_i$ equal
$[ace]/m$ and $[bdf]/m$. AM–GM on each sum proves

$$
[ace][bdf]\ge 27m^2.
$$

### 4. Stability, equality and attainment

[`DiskInteriorRigidity.lean`](../../TruthMines/HeilbronnTriangle/DiskInteriorRigidity.lean)
uses $Q(u,v,w)=3(\|u\|^2+\|v\|^2+\|w\|^2)-\|u+v+w\|^2$.
The squared determinant identity for $u-w$ and $2v-u-w$ gives
$48[uvw]^2\le Q^2$ and $Q\ge0$. Thus $Q(a,c,e)Q(b,d,f)\ge(36m)^2$.
Adding the two $Q$ values gives at least $72m$, exactly the estimate at
the start after rearranging (`alternating_triangle_deficit`).

Since $Q\le9$ in the disk, $m\le1/4$. Equality forces both triples
to sum to zero and all six radii to be one. For example, with
$L(x,y)=\det(p,2x+y)$, the first two incident area bounds give

$$
1\le 2([pab]+[peb])=\det(b,c)-L(b,c).
$$

The other two pairs give the same inequality at $(d,e)$ and $(f,a)$.
The three $L$ values sum to zero and each determinant is at most one.
Consequently all three determinants are one and all three $L$ values
vanish. Thus $c,e,a$ are the positive quarter-turns of $b,d,f$.
The determinant of $2b+c,2d+e$ equals $5\det(b,d)\ne0$, forcing $p=0$.

Three unit vectors summing to zero have all pairwise inner products
$-1/2$. This gives the two equilateral triangles, and a quarter-turn
modulo their $120°$ symmetry gives the stated offset. More explicitly,
`centeredTrianglePair_unique` uses $[pac]>0$ and the equality conditions
to verify that the surjective isometry $v\mapsto(a\cdot v,\det(a,v))$
fixes zero and maps all seven points to the specified coordinates.
Finally `centeredTrianglePair_mem`, `centeredTrianglePair_centroid` and
`centeredTrianglePair_minimum` check membership, the interior centroid,
distinctness, and the minimum over all 35 triples of the explicit example.

## Replay from the repository root

```sh
python3 -E -B -O experiments/heilbronn-disk-interior/verify_orientations.py
lake build TruthMines.HeilbronnTriangle.AlternatingTriangles TruthMines.HeilbronnTriangle.DiskInteriorRigidity
python3 -B tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/HeilbronnTriangle/AlternatingTriangles.lean \
  TruthMines/HeilbronnTriangle/DiskInteriorRigidity.lean
```

The Python verifier uses only the standard library (Python 3.10 or later).
