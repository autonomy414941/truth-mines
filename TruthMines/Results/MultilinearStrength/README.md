# Polynomial strength can be strictly smaller than partition rank

[Chen and Zhao, Question 6.1](https://arxiv.org/pdf/2607.21015v1#page=13)
asks whether the strength of the polynomial associated to a multilinear
form always equals the tensor's partition rank. **No.** Over $\mathbb C$
there is an explicit $8\times8\times8\times8$ tensor $T$ for which

$$
 \operatorname{str}(f_T)\le 6 < 7\le \operatorname{prk}(T).
$$

In fact let $T_t$ be the direct sum of $t$ copies of this tensor, of side
$8t$. Over **every infinite field of characteristic different from two**,

$$
 \operatorname{str}(f_{T_t})\le 6t,\qquad
 4\operatorname{prk}(T_t)\ge25t.
$$

The additive gap is at least $\lceil t/4\rceil$. These are bounds, with
no assertion that either rank is computed exactly. The lower bound is
proved on the whole direct sum and allows products mixing different
copies.

[Solution.lean](Solution.lean) (statements in [Statement.lean](Statement.lean)) contains the theorems
`separation` and `complex_example`. The field assumptions include the
algebraically closed characteristic-zero setting of the question.
[Chen and Zhao, Theorem 6.3](https://arxiv.org/pdf/2607.21015v1#page=13)
proves equality for the slice versions. The construction here uses
products of two quadrics.

## Explicit form

Write $V=K^4\oplus K^4$ and $W=K^3\oplus K^3$. For $u,v\in K^4$ set
$[ij]=u_i v_j-u_j v_i$ and put

$$
 u\wedge v=([01],[02],[03]\mid[23],[31],[12])\in W.
$$

Let $q(a,b)=a\cdot b$, let $B$ be its polar form and write
$*(a,b)=(b,a)$. On $W\oplus W$ let $Q=q\oplus q$ with polar form
$B_2=B\oplus B$. Define

$$
 D(x,y)=(x_0\wedge y_0,x_1\wedge y_1),\qquad
 M(u,v)=(u+*v,*u-v).
$$

The four-tensor is
$T(x,y,z,w)=B_2(MD(x,y),D(z,w))$. The Plücker relation gives
$Q(D(x,y))=0$ and direct expansion gives $Q(Mp)=2Q(p)$. Consequently

$$
 f_T(x,y,z,w)=Q\big(MD(x,y)+D(z,w)\big).
$$

Expanding the two dot products on the right gives six products.
[Exterior](Exterior.lean), [Mix](Mix.lean) and [Factors](Factors.lean)
verify the identities and homogeneity. The polynomial equality is in
`MvPolynomial`, proved by evaluation over an infinite field.

## Why six partition products cannot work

Consider any partition decomposition of $T_t$ with $R$ terms. Intersect
the kernels of all singleton factors in each slot to get subspaces
$X,Y,Z,U$ of $V^t$. Write $a,b,c,d$ for their codimensions.
On this product only the three balanced cuts remain. Write $e,f,g$
for their term counts in the order $xy|zw,xz|yw,xw|yz$. Put
$S=a+b+c+d$, $H=f+g$ and $r=S+e+H\le R$.

### A contraction forces concentration on one cut

For subspaces $A,C\le V$, generic $x\in A$ and then generic $y\in C$
satisfy

$$
 3\dim A+4\dim C\le 32+3\operatorname{rank}T(x,y,-,-).
$$

Here is the calculation. If $\dim A\ge5$ then generically
$x_0\cdot x_1\ne0$, since the split quadratic space has maximal
isotropic dimension four. Both projections of $y\mapsto MD(x,y)$ have
kernel of dimension at most two. This follows by pairing a relation
$x_0\wedge y_0=\pm *(x_1\wedge y_1)$ against $x_0\wedge v$, which
forces $y_1$ proportional to $x_1$ and then $y_0$ proportional to $x_0$.
For any nonzero $x$ the two kernel dimensions are at most five.

The contraction is block diagonal with two skew matrices of size four.
When $\dim A\ge5$ and $\dim C\ge6$ the first projected image has
dimension at least four, so its Pfaffian is generically nonzero.
The second Pfaffian is its negative, giving rank eight. In the cases
$\dim A\ge5,\ \dim C\ge3$ or $\dim A\ge1,\ \dim C\ge6$ both
projections are generically nonzero, giving rank at least four. Rank
zero as a lower bound suffices elsewhere. See [Kernels](Kernels.lean),
[Skew](Skew.lean) and [Block](Block.lean).

Choose $x\in X$ simultaneously generic in every projection to $V$.
Impose on $Y,Z,U$ respectively the $e,f,g$ linear equations obtained
from the factors involving $x$. The contraction then vanishes on the
remaining product. The projection dimensions sum to at least the
original dimension. Adding the local inequalities and using the matrix
rank bound from the last two spaces gives $24t\le 3r+b+e$.
Interchanging $x,y$ negates the tensor and exchanging the two pairs
preserves it. Applying the same argument in all four orientations gives

$$
 96t\le12r+4e+S.
$$

See [Avoidance](Avoidance.lean), [Contraction](Contraction.lean) and
[Concentration](Concentration.lean).

### The balanced flattening prevents that concentration

Choose three vectors $x_j$ in $X$ and consider the linear map
$(y_j)_j\mapsto\sum_j D(x_j,y_j)$ with $D$ applied in each block.
The samples can be chosen to give rank at least $3\dim X/2$.
Indeed, for every projection to a $K^4$ of dimension $m$ the three
projected samples can simultaneously span dimension $\min(3,m)$.
Wedging with arbitrary partners gives all six coordinates when $m\ge3$
and at least three for $m=1,2$. See [Samples](Samples.lean),
[Spanning](Spanning.lean) and [Aggregate](Aggregate.lean).

Similarly choose three $z_k$ from $Z$ after imposing $3f$ equations
to kill all $xz$ factors against the $x_j$. The two resulting maps
pair in dimension $12t$ by a nonsingular form since $M^2=2I$.
Their pairing is $\sum_{j,k}T_t(x_j,y_j,z_k,w_k)$.
On $Y^3\times U^3$ a further $e+9g$ equations in the $y_j$ kill it.
One equation per $xy$ term kills its sum over $j$, and nine per $yz$
factor kill its evaluations at all pairs of samples. The dimension
bound for orthogonal subspaces now gives

$$
 24t\le 3a+6b+3c+6d+2e+9f+18g.
$$

Adding the $x,y$-swapped inequality and relaxing some coefficients gives
$48t\le12S+4e+27H$. Together with the contraction inequality this
implies $25t\le4r$. See [Balanced](Balanced.lean), [Measure](Measure.lean)
and [Lower](Lower.lean).

## Formal definitions

[Partition](Partition.lean) checks all seven masks in the existing
[partition rank](../../Core/Algebra/PartitionRank.lean) and turns a decomposition
into the cover used above. [Coordinates](Coordinates.lean) and
[Evaluation](Evaluation.lean) connect the table of basis entries with
the [multilinear polynomial](../../Core/Algebra/PartitionRank.lean) on
the direct sum of the four coordinate spaces. The quartic strength `Quartic.strength` in
[Core/Algebra/PolynomialStrength.lean](../../Core/Algebra/PolynomialStrength.lean) allows both homogeneous degree
splits $1+3$ and $2+2$, with no block constraint.
