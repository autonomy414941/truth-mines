# Explicit quartics with a gap between strength and border strength

Over $\mathbb C$, set

$$
P=\sum_{j=0}^{12}y_j^2
       (x_0^2+j x_1^2+j^2 x_2^2+j^3 x_3^2).
$$

**This quartic in 17 variables has strength 4 and border strength at most 3.**
The Lean theorem is `Claim.complex_quartic` in [Statement.lean](Statement.lean) (proved as `TruthMines.Results.BorderStrength.complex_quartic` in [Solution.lean](Solution.lean)).

More generally, for each $k\ge1$ put $t=4k$, $N=5t-7$ and

$$
P_k=\sum_{i=0}^{t-1}x_i^2\sum_{j=0}^{N-1}j^i y_j^2,
\qquad 0^0=1 .
$$

Theorem `gap` (`Claim.gap` in [Statement.lean](Statement.lean), proved in [Solution.lean](Solution.lean)) proves over **every field of characteristic zero** that
$P_k$ has strength $4k$ and belongs to the Zariski closure of the locus
of strength at most $3k$. Thus the additive gap grows at least as $k$
in $24k-7$ variables. All blocks use the same auxiliary variables. The
lower bound allows decompositions mixing the blocks in any way.

## The question

[Ballico, Bik, Oneto and Ventura, Theorem 1.3 and Question 1.4](https://arxiv.org/pdf/2012.01237v2#page=2)
prove nonconstructively that a quartic $x^2f+y^2g+u^2p+v^2q$ can have
strength 4 in sufficiently many variables and ask for the smallest
number of variables. Their [Remark 4.2](https://arxiv.org/pdf/2012.01237v2#page=8)
explains the difficulty of obtaining a finite example from their argument.
[Bik, Draisma, Lampert and Ziegler, Remark 1.5](https://arxiv.org/pdf/2502.10007v2#page=2)
record the lack of an explicit complex example of a strength jump.

This gives such an example and an upper bound of 17 for the minimum
over $\mathbb C$. The exact minimum remains open here.

[Baily and Danelon, Theorems 3.2 and 3.5](https://arxiv.org/pdf/2610.28792v1#page=8)
prove nonclosedness for all strength bounds at least two by inverse limits and suspension.
Their existence results for sufficiently large dimensions leave the explicit dimension
and growing additive gap addressed here.

## Definitions and degeneration

[Core/Algebra/PolynomialStrength.lean](../../Core/Algebra/PolynomialStrength.lean) and [Quartic.lean](Quartic.lean) work in the ordinary multivariate polynomial
ring. A strength decomposition (`Quartic.Splits`) groups homogeneous products by the two
possible unordered degree splits, $(1,3)$ and $(2,2)$. The minimum is taken
over their total number (`Quartic.strength`). `Quartic.BorderAtMost` says that every polynomial equation
in monomial coefficients valid on the bounded-strength locus is valid at
the given form. This describes its Zariski closure. Every equation uses
finitely many coefficients, and coefficients outside degree four vanish
throughout.

[Pencil.lean](Pencil.lean) checks the degeneration in
[BBOV, equations (8)–(9)](https://arxiv.org/pdf/2012.01237v2#page=8).
For a block $H=x^2f+y^2g+u^2p+v^2q$ one has

$$
z\bigl(H+z(gf-qp)\bigr)
=(x^2+zg)(y^2+zf)-(u^2-zq)(v^2-zp)-(xy-uv)(xy+uv).
$$

Use the same nonzero parameter $z$ in all $k$ blocks. On this affine line
every coefficient equation becomes a univariate polynomial and hence also
vanishes at zero by [Closure.lean](Closure.lean).

## Why a shorter decomposition is impossible

Write $P(x,y)$ for $P_k$. Suppose a decomposition uses $s$ linear times
cubic products and $m$ quadratic pairs with $s+m<t$. Impose the $s$
linear equations separately on $x$ and $y$, giving spaces $X,Y$ of
codimension at most $s$ in their respective coordinate spaces.
[Representation.lean](Representation.lean) packages the remaining quadrics
as a symmetric bilinear map $F$ to a hyperbolic space of dimension $2m$,
with pairing $B$. For $x\in X$ and $y\in Y$,

$$
B(F(x+y,x+y),F(x+y,x+y))=2P(x,y).
$$

The notation identifies each group with its coordinate subspace.

1. Choose $a\in X$ so $x\mapsto (a_i x_i)_i$ is injective on $X$.
   Use the all-ones vector when $s=0$. Let $M(y)=F(a,y)$,
   $U=M(Y)$, and $S=Y\cap\ker M$. Polarization gives, for $x\in X$
   and $u,y\in S$,

   $$
   B(F(a,x),F(u,y))=\sum_j\Big(\sum_i a_i x_i j^i\Big)u_j y_j .
   $$

   Also $U$ is orthogonal to $F(S,S)$ since bidegree $(1,3)$ is absent.
   See [Polar.lean](Polar.lean) and [Translation.lean](Translation.lean).

2. For any subspace $D\subseteq S$ of codimension $c$ in the full
   auxiliary space one can choose $u\in D$ with

   $$
   \dim F(u,D)\ \ge\ \min(t,N-2c)-s .
   $$

   Indeed, prescribe the nonpivot coordinates of a solution of a system
   defining $D$. There are at most $c$ pivots. Setting those coordinates
   to zero as extra equations still leaves a vector $u$ equal to one
   on at least $N-2c$ coordinates. Testing against solutions with a single
   prescribed free coordinate isolates those distinct Vandermonde nodes.
   Supplement them up to $t$ nodes if needed, charging one dimension per
   added node. The display follows by injectivity into a dual space.
   See [Free.lean](Free.lean), [Testing.lean](Testing.lean) and
   [Images.lean](Images.lean).

3. Apply the bound first on $S$, producing $W=F(u,S)$, and then on
   $T=S\cap\ker F(u,-)$, producing $Z=F(v,T)$. Polarizing the identity
   on $Y$ alone gives $W\perp Z$. Write $b=\operatorname{codim}Y$,
   $p=\dim U$, $q=\dim W$. The two test codimensions are $b+p$ and
   $b+p+q$. Since $b\le s$, $p+q\le 2m$ and $q+\dim Z\le2m$, the two
   dimension estimates force $s=0$ and $p+q=2m$.
   [Obstruction.lean](Obstruction.lean) checks these integer inequalities.

4. Equality gives $W^\perp=U$, so $F(T,T)\subseteq U$. The absent
   bidegree $(3,1)$ gives $F(a,a)\perp U$. The first display in step 1
   now says the diagonal form with coefficients $\sum_i j^i$ vanishes
   on $T\times T$. Each coefficient is nonzero. But $T$ has codimension
   $2m$ and $N>4m$, contradicting nondegeneracy. See
   [Saturation.lean](Saturation.lean) and [Exact.lean](Exact.lean).
