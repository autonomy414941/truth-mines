# The sharp bias bound for trilinear forms

Let $T$ be a trilinear tensor over a finite field of size $q$. Write its
contraction in two arguments as $B(x,y)=M(x)y$, where $x\in\mathbb F_q^n$
and $y\in\mathbb F_q^m$. If the geometric rank is at least $r$, then

$$
\Pr_{x,y}[B(x,y)=0]\le\left(\frac{2q-1}{q^2}\right)^r,
\qquad
\operatorname{AR}(T)\ge \log_q\!\left(\frac{q^2}{2q-1}\right)r .
$$

**The constant is optimal over every finite field, at every rank.**
For $B(x,y)=(x_i y_i)_{i=1}^r$ both inequalities are equalities.
In particular the optimal factor in the second inequality over the binary
field is $\log_2(4/3)$.

[Cohen and Moshkovitz, Proposition 4.1](https://arxiv.org/pdf/2102.04657#page=12)
give the factor $1-\log_q 2$ by Bézout and point counting. That estimate
gives zero at $q=2$. [Chen and Ye, Proposition 4.4](https://arxiv.org/pdf/2409.04034#page=15)
and [Moshkovitz and Zhu, Theorems 1 and 3](https://arxiv.org/pdf/2411.03412#page=1)
establish comparisons via field extensions, with constants depending
on tensor order. This result determines the exact dependence on field
size in the lower bound on analytic rank for order three. The reverse
inequality and higher orders are outside the statement.

## Formal statement

The formal statements live in [Statement.lean](Statement.lean) and the entry points in
[Solution.lean](Solution.lean) (proved via [Sharp.lean](Sharp.lean)) are `bias_le` and
`analyticRank_ge` in the namespace `TruthMines.Results.SharpBias`. The definitions
use the uniform zero-contraction probability and its negative base-$q$
logarithm, as in [Cohen and Moshkovitz, Fact 4.5](https://arxiv.org/pdf/2102.04657#page=14).
[Count.lean](Count.lean) proves the equivalent integer inequality `count_le`.
The input and output coordinate sets are arbitrary finite types.

[Statement.lean](Statement.lean) defines `GeomAtLeast T r` via the
transcendence-degree definition of codimension (with supporting lemmas and
`GeomAtLeast.sides` in [Geometry.lean](Geometry.lean)). The predicate quantifies over all field
extensions and all pairs $x,y$ with $B(x,y)=0$. It requires that the
maximum number of algebraically independent elements among their
coordinates, plus $r$, be at most $n+m$. This maximum is the rank of the
coordinate set in Mathlib's algebraic matroid. Equivalently, every component
of the zero variety has dimension at most $n+m-r$. A point gives a prime
kernel of evaluation, and the fraction field of any prime quotient gives
a point attaining its transcendence degree. The Lean proof works directly
with coordinates. [Diagonal.lean](Diagonal.lean) checks `diag_rank` and
`diag_count`. Together with `GeomAtLeast.sides` these show that the
extremizer has geometric rank exactly $r$. Its analytic rank is `diag_ar`.

## Why the diagonal is extremal

The key estimate, `moment` in [Moments.lean](Moments.lean), holds for
every $0\le k\le r$. With $D(x)=\max(0,r-\operatorname{rank} M(x))$ it gives

$$
\sum_{x\in\mathbb F_q^n}\binom{D(x)}{k}
\le q^{n-k}\binom rk.
$$

These are the binomial moments of the number of zero coordinates of a
uniform vector of length $r$, as upper bounds for the moments of $D(x)$.
Expanding $q^{D(x)}=(1+(q-1))^{D(x)}$ gives the result, since the fiber
above $x$ has size at most $q^{m-r} q^{D(x)}$.

For $k>0$, set $b=r-k+1$ and work over an algebraically closed extension.

1. Choose graph subspaces of dimensions $k$ and $b$ so the restriction
   $B_0$ has no zero with both inputs nonzero. Use independent graph
   coefficients. In a hypothetical zero normalize one nonzero coordinate
   in each factor to an additional independent scalar. The zero and the
   graph coefficients outside the two pivot columns recover all parameters.
   This saves $(n-k)+(m-b)+2=n+m-r+1$ parameters, contradicting the
   geometric rank bound. See [Generic.lean](Generic.lean).
2. Keep the second subspace, and let $x$ range over the original grid.
   On each kernel in that subspace count degree-$k$ monomials. Its
   dimension $a_x$ is at least $b-\operatorname{rank} M(x)$, so there
   are $\binom{a_x+k-1}k\ge\binom{D(x)}k$ independent functions there.
   Interpolating indicators in $x$ makes contributions from different
   fibers independent. See [Fibers.lean](Fibers.lean).
3. Eliminate the first $k$ coordinates using $B_0$. Its bilinear
   equations generate every polynomial of bidegree $(1,k)$. Consequently
   on the kernels, multiplying any degree-$k$ form in the second variables
   by a coordinate of $x$ can be expressed using only the $n-k$ residual
   coordinates and forms of the same degree. See [Reduce.lean](Reduce.lean).
4. Each residual coordinate is a linear combination of ground-field
   coordinates. Its $q$-th power is again such a combination. Step 3
   therefore reduces exponents to less than $q$ by induction on total
   degree. There are at most $q^{n-k}\binom{b+k-1}k$ independent functions,
   giving the bound. See [Grid.lean](Grid.lean).

### The elimination step

[Complex.lean](Complex.lean) builds a square-zero matrix $D$ by folding
the Koszul complex. Every equation acts on cycles by a boundary, and by
the Nullstellensatz so does a power of each coordinate product $X_iY_j$.
[Descent.lean](Descent.lean) strips off one variable at a time. If
$X_i v=Dw$, reduce $w$ modulo $X_i$ to get a cycle. If that cycle is a
boundary, subtract a lifted boundary from $w$ and divide by $X_i$. The
argument also permits a multiplier.

[Exact.lean](Exact.lean) first strips off the $Y$ powers, allowing powers
of a fixed $X_i$ as multipliers. This needs positive $Y$ degree. It then
strips off the $X$ powers with no multiplier. In this second induction
the degree in $Y$ drops by one when removing a first variable, so
$k$ suffices. Applying this to a cycle supported on the distinguished
coordinate gives [Eliminate.lean](Eliminate.lean).
