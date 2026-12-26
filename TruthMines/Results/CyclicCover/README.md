# Analytic rank can oscillate along finite-field extensions

Fix **any** finite field $F=\mathbb F_q$. For each $s\ge 2$ and $n\ge1$
let $L=sn$. There is an order $s+1$ tensor $T$ over $F$ with these bounds.
Write $A_m$ for its analytic rank over $\mathbb F_{q^m}$, with logarithm
to base $q^m$.

$$
\begin{aligned}
 \mathrm{GR}(T)&\le L(2n+1),\\
 A_m&\ge L^2-sL &&\text{if }\gcd(m,L)=1,\\
 A_m&\le L(2n+1) &&\text{if }L\mid m .
\end{aligned}
$$

[Statement.lean](Statement.lean) states and [Solution.lean](Solution.lean) (via [Family.lean](Family.lean), [Oscillation.lean](Oscillation.lean), and [Comparison.lean](Comparison.lean)) proves all three estimates for the same tensor,
including $A_1\ge L^2-sL$. Two questions about the relationship between
these ranks can now be answered.

* **Ordinary convergence fails.** [Chen and Ye, Theorem 4.3](https://arxiv.org/pdf/2409.04034v4#page=14)
  in [Discrete Analysis 2025:27](https://doi.org/10.19086/da.145807)
  states that $A_m\to\mathrm{GR}(T)$ as $m\to\infty$.
  [Oscillation.lean](Oscillation.lean) proves that for every $s\ge3$
  and $n\ge5$ the sequence has **no limit**. At $s=3,n=5$ the bounds
  are $A_{15k}\le165$ and $A_{15k+1}\ge180$ for all $k\ge1$.
  The proof works with any models of the finite extensions.
* **A linear loss in tensor order is necessary.**
  [Chen and Zhao, §7.3](https://arxiv.org/pdf/2607.21015#page=15)
  ask in particular whether an absolute $c>0$ satisfies
  $c\,\mathrm{AR}(T)\le\mathrm{GR}(T)$.
  [Comparison.lean](Comparison.lean) proves that even for one prescribed
  finite field, every factor $C$ in $\mathrm{AR}\le C\,\mathrm{GR}$
  for order $s+1$ must satisfy $C\ge s/2$. Indeed, the ratio of the two
  bounds at $m=1$ is $s(n-1)/(2n+1)$. The upper bound $C=s$ is
  [Baily and Lampert, Theorem 2.5(2)](https://arxiv.org/pdf/2410.00248v3#page=4).
  The optimal constant within this factor of two is open here.
  Rounding analytic rank up can only strengthen the lower obstruction.

The distinction between convergence and a limit inferior matters.
In the proof of Theorem 4.3 the lower bound after (17) needs a
top-dimensional geometric component defined over the field being
counted. Frobenius may permute the components. Extending far enough
to define them gives such a bound along **multiples** of a degree.
The example leaves the limit inferior and the comparison up to
order-dependent constants intact. It does not address convergence
along the divisibility-directed system of extensions.

## Model

[Statement.lean](Statement.lean) defines the contraction by summing the products
of tensor entries and input coordinates. The last slot pairs with the
output vector. The bias is the number of zero contractions divided by
the number of inputs, equivalently the character average after summing
over the last slot. Analytic rank is minus the base-field logarithm of
this probability. The proof uses real-valued ranks throughout.

`GeomAtLeast T r` expresses that the zero locus of this contraction
has codimension at least $r$. It tests all extension points using the
transcendence degree of their coordinates, as measured by the algebraic
matroid. Thus the upper bound is stated for every integer $r$ satisfying
this predicate. This is the usual geometric rank over the algebraic
closure, since a generic point of a component realizes its dimension.
The construction has $s$ input spaces of dimension $L^2$, and the
last slot has dimension $L$ times the number of edges below.

## Construction and proof

1. **Cover costs.** In each of $s$ parts label $L$ vertices by
   $0\le j<L$ and give them weights $w(j)=\max(2n-j,0)$.
   An edge is a tuple with one vertex per part and total weight at least
   $L$. This is a version of the Aharoni–Holzman–Krivelevich example
   for the vertex cover relaxation, described in
   [Guruswami, Sachdeva and Saket, Appendix A](https://eccc.weizmann.ac.il/report/2013/071/download/#page=25).
   Deleting $a_i$ vertices from part $i$ leaves one with index at most
   $a_i$ unless the part is empty. If $\sum a_i<L$, these survivors
   have weight at least $2sn-\sum a_i>L$. Thus covering the edges
   requires at least $L$ vertices. Meanwhile the sum of the weights
   over all vertices is $L(2n+1)$. See [Cover.lean](Cover.lean).
2. **Realizing the two costs.** Attach a variable $x_{ij}$ in
   $K=\mathbb F_{q^L}$ to each vertex, using $L$ coordinates in an
   $F$-basis. For each edge $e$ output the $L$ basis coordinates of
   $\prod_i \sigma^{a_{e,i}}(x_{i,e_i})$, where $\sigma(z)=z^q$.
   This is multilinear over $F$. For that edge, place intervals of
   lengths $w(e_i)$ consecutively starting at zero. Take $a_{e,i}$
   to be the negative starting position modulo $L$. Every residue $t$
   has $(t+a_{e,i})\bmod L<w(e_i)$ for some $i$.
   See [Cycles.lean](Cycles.lean) and [Tensor.lean](Tensor.lean).
3. **Splitting.** The $L$ Frobenius embeddings give an invertible
   coordinate change by the trace-dual identity in [Orbit.lean](Orbit.lean).
   After this change each edge output has one monomial per residue $t$,
   with input indices $t+a_{e,i}$ modulo $L$. Set the first $w(j)$
   split coordinates of each vertex to zero. This kills every monomial.
   [SplitCount.lean](SplitCount.lean) counts this subspace over each
   extension containing $K$. [Geometric.lean](Geometric.lean) takes
   the remaining coordinates algebraically independent over $K$ and
   recovers them from the original coordinates of a zero. This gives
   the geometric bound directly.
4. **Descent.** Over an extension of degree $m$ coprime to $L$, raising
   to $q^m$ cycles transitively through all split coordinates of each
   vertex while fixing the input coefficients. If any one coordinate
   vanishes they all vanish, so the vertex is zero.
   [Descent.lean](Descent.lean) and [Zeros.lean](Zeros.lean) show that
   the zero vertices must form a cover. For a prescribed cover the
   probability is at most $(q^m)^{-L^2}$ and there are at most
   $2^{sL}$ subsets to consider. [GroundCount.lean](GroundCount.lean)
   and [Analytic.lean](Analytic.lean) give the lower estimate.
