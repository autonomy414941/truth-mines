# The sharp two-level case of randomized metric distortion

For every candidate count $m\ge 4$, the election family in
[Charikar and Ramakrishnan, §4, equation (3)](https://arxiv.org/pdf/2111.03694#page=8)
is extremal for their **generalized (0,1,2,3) metrics**. The sharp factor
uniformly over these counts satisfies

$$2.11263537 < D_\infty \le 2.11263538.$$

This resolves the worst-election step (3) in their [§5 proof strategy](https://arxiv.org/pdf/2111.03694#page=10).
Their Theorem 6 gives 2.13968 for the singleton constraints, and §6 also
reports 2.13553. The result here shows exactly how far this class of
metrics can take the lower bound. Step (1), allowing general biases,
remains open beyond [four candidates](../Four/README.md).
For the unrestricted problem [Cai et al., Theorem 1](https://arxiv.org/pdf/2609.08259v2)
give 2.1248 and report a refinement to 2.12466 in §6.

## The exact thresholds

Write $k=m-3$, $r=1/k$. Choose $x\ge y\ge z>0$ with $v=1-x-y-z\ge 0$
and $rv\le z$. The first three names have weights $x,y,z$ and each of the
other $k$ names has weight $rv$. Put $e=1-x$ and $t=z+v$. Define

$$a=\frac{e^2+y^2+z^2+rv^2}{2e},\qquad
b=\frac{t^2+z^2+rv^2}{2et},\qquad c=\frac{v+rv}{2t}.$$

Keep the triples with $a+b+c\ge 1$. The order of the weights implies
$0\le a,b,c\le 1/2$. Then the optimal factor is

$$D_m=\sup\left(1+\frac{1-x^2-y^2-z^2-rv^2}{1-xa-yb-z(1-a-b)}\right).$$

The same formula with $r=0$ gives $D_\infty$. The denominator is at
least $1-x>0$. [Statement.lean](Statement.lean) defines `Family r D` by
requiring $D$ to bound this expression for every such triple.
The characterization does not depend on rounding or numerical optimization.

For any finite nonempty electorate, the rule sees the full rankings and
chooses **one lottery** $p$ for all metrics or all tests. The following
theorems in [Sharp.lean](Sharp.lean) identify three equivalent conditions
on an achievable factor $D$ at each $k\ge 1$.

* `sharp_generalized` gives the inequalities in [Definition 5 and Lemma 5](https://arxiv.org/pdf/2111.03694#page=12),
  normalized to a lottery. For every nonempty set $S$, the expected lottery
  mass ranked after **every** member of $S$ must be at most $(D-1)/2$ times
  the probability that some outsider precedes some member. The probability
  and expectation use a uniformly sampled voter.
* `sharp_weak` allows weakly consistent pseudometrics. The expected sum of
  distances from voters must be at most $D$ times the sum for each benchmark
  candidate whose distances to all candidates belong to $\{0,R\}$ for some
  $R\ge 0$. Voters can lie anywhere. Both labels at distance zero and
  candidates at zero social cost are allowed.
* `sharp` requires genuine metrics on distinct points, strict preferences,
  and a common distance between **all** distinct candidates. The comparison
  is with the best candidate.

The implications run from `Family` to the generalized inequalities, to
the weak geometric guarantee, to the strict one, and back to `Family`.
Theorems `uniform` and `uniform_weak` characterize simultaneous guarantees
at all counts by `Family 0 D`. Theorem `enclosure` gives the displayed bounds.

## Why three weights suffice

[Deletion.lean](Deletion.lean) uses the [sparse separation theorem](../Four/Alternatives.lean).
In a smallest failing subelection, assign positive multipliers to at most
as many constraints as there are candidates so their weighted sum is
strictly violated in every column. If the singleton of a candidate is
absent, erase that candidate from the election and all the sets. Each set
remains nonempty. The event that a surviving column follows the set can
only grow, and the event that an outsider precedes a member can only
shrink. Thus the separation survives, a contradiction. Exactly the
singleton constraints remain. This is the deletion idea of Lemma 6.

Normalize their multipliers $w_i$ to sum to one. Append deleted candidates
at the end with weight zero. Let $M$ be the minimum over candidates of
the mean weight ranked ahead of the candidate. Let $G$ be the mean
weight of the first name. Separation means $2M>(D-1)(1-G)$.

Take the top three weights $x,y,z$, and define $v,e,t$ as above. Write
$A,B$ for the probabilities that names one and two lead the ballot and
$U=xA+yB$. [Moments.lean](Moments.lean) gives

$$2M\le 1-\sum_i w_i^2\le 1-x^2-y^2-z^2-rv^2,\qquad
eA\le e-M,\qquad tU\le xy+(x+y)(t-M).$$

The first estimate averages columns with weights $w_i$, counting each pair
once. The next uses just column one. In the weighted sum of columns one
and two the internal pair contributes $xy$ and the remaining weight $t$
can contribute only to columns that do not lead.

Set $a'=1-M/e$ and $tb'=a'-y$. The last two estimates bound $A$ by $a'$
and $U$ by $xa'+yb'$. Since every name after the first two has weight at
most $z$, this gives two affine bounds

$$G\le y+(x-y)a',\qquad G\le z+(x-z)a'+(y-z)b'.$$

[Projection.lean](Projection.lean) uses their intersection. At
$a'=e/(1+t)$ both right sides give $1-G-2M\ge (x-y)^2/(1+t)$.
Since $D\ge2$, a strict violation requires a larger $M$. By affinity it
persists on the second line as $M$ increases to its moment bound. There
$a',b'$ are exactly $a,b$ above. The proof handles zero weights before
dividing by $e$ or $t$.

[Boundary.lean](Boundary.lean) excludes a violation with $a+b+c<1$.
Decreasing $r$ preserves the violation and decreases all three parameters
weakly. For $k\le2$ decrease $r$ to $1/2$, for $k\ge3$ to zero.
Write $Q=1-xa-yb-z(1-a-b)$ and $N=1-x^2-y^2-z^2-rv^2$.
[Signs.lean](Signs.lean) verifies the following bounds after clearing
denominators and homogenizing.

| $r$ | Inequality |
|---|---|
| $1/2$ | $10495Q-10000N\ge870(1-a-b-c)$ |
| $0$ | $1072Q-1000N\ge209(1-a-b-c)$ |
| $0$ | $111263538Q\ge100000000N$ |

Explicit feasible triples force $D>2.0495$ and $D>2.072$ in the respective
ranges. Thus the first two inequalities suffice on the excluded region.
The third gives the decimal upper bound. These are homogeneous quintic
checks by the [Lean subdivision proof](../Four/Quintic.lean), including
coefficient identities and kernel reduction of the trees.

[Upper.lean](Upper.lean) applies the tests with $S$ the names at the
benchmark location. The triangle inequality bounds each voter's excess
by $R$ times the indicator of following $S$. An outsider preceding a
member forces that voter to be at least $R/2$ from the benchmark.

## Why the bound is sharp

[Lower.lean](Lower.lean) pairs the forward and reverse order of the block
$T$ of $k$ names in each of five types. The two orientations have the same
frequency. The following masses sum to $a+b$ before normalization.

| Order | Mass |
|---|---|
| $1,T,3,2$ | $a(1-c)$ |
| $1,3,T,2$ | $a(a+b+c-1)$ |
| $2,T,3,1$ | $b(1-c)$ |
| $2,3,T,1$ | $b(a+b+c-1)$ |
| $3,T,2,1$ | $(a+b)(1-a-b)$ |

The top probabilities are $a,b,1-a-b$. The mean weights ahead of the
three leading names and of each block name are respectively

$$(1-a)e,\quad ax+(1-b)t,\quad ax+by+(1-c)v,\quad
ax+by+cz+(v-rv)/2.$$

All equal $N/2$. Hence every lottery has the same weighted sum of
singleton inequalities. [SingletonWitness.lean](../SingletonWitness.lean)
passes from finite electorates to real frequencies by rounding with a
bounded error. A strict violation of a singleton inequality survives the
[metric perturbation](../Geometry.lean), which separates all points while
preserving equidistance of the candidates.

Finally, [Limit.lean](Limit.lean) uses the affine argument again to carry
the limiting upper bound to every finite count. Conversely, for a violating
triple at $r=0$, take $k$ large enough that $v/k\le z$ and $v^2/k$ is
smaller than the strict gap. Increasing $r$ to $1/k$ increases $a,b,c$
weakly, preserving feasibility even at $a+b+c=1$. The denominator cannot
increase, and the numerator loses exactly $v^2/k$.
