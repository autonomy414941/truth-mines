# Rational points on power twists

For a fixed $F\in\mathbb Z[X]$ separable over $\mathbb Q$ of degree $r$,
let $N(D)$ count the **distinct signed** $m$-free integers $0<|d|\le D$
for which $d y^m=F(x)$ has a solution in $\mathbb Q$ with $y\ne 0$.
There is no height restriction on either coordinate. See [the definition of
`twists`](Statement.lean).

## Order of growth

Suppose $m\ge 3$ and $r+m+\gcd(m,r)<mr$ (genus at least two).
For $1\le e\le m$ let $c_e$ be the least nonnegative residue of $-re$
modulo $m$. Set $q_e=re+c_e$. The [exponents](Weights.lean) are

$$
\alpha=\max_{1\le e\le m}\frac{e+1}{q_e},
\qquad b=\#\{e:e+1=\alpha q_e\}.
$$

[`PowerTwists.order_of_growth`](Order.lean) gives positive lower and upper
bounds for the ratio
$N(D)/(D^\alpha(\log D)^{b-1})$ for all sufficiently large real $D$.
The constants can depend on $F$ and $m$.

[Results.lean](Results.lean) spells out the comparison with $D^{2/r}$.
If $m\mid r$, only $e=1$ maximizes the ratio and $N(D)\asymp D^{2/r}$.
If $m\nmid r$, then $\alpha<2/r$ and $N(D)/D^{2/r}\to 0$.
For cubic twists of a separable quartic the three ratios are
$2/6=3/9=4/12$. Thus $N(D)\asymp D^{1/3}(\log D)^2$.

## How the denominator determines the answer

[Normalization](Normalize.lean) makes $F$ monic at the cost of fixed
dilations of the label bound. Write $x=a/v$ in lowest terms with $v>0$.
[Split](Representation.lean) the denominator as $v=\prod_e s_e^e$ so
$W=\prod_e s_e^{c_e}$ is $m$-free and $v^r W$ is an $m$-th power. The
integer $A=|v^r F(a/v)|$ is coprime to $v$. For $A\ne 0$ write
$A=\ell h^m$ with $\ell$ positive and $m$-free. The absolute label is
$\ell W$. Taking absolute values changes the count by at most a factor of two.

**Lower bound.** Restrict to positive tuples with $a\prod_e s_e$
squarefree. Each prime of $v$ belongs to the unique slot indexed by its
valuation in $v$, so [the tuple is recoverable](Parameters.lean).
[Disjoint windows](Windows.lean) retain a positive proportion of points
uniformly in the side lengths. With $s_e$ in $[K^{t_e-1},K^{t_e})$ and
$a<K^{\sum e t_e}$, the label is $O(K^{\sum q_e t_e})$ and the box
has volume comparable to $K^{\sum(e+1)t_e}$. For a fixed sufficiently
large $K$ and suitable positive integers $U,B$, at total cost
$\sum q_e t_e=U+Bn$ there are
[$(n+1)^{b-1}$ choices of scales](LowerScales.lean) with volume at least
$K^{\alpha Bn}$. [LowerCount](LowerCount.lean)
counts primitive arguments before applying the [uniform bound](Multiplicity.lean)
on representatives of any one label. Its proof charges the shared label
once in a joint radical bound for a tuple of cover values.

**Upper bound.** On a [dyadic box](DyadicBoxes.lean), let $H$ denote the
height scale, $V$ the product of the upper endpoints for the $s_e$ and
$W_0$ the lower bound for $W$ from the slot scales. Put
$z=\min(1,D/(H^r W_0))$. The [genus inequality](Exponents.lean) allows
$\alpha<\beta<1-1/m$. Both ranges give $O(V H z^\beta)$.

* For $h^m\le Hz$, [fix the denominator](LocalCount.lean). Real directions
  restrict $a$ to finitely many intervals of radius $O(H z^\beta h^{m\beta})$.
  This radius can be taken at least $h^m$. Counting the root classes
  modulo $h^m$ leaves a convergent series since $m(1-\beta)>1$.
* For $h^m\ge Hz$, [interpolation](Interpolation.lean) gives
  $\ell h H^\delta\ll H^r z^\beta$ for some $\delta>0$. This saving
  absorbs the loss in the [radical estimate](LargeFactors.lean) for the
  whole box.

The extra scale for height has ratio $1/r<\alpha$. Away from the
maximizing scales, the [box estimates decay geometrically](Decay.lean).
At fixed total cost, one maximizing coordinate is determined by the others.
The [sum](ScaleSum.lean) thus contributes at most $(1+\log D)^{b-1}$
on top of $D^\alpha$, matching the lower bound.

## Comparison

[Granville, §11](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=18)
predicts a positive leading constant on the $D^{2/r}$ scale under the usual
convention $m\mid r$. The two-sided estimate here leaves that constant open.
For general degrees the upper bound under the abc conjecture following (5), also given
in [Watson, Theorem 7](https://arxiv.org/pdf/2103.05731#page=3), counts
possible rational arguments by height. Its exponent, up to $o(1)$, is
$2/(r-1-(\gcd(m,r)+1)/(m-1))$ when the denominator is positive.
For $m=3,r=4$ this gives $1$. The explicit denominator analysis
above gives matching bounds including the logarithmic factor.

The existing [rational twist theorem](../RationalTwists/Results.lean)
treats the quadratic case. The [general integral twist theorem](../IntegralTwists/Results.lean)
requires both coordinates to be integers.
