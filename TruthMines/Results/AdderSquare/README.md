# The binary self-convolution problem above order one

Let $X,X'$ be independent draws from an arbitrary probability law $p$ on
$\{0,1\}^n$. For every $1<a\le2$, with integer addition in each coordinate,

$$
H_a(X+X')\le nH_a(\operatorname{Bin}(2,1/2)).
$$

This proves the remaining two-summand range in
[Gu's Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21).
Gu proved the collision endpoint in Proposition 3.8, local optimality in
Proposition 5.7 and failure for some dimension at every order above two
in Proposition 5.6. For orders below one see [ManyAdder](../ManyAdder/README.md).
The Shannon case follows from subadditivity and the scalar bound.
The proof here concerns the common-law case with two summands.

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) gives `uniform_maximizes` and the equivalent
`power_sum_lower`, both in `TruthMines.Results.AdderSquare`. The inputs are two
independent copies of the entire word. There is no independence assumption
between coordinates. The sum, fibers and reference distribution are those
of [Core/InformationTheory/BinaryAdder.lean](../../Core/InformationTheory/BinaryAdder.lean).

## Evaluating the generating functions at two phases

Put $q=a/(a-1)$, $t=2^{a-1}$, $c=1/t$, $r=\sqrt{t^2-1}$ and $s=cr$.
Independently in each position choose $z=c\pm is$ with equal probabilities.
Evaluate the word polynomial $P$ using multipliers $(z,1)$ for the two bits.
Evaluate the output polynomial $T F$ using $(z,1,\bar z)$ for the three counts,
where $F=p*p$. Multiplication of word polynomials gives $|T F|=|P|^2$.

For arbitrary complex $u,v$ and $d=(1+c)/2$,

$$
\mathbb E|u+zv|^2=d|u+v|^2+(1-d)|u-v|^2.
$$

Keeping the first term in every coordinate gives
$\mathbb E|P|^2\ge d^n$ since $p$ has mass one.
See [Phase.lean](Phase.lean), [Evaluation.lean](Evaluation.lean)
and [Square.lean](Square.lean).

The matching upper bound is

$$
d^n\le\mathbb E|TF|\le\|TF\|_{L^2}
\le (1+c)^{n/q}\|F\|_{\ell^a}.
$$

In fact $(d/(1+c)^{1/q})^a=2(1/4)^a+(1/2)^a$, giving precisely the
fair power sum. The entropy inequality uses the negative sign of $1-a$.

## The one-coordinate bound

The real and imaginary components of one evaluation form a two-row
operator on three real entries. By Hölder duality its bound follows from

$$
t|x|^q+\tfrac12(|x+ry|^q+|x-ry|^q)
\le(t+1)(x^2+y^2)^{q/2}.
$$

Indeed $c^q=c/2$. The estimate iterates by reverse Minkowski at exponent
$a/2$ and the parallelogram identity. See [Operator.lean](Operator.lean),
[Rows.lean](Rows.lean) and [Tensor.lean](Tensor.lean).

For $q\ge3$ we have $(q-1)r^2\le2$ by convexity of the exponential.
Since $t\ge1$, the normalized left side is bounded by the power average
of $x+ry(\varepsilon_1+\varepsilon_2)/2$ for two independent fair signs.
Apply the two-point Bonami bound twice. [Symmetric.lean](Symmetric.lean),
[TwoPoint.lean](TwoPoint.lean) and [Signs.lean](Signs.lean) prove these steps.

For $2\le q\le3$, let $B=q(q-1)/2$. On $0\le u\le1$,

$$
\tfrac12((1+u)^q+(1-u)^q)\le1+Bu^2
$$

by a second derivative comparison. When $|x|\ge|ry|$, normalize $|x|$
to one and apply this and Bernoulli's inequality.
Otherwise normalize $|ry|$ to one and put $w=x^2$ after normalization.
The sufficient estimate becomes

$$
1+(t+B)w\le(t+1)(w+r^{-2})^{q/2},\qquad 0\le w\le1.
$$

The tangent to the right side at one dominates the left side at both
endpoints. The endpoint at zero uses
$1/(t-1)\ge1+11(q-2)/8$, proved by splitting
$(11-3b)2^b-11-5b$ at its inflection point for $0\le b\le1$.
See [Rational.lean](Rational.lean), [Tangent.lean](Tangent.lean) and
[ThreePoint.lean](ThreePoint.lean).
