# Rényi entropy of the sum of three binary vectors

Let $X_1,X_2,X_3$ be independent copies of a binary vector with arbitrary
law $p$ on $\{0,1\}^n$. For every $1<a\le2$,

$$
H_a(X_1+X_2+X_3)\le nH_a(\operatorname{Bin}(3,1/2)).
$$

All additions are over the integers. There is no assumption on dependence
between bits within a vector. Independent uniform words attain equality.
[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) gives `TruthMines.Results.AdderCube.uniform_maximizes`
and the equivalent power-sum inequality `power_sum_lower`, using the
[sum distribution](../../Core/InformationTheory/BinaryAdder.lean).

This proves the remaining three-summand range of
[Gu's Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21).
Gu presents Yury Polyanskiy's proof of the collision endpoint in
[Proposition 3.8](https://arxiv.org/pdf/1809.07364#page=13) and notes the
Shannon case in Remark 5.5. [ManyAdder](../ManyAdder/README.md) handles orders
below one for any number of summands. [AdderSquare](../AdderSquare/README.md)
handles two copies above order one, and [AdderFourth](../AdderFourth/README.md)
handles four copies above order one, leaving five or more copies at
intermediate orders $1<a<2$ open.

## A transform that respects cubing

Write $b=a-1$, $q=a/b$, $t=3^b$, $Z=2+6t$, $m=8/Z$ and $C=mZ^{1/q}$.
For a symmetric imaginary random variable $u$ supported on $0,\pm ir$,
use independent draws in each coordinate. Evaluate the input polynomial
$P$ with bit multipliers $(1-u,1+u)$ and the output polynomial $TF$ with
count multipliers

$$
\phi_k=(1-u)^{3-k}(1+u)^k,\qquad k=0,1,2,3.
$$

Here $F=p*p*p$. Then $TF=P^3$ and $\mathbb E P=1$. The inequality
$|P|^6\ge6\operatorname{Re}P-5$ gives $1\le\|TF\|_{L^2}$.
See [Evaluation.lean](Evaluation.lean) and [Cube.lean](Cube.lean).

The key is to choose the distribution of $u$ so that for every real row $f$,

$$
\mathbb E\left|\sum_k f_k\phi_k\right|^2\le C^2\|f\|_{\ell^a}^2.
$$

The zero evaluation gives one real row. Averaging the conjugate pair
separates the real and imaginary rows by the parallelogram identity.
Reverse Minkowski at exponent $a/2$ then gives the same estimate with
constant $C^n$ on words. Hence $\|F\|_{\ell^a}^a\ge (C^{-a})^n$.
This is sharp since $C^{-a}=Z/8^a$ is the power sum of the fair binomial.
See [Rows.lean](Rows.lean), [Tensor.lean](Tensor.lean) and
[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

## A pair of phases for $q\ge3$

Take $u=\pm ir$ equiprobably with $r^2=(t-1)/(1+3t)$.
Put $R=(2t+1)r$. The real part of the four multipliers is
$m(1,t,t,1)$, and the imaginary part is $\pm m(-R,-tr,tr,R)$.
Since $t^q=3t$, Hölder duality reduces the estimate to

$$
\mathbb E|x+yW|^q\le (x^2+y^2)^{q/2}
$$

for symmetric $W$ with $|W|=R$ with probability $1/(1+3t)$ and $|W|=r$
otherwise. For $q\ge8$ we have $R^2\le3b$ and $r^2\le b/3$. The
symmetric power average increases with the magnitude. Compare with
$\sqrt{b/3}$ times the sum of three independent fair signs and iterate
the two-point Bonami bound. See [ThreeSigns.lean](ThreeSigns.lean).

For $3\le q\le8$ compare second derivatives in $y$. After normalizing
$x^2+y^2=1$ the required comparison is

$$
\mathbb E W^2 |x+yW|^{q-2}\le b x^2+y^2.
$$

Interpolate the power $q-2$ between consecutive even powers by convexity
in the exponent. Expand the symmetric averages and homogenize using
$x^2+y^2=1$. Coefficient comparison uses $\mathbb E W^2\le b$,
$\mathbb E W^4\le1$ and, for $q\ge4$, the stronger estimates
$\mathbb E W^4\le3b^2$ and $R^2\le4b$.
[Moments.lean](Moments.lean) proves these bounds.
[CurveBound.lean](CurveBound.lean) and [FourPoint.lean](FourPoint.lean)
give the comparison and its integration, including zero arguments.

## A mixture for $2\le q\le3$

Now set $u=0$ with probability $\alpha=2(t+1)/(1+3t)$ and otherwise
choose $\pm i$ equiprobably. The ratios of successive count multipliers
are $1,i,-i$. Put $d=4(1-\alpha)/\alpha=2(t-1)/(1+t)$,
$S(z)=(|1+z|^q+|1-z|^q)/2$ and $D=S(d/2)/(1+d/4)^{q/2}$.
The scalar dual bound, after scaling, becomes

$$
\frac{S(y)+S(z)}{2}\le D\left(1+\frac{y^2+z^2}{2d}\right)^{q/2}.
$$

On $[0,1]$ the derivative $S'$ is concave and vanishes at zero.
Thus $S$ as a function of $z^2$ lies below its tangent at $z=d/2$.
Since $(1+d/2)^{q-1}=3(1-d/2)^{q-1}$, the two averaged tangents
coincide with the tangent of the right side at $y=z=d/2$.
In particular $D\ge1$. See [Center.lean](Center.lean) and
[Contact.lean](Contact.lean).

For $z\ge1$, the derivative of $S(z)/2$ is at most
$qz(1+z)^{q-2}/2$. The derivative on the right dominates this since
$(1+z)^2\le3(1+z^2/(2d))$ and $d\,3^{(q-2)/2}\le1$.
The latter follows by bounding $(3-b)3^b$ by its chord on $[0,1]$.
This allows both variables to be clipped to the central interval.
Finally $4D\alpha^{q/2}=m^q Z$, giving the required constant.
See [Chords.lean](Chords.lean), [Tails.lean](Tails.lean),
[FourCycle.lean](FourCycle.lean), [Operator.lean](Operator.lean) and
[Phases.lean](Phases.lean).
