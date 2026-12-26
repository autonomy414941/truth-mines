# Erasure MAC capacity and its maximizers

[D’yachkov, Polyanskii, Vorobyev and Shchukin, Section III.C](https://arxiv.org/pdf/1701.06085#page=5)
ask whether the capacity of their erasure multiple-access channel is
independent of the alphabet size. The channel returns a symbol if all
$s$ inputs agree on that symbol. Every disagreement produces the same
erasure. In equation (18) the capacity $C(s,q)$ is the maximum of the
one-use output entropy for $s$ independent draws from a common law on
$q$ letters, divided by $s$. Entropies here are in nats.

[Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves **$C(s,q)=C(s,2)$ for all $s,q\ge 2$**.
This resolves the stated conjecture. The zero-error separable code rate
in equation (13) is a different quantity and remains open.

The proof also determines **all** maximizing inputs even if the independent
senders may use different laws. They must all use the same two letters with
the same masses $x,1-x$. The heavier mass is unique. At $s=2$ it is $1/2$.
For $s\ge3$ it is the unique root in $(1/2,1)$ of

$$
\ln(1-x^s-(1-x)^s)
=s\left(\ln x + \frac{\ln v}{v^{s-1}-1}\right),
\qquad v=\frac{x}{1-x}.
$$

With this choice $sC(s,q)$ is the entropy of
$(x^s,(1-x)^s,1-x^s-(1-x)^s)$. The formal entry points are
`optimal_bias`, `erasure_maximizers`, `maximum` and `erasure_capacity`.
The last two include attainment on the actual $q$-letter alphabet.

## Why only two symbols survive

Write $h(u)=-u\ln u$, with $h(0)=0$. For common input probabilities $p_i$,
the non-erased masses are $p_i^s$. Suppose at least three input masses
are positive. Merge the two smallest positive masses $a,b$ into $c=a+b$.
Let $R$ be the erasure probability **after** the merge, and write
$\Delta=c^s-a^s-b^s$. The tangent to $h$ at $R$ bounds the increase
in entropy from below by

$$
\Delta(1+\ln R-\ln c^s)
-s\left(a^s\ln(c/a)+b^s\ln(c/b)\right).
$$

* For $s\ge3$ the second term being subtracted is at most
  $s(a^{s-1}b+b^{s-1}a)\le\Delta$. This counts the outcomes with exactly
  one occurrence of the minority letter. The remaining input mass
  $d=1-c$ is at least $c/2$, so
  $R\ge(c+d)^s-c^s-d^s\ge s c^{s-1}d>c^s$.
* For $s=2$ and $c\le1/2$ we have $R\ge2c(1-c)\ge2c^2$.
  The scalar bound $u\ln u\ge(u^2-1)/2$ on $[0,1]$ applied to
  $a/c,b/c$ bounds the subtracted term by $3ab$.
  This is strictly less than $2ab(1+\ln 2)$.

Both merges strictly improve the objective. See
[Entropy](Entropy.lean), [Powers](Powers.lean) and [Merge](Merge.lean).

The remaining case has $s=2$ and exactly three positive masses, all
at most $1/2$. Apply the tangent at $1/2$ to the erasure term and the
same scalar inequality to $2p_i$. This gives the upper bound

$$
\ln 2 + (1+\ln 2)\sum_i p_i^2 - 2\sum_i p_i^3.
$$

Schur's cubic inequality gives $6\sum_i p_i^3\ge5\sum_i p_i^2-1$.
Since $\sum_i p_i^2<1/2$ and $\ln 2>2/3$, the bound is strictly less
than the fair binary value $\tfrac32\ln 2$. See
[Triangle](Triangle.lean), [Reduction](Reduction.lean) and [Support](Support.lean).

## Optimizing the two masses

For $1/2<x<1$ put $R=1-x^s-(1-x)^s$, $m=s-1$ and
$D=\ln x + \ln v/(v^m-1)$. The derivative of binary output entropy has
the sign of $\ln R-sD$. For $s=2$ this sign is negative by
$\ln(2/v)<2/v$ and $\ln v\ge 1-1/v$.
For $s\ge3$ it is positive just to the right of $1/2$ since
$\ln(2^s-2)>3/2$ and $s\ln v/(v^m-1)\le s/m\le 3/2$.

Now $R$ strictly decreases, and for $m\ge2$ the function $D$ is
nondecreasing. To see the latter, set $r=v^m$. The sign of $D'$ is the
sign of

$$
(1-x)(r-1)^2 - (r\ln r-r+1).
$$

Use the scalar inequality above at $1/\sqrt r$ to bound the subtracted
quantity by $(r-1)(\sqrt r-1)$. This suffices since $\sqrt r\ge v$.
Compactness gives a maximum, the endpoints are excluded for $s\ge3$,
and strict decrease of $\ln R-sD$ yields uniqueness. See
[Odds](Odds.lean), [Derivative](Derivative.lean), [Center](Center.lean)
and [Optimum](Optimum.lean).

## Why different marginals cannot help

For independent laws $p_{ui}$ form $g_i=(\prod_u p_{ui})^{1/s}$.
This preserves all agreement masses, and AM–GM gives $\sum_i g_i\le1$.
Complete $g$ to a probability vector with one extra letter. If there is a
deficit and some original positive mass, this strictly increases entropy
by splitting the erasure event. If all $g_i$ vanish, the entropy is zero.
Thus any maximizer has equality in every AM–GM comparison, forcing all
marginals to agree. See [Deficit](Deficit.lean) and [Product](Product.lean).
