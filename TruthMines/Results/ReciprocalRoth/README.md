# Reciprocal progressions over finite fields

Let $F$ be any finite field of order $q$, let $c\in F^\times$, and use
normalized counting measure for expectations and norms. For complex
functions on $F$, [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) proves
$\texttt{TruthMines.Results.ReciprocalRoth.reciprocal_roth}$.

$$
\left\|\frac1q\sum_{y\ne0} f(x+y)g(x+c/y)
          -\mathbb E f\,\mathbb E g\right\|_{L^2_x}
\le 10q^{-1/6}\|f\|_{L^2}\|g\|_{L^2}.
$$

In Lean, $D$ denotes $q$ times the function on the left and
$E(f)=\sum_x|f(x)|^2$. The equivalent inequality is
$E(D)^3\le 10^6q^2(E(f)E(g))^3$. For example, $f=g=1$ gives $D=-1$
because the sum omits zero.

## Comparison

[Bourgain and Chang, Theorem 3.1](https://arxiv.org/pdf/1608.05448#page=10)
give exponent $1/10$ for $c=1$ over prime fields.
[Dong, Li and Sawin, Remark 1.6](https://arxiv.org/pdf/1709.00080#page=3)
state that the $1/8$ estimate of their Theorem 1.3 also holds for
$(y,1/y)$ via Kloosterman sums. The choice of any single summand at the
pole changes the normalized estimate by at most
$q^{-1/2}\|f\|_{L^2}\|g\|_{L^2}$, by the counting norm bound on a pointwise
product of translates.
[Hong and Lim, Theorem 1.1](https://arxiv.org/pdf/2401.01137#page=3)
give $1/10$ in the general prime-field problem for fixed rational
functions which, together with $1$, are linearly independent. The
improvement here uses the particular structure of the reciprocal pair.

For context, Cauchy–Schwarz against the indicator of $A$ gives

$$
\left|\#\{(x,y)\in F\times F^\times:x,x+y,x+c/y\in A\}
     -|A|^3/q\right|\le 10q^{1/3}|A|^{3/2}.
$$

There are at most $2|A|$ pairs with a repeated point, since then
$y^2=c$. Thus a set avoiding pairwise distinct triples has size
$O(q^{8/9})$, compared with $O(q^{11/12})$ from exponent $1/8$.
This application is an informal consequence of the formal norm bound.

## How the proof works

Use counting norms throughout the proof. Extend a real $g$ of sum zero
by zero at infinity, calling the result $v$. Let $W_x$ exchange $x$ and
infinity and send $u$ elsewhere to $x+c/(u-x)$. For real $h$ the operator
$T=\sum_x h(x)W_x$ acting by pullback is self-adjoint.

1. [Projective.lean](Projective.lean) and [Fibers.lean](Fibers.lean)
   control $W_xW_yW_z$. Set $a=x-y$, $b=y-z$ and $L=c+ab$. If $abL\ne0$,
   the product is $u\mapsto t+k/(u-s)$ with
   $s=z+ca/L$, $t=x-cb/L$ and $k=c^3/L^2$. There are at most four
   triples for given $(s,t,k)$. The numerator fixes $L$ up to sign,
   then $ab=L-c$ and $a+b=(t-s)L/(L-c)$ determine the two differences
   up to interchange. Knowing $t$ recovers $x$.
2. [Moment.lean](Moment.lean) bounds the sum over $(s,t,k)$ of squared
   matrix coefficients against **any** projective test function $w$ by
   $q^2 E(w)E(g)$. For fixed $s$, change coordinates to $r=1/(u-s)$.
   The pole contributes zero. The sum of squares is enlarged to include
   $k=0$, so at distinct inputs $r,r'$ the pair $(t+kr,t+kr')$ runs
   bijectively through $F^2$. All cross terms vanish because $g$ has sum
   zero. Each diagonal term costs $q E(g)$ times the corresponding
   squared weight of $w$.
3. [Exceptional.lean](Exceptional.lean) and [Cubic.lean](Cubic.lean)
   combine these facts with Cauchy–Schwarz. The regular part costs
   $2q\|h\|_2^3\|w\|_2\|v\|_2$. Each diagonal $x=y$ or $y=z$ and the
   locus $L=0$ cost at most $\sqrt q\|h\|_2^3\|w\|_2\|v\|_2$ each.
   In the last case $z=y+c/(x-y)$ permutes the allowed $x$ for fixed
   $y$. In all,
   $|\langle w,T^3v\rangle|\le 5q\|h\|_2^3\|w\|_2\|v\|_2$.
4. [Operator.lean](Operator.lean) takes $w=Tv$, which may be nonzero at
   infinity. Then $\|Tv\|_2^4\le \|v\|_2^2\|T^2v\|_2^2
   =\|v\|_2^2\langle Tv,T^3v\rangle$. Canceling gives
   $\|Tv\|_2^3\le 5q\|h\|_2^3\|v\|_2^3$. Pair with the zero extension
   of $f$ and use duality in $h$.
5. [Real.lean](Real.lean) subtracts the mean $m$ of $g$. Omitting
   $y=0$ leaves the extra term $-m f(x)$ in $D$. [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean)
   combines the four real estimates for the real and imaginary parts.
