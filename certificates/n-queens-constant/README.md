# A rational enclosure of the n-queens constant

Let $Q(n)$ count placements of $n$ mutually nonattacking queens on the ordinary
$n\times n$ board. Write
$\alpha=-\lim_{n\to\infty}\log(Q(n)^{1/n}/n)$.
The following strict bounds determine 65 decimal places of the exponent.

$$
\begin{aligned}
1.94400102260000149077907968640643615844077869593230107492567634699 &< \alpha \\
 &< 1.94400102260000149077907968640643615844077869593230107492567634700.
\end{aligned}
$$

This sharpens the bounds discussed in
[Green's Problem 97](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=46).
The explicit evaluation of $\alpha$ in closed form and a relative-error
asymptotic for $Q(n)$ remain open.
[Nobel, Agrawal and Boyd](https://arxiv.org/abs/2112.03336) report
$[1.944000752,1.944001082]$. The closest interval we found is
$[1.9440010223327,1.9440010262694]$ from
[Épi](https://github.com/BakeLab/Epi-results/tree/97fa6a420f417458e11723c8bceb70f1529e447a/mathematics/nqueens).
Their upper witness uses over 67 million coordinates.

Here two short univariate profiles suffice for both directions. The key is
to correct the row and column marginals **exactly** and charge only a
quadratic entropy cost for the correction and the diagonal defects.
The certificate uses no discretization limit for the entropy and needs no
regularity assumption about its optimizer.

## From counting to the entropy

Use $I=[-1/2,1/2]$, $J=[-1,1]$ and ordinary Lebesgue measure throughout.
For a density $g$ on $I^2$ let $P_\pm g$ be its pushforward densities under
$x\pm y$. Equivalently, integrate $g(x,y)$ in $x$ with $y$ determined by
$x\pm y=t$, taking the integrand to be zero off the square.
Write $s_\pm=1-P_\pm g$ on $J$.

By [Simkin, Definition 2.9 and Theorem 2.24 applied to the full space](https://arxiv.org/pdf/2107.13460),
$\alpha$ is the minimum over queenons of

$$
\Phi(g)=3+\int_{I^2}g\log g+\sum_\pm\int_J s_\pm\log s_\pm.
$$

Indeed each slack has mass one, so the two $\log 2$ normalization terms
cancel. Take $0\log 0=0$ and infinite cost for singular measures. Every
finite-cost competitor has uniform coordinate marginals and nonnegative
slacks. The bounded competitor constructed below has these properties with
strictly positive slack, so is admissible by Simkin's Remark 2.7.

For clarity, one can also check membership in the weak closure in Definition
2.4 directly. Smooth our competitor periodically, averaging translations by
at most $\epsilon$ per coordinate. This preserves the uniform marginals.
For each translation the nonwrapping part of a diagonal integral is bounded
by the corresponding full translated diagonal integral. The wrapped parts
have total $x$-length at most $2\epsilon$ and add at most
$2\epsilon\|g\|_\infty$. Thus a uniform diagonal slack persists for small
$\epsilon$. The bounds hold almost everywhere by Fubini, and everywhere
after smoothing by continuity. Averaging the smooth density on sufficiently
fine equal square cells preserves both marginals and costs arbitrarily little
in uniform norm, hence preserves sub-uniform diagonals. These step queenons
approximate $g$ weakly as $\epsilon\to0$.

## One witness and a quadratic gap

Take profiles $a,b$ on $[0,1]$ with positive lower and finite upper bounds.
Extend them evenly.
Set $A(x)=a(2x)$, $B(t)=b(t)$ and

$$
F(x,y)=A(x)A(y)B(x+y)B(x-y).
$$

This product is motivated by the Euler equations (compare
[Mejia, Theorem 1.2](https://doi.org/10.5281/zenodo.24509033)).
All bounds below work directly with the supplied profiles.
For $u\ge0$, $v>0$ put
$D(u,v)=u\log(u/v)-u+v$. Convexity and $\log z\le z-1$ give
$0\le D(u,v)\le (u-v)^2/v$, including $u=0$ by continuity.

For every admissible $g$ there is an exact identity

$$
\Phi(g)=L+\int_{I^2}D(g,F)+\sum_\pm\int_J D(s_\pm,B),
$$

$$
L=6+2\int_I\log A+2\int_J\log B-\int_{I^2} F-2\int_J B.
$$

To see this, integrate $\log F$ against $g$ using the two uniform marginals
and combine the diagonal terms with the slacks via $P_\pm g+s_\pm=1$.
The three mass-one terms contribute three more units to the constant.
In particular $L\le\alpha$.

Define the even residuals and their mean squares by

$$
r(x)=\int_I F(x,y)\,dy-1,\qquad
d(t)=B(t)+P_+ F(t)-1,\qquad
R_2=\int_I r^2,\qquad D_2=\tfrac12\int_J d^2.
$$

The same $r$ works for columns and the same $d$ for the other diagonal,
by symmetry. The checker verifies $A>1$, $B>1/10$ and
$\|r\|_\infty,\|d\|_\infty<1/1000$ in essential supremum.
Take

$$
e(x,y)=-r(x)-r(y)+\int_I r,\qquad g=F+e.
$$

Both coordinate marginals of $g$ are identically one almost everywhere.
We have $F>1/100$ and $|e|<3/1000$, so $g$ is positive.
Each diagonal has $x$-length at most one, so
$|s_\pm-B|=|d+P_\pm e|<4/1000$, giving the required strict slack.

Expansion gives $\int e^2=2R_2-(\int r)^2\le2R_2$.
Cauchy–Schwarz on each diagonal and integration in $t$ give
$\int_J (P_\pm e)^2\le\int e^2$. Therefore, for each sign,

$$
\int_J(s_\pm-B)^2\le 4D_2+2\int e^2.
$$

Using the upper bound on $D$ in the identity now proves

$$
\boxed{L\le\alpha\le\Phi(g)\le L+280R_2+80D_2.}
$$

## Exact computation

The rows and diagonals in `profiles.json` specify $a$ and $b$ respectively.
Each profile consists of $m=16$ panels of degree at most $31$. On panel
$i$ (zero-based), the local variable is $u=2m|z|-2i-1\in[-1,1]$.
Each array lists integer coefficients in increasing powers of $u$ with
common denominator $10^{60}$. Knot values do not affect the integrals.

For $0\le X\le1$, folding by symmetry gives

$$
\begin{aligned}
r(X/2)+1&=a(X)\int_0^1 a(Y)b((X+Y)/2)b((X-Y)/2)\,dY,\\
d(X)+1&=b(X)\left(1+\int_0^{1-X} b(Y)a(X+Y)a(X-Y)\,dY\right).
\end{aligned}
$$

In the second line $X=x+y$ and $Y=x-y$, with $dx=dY/2$ before folding.
Thus $R_2,D_2$ are the respective averages of the squared residuals in
$X$. Also $\int_{I^2} F=1+\int_I r$, checked independently against
$2\int_0^1(1+d-b)$. The code evaluates
$L=5+2\int_0^1\log a+4\int_0^1\log b-4\int_0^1 b-\int_I r$.

* **Polynomial integration.** In units $x=mX,y=mY$ every inner breakpoint
  or endpoint lies on $y=k,k+x$ or $k-x$ for an integer $-m\le k\le 2m$.
  This includes changes of sign. The lines can exchange order only at
  half-integers in $x$. On each open half-panel in $x$ the integrand pieces
  are fixed polynomials with affine limits. With maximum profile degree $p$, the
  product of four factors has total degree at most $4p$, so either residual
  has degree at most $4p+1$ after integration. The checker reconstructs it
  exactly by interpolation at $4p+2$ distinct interior rationals. At each
  node it splits the slice at all the indicated lines, verifies containment
  in each selected panel and integrates by polynomial antiderivatives.
  The sum of absolute coefficients in the local variable bounds the residual
  on the entire half-panel. Integrating its square gives the exact second
  moment.
* **Logarithms.** For a local profile $p(u)$ the constant term minus the
  sum of the absolute values of the other coefficients proves a lower bound $c>0$. At zero use
  $\log p(0)=2\operatorname{atanh} t$ with $t=(p(0)-1)/(p(0)+1)$.
  The first $N=360$ terms incur at most $N10^{-110}$ rounding error
  and the omitted tail is bounded by $2|t|^{2N+1}/(1-t^2)$.
  To integrate away from zero, the verifier generates a rational polynomial
  $h$ approximating $p'/p$. The sum of absolute coefficients of $p'-ph$,
  divided by $c$, bounds the derivative error uniformly. Since $|u|\le1$,
  this also bounds the error in using the primitive of $h$ from zero,
  and in its mean. All calculations, including the final endpoint comparisons,
  use integers and rationals.

## Reproduction

To find the profiles, start with $a(X)=3$ and $b(X)=(1+3X)/4$.
On each panel interpolate the **values** of the profiles at the roots of
the Chebyshev polynomial of degree $k$. At these nodes form the vector
$w=(\log(1+r(X/2)),\log(1+d(X)))$. From the current log values $v$ propose
$v-w/2$. Apply Anderson acceleration by taking the affine combination of
the last 14 proposals (or all available proposals) that minimizes the
Euclidean norm of the corresponding combination of $w$ vectors. Exponentiate
to obtain new node values. Transfer the polynomials to the next grid by
evaluation, resetting the history. The sequence of $(m,k)$ used here was
$(2,14),(4,18),(8,22),(8,36),(16,32)$.

Only the rounded integer data enter the proof. The verifier uses the pinned
Python FLINT package and can be run from the project root with

```
python3 -E -B -O tools/verify_certificates.py certificates/n-queens-constant --tier standard
```

The negative control raises the first diagonal panel by $1/100$.
The same verifier then rejects the residual bound.
