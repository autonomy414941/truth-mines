# Three rational orbits on quadratic twists in every genus

[Granville's Conjecture 2(ii)](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=3)
predicts that in sufficiently high genus only finitely many squarefree twists
of each fixed hyperelliptic curve have more than two automorphism classes of
nontrivial rational points. [`three_orbits`](Results.lean) gives counterexamples
in **every genus $g\ge2$**.

Put $k=\lfloor(2g+1)/3\rfloor$, $P(X)=X^3-3X+2$, and

$$
F_g(X) =
\begin{cases}
 (2-X)(P(X)^k+1), & g\equiv 1 \pmod 3,\\
 (4-X^2)(P(X)^k+1), & \text{otherwise}.
\end{cases}
$$

The polynomial is separable of degree $2g+1$ or $2g+2$.
For all sufficiently large $D$, the number of positive squarefree $d\le D$
for which $dy^2=F_g(x)$ has at least three such classes is

$$
\gg_g
\begin{cases}
D^{1/(2g+1)}, & g\equiv1\pmod3,\\
D^{1/(2g)}, & g\equiv0,2\pmod3.
\end{cases}
$$

For comparison, [Theorem 4(ii) in the same preprint](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=4)
gives a conditional upper bound with exponent $1/(2g)$ even for two classes.
[Granville's corrigendum](https://dms.umontreal.ca/~andrew/PDF/hyperellCorr.pdf)
discusses Ulas's construction of two points and corrects two conditional results.
A [MathOverflow proposal](https://mathoverflow.net/questions/213005/) considers
another construction. The issue here is to separate three entire orbits.

## The splitting cubic

Write $B=t^2+3$ and $S=4t^2(t^2-9)^2$.
The three fractions with denominator $B$ and numerators

$$
2(t^2-3),\quad -t^2+6t+3,\quad -t^2-6t+3
$$

all have $P(x)=S/B^3$. For them $4-x^2$ is three times a rational square
and $2-x$ is three times a rational square divided by $B$.
Define the parameter polynomial

$$
H_g(t)=3 B^{[g\equiv2\bmod3]}(S^k+B^{3k}).
$$

[Fibre.lean](Fibre.lean) proves $F_g(x_i)=H_g(t)(v_i/B^{g+1})^2$ with explicit
$v_i$. [Branch.lean](Branch.lean) and [Curve.lean](Curve.lean) prove separability
by examining the critical points. The extra $B$ occurs precisely for the
odd-degree models. In particular $H_g$ is positive on the rational line
and has degree $4g+2$ in the first case above and $4g$ in the second.

## Why the three points are inequivalent

[`substitution`](Statement.lean) permits invertible fractional linear
transformations $M(x)=(ax+b)/(cx+d)$ over $\overline{\mathbb Q}$ satisfying
$(cx+d)^n F_g(M(x))=u F_g(x)$ off the pole, for **any** natural $n$ and
scalar $u$. This includes the transformations in Granville's definition,
where $n=2g+2$ and $u$ is the square of the multiplier on the second coordinate.
The sign change of $y$ also cannot connect distinct first coordinates.

Every such transformation sends each finite root to a root or a pole.
Its action there determines the fractional linear transformation by
quadratic interpolation on at least three roots, so there are only
finitely many possibilities. Each pair of the displayed fractions lies on
$x^2+xz+z^2=3$. The graph $z=M(x)$ cannot lie on this conic, since

$$
(2(ax+b)+x(cx+d))^2 = 3(4-x^2)(cx+d)^2
$$

as a polynomial identity would force both linear forms to vanish at $2$
by evaluation and differentiation. [Conic.lean](Conic.lean) and
[Parameters.lean](Parameters.lean) remove the resulting finite exceptional
set, including collisions, poles and zero second coordinates.

Finally [Counting.lean](Counting.lean) shows each discarded parameter costs
at most one squarefree integer. Apply the [rational twist asymptotic](../RationalTwists/Results.lean)
to $H_g$ to count distinct twists. This does not address the separate
prediction for integral points in Conjecture 2(i).
