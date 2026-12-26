# The asymmetric derivatives of circular theta

For a reduced rational $r=q/p>2$, give $\mathbb Z/q$ the graph in
which distinct points at cyclic distance less than $p$ are adjacent.
Let $T(r)$ be its Lovász theta number.

[Polak, thesis, Chapter 9, p. 120](https://ir.cwi.nl/pub/30367/30367.pdf)
conjectured on numerical evidence that at **every rational** $r>2$

$$
\lim_{s\uparrow r}\frac{T(r)-T(s)}{r-s}=+\infty,
\qquad
\lim_{s\downarrow r}\frac{T(s)-T(r)}{s-r}=0.
$$

[Theorem `polak_derivatives`](Solution.lean) (stated in [Statement.lean](Statement.lean)) proves both limits on
the rational domain, with independent quantification over all reduced
arguments on each side. The same inequalities pass by density to the
continuous extension. This concerns the theta number. The corresponding
question of left continuity of Shannon capacity remains separate.

## The model and previous results

[Statement.lean](Statement.lean) and [Program.lean](Program.lean) use the linear program of
[Bachoc, Pêcher and Thiéry, Proposition 3.1, equation (7)](https://arxiv.org/abs/1103.0444).
It maximizes $qf_0$ over probabilities on the residues with zero cosine
moments at distances $1,\ldots,p-1$. The paper groups opposite
frequencies. Their two weights enter every constraint through their
sum, and any grouped weight can be put on a single representative.
Only values on the finite range $0,\ldots,q-1$ enter the program.

There is also a connection with the integral Turán problem on the circle.
The extremal constant at support radius $p/q$ is $1/T(q/p)$.
[Ivanov and Ivanov, Sections 8–9](https://ac.inf.elte.hu/Vol_033_2010/doi/219_33.pdf)
give explicit extremizers and prove continuity. The derivative estimates
here require comparing the extremizers on different grids at the scale
of their parameter separation.

## Proof

Write $M(j)$ for the cosine moments of an auxiliary probability $\mu$.
They vanish for $p\le j\le q-p$. The support of $\mu$ is contained in
zero and the frequencies $k$ with $p\le pk\bmod q\le q-p$.

To construct this pair, take a signed inverse $u$ of $p$ modulo $q$ and
write $S(a)=\sin(\pi a/q)$. The consecutive differences
$M(j)-M(j+1)$ for $0\le j<p$ are proportional to positive numbers
$d_j$ given by

$$
d_0=1,\qquad
d_j=d_{j-1}\frac{S(uj-1)}{S(uj+1)}\quad(1\le j<p).
$$

[Weights](Weights.lean), [Shift](Shift.lean) and [Moments](Moments.lean)
construct the transform from Dirichlet kernels. The recursion telescopes
to a shift identity for $\mu(k)$ and $\mu(k+u)$, giving its sign and
support. Orthogonality then proves $T(q/p)=1/\mu(0)$ by matching an
upper bound with a feasible vector in the original program.

For $p/q\le P/Q$ use subscripts $g,G$ for the two grids. Set
$U(n)=|Q^{-1}\sum_{l=0}^{Q-1}\exp(2\pi\mathrm{i} l n/(qQ))|^2$,
where $\mathrm{i}^2=-1$.
[Interpolate.lean](Interpolate.lean) proves

$$
\mu_G(0)=\sum_{k=0}^{q-1}\mu_g(k)
  \sum_{b=0}^{Q-1} U(k+bq)M_G(P(k+bq)).
$$

The weights in each inner sum add to one. Expanding the square shows
that on the support of $\mu_G$ every nonconstant term samples only
vanishing moments of $\mu_g$. This identity implies monotonicity and
gives the following two estimates for Farey neighbors.

* On the left of $r$, where $qP=pQ+1$, the term $k=q-1,b=0$
  samples $M_G(P-1)$. Its weight is bounded below independently of
  $Q$. Thus $T(r)-T(Q/P)$ is at least a positive constant times
  $d_{P-1}/\sum d_j$ on the new grid.
* On the right, where $qP=pQ-1$, reverse the roles of the grids.
  For each nonzero frequency on the new support, the representative
  nearest zero samples a vanishing moment. The weight on the others
  is at most $\pi^2(1-\cos(2\pi k/Q))$. Thus $T(Q/P)-T(r)$ is at most
  a constant times $1-M_G(1)=1/\sum d_j$.

Here the new signed inverses are $q$ and $-q$. In the first case set
$x_j=d_j$ and in the second set $x_j=1/d_j$. Both products have the
same recursion. Discrete log-concavity of sine compares a two-step
ratio with a full step of length $q$. Raising to the power $q$ makes
the estimates telescope. [ProductBounds.lean](ProductBounds.lean)
obtains, with constants depending only on the fixed rational,

$$
 x_j^q (Q\sin(\pi q(j+1)/Q))^2\le C,\qquad x_{P-1}\ge 1/C.
$$

Each passage across a multiple of $Q$ costs a bounded factor. There
are at most $p$ such passages. The residues $q(j+1)\bmod Q$ are
distinct and nonzero. All but at most $2L$ are at least $L$ from both
endpoints, giving $\sum x_j=o(Q)$ by taking $L$ large and then $Q$
large. On the right the sum of the reciprocals consequently grows
faster than $Q$. This proves the two one-sided rates along neighbors.
[Scale.lean](Scale.lean) chooses neighbors at a prescribed scale, and
monotonicity transfers the bounds to arbitrary nearby rationals.
