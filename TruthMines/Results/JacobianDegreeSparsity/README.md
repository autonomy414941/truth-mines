# How sparse are the total degrees of plane Keller pairs?

Let $P,Q$ be polynomials in two variables over a field of characteristic
zero, with nonzero constant Jacobian. Write $a=\deg P\le N=\deg Q$.
We study which pairs of **ordinary total degrees** can occur.

## Two counts from the same restriction

* **At every maximum degree.** For each $\varepsilon>0$ there is a
  constant $C_\varepsilon$ such that, for every $N\ge1$, at most
  $C_\varepsilon N^{1/2+\varepsilon}$ choices of $a$ are possible.
  A single explicit finite set covers them over every such field.
* **Close to the diagonal.** Write $t=N-a>0$. If $t^2<a+N$ and $a>0$,
  then $t$ divides $a$, hence $N$. In this interval there are at most
  $\tau(N)$ choices, where $\tau$ counts positive divisors. In particular,
  the two degrees after division by their gcd must be consecutive.

Both statements appear in [Main.lean](Main.lean) (canonical claims in [Statement.lean](Statement.lean), proofs in [Solution.lean](Solution.lean)) as
`keller_degree_count` and `small_gap_dvd`. For example, the second excludes
$(g(2g+1),g(2g+3))$ for **every** $g\ge1$. The gap is $2g$ and
its square is smaller than the degree sum $4g^2+4g$, yet $2g$ does
not divide the first degree. This exclusion lets the gcd, both reduced
degrees and the gap all tend to infinity.

The two counts restrict actual Keller pairs, including automorphisms.
For example, $(x+y^a,y+(x+y^a)^d)$ has Jacobian one and degrees
$(a,ad)$ for positive $a,d$. Thus the positive divisors of $N$ really
do occur. We give necessary conditions. We do not decide whether there
is a Keller pair with neither degree dividing the other, or settle the
plane Jacobian conjecture.

## Relation to previous work

[Guccione, Guccione and Valqui, Corollary 5.21](https://arxiv.org/pdf/1401.1784#page=29)
obtain a minimal pair. [Guccione, Guccione, Horruitiner and Valqui,
Theorem 2.20](https://arxiv.org/pdf/1708.07936#page=12) start with a standard
pair. Their [§2.4](https://arxiv.org/pdf/1708.07936#page=16) constrains
the denominators of ratios of weights along the chain by gcds computed
from successive corners. Their algorithm enumerates admissible chains
under a bound on the starting corner. These tools motivate looking at
the arithmetic of the last face. Existence of a normalized minimal pair
alone would not preserve the degrees of a given input.

The [even-column proof](../JacobianDegreeColumn/README.md) used a
finite set of vertices for a specified family of degree ratios and
a bound on the original gcd. Here the input gcd is arbitrary. We retain
one inequality through the entire descent and count the resulting
possibilities at each $N$. The formal argument does not assume the
completeness of a classification or the validity of any published reduction.

## The terminal divisor

Assume $a=gm$, $N=gn$, $g>0$, $\gcd(m,n)=1$ and $m,n\ge2$.
`terminal_divisor` in [Main.lean](Main.lean) gives integers $b,j$ such that

$$
0<b<j,\qquad j+2\le g,\qquad
D=(m+n)b-1,\qquad D\mid mj\quad\text{or}\quad D\mid nj.
$$

Here is how we get this directly from the two input polynomials.

1. Extension to an algebraic closure preserves both degrees and the
   bracket. For commuting faces the dehomogenized polynomials satisfy
   $G^m=cF^n$. Choose $u,v$ with $um=vn+1$. Then $F^u/G^v$
   is a polynomial, by taking the $m$th powers in the divisibility.
   This extracts the common basic face for arbitrary coprime multiplicities.
   See [Reduced.lean](../JacobianDegreeColumn/Reduced.lean).
2. Begin with the top homogeneous forms. Positive shears and variable
   exchanges lead to a common basic vertex $(b-j,b)$ with $0<j<b$
   and $2b-j\le g$. In particular $j+2\le g$. While the tip is on an
   axis, its height is at most the current basic degree and thus at most
   $g$. The proof with the original bound $g$ passes through
   [Positive.lean](../JacobianDegreeColumn/Positive.lean),
   [Axis.lean](../JacobianDegreeColumn/Axis.lean) and
   [Total.lean](../JacobianDegreeColumn/Total.lean).
3. In a primitive outgoing direction $(r,s)$ put $e=r+s$ and
   $d=eb-rj$. Positivity and the bracket give $0<e\le(m+n)d$.
   In the strict case the central equation and the lattice spacing
   give a root of multiplicity $k$ with $ek>d$.
   A full translation keeps the tip and decreases an integral bound
   on the slope. Otherwise $k<b$. At zero, the difference of coordinates
   becomes $(ek-d)/r\le j$. At a nonzero root, ramification changes it
   to $ek-d$. The orbit of the root costs $rk$ degrees, so
   $r(ek-d)\le eb-rd\le rj$. The new difference remains positive.
   See [Terminal.lean](Terminal.lean).
4. Lexicographic descent on the height and the slope bound forces
   $e=(m+n)d$. Then $Dd=rj$. The constant bracket requires a term
   of second exponent zero on at least one face, so $r\mid md$ or
   $r\mid nd$. Multiplying by $j$ gives the asserted divisibility.
   As $D$ exceeds both $mb$ and $nb$, we have $b<j$.
   See [Descent.lean](../JacobianDegreeColumn/Descent.lean)
   and [End.lean](../JacobianDegreeColumn/End.lean).

The shared descent takes a predicate on the current vertex with proofs
of preservation and exclusion of a terminal vertex. The predicate for
the counting argument just keeps $j,b>0$ and $j+2\le g$ under a
contradiction hypothesis. The finite table and special F11 case are used
only in the earlier even-column application.

## Counting

For the short interval, suppose $n=m+k$ with $k\ge2$. Subtracting
$2mb$ or $2nb$ from $D$ shows $D$ divides $(kb-1)j$ or $(kb+1)j$.
Both multiples are positive, hence $m+n<g(k+1)$. It follows that
$a+N\le(gk)^2$. If $m=1$, this last inequality follows directly from
$2+k\le k^2$. Thus a smaller gap forces $k=1$.
[Gap.lean](Gap.lean) implements the subtraction more generally for
$q n=p m+k$, with the possible cancellation $k\mid q$ kept explicit.

For the full range, fix $g\mid N$ and put $n=N/g$. When $g>\sqrt N$
there are at most $\lfloor\sqrt N\rfloor$ positive possibilities for $m$.
Otherwise, set aside $m=1$ and use the terminal divisor.

* If $D\mid nj$, choose $j<g$, then $D\mid nj$ and $b\mid D+1$.
  These determine $m=(D+1)/b-n$. We have $nj<N$ and $D+1\le N$.
* If $mj=\ell D$, put $v=\ell b$. Then
  $m(j-v)=vn-\ell>0$. Choose $0<v<j<g$, then $\ell\mid v$ and
  $m\mid vn-\ell$. All arguments of the divisor counts are at most $N$.

Writing $M(N)=\max_{1\le d\le N}\tau(d)$,
[Cover.lean](Cover.lean) and [Size.lean](Size.lean) give an explicit
cover of size at most $4\lfloor\sqrt N\rfloor M(N)^3$. The third divisor
count comes from $g\mid N$. [Count.lean](Count.lean) applies the existing
[divisor estimate](../../Core/NumberTheory/Sieve/DivisorSubpower.lean)
with exponent $\varepsilon/3$.

The square-root exponent is intrinsic to **this arithmetic test alone**.
Take $N=s^2$ with $s$ a power of two at least eight and put $g=n=s$.
For each odd $m$ from $3$ to $s-3$, the choices $b=1$ and
$j=(m+s-1)/2$ satisfy all the terminal conditions, since $D=2j$
divides $nj$. These are integer witnesses to the test, with no claim
that a polynomial pair realizes any of them.
