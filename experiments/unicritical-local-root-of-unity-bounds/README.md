# A local criterion for uniform boundedness in the unicritical family

Let $F/\mathbb Q_p$ be a finite extension with normalized valuation $v$,
ramification index $e=v(p)$, and residue field of size $q$. Fix $d\ge2$.
The number of $F$-rational preperiodic points on $\mathbb P^1$ is bounded
uniformly over degree-$d$ unicritical polynomials over $F$ **if and only
if** $F$ contains no nontrivial $d$-th root of unity. Here unicritical
means that the polynomial has one distinct finite critical point over an
algebraic closure. In the bounded case an explicit upper bound is
$1+\sum_{n=1}^{N}d^n$, where $N=q^{2e+1}(q-1)$. If a nontrivial root is
present, even a single polynomial $x^d+c$ with $c\in\mathbb Q$ has
infinitely many $F$-rational periodic points.

In particular, for an odd prime $p$ and $a\ge1$, the degree-$p^a$
unicritical polynomials have an effective preperiodic-point bound
depending only on $p$, $a$ and $D$ over all number fields $K$ with
$[K:\mathbb Q]\le D$ and $p-1\nmid[K:\mathbb Q]$. This includes all
quadratic fields for $p\ge5$ and all quartic fields for $p\ge7$. More
generally, for fixed $p,d,D$ the bound applies to every field of degree
at most $D$ with at least one completion at $p$ lacking nontrivial
$d$-th roots of unity.

For an odd prime $p$, the monic family $x^p+c$ has at most $p^D+1$
preperiodic points if some place at $p$ has ramification index not
divisible by $p-1$. In particular, this covers $p-1\nmid[K:\mathbb Q]$.
For $x^{p^a}+c$ the
same bound holds if some place at $p$ has ramification index less than
$p-1$. This includes every field unramified at $p$ and every field
with $D<p-1$. For example, $x^5+c$ has at most $26$ preperiodic points
over any quadratic number field, including infinity.

In characteristic zero the unique finite critical point belongs to the
coefficient field because it is the root of multiplicity $d-1$ of the
derivative. Translating it to zero puts the polynomial in the form
$f(x)=A x^d+c$ with $A\ne0$.

## Valuations without roots of unity

Write $d=p^a m$ with $p\nmid m$. The hypothesis gives $\gcd(m,q-1)=1$
by the Teichmüller lift and, if $a>0$, excludes primitive $p$-th roots of
unity. For a unit $t\ne1$ and $u=v(t-1)\ge0$, we have $v(t^m-1)=u$.
For $u=0$ this uses the permutation of the residue-field units. For $u>0$
the linear term of the binomial expansion uniquely attains the minimum.

When $a>0$, we also have $v(t^p-1)=\min(pu,u+e)$. For $u=0$ this follows
from Frobenius. For $u>0$, put $h=t-1$. In $((1+h)^p-1)/h$ only the
constant $p$ and the last term $h^{p-1}$ can minimize the valuation. If
they tie, write $h=\pi^u z$, where $\pi$ is a uniformizer. Dividing that
quotient by $\pi^e$ gives an integral polynomial in $z$ whose reduction
is $\overline{p/\pi^e}+z^{p-1}$. Cancellation would give a nonzero simple
root in the residue field. Hensel lifting would produce a nontrivial
$p$-th root of unity in $F$, a contradiction.

Iterating the minimum for the $p$-th power gives
$$
v(t^d-1)=R(u),\qquad R(u)=\min_{0\le i\le a}\{p^i u+(a-i)e\}.
$$
Indeed, applying $\min(pR(u),R(u)+e)$ to the formula for $a$ yields
the formula for $a+1$: for $i+1>0$, $p(a-i)e\ge (a-i)e$, and the term
with slope $p^{a+1}$ has zero constant.

We also have the coefficient identity
$$
 R(u)=\min_{1\le j\le d}\{v(\tbinom dj)+ju\}. \tag{1}
$$
For $1\le j\le p^a$, the identity $j\binom dj=d\binom{d-1}{j-1}$ gives
$v(\binom dj)=(a-v_p(j))e$. The binomial on the right is a $p$-adic unit
because $(1+X)^{d-1}=(1+X^{p^a})^m/(1+X)$ in characteristic $p$ as a
formal power series. Its coefficients below degree $p^a$ are $(-1)^k$.
For each index valuation $i=v_p(j)$, the least $j$ is $p^i$.
Indices $j>p^a$ cannot improve on $p^a u$.

## Escape and invariant discs

Put $\rho=-v(A)/(d-1)$. If $v(c)\ge\rho$, every point with valuation
$w<\rho$ escapes, since its image has valuation
$v(A)+dw=\rho+d(w-\rho)$. All affine periodic points therefore lie in
$\pi^b\mathcal O_F$ for $b=\lceil\rho\rceil$. In the coordinate
$x=\pi^b X$, the polynomial has integral coefficients because
$v(A)+(d-1)b\ge0$ and $v(c)\ge b$. If $p\mid d$, two points in one
residue class in this coordinate have difference quotient divisible by
$\pi$. Their separation valuation strictly increases at every step, so
there are at most $q$ affine periodic points in this case.

Now suppose $v(c)<\rho$ and put $\lambda=(v(c)-v(A))/d<\rho$. Every point
with valuation below $\lambda$ escapes by the same valuation update.
Every point with valuation above $\lambda$ maps to a point of valuation
$v(c)<\lambda$ and then escapes. If there is an affine periodic point,
its valuation is $\lambda\in\mathbb Z$.

For distinct periodic points $x,y$ of valuation $\lambda$, put
$u=v(x-y)-\lambda$ and $M=-v(A)-(d-1)\lambda>0$. By the unit formula
applied to $x/y$, $u$ evolves by the increasing map $u\mapsto R(u)-M$.
The separation is periodic since the points are periodic, and
distinctness is preserved by injectivity. Its normalized valuation is
therefore fixed, giving
$$
R(u)-u=M. \tag{2}
$$
If $a=0$, the left side is zero. For $a>0$, the function $R(u)-u$ is
strictly increasing for $0\le u<e/(p-1)$ and equals $ae$ thereafter.
Before the cutoff the $i=1$ term is below $ae$, and all terms except
$i=0$ are strictly increasing. At the cutoff all terms are at least
$ae$, since $p^i-1\ge i(p-1)$.

If $M>ae$, there is at most one affine periodic point. If $M<ae$,
there is at most one possible value of $w=v(x-y)$. When there are at
least two points, they lie in a disc of radius $|\pi|^w$ and occupy
distinct residue classes after translating and rescaling it. There
are at most $q$ of them.

In the equality case $M=ae$, we have $a>0$. Put
$b=\lambda+\lceil e/(p-1)\rceil$. By (2), all affine periodic points lie in
$z+\pi^b\mathcal O_F$ for any periodic point $z$. In that coordinate,
$$
g(X)=\frac{f(z+\pi^b X)-z}{\pi^b}
 =\frac{f(z)-z}{\pi^b}
  +\sum_{j=1}^d A\binom dj z^{d-j}\pi^{(j-1)b}X^j.
$$
The constant is integral since $f(z)$ is periodic. By (1) the minimum
valuation of the nonconstant coefficients is
$R(b-\lambda)-(b-\lambda)-M=0$. Hence $g$ is integral and preserves the
unit disc in the new coordinate. Its leading coefficient can be a
nonunit.

## A period bound for integral polynomials

Let $g\in\mathcal O_F[X]$ and let $z$ be a periodic integral point. Put
$k=e+1$. Modulo $\pi^k$, its period $m_0$ is at most $q^k$. The polynomial
$h=g^{m_0}$ preserves the ball $z+\pi^k\mathcal O_F$. If $h'(z)$ is a
nonunit, $h$ is strictly contracting there, so $z$ is fixed by $h$.
Otherwise let $r=|(\mathcal O_F/\pi^k)^\times|=q^{k-1}(q-1)$. The
derivative of $h^r$ at $z$ is $1$ modulo $\pi^k$ because all points of
the $h$-orbit are congruent to $z$ there. In the scaled coordinates of
that ball, $H=h^r$ takes the form $H(X)=X+E(X)$, with all nonconstant
coefficients of $E$ divisible by $\pi^k$. This follows by expanding the
integral polynomial $h^r(z+\pi^k X)$.

For any such $H$, if $E(x)\ne0$ has valuation $\ell$, all its iterates
stay congruent to $x$ modulo $\pi^\ell$. Indeed, $H$ is $1$-Lipschitz and
the first displacement is in $\pi^\ell\mathcal O_F$. Thus
$$
 H^j(x)-x\equiv j E(x)\pmod{\pi^{\ell+k}}.
$$
This gives valuation $\ell$ for $p\nmid j$ and $\ell+e$ for $j=p$, since
$k>e$. The property of the nonconstant coefficients is preserved under
iteration, by reduction modulo $\pi^k$, where $H$ is a translation.
Applying the displacement argument successively to $H^{p^i}$ and then
to the prime-to-$p$ part of any exponent shows that $x$ cannot be
periodic unless $E(x)=0$. Therefore $z$ is fixed by $h^r$ and has
$g$-period at most $q^kr=q^{2e+1}(q-1)$.

The affine periodic points in the integral cases number at most
$\sum_{n=1}^N d^n$ by counting roots of $f^n(x)-x$. This also exceeds
the bounds $1$ and $q$ in the other cases. The root-of-unity hypothesis
makes $f$ injective, so every preperiodic point is periodic. Infinity
adds one fixed point.

For the number-field bound, at the chosen place write $q=p^f$. Then
$ef\le D$ and $N<p^{(2e+2)f}\le p^{4D}$. If $d=p^a$, any completion
with a nontrivial $d$-th root contains $\mathbb Q_p(\mu_p)$, of degree
$p-1$ by Eisenstein applied to $\Phi_p(1+X)$. If every local degree
were divisible by $p-1$, so would their sum $[K:\mathbb Q]$.
Thus $1+\sum_{n=1}^{p^{4D}}d^n$ suffices uniformly over the stated
degree-bounded collections of fields.

For the sharper monic bounds, a place with $p-1\nmid e$ cannot contain
$\mathbb Q_p(\mu_p)$ since that extension is totally ramified of
degree $p-1$. For $d=p$ the bad-reduction boundary
$M=(p-1)(-\lambda)=e$ is then impossible. If $e<p-1$ and $d=p^a$,
the bad-reduction case has $-\lambda\ge1$ and
$M\ge p^a-1\ge a(p-1)>ae$. In both settings there are at most $q$
affine periodic points in the bad-reduction cases and also in the
integral case since $p\mid d$. Now $q+1\le p^D+1$.

## Inverse branches when roots are present

Take $s>0$ with $M=(d-1)s>2E_0$, where $E_0=v(d)$. Choose a rational
$b_0=p^{-j}$ with $v(b_0)=-s$ by taking $j$ large and $s=ej$.
Set $c=b_0-b_0^d$. In the complete disc $B=\{y:v(y)\ge-s\}$, Hensel's
lemma gives a unique root $t_y$ with $v(t_y-1)>E_0$ of
$$
t_y^d=1+\frac{y-b_0}{b_0^d}.
$$
In fact the right side differs from $1$ by valuation at least $M$,
so $v(t_y-1)\ge M-E_0$. Uniqueness follows because for a unit $t$
with $v(t-1)>E_0$ the linear term in $t^d-1$ dominates strictly.
In particular every nontrivial $d$-th root $\zeta$ in $F$ has
$v(\zeta-1)\le E_0$. The functions $I_\zeta(y)=b_0\zeta t_y$ are inverse
branches $B\to B$ whose images lie in disjoint discs given by
$v(x/b_0-\zeta)>E_0$. For $y\ne y'$ the same linear term argument
applied to $t_y/t_{y'}$ gives
$$
v(I_\zeta(y)-I_\zeta(y'))=v(y-y')+M-E_0.
$$
A length-$n$ composition of branches therefore has a unique fixed point.
Different words give different points by applying $f_c$ until the first
differing branch symbol. All are fixed by $f_c^n$. This proves
infinitude over $F$. A rational parameter does not imply that these
periodic points are rational over a number field.

## Relation to prior work

- Zhang proves fixed-field bounds in Theorem A and Corollary 1, and
  treats a fixed nonzero leading coefficient by a field extension in §3.5.
  His Proposition 2.5 gives the tame bad-reduction separation identity, and
  Proposition 3.8 combines its root-free case with Pezda's period bound
  to handle cubics over fields lacking a cube
  root of unity. The local criterion above also handles residue
  characteristic dividing $d$, including the boundary with $\mathcal O_F$
  replaced by a smaller disc. Its field-degree bound needs no
  field-dependent choice of prime. [Zhang, arXiv:2609.13431v2](https://arxiv.org/html/2609.13431v2)
- Narkiewicz's 2010 theorem gives period bounds for monic prime-power
  degrees $p^a$ over totally complex number fields without a primitive
  $p$-th root of unity. If $p>2^{[K:\mathbb Q]}$, the period bound already
  depends only on the field degree. His later Theorem 2 and Corollary 4
  apply the good-place method to other odd degrees. The argument here
  uses a place above $p$ itself, allows arbitrary nonzero leading
  coefficient, and covers primes $p\le 2^{[K:\mathbb Q]}$ under the stated
  degree condition.
  [Narkiewicz, 2010, pp. 164 and 167](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-42/issue-2/Cycle-lengths-of-a-class-of-monic-binomials/10.7169/facm/1277811639.pdf#page=2),
  [Narkiewicz, On a class of monic binomials](https://www.mathnet.ru/eng/spm36)
- Doyle and Hindes obtain bounds controlled by the field degree and the
  primes allowed in the denominator of $c$ for $S$-integral parameters.
  The bounds here allow arbitrary denominators under the local
  root-of-unity hypothesis.
  [Doyle and Hindes, arXiv:2510.14067, Theorem 1.1 and Corollary 1.2](https://arxiv.org/html/2510.14067)
- Rajagopal and Zhang's Theorem 3 bounds the number of affine periodic
  points under inseparable good reduction. When $p\mid d$ and $c$ is
  integral, it gives the same residue-class bound for $x^d+c$. The
  integral-disc period argument uses the classical method of lifting cycles.
  [Rajagopal and Zhang, arXiv:2510.26119v2](https://arxiv.org/html/2510.26119v2),
  [Pezda, Theorem 1](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/66/1/108136/polynomial-cycles-in-certain-local-domains)
- For quadratic polynomials, the local full shift is classical.
  [Benedetto, Briend and Perdry, Theorem 1.1](https://www.numdam.org/item/JTNB_2007__19_2_325_0/)
- A separate Lean project studies integral unicritical periods over
  $\mathbb Z_2$ and $\mathbb Z_3$ and derives denominator restrictions
  over $\mathbb Q$. The local criterion here allows arbitrary $c$ and
  finite extensions of $\mathbb Q_p$.
  [Unicritical p-adic cycle bounds, mathematical overview](https://mathematics.distributed.systems/problems/open-arithmetic-dynamics-preperiodic.html)
- The degree condition in the prime-power corollary includes odd-degree
  fields. At a real place an odd-degree unicritical polynomial is strictly
  monotone, so its square is strictly increasing and all preperiodic
  points are fixed by its second iterate. The theorem also applies to
  totally imaginary fields. For instance it gives a bound of $10$ for
  $x^3+c$ over $\mathbb Q(i)$ using the place at $3$. The root-free criterion
  leaves open the uniform global bounds in degree two and for cubics
  over fields containing a primitive cube root of unity.

The automated search is recorded in [prior-work.md](prior-work.md).
The comparison above comes from reading the cited results and their
hypotheses.

## Reproduction

Run `python3 -E -B -O verify.py` in this directory. It checks the
valuation identities by exact integer and ramified field arithmetic.
Its negative controls exercise cancellation in the presence of a
primitive cube root, the need for rescaling at the bad-reduction
boundary, and the strict ramification margin in the period argument.
