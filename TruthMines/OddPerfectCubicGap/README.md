# A stretched exponential saving for prime divisors of odd perfect numbers

Let $N$ be odd with $\sigma(N)=2N$. For **every** prime $q\mid N$ and
nonnegative integer $k$,

$$
(512k)^{31}\le \lfloor\log_2 N\rfloor
\quad\Longrightarrow\quad q^3 2^k\le 8192N.
$$

This is [`prime_divisor_cubic_gap`](Main.lean). Taking the largest admissible
$k$ gives $q^3\ll N\exp(-c(\log N)^{1/31})$ for an absolute $c>0$.
In particular, the ratio $N/q^3$ must grow faster than every fixed power of
$\log N$ along any unbounded sequence of examples. The gain is asymptotic.
Even to beat $q^3<N$ with these constants requires $k\ge14$. Existence of
odd perfect numbers remains open.

## Comparison with previous bounds

* [Acquaah and Konyagin (2012)](https://doi.org/10.1142/S1793042112500935)
  proved $P^3<3N$ for the largest prime $P$, as recorded in
  [Bibby, Vyncke and Zelinsky (2021), (1)](https://math.colgate.edu/~integers/v115/v115.pdf).
  [Brown (2016), Theorem 1](https://arxiv.org/abs/1602.01591) gives $q<t$
  for the Euler prime in $N=q^e t^2$, hence $q^3<N$ when $e=1$.
  Brown's discussion following (2.17) suggests retaining extra prime factors.
  Here the key is a quantitative lower bound on the **combined** cost of
  the cofactors, even if the remaining prime powers contribute mostly to
  one common prime.
* [Taylor (2026), Theorems 1.1–1.4](https://doi.org/10.5281/zenodo.24944828)
  improves several ranks and products. His general bound $P_j^{2j+1}<8jN$
  still gives a constant times $N$ for $P_1^3$.
  [Xin (2026)](https://doi.org/10.5281/zenodo.25191347) reports a radical
  bound and $p^5<64N$ when $p^2\parallel N$. A prime of multiplicity one
  is precisely the remaining obstruction here.
* The approach adapts the matrix comparison at prime powers in
  [OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, §1](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)
  and the idea of varying the orders of approximation in
  [*Absolute spectral height inequalities on the projective line*, §§1–2](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf).
  We prove the required finite comparisons directly. The relevant integral
  matrices are sparse recurrences. Their real kernels are controlled by a
  maximum principle, and a box argument measures their loss of rank locally.
* No external Diophantine theorem is assumed. The classification in
  [OpenAI, *Beal's conjecture and primes of order three*, Corollary 8.2](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)
  would address the pure powers below with $a\ge2$. It leaves the general
  cofactor and the case $a=1$. The effective bound in
  [OpenAI, *The abc conjecture*, Theorem A](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
  suggests applying $abc$ to $r^D+A=2(r-1)r^v U/W$ in the notation below.
  This looks useful for large $D$. But for $D=3$ even with bounded $S,W$
  and $v=0$, the direct radical estimate $2rA(r-1)\sqrt U$ costs up to
  four powers of $r$, against three on the left. The two local precisions
  below also handle short lengths.

## How the proof works

### Accounting

Write $L(x,d)=1+x+\cdots+x^{d-1}$. If the exponent of $q$ is at least two,
the exact prime power and its coprime divisor sum both divide $2N$, so
$q^4\le 2N$. Otherwise invoke Euler's theorem, choose $r$ with
$L(r,D)=Sq$, and write

$$
N=q r^m U,\qquad D=m+1,\qquad v=\operatorname{ord}_r(q+1).
$$

For each $p^n\parallel U$ write $L(p,n+1)=k_p r^{a_p}$ with $r\nmid k_p$,
and put $W=\prod k_p$. Accounting for the entire product gives

$$
m=v+\sum a_p,\qquad 2r^v U=(q+1)SW.
$$

Here $m,n$ are even. Also $(r-1)S-1=j r^v$ for a positive integer $j$,
and $r-1\mid j+1$. Thus $2S\ge r^v$. Combining this with $Sq<2r^m$
gives $SWq^3\le8N$. Take $b=10+\lfloor\log_2\lfloor8N/q^3\rfloor\rfloor$.
Both $SW$ and $r^v$ fit under $2^b$.

[Accounting](Accounting.lean), [Budget](Budget.lean) and
[Reduction](Reduction.lean) implement this passage using the repository's
[definition and Euler theorem](../OddPerfectPrimeMultiplicity/LinkingAndCollisions.lean).
A row in [Basic](Basic.lean) records a prime with $a=a_p>0$, together
with $n$ and $k=k_p$. Put $R=\lfloor\log_2 r\rfloor$ and $A=(r-1)S-1$.

### Two orders of approximation

Every such row satisfies

$$
p^n\mid W(r^D+A),\qquad k(1-p)r^a\equiv1\pmod{p^n},
\qquad kr^a\equiv1\pmod p.
$$

At precision $\mu=p^n$ take $C=k(1-p)$, and at $\mu=p$ take $C=k$.
The vector of the first $D+a$ powers of $r$ is a local kernel vector
with first entry one. Partition each coordinate modulo $\mu$ into $M$
equal intervals, with $M$ at least $2W(S+1)$ and $|C|+1$. If
$\mu>M^{D+a}$, two distinct multiples of this vector lie in one box.
The coordinate differences $z_i$ then satisfy $z_0\ne0$, $|z_i|<\mu/M$.
The congruences lift to exact integer relations

$$
(S+1)z_i=S z_{i+1}+z_{i+D}\quad(i<a),\qquad
Cz_{i+a}=z_i\quad(i<D).
$$

If $|C|>1$, an entry of greatest absolute value has index below $a$.
The first equation propagates that value to the next coordinate, a
contradiction. For $C=1$ use only $a$ coordinates cyclically. The same
propagation forces a constant vector, hence $r\equiv1\bmod p$ and
$p\mid W(D+S)$. This proves $R\le32bD^2$ from any row. If $k=1$ and
$p\nmid W(D+S)$, the shorter comparison gives $R\le5bn$.
See [Simultaneous](Simultaneous.lean) and [Heights](Heights.lean).

### Concentration

Suppose $D\le Ha$. For $T\ge1$ choose $1\le u\le T$ and $1\le j\le TH$
with $uD+y=ja+x$ and $0\le x,y\le a/T$ by pigeonholing residues.
At either precision,

$$
\mu\mid W\left(r^x-(-A)^u C^j r^y\right).
$$

At full precision parity prevents cancellation. At the prime, exact
cancellation would force $A$ to be an $r$-power. Since $A\equiv-1\bmod S$,
$r^D\equiv1\bmod S$ and $D$ is odd, $S\mid2$. Parity forces $S=1$, so
$L(r,D)$ is prime and $D$ is prime. Now $A=r-2$ forces $A=1$ and
$r\nmid k$ forces $uD=ja$. This is impossible for $u<a<D$.

Use $T=4$ at full precision. Unless $a\le128bH$ we get $n<16H$.
Then take $T=32H$ at the prime to get $a\le8192bH^3$. Thus

$$
D\le8192bH^4.
$$

For $k=1$, $p\nmid W(D+S)$, and $r\ge(4WS)^9$, we have $a\ge2$.
Writing $D=ja+x$ with $x<a$, full precision with $u=1$ gives
$r^a\le4WSr p^j$. Raising to the power $9n$ gives
$(9a-10)n\le9D$, hence $4an\le9D$.
See [Elimination](Elimination.lean) and [Concentration](Concentration.lean).

### Many small contributions

When $k=1$, lifting the exponent shows that $n+1$ is a prime dividing
$r-1$. At fixed $n$, if $h\le a\le Kh$, each $p$ is an $(n+1)$st root
of unity modulo $r^h$ and $p^n<r^{Kh}$. Distinct roots represented below
$r^h$ remain distinct modulo $r$. For $K=2$ this gives at most $n+1$
choices. For $n\ge(2K+1)^2$ even two distinct primes would yield more
than $n+1$ different small roots by taking all products with exponents
at most $\lfloor n/(2K+1)\rfloor$. Summing over geometric scales gives
$\sum a\le64\max a$ for any one length and $15\sum a\le16\max a$ for
$n\ge33^2$. See [Roots](Roots.lean) and [Groups](Groups.lean).

If $R\le(40b)^6$, at most $R$ different prime lengths divide $r-1$.
At most $b$ rows have $k>1$. Concentration now gives $D\ll b^{25}$.
Otherwise put $i=\lfloor\log_2(10b)\rfloor+1$, $w=5(i+1)$ and
$X=\lfloor R/(5b)\rfloor\ge2^w$. For $k=1$ and $p\nmid W(D+S)$,
the rows have $n\ge X$ and $4an\le9D$. For $Y\le n<2Y$ the distinct
prime lengths divide $\binom{2Y}{Y}\le2^{2Y}$. Thus there are at most
$2Y/w$ groups, giving $5w\sum a\le24D$ on that interval. Take $i$ such
intervals starting at $X$, doubling each time, and use $r-1$ for the one
remaining range $n\ge2^i X\ge R$. Together they give $25\sum a\le24D$.

The exceptions have $k>1$ or $p\mid W(D+S)$ and number $O(b+\log D)$.
Thus $D\ll b(b+\log D)^4$. This leaves a polynomial bound for $R$ as
well. When there are no rows, $v=m$ pays for $r^m$ directly.
[Density](Density.lean), [Counting](Counting.lean) and
[Polynomial](Polynomial.lean) give $q\le2^{(256b)^{31}}$. Finally
$\lfloor\log_2 N\rfloor\le(512b)^{31}$ forces $k\le b$ in the headline
theorem, so $q^3 2^k\le q^3 2^b\le8192N$.
