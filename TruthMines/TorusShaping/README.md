# Cube-root torus degree for symmetric Boolean functions

This note gives a counterexample to [Bhrushundi, Hosseini, Lovett and Rao, ITCS 2019, Conjecture 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol124-itcs2019/LIPIcs.ITCS.2019.13/LIPIcs.ITCS.2019.13.pdf#page=4) ([arXiv version, Conjecture 1.5](https://arxiv.org/abs/1804.08176)). The conjecture is a proposed route to a circuit lower bound. This result leaves the circuit lower bound open.

**Theorem.** Given $n$ bits and an arbitrary real table $f(0),\ldots,f(n)$, there is a real polynomial $P$ in the bits of degree $O(n^{1/3})$ with
$$
 \operatorname{dist}(P(x)-f(|x|),\mathbb Z)\le 1/(20n)
 \qquad\text{for every }x\in\{0,1\}^n.
$$
Here $|x|$ denotes Hamming weight. The constant is absolute. In particular take the table to be half the Boolean majority value. The bound is $o(\sqrt{n/\log n})$. The polynomial is allowed to be asymmetric and can be multilinearized on the cube.

**Idea.** For angles close to a fraction of prime denominator $p$, randomized rounding of each bit to a $p$-th root costs much less than rounding at a general angle. The useful frequencies for different primes together occupy a constant fraction of the circle. We use the freedom to change every table entry by an integer to concentrate the spectrum there. For this we choose a polynomial filter with constant coefficient one and very small gain at all other frequencies. Rounding in increasing order of weight then gives the desired table modulo one with bounded filter inputs.

Write $q$ for a sufficiently large integer, and allow any $1\le n\le q^3$. We obtain degree $O(q)$ at error $1/(20q^3)$. Take $q=\lceil n^{1/3}\rceil$ at the end. Logarithms are natural.

## 1. A positive density of useful frequencies

Let $\mathcal P$ be the primes in $(q,16q]$ and $h=|\mathcal P|$. For large $q$,
$$
 h\log q\ge q .
$$
For instance, use the Chebyshev bounds
$\vartheta(y)\le y\log 4$ and
$\vartheta(y)\ge y\log 2-O(\sqrt y\log y)$
for the sum of logarithms of primes through $y$, and $\log(16q)\le2\log q$.

Set $M=qh$. On the grid of $2M$-th roots put a mark at index
$\lfloor 2Ma/p\rfloor$ for each $p\in\mathcal P$ and $1\le a\le q$. Denote the set of marked roots by $J$. We claim $|J|\ge M/257$.

Indeed we have $M$ marks with multiplicities. At a fixed prime they are distinct since $2M\ge16q$. For distinct primes $p,r$ a collision requires
$$
 0<|ar-bp|<pr/(2M)\le128q/h.
$$
Each possible signed integer occurs for at most one pair $(a,b)$ by reduction modulo $p$ and $r$. Thus there are at most $256q/h$ collisions per ordered pair of different primes. Including identical marks we have at most $257M$ ordered collisions. Apply Cauchy–Schwarz to the occupancy numbers.

Every element of $J$ is within distance $\pi/M$ of a $p$-th root of unity for some $p\in\mathcal P$. Call a unit complex number $z$ **good** if $|z-u|\le128/M$ for some $u\in J$. In particular, both $z$ and $\bar z$ are within $132/M$ of a $p$-th root for some common $p\in\mathcal P$.

## 2. A polynomial filter

Put $D(w)=\sum_{i=0}^{M-1} w^i$. On the unit circle $|D(w)|^4$ has the expansion
$$
 C+2\Re T(w),\quad
 T(w)=\sum_{a+b>c+d} w^{a+b-c-d},
$$
where all four indices range from $0$ to $M-1$ and $C$ counts the tuples with $a+b=c+d$. By Cauchy–Schwarz on the at most $2M$ possible sums, $C\ge M^3/2$. Consider
$$
 A(z)=\frac{2}{C|J|}\sum_{u\in J} T(\bar u z).
$$
It has zero constant term and $|A(z)|\le4M$ on the unit circle by counting the terms. More importantly
$$
 1+\Re A(z)=\frac{1}{C|J|}\sum_{u\in J}|D(\bar u z)|^4.
$$
Orthogonality on the whole grid gives $\sum_{u^{2M}=1}|D(\bar u z)|^2=2M^2$. Bounding one squared factor by $M^2$ gives $1+\Re A(z)\le4M/|J|\le1028$ everywhere. If $z$ is not good, the geometric sum gives $|D(\bar u z)|\le 2M/128$ for every marked point. Thus on this part of the circle $1+\Re A(z)\le 16\cdot257/128^2<1/2$.

For $\lambda=32\log q$ and an integer $k\ge(4M\lambda)^2$ put
$$
 H(z)=(1+\lambda A(z)/k)^k .
$$
It has constant coefficient one. By $1+x\le\exp x$ applied to the squared modulus,
$$
 |H(z)|\le \exp\left(\lambda\Re A(z)+\frac{\lambda^2|A(z)|^2}{2k}\right).
$$
Consequently $|H|\le q^{33000}$ on the whole circle, and $|H|\le 2q^{-16}$ outside the good set. Only polynomial size bounds are needed. No efficiency of computing the coefficients is asserted.

## 3. Changing the lift

Let $\Gamma$ consist of all $L$-th roots of unity for some $L>n+\deg H$. For any real numbers $e_0,\ldots,e_n$ consider
$$
 y_t=\Re\frac1L\sum_{z\in\Gamma}
 H(z)\left(\sum_{j=0}^n e_j z^j\right)\bar z^{\,t},
 \qquad 0\le t\le n.
$$
This takes the real part of coefficient $t$ of the product, with no wraparound. In particular $y_t=e_t$ plus a real linear combination of $e_0,\ldots,e_{t-1}$. In increasing order pick $e_t\in[-1/2,1/2]$ so that $y_t-f(t)$ is an integer.

Remove the frequencies which are not good. This changes every entry by at most $2(n+1)q^{-16}$. We have obtained
$$
 g_t=\Re\sum_{z\in\Gamma\ {\rm good}} b_z\bar z^{\,t},
 \qquad\sum_z|b_z|\le(n+1)q^{33000}.
$$
It is essential that we approximate a chosen lift of the table. An arbitrary real lift need not admit this spectral concentration.

## 4. Rounding a nearby frequency

For a good $z$, let $u=\bar z$, and choose $q<p\le16q$ prime and $w^p=1$ with $\delta=|u-w|\le132/M$. For any complex $a,b$,
$$
 |a+bu|\le\left(1+\frac{10000}{qM}\right)
                  \max_{v^p=1}|a+bv|.                         \tag{1}
$$
Here is a proof. We can assume $a,b$ nonzero and the left side larger than the maximum $R$. Let $v_0$ be the unit complex number aligning $bv_0$ with $a$. For every unit $v$,
$$
 |a+bv|^2=(|a|+|b|)^2-|a||b|\,|v-v_0|^2 .
$$
Some $p$-th root lies within $2\pi/p$ of $v_0$. Thus $|u-v_0|\le2\pi/p$ and $R^2\ge |a||b|$ for large $q$. Comparing to $w$ gives
$$
 |a+bu|^2-R^2\le |a||b|\bigl(4\pi/p+\delta\bigr)\delta .
$$
Since $h$ tends to infinity this implies (1).

For real weights $v_x$ on the Boolean cube apply (1) one variable at a time to the multiaffine polynomial $\sum_x v_x\prod_{i:x_i=1} U_i$, initially with all $U_i=u$. As $n\le q^3$, the loss is at most
$$
 \left(1+\frac{10000}{qM}\right)^n
 \le \exp(10000 q/h)\le q^{10000}.
$$
All final $U_i$ are $p$-th roots for the same prime. Taking a real part after a common phase rotation attains the complex modulus. It follows for every real vector $v$ that
$$
 \sum_x v_x g_{|x|} \ \le\ B \max_b\sum_x v_x b(x),
 \qquad B=q^{50000},
$$
where an atom $b$ ranges over functions
$$
 b(x)=\Re\bigl(\xi e^{2\pi i\sum_i a_i x_i/p}\bigr),
 \qquad |\xi|=1,\quad a_i\in\mathbb N,\quad p\in\mathcal P .
$$
In particular the vector $g_{|x|}/B$ lies in the convex hull of the atoms by separation in finite dimension. They form a compact set closed under negation.

## 5. Sparsification and conversion to torus polynomials

Take $m=q^{120000}$ independent atoms from a convex combination with this mean. By the bounded variable tail inequality and a union bound on $2^n$ inputs there is a choice with
$$
 \left|\frac{B}m\sum_{j=1}^{m} b_j(x)-g_{|x|}\right|
 \le 1/(100q^3)\qquad\text{for all }x.
$$
In fact the failure probability is at most $2^{n+1}\exp(-m/(20000q^6B^2))<1$. One may also choose the atoms greedily by the exponential potential for the positive and negative coordinate errors.

For each atom round the values of its real period-$p$ table, including the factor $B/m$, to multiples of $p^{-\ell}$, where $\ell=120010$. The total additional error is at most $m q^{-\ell}\le q^{-10}$. To see the degree bound directly, on an integer argument $t$ the integer polynomial
$$
 R_a(t)=\left(1-\left((t-a)^{p-1}\right)^\ell\right)^\ell
$$
is congruent modulo $p^\ell$ to the indicator of $t\equiv a\bmod p$. When $t\equiv a$, the inner power is divisible by $p^\ell$. In the other case use Fermat's little theorem on the inner base. Thus sum $R_a$ times the rounded value at $a$ over the $p$ residues, and substitute $t=\sum_i a_i x_i$. This agrees with the rounded table modulo one, with total degree at most $(p-1)\ell^2$. This last conversion also follows with better constants from the prime-power argument of [Osaki and Mori](https://arxiv.org/abs/2611.32163).

Adding the polynomials does not increase the maximum degree. Combining the three error estimates proves the theorem. The construction depends on the input coordinates individually in the atom selection. Hence it does not contradict the symmetric-polynomial lower bound in the cited ITCS paper.

**Scope.** The proof disproves the proposed quantitative lower bound. It gives no polynomial-size circuit for majority in the fixed-modulus class. It is compatible with a superpolylogarithmic lower bound on the asymmetric torus degree.
