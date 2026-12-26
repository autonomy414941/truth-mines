# Cube-root torus degree for symmetric Boolean functions

This note gives a counterexample to [Bhrushundi, Hosseini, Lovett and Rao, ITCS 2019, Conjecture 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol124-itcs2019/LIPIcs.ITCS.2019.13/LIPIcs.ITCS.2019.13.pdf#page=4) ([arXiv version, Conjecture 1.5](https://arxiv.org/abs/1804.08176)). The conjecture is a proposed route to a circuit lower bound. This result leaves the circuit lower bound open.

**Theorem.** For every sufficiently large $n$ and every real table $f(0),\ldots,f(n)$, there is a real polynomial $P$ in the bits of degree $O(n^{1/3})$ with

$$
 \operatorname{dist}(P(x)-f(|x|),\mathbb Z)\le 1/(20n)
 \qquad\text{for every }x\in\{0,1\}^n.
$$

Here $|x|$ denotes Hamming weight. The constant is absolute. Take $f(t)=1/2$ for $2t\ge n$ and $f(t)=0$ otherwise to obtain the majority counterexample. The bound is $o(\sqrt{n/\log n})$. The polynomial can use different coefficients at different bits. It can be multilinearized without increasing the degree by replacing each positive power of a bit by the bit itself.

**Idea.** For a multiaffine form on the circle, the loss in rounding one coordinate to a $p$-th root is especially small near a $p$-th root. Together the neighborhoods for many different primes occupy a constant fraction of the circle. We use the freedom to change every table entry by an integer to concentrate the spectrum there. For this we choose a polynomial filter with constant coefficient one and very small gain at all other frequencies. Rounding in increasing order of weight then gives the desired table modulo one with bounded filter inputs.

[Main.lean](Main.lean) proves `cubeRoot_profiles` and derives `not_bhlrConjecture5` from it. [Statement.lean](Statement.lean) gives the unrestricted model and the conjecture. The proof uses [the existing Boolean cube and Hamming weight](../TorusPolynomialBounds/Statement.lean).

In Lean, `Approximable f d ε` asks for a real polynomial of total degree at most $d$ whose value at every Boolean point is within $\varepsilon$ of the target plus an integer. `halfMajority n` is $1/2$ when $2|x|\ge n$ and $0$ otherwise. `BHLRConjecture5` asserts a constant $c>0$ such that for all sufficiently large $n$ every $d$ with `Approximable (halfMajority n) d (1/(20n))` satisfies $c\sqrt{n/\log n}\le d$. `cubeRoot_profiles` gives one constant $C$ and, for all sufficiently large $n$ and every profile, a degree $d$ with $d^3\le Cn$. It therefore also contradicts a lower bound that is only required along infinitely many $n$.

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

Every element of $J$ is within distance $\pi/M$ of a $p$-th root of unity for some $p\in\mathcal P$. Call a unit complex number $z$ **good** if $|z-u|\le128/M$ for some $u\in J$. A good $z$ is within $132/M$ of a $p$-th root for some $p\in\mathcal P$. This prime can be fixed as soon as $z$ is known.

## 2. A polynomial filter

Put $D(w)=\sum_{i=0}^{M-1} w^i$. On the unit circle $|D(w)|^4$ has the expansion

$$
 C+2\Re T(w),\quad
 T(w)=\sum_{a+b>c+d} w^{a+b-c-d},
$$

where all four indices range from $0$ to $M-1$ and $C$ counts the tuples with $a+b=c+d$. By Cauchy–Schwarz on the at most $2M$ possible sums, $C\ge M^3/2$. Consider

$$
 A(z)=\frac{2}{C|J|}\sum_{u\in J} T(u z).
$$

It has zero constant term and $|A(z)|\le4M$ on the unit circle by counting the terms. More importantly

$$
 1+\Re A(z)=\frac{1}{C|J|}\sum_{u\in J}|D(u z)|^4.
$$

Orthogonality on the whole grid gives $\sum_{u^{2M}=1}|D(u z)|^2=2M^2$. Bounding one squared factor by $M^2$ gives $1+\Re A(z)\le4M/|J|\le1028$ everywhere. If $\bar z$ is outside the good set, the geometric sum gives $|D(u z)|\le 2M/128$ for every marked point. Thus on this part of the circle $1+\Re A(z)\le 16\cdot257/128^2<1/2$.

For $\lambda=32\log q$ and an integer $k\ge(4M\lambda)^2$ put

$$
 H(z)=(1+\lambda A(z)/k)^k .
$$

It has constant coefficient one. Using $2r\le1+r^2$ with $r=|1+\lambda A(z)/k|$ and then $1+x\le\exp x$ gives

$$
 |H(z)|\le \exp\left(\lambda\Re A(z)+\frac{\lambda^2|A(z)|^2}{2k}\right).
$$

Consequently $|H|\le q^{33000}$ on the whole circle, and $|H|\le 2q^{-16}$ whenever $\bar z$ is outside the good set. Only polynomial size bounds are needed. No efficiency of computing the coefficients is asserted.

## 3. Changing the lift

Let $\Gamma$ consist of all $L$-th roots of unity for some $L>n+\deg H$. For any real numbers $e_0,\ldots,e_n$ consider

$$
 y_t=\Re\frac1L\sum_{z\in\Gamma}
 H(z)\left(\sum_{j=0}^n e_j z^j\right)\bar z^{\,t},
 \qquad 0\le t\le n.
$$

This takes the real part of coefficient $t$ of the product, with no wraparound. In particular $y_t=e_t$ plus a real linear combination of $e_0,\ldots,e_{t-1}$. Write the contribution of earlier entries as $a_t$, and take

$$
 e_t=f(t)-a_t-\operatorname{round}(f(t)-a_t).
$$

Then $|e_t|\le 1/2$ and $y_t-f(t)$ is an integer. This recurrence takes real parts before choosing $e_t$, so complex filter coefficients cause no difficulty.

Keep only terms with $\bar z$ good. This changes every entry by at most $2(n+1)q^{-16}$. With $b_z=H(z)\sum_j e_j z^j/L$, the result is

$$
 g_t=\Re\sum_{z\in\Gamma,\ \bar z\ {\rm good}} b_z\bar z^{\,t},
 \qquad\sum_z|b_z|\le(n+1)q^{33000}.
$$

It is essential that we approximate a chosen lift of the table. An arbitrary real lift need not admit this spectral concentration.

## 4. Rounding a nearby frequency

For a retained term put $u=\bar z$ and choose $q<p\le16q$ prime and $w^p=1$ with $\delta=|u-w|\le132/M$. For any complex $a,b$,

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

For $h\ge132$ we have $\delta\le1/q$ and the parenthesis is at most $17/q$. This gives (1), with room to spare.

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
 b(x)=\Re\bigl(\xi e^{2\pi \mathrm{i}\sum_i a_i x_i/p}\bigr),
 \qquad |\xi|=1,\quad a_i\in\mathbb N,\quad p\in\mathcal P .
$$

Indeed the real part of each summand, tested against $v$, is at most $|b_z|q^{10000}$ times the maximum on the right. This maximum is nonnegative by the phase choice. Now use $(n+1)q^{33000}q^{10000}\le B$. Only finitely many phases are needed for this comparison, one from each retained term. If there are no terms one can take the zero atom by setting each $a_i=0$ and $\xi=i$.

## 5. Sparsification and conversion to torus polynomials

Write $h_x=g_{|x|}/B$. For every $v$ there is an atom $b$ with $\sum_x v_x(h_x-b(x))\le0$. Testing at a single point with either sign shows $|h_x|\le1$. Use

$$
 m=q^{120000},\qquad \eta=\frac1{Bq^5},\qquad
 \Phi(S)=\sum_x\big(e^{\eta S_x}+e^{-\eta S_x}\big).
$$

Start with $S=0$. Pick an atom for the weights $v_x=e^{\eta S_x}-e^{-\eta S_x}$ and add $u=h-b$ to $S$. Since $|\eta u_x|\le2\eta\le1$, the estimate $e^t\le1+t+t^2$ for $|t|\le1$ gives

$$
 \Phi(S+u)\le e^{4\eta^2}\Phi(S)+\eta\sum_x v_xu_x
             \le e^{4\eta^2}\Phi(S).
$$

Initially $\Phi(0)=2^{n+1}\le e^{n+1}$. After $m$ steps, $S_x=mh_x-\sum_{j=1}^m b_j(x)$ and

$$
 \eta |S_x|\le n+1+4m\eta^2\le5m\eta^2.
$$

Here $m\ge B^2q^{14}$ and $n+1\le q^4$. Thus the error $|(B/m)S_x|$ is at most $5/q^5$ simultaneously for all $2^n$ points.

For each atom round the values of its real period-$p$ table, including the factor $B/m$, to multiples of $p^{-\ell}$, where $\ell=120010$. The total additional error is at most $m q^{-\ell}\le q^{-10}$. To see the degree bound directly, on an integer argument $t$ the integer polynomial

$$
 R_a(t)=\left(1-\left((t-a)^{p-1}\right)^\ell\right)^\ell
$$

is congruent modulo $p^\ell$ to the indicator of $t\equiv a\bmod p$. When $t\equiv a$, the inner power is divisible by $p^\ell$. In the other case use Fermat's little theorem on the inner base. Thus sum $R_a$ times the rounded value at $a$ over the $p$ residues, and substitute $t=\sum_i a_i x_i$. This agrees with the rounded table modulo one, with total degree at most $(p-1)\ell^2$. This last conversion also follows with better constants from the prime-power argument of [Osaki and Mori](https://arxiv.org/abs/2611.32163).

The sum has degree at most $16q\ell^2$. Adding all three errors gives at most

$$
 2(n+1)q^{-16}+5q^{-5}+q^{-10}\le8q^{-5}\le1/(20q^3)
$$

for $q\ge16$, proving the stated finite-scale bound. For $q=\lceil n^{1/3}\rceil$ we have $n\le q^3\le8n$ for large $n$. The degree cubed is therefore at most $8(16\ell^2)^3n$, with an absolute constant independent of the table.

## 6. Comparison and scope

- [Bhrushundi et al., Corollary 23 and Conjecture 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol124-itcs2019/LIPIcs.ITCS.2019.13/LIPIcs.ITCS.2019.13.pdf#page=4) give a symmetric lower bound and conjecture that it extends to unrestricted polynomials. The individual coordinate choices in Section 4 allow different coefficients on different input coordinates. The upper bound separates the models on majority itself. For AND at the same error, [Krishan and Vishwanathan, Corollary 1](https://arxiv.org/pdf/2607.12346#page=20) had already separated symmetric from unrestricted polynomials. [Their Conjecture 2](https://arxiv.org/pdf/2607.12346#page=4) restates the majority target, and they name its resolution as the main goal of their work. Their plan is to show that no integer lift of half majority admits an approximating polynomial of degree $o(\sqrt{n/\log n})$. The theorem above supplies such a lift with a polynomial of degree $O(n^{1/3})$. Their lower bounds for unrestricted polynomials at very small error concern a different regime.
- [Osaki and Mori, Lemmas 9–10 and Propositions 25–26](https://arxiv.org/pdf/2611.32163) give prime-power conversion and bounds relating torus degree and periodic Fourier sparsity. Their sampling bound in Proposition 25 uses the ordinary Boolean Fourier norm of the prescribed function and parity characters. Here we first choose integer translates, then control the mass in characters of varying prime orders. Each individual character uses one prime across all bits. The proof supplies no polynomial sparsity estimate in the parity basis. [Their introduction](https://arxiv.org/pdf/2611.32163#page=3) also derives conditional size lower bounds for majority from the conjecture. Such a derivation now needs a different degree lower bound as its hypothesis. By the theorem above, that bound is at most of order $n^{1/3}$.
- [Wesonga, Corollary 3.1.3](https://arxiv.org/pdf/2610.19174#page=8) proves a lower bound on degree times one plus the interval width of a majority lift. The small values $e_t$ above are filter inputs. Neither the integer offsets of the filtered table nor the further integer offsets from the residue polynomials are constrained to a short interval. The result is compatible with that tradeoff.

A superpolylogarithmic lower bound on unrestricted torus degree remains possible. The circuit separation of majority from $\mathrm{AC}^0[6]$ remains open.

## Proof map

- [PrimeScale](PrimeScale.lean), [Cells](Cells.lean) and [Energy](Energy.lean) prove the density estimate.
- [Circle](Circle.lean), [Kernel](Kernel.lean) and [Peaks](Peaks.lean) control the grid and the generator. [Moments](Moments.lean), [Triangular](Triangular.lean), [Lift](Lift.lean) and [Filter](Filter.lean) give the simultaneous error and mass bounds in `shaped`.
- [Geometry](Geometry.lean), [Rounding](Rounding.lean) and [Support](Support.lean) prove the linear-functional bound `supported_lift`.
- [Greedy](Greedy.lean) uses [Tables](Tables.lean) to round each selected atom at its final scale. [Finite](Finite.lean) collects the error bounds in `profiles_at_scale`.
