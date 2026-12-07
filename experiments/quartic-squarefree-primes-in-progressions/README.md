# Squarefree values of quartics at primes in arithmetic progressions

For every fixed finite family of irreducible integer quartics, the primes at which all its values are squarefree satisfy a maximal Bombieri–Vinogradov theorem up to the classical square-root range. The main term depends on the residue class, including at primes whose squares divide the modulus. At modulus one this gives the predicted positive relative density under exactly the unit-class local conditions, with an error smaller than any fixed inverse power of the logarithm.

## Reusable core & next barrier

An integer large-square estimate can survive restriction to primes and maximization over residue classes. We approximate the squarefree indicator by congruence conditions of polylogarithmic modulus in mean square. A second-moment bound for intersections of residue classes transfers the approximation error to all moduli up to the square root. The sharp constant for this transfer has an elementary finite formula. Ordinary Bombieri–Vinogradov then handles the congruence conditions.

The geometric input is the September 2026 preprint on the determinant construction for quartics. Its enlarged first parameter cell applies to a general irreducible quartic by the argument below. For a fixed irreducible quintic, the same transfer would apply given a sufficiently strong bound for *squares* of large primes dividing its values. The corresponding geometric bound in the source concerns cubes. General squarefree values in degrees five and higher remain open.

## The distribution theorem

Fix polynomials $f_1,\ldots,f_s\in\mathbb Z[T]$, each of degree four and irreducible over $\mathbb Q$. Their contents may be arbitrary. Squarefreeness refers to the absolute value. Write $\pi_{\mathcal F}(y;q,a)$ for the number of primes $p\le y$ with $p\equiv a\bmod q$ for which every $f_i(p)$ is squarefree. Take $\operatorname{Li}(y)=\int_2^y dt/\log t$ for $y\ge2$ and $\varphi(1)=1$.

For each prime $\ell$ let $B_\ell$ be the union of the roots of the $f_i$ modulo $\ell^2$. For a reduced class $a\bmod q$ put $g_\ell=(q,\ell^2)$ and
$$
 b_\ell(q,a)=
 \frac{\#\{u\in B_\ell:(u,\ell)=1,\ u\equiv a\bmod g_\ell\}}
 {\varphi(\ell^2)/\varphi(g_\ell)},\qquad
 C(q,a)=\frac1{\varphi(q)}\prod_\ell(1-b_\ell(q,a)).
$$

**Theorem.** For every $A>0$ there is $B>0$ such that for $x\ge3$,
$$
 \sum_{q\le \sqrt{x}/(\log x)^B}
 \max_{(a,q)=1}\ \sup_{2\le y\le x}
 \left|\pi_{\mathcal F}(y;q,a)-C(q,a)\operatorname{Li}(y)\right|
 \ll_{\mathcal F,A}\frac{x}{(\log x)^A}. \tag{1}
$$
In particular the relative density among primes at $q=1$ is positive precisely when each $\ell$ has a unit class modulo $\ell^2$ avoiding all the $f_i$'s roots. Outside finitely many primes, Hensel lifting gives $|B_\ell|\le 4s$, so the local series converges. If some unit fiber is exhausted, only the single exceptional input prime $\ell$ can escape that obstruction. Repeated polynomials and common local roots are counted by the union.

For example, for $T^4+1$ the density among primes is
$$
 \prod_{\ell\equiv1\pmod8}\left(1-\frac4{\ell(\ell-1)}\right).
$$
There is no root modulo $4$. At an odd prime a root has order eight, and all four roots when they exist lift uniquely. The October note deduced this modulus-one density with error $o(\pi(x))$ from the September estimates. Formula (1) strengthens its error and handles growing moduli and arbitrary fixed quartic families. [dr vengy, Theorem 1](https://zenodo.org/records/23329267)

The polynomial $T^4+3$ is Eisenstein at $3$ and takes the squarefree value $19$ at $2$, yet $4$ divides its value at every odd prime. Integer admissibility alone would give a false prime-density criterion.

## The large-square estimate below the input scale

**Quartic large-square lemma.** For each fixed irreducible quartic $f$ there is $\delta_f>0$ such that, with $\epsilon_0=10^{-6}$,
$$
 \#\{N<n\le2N:\ell^2\mid f(n)\text{ for some prime }\ell\ge N^{1-\epsilon_0}\}
 \ll_f N^{1-\delta_f}. \tag{2}
$$
Here is the passage from the existing geometric estimates to (2). Divide out the content and choose positive leading coefficient. The finite content primes are eventually below the threshold. Proposition 1.4 of the September manuscript proves (2) for $\ell>N$ for this primitive quartic. Proposition 12.2 states the enlarged first cell for $T^4+1$. Its parameter inequalities are independent of the polynomial. The arithmetic and geometry needed to apply that cell to another quartic are as follows. [Source manuscript, §§4–12 and Appendix A.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/manuscript.pdf)

* In a dyadic prime block $P\le\ell\le 2P$ beginning between $N^{1-\epsilon_0}$ and $N$, write $\eta=\log P/\log N$ and $b=4-2\eta$. Lemma 4.1 uses the root field of the given polynomial. Away from its fixed index, discriminant and leading-coefficient primes, the prime ideal over $\ell$ dividing the evaluation has norm $\ell$. The class-group and unit steps give $\alpha^2\beta=\mu(n-\theta)$ for a fixed normalization integer $\mu$, with archimedean sizes $\asymp_f P^{1/4}$ and $\asymp_f N/P^{1/2}$ for $\alpha$ and $\beta$. A fixed ideal case and $\alpha$ determine the prime. Since $\ell^2>N$, each of its at most four root classes contributes at most one input in the interval. For large $N$ even $2N$ lies below $N^{3001/3000}$, so a last overlapping dyadic block fits the upper endpoint. These two uses of the lower bound on $\ell$ hold throughout the enlarged block.
* Lemma 4.2 and §§5–7 use the embedding forms of this root field and the displayed size bounds. The quartic fiber lemma of §6 is stated for the general quartic charts. The surface and curve estimates of §§8–9 use the four distinct conjugates of $\theta$. Proposition 8.2 discards a single exceptional set of $O_f(N^{1/5})$ integer inputs, uniformly in the blocks. Its definition involves only the four critical values, without a prime parameter. The selected-point multiplicities used at the start of §9 follow from Lemma 4.1 as above. These results and the number-field summation in §11.2 are for a general irreducible quartic. The Euclidean ring and Pell equation particular to $T^4+1$ enter later in §12.2.
* In the source's quartic mode take the endpoint bounds $\eta_-=1-10^{-6}$, $\eta_+=3001/3000$, $b_-=4-2\eta_+$, $b_+=2+2\cdot10^{-6}$. With $w=24809/100000$, $t_*=1/2$, $\tau=1/50000$, put $m=3w$, $u=(\eta_+-m)/4$, $v=(b_+-m)/4$. The two determinant cuts hold strictly, $m<\min(\eta_-,b_-)$, and $3/20\le v/u\le5$. This ratio lies in the domain of the shift inequality of Proposition 10.1, hence $E_h(u+s,v+s)\le E_h(u,v)+s$ for every $s\ge0$ on the enlarged cell. The conservative thresholds in descending dimension are $4729/100000,5097/100000,6899/100000,76819/1200000$. Calling their cumulative maxima $\bar E_h$ in that order, the summation margin $1-m-\sum_h\bar E_h-4\tau$ is $1941/100000$. The infinite-fiber deletion margin $1-m-2u-2\tau$ is $15319/120000$. Thus §11.2 gives a positive power saving uniform in the block. The dyadic sum costs only $O(\log N)$.

This uses the source's general quartic lemmas with the numerical cell in its preprint. No uniformity in the coefficients is required. Below we use (2) for finitely many fixed polynomials and take the minimum saving.

## Approximation by square divisors

Put $I(n)=1$ if all $f_i(n)$ are squarefree and $0$ otherwise. For squarefree $d$, let $J_d(n)$ indicate that $n\bmod\ell^2\in B_\ell$ for every $\ell\mid d$, and put $r(d)=\prod_{\ell\mid d}|B_\ell|$. There is a fixed $K$ with $r(d)\le K^{\omega(d)}\ll_{\mathcal F,\gamma}d^\gamma$ for every $\gamma>0$. The finitely many exceptional primes have finite root sets. Use $J_1=r(1)=1$ and let $\mu$ denote the Möbius function.

For $D\ge2$ put $T_D(n)=\sum_{d\le D}\mu(d)J_d(n)$, summing only squarefree $d$ throughout. For every $H>0$ we can choose $D=(\log x)^L$, with $L$ depending on $H$ and the fixed family, so that
$$
 \sum_{n\le x}|I(n)-T_D(n)|^2\ll_{\mathcal F,H} x(\log x)^{-H}. \tag{3}
$$
To see this, let $R(n)$ be the product of all the bad primes at $n$. Each polynomial value is nonzero at an integer, so $R(n)$ is finite. Full inclusion–exclusion gives $I(n)$, and the truncated expression is exact if $R(n)\le D$.

If a bad prime exceeds $D$, count such $n$ on dyadic intervals $(N,2N]$. For $D<\ell<N^{1-\epsilon_0}$ there are at most $|B_\ell|(N/\ell^2+1)$ inputs per prime. The sum is $O_{\mathcal F}(N/D+N^{1-\epsilon_0})$. For larger primes use (2). Summing the geometric series of dyadic lengths gives $O_{\mathcal F}(x/D+x^{1-\delta})$ for some $\delta>0$. If every bad prime is at most $D$ but $R(n)>D$, successive multiplication gives a squarefree divisor $D<e\le D^2$ with $J_e(n)=1$. CRT bounds the size of this set by
$$
 \sum_{D<e\le D^2}r(e)(x/e^2+1)\ll_{\mathcal F}xD^{-1/2}+D^3. \tag{4}
$$
For the fourth moment of $1+\sum_{d\le D}J_d$, group the expanded products by their least common multiple $h\le D^4$. Each prime divisor of $h$ can occur in any nonempty subset of four slots. The additional constant can be absorbed by doubling the $d=1$ term. This gives
$$
 \sum_{n\le x}(1+\sum_{d\le D}J_d(n))^4
 \ll \sum_{h\le D^4}15^{\omega(h)}r(h)(x/h^2+1)
 \ll_{\mathcal F} x+D^6. \tag{5}
$$
The convergent series and the error bound both follow by bounding the numerator by $O_{\mathcal F}(h^{1/2})$. Cauchy–Schwarz on the exceptional support using (4)–(5) proves (3) with arbitrarily large $H$. Primes form a subset of these inputs.

The September preprint already gives the joint integer density in Corollary 1.3 with error $o(x)$. The same estimates above give it with a power saving. Take $D=x^{1/20}$, so (4) and (2) give an exceptional set $O_{\mathcal F}(x^{1-c})$ for some $c>0$, and (5) is $O_{\mathcal F}(x)$. Hölder's inequality bounds $\sum|I-T_D|$ by $O_{\mathcal F}(x^{1-3c/4})$. Summing $T_D$ by complete classes gives $x\sum_{d\le D}\mu(d)r(d)/d^2+O_{\mathcal F}(D^{3/2})$. The tail is $O_{\mathcal F}(xD^{-1/2})$. Consequently for some $\kappa_{\mathcal F}>0$,
$$
 \sum_{n\le x} I(n)
 =x\prod_\ell(1-|B_\ell|/\ell^2)+O_{\mathcal F}(x^{1-\kappa_{\mathcal F}}). \tag{6}
$$

## Transferring the error to progressions

For integers $N,Q\ge1$ the exact smallest constant $K(N,Q)$ in
$$
 \sum_{q\le Q}\max_{(a,q)=1}\sum_{\substack{n\le N\\n\equiv a\bmod q}}h_n
 \le K(N,Q)\|h\|_2,\qquad h_n\ge0,
$$
satisfies
$$
 K(N,Q)^2=\sum_{q,r\le Q}\left\lceil\frac{N}{[q,r]}\right\rceil
 \ll N\log^3(2Q)+Q^2. \tag{7}
$$
All sums over inputs start at one. Choose a maximizing class for each $q$ and let $G(n)$ count the chosen classes containing $n$. Cauchy–Schwarz bounds the left side by $\|G\|_2\|h\|_2$. On expansion each pair $(q,r)$ contributes at most $\lceil N/[q,r]\rceil$ to $\|G\|_2^2$, by CRT. Choosing the class $1$ simultaneously at every modulus attains every ceiling, since the intersection starts at $1$. Using the resulting $G$ itself as $h$ proves equality in the operator norm. In particular the common class attaining the constant is reduced for every modulus.

For the size bound, write $H_m=\sum_{j\le m}1/j$. Expanding $(q,r)=\sum_{d\mid(q,r)}\varphi(d)$ gives
$$
 \sum_{q,r\le Q}\frac1{[q,r]}
 =\sum_{d\le Q}\frac{\varphi(d)}{d^2}H_{\lfloor Q/d\rfloor}^2
 \ll \log^3(2Q).
$$
In fact this sum is $(\log Q)^3/(3\zeta(2))+O(\log^2(2Q))$. Indeed $\varphi(d)/d=\sum_{s\mid d}\mu(s)/s$ gives $\sum_{d\le t}\varphi(d)/d^2=(\log t)/\zeta(2)+O(1)$. Replace $H_{\lfloor Q/d\rfloor}$ by $\log(Q/d)+O(1)$ and use partial summation. Rounding the ceilings costs at most $Q^2$, so the exponent $3/2$ on the logarithm in $K(N,Q)\ll\sqrt N\log^{3/2}(2Q)$ for $Q\le\sqrt N$ is attained as $Q\to\infty$.

Apply (7) with $N=\lfloor x\rfloor$ and $h_n=|I(n)-T_D(n)|$ using (3). This controls the prime-restricted error simultaneously for every upper endpoint $y\le x$, since each prefix of a class has mass at most its full nonnegative mass.

## The periodic terms and their local factors

For $(a,q)=1$, put $m=[q,d^2]$. Let $t(d;q,a)$ be the number of unit classes modulo $m$ reducing to $a\bmod q$ and satisfying $J_d=1$. Each acceptable root class modulo $d^2$ gives at most one such class, by CRT. For primes $p\nmid d$, the count for $J_d$ in the progression is exactly the sum of prime counts in those $t(d;q,a)$ classes. The possible exceptional contributions at primes $p\mid d$ in the unrestricted count are at most $D^2$ per modulus after summing all $d\le D$.

Write $E(m)=\max_{(b,m)=1}\sup_{2\le y\le x}|\pi(y;m,b)-\operatorname{Li}(y)/\varphi(m)|$. The error from all $d\le D$ and $q\le Q$ is at most
$$
 QD^2+\sum_{d\le D}r(d)\tau(d^2)\sum_{m\le QD^2}E(m). \tag{8}
$$
For fixed $d,m$ there are at most $\tau(d^2)$ possible $q$, since $m/q$ divides $d^2$. The prefactor summed over $d$ is $O_{\mathcal F,\gamma}(D^{1+\gamma})$ for each $\gamma>0$. Choose $H$ in (3) first to absorb (7), then $L$, and apply ordinary maximal Bombieri–Vinogradov with saving exponent $A+2L+1$ in (8), using $\gamma=1$. Its usual Siegel–Walfisz input leaves the implied constant ineffective. Taking $B$ larger by $2L$ than the logarithmic range exponent in that theorem gives (8) $\ll_{\mathcal F,A}x(\log x)^{-A}$. [Cojocaru–Murty, Theorem 9.2.1, eq. (9.27)](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf)

It remains to extend the *main term* from $d\le D$ to infinity, still averaged over all moduli. For fixed $d$,
$$
 \sum_{q\le Q}\max_{(a,q)=1}\frac{t(d;q,a)}{\varphi([q,d^2])}
 \ll \frac{r(d)\tau(d^2)\log(2Q)}{\varphi(d^2)}. \tag{9}
$$
Indeed $\varphi([q,d^2])\varphi((q,d^2))=\varphi(q)\varphi(d^2)$. Bound $\varphi((q,d^2))$ by $\sum_{h\mid(q,d^2)}\varphi(h)$. For $h\mid q$, $\varphi(q)\ge\varphi(h)\varphi(q/h)$, and $\sum_{j\le Q}1/\varphi(j)\ll\log(2Q)$. The last bound follows by expanding $j/\varphi(j)=\sum_{k\mid j}\mu^2(k)/\varphi(k)$ and using convergence of $\prod_\ell(1+1/(\ell(\ell-1)))$. Since $r(d)\tau(d^2)d^2/\varphi(d^2)\ll_{\mathcal F} d^{1/2}$, (9) sums over $d>D$ to $O_{\mathcal F}(\log(2Q)D^{-1/2})$. Increase $L$ at the outset if necessary.

Finally the conditional uniform measure on unit classes modulo $[q,d^2]$ over $a\bmod q$ splits into independent uniform local fibers. Hence
$$
 \frac{t(d;q,a)}{\varphi([q,d^2])}
 =\frac1{\varphi(q)}\prod_{\ell\mid d}b_\ell(q,a).
$$
Absolute convergence and inclusion–exclusion identify the completed series with $C(q,a)$. This proves (1). ∎

The [primary-source comparison and audit](audit.md) explains the dependence on the 2026 quartic preprint and the independent checks.
