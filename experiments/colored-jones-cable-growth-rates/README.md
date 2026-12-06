# Growth rates of colored Jones evaluations on cables

Let \(E=4_1\), let \(V=\operatorname{Vol}(S^3\setminus E)\), and use the reduced colored Jones polynomial \(J_N\) with \(J_N(\text{unknot};q)=1\). Write \(E^{\#d}\) for the connected sum of \(d\) copies. The cable \(C_{p,w}(K)\) has slope \(p\mu+w\lambda\) in the meridian and preferred longitude basis, and hence winding number \(w\).

**Theorem.** Let \(p,w\) be coprime integers with \(w\ge2\), and let \(d\ge2\). For \(L=C_{p,w}(E^{\#d})\), the limits of
\[
\frac{2\pi}{N}\log\left|J_N(L;e^{2\pi i/N})\right|
\]
as \(N\to\infty\) along the colors with \(\gcd(N,w)=1\) and with \(\gcd(N,w)>1\) are \(dV\) and \(V\), respectively. For \(d\ge2\), the full sequence fails to converge and has limsup \(dV\). The limit on the noncoprime colors also holds for \(d=1\).

**Corollary.** For each \(k\ge1\) there is a prime satellite knot for which the above sequence has at least \(2^k\) distinct finite accumulation points. One can take a single cable of a connected sum of cables of figure-eight sums.

Hang's [Theorem 1](https://arxiv.org/abs/2611.09063v1) established the \(dV\) limit for colors coprime to \(2w\) and the limsup bound \(V\) for the noncoprime colors. We determine the actual limit on the noncoprime colors and include the even colors coprime to odd \(w\). The noncoprime calculation extracts the saddle from the derivative of the cabling sum and proves its leading coefficient cannot cancel. The last step allows the independent choices of growth rates to be retained under an additional cabling. The theorem concerns satellite knots. For \(d\ge2\) their JSJ hyperbolic volume is \(dV\), as in Hang.

## Cabling and the coprime colors

Use \(\zeta=e^{2\pi i/N}\), \(D=q\,d/dq\), \(\{j\}=q^{j/2}-q^{-j/2}\), and \(X_j=q^j+q^{-j}\). At the root take \(q^\theta=e^{2\pi i\theta/N}\). For any positive \(m\), the signed cabling formula of [Hang, Section 3](https://arxiv.org/abs/2611.09063v1) is the Laurent polynomial identity
\[
\{m\}J_m(C_{p,w}(K);q)
 =\sum_{n=1-w(m-1),\,\mathrm{step}\,2w}^{1+w(m-1)}
 W_{m,n}(q)\{n\}J_{|n|}(K;q),\qquad
 W_{m,n}(q)=q^{-pw(m^2-1)/4+p(n^2-1)/(4w)} .
\]
There is no color zero since \(n\equiv1\bmod w\). For \(m=N\), differentiate, evaluate at \(\zeta\), and divide by \(D\{N\}=-N\). The terms \(n=aN\) contribute
\[
a(-1)^{a-1}W_{N,aN}(\zeta)\,J_{|aN|}(K;\zeta).
\tag{1}
\]
For the figure-eight, use the Habiro–Lê product formula in Hang's Section 2,
\[
 J_m(E;q)=\sum_{\ell=0}^{m-1}\prod_{s=1}^{\ell}(X_m-X_s).
\tag{2}
\]
For \(N\mid m\), (2) shows \(J_m(E;\zeta)=T_N:=J_N(E;\zeta)\). By [Andersen and Hansen, Theorem 1](https://arxiv.org/abs/math/0506456), \((2\pi/N)\log T_N\to V>0\). For fixed \(c\), Hang's Lemma 3 gives \(|J_m(E;\zeta)|\le N^2\) and \(|DJ_m(E;\zeta)|\le N^{O(1)}T_N\) for \(1\le m\le cN\) with \(N\nmid m\). Here and below polynomial constants and exponents may depend on fixed cabling parameters and \(d\). By the product rule and connected-sum multiplicativity, the total contribution of \(n\) not divisible by \(N\) to \(J_N(C_{p,w}(E^{\#d});\zeta)\) is \(O(N^C T_N)\).

A color \(n=aN\) must satisfy \(aN\equiv b\bmod 2w\), where \(b=1\) for odd \(N\) and \(b=1+w\) for even \(N\). For \(N\ge w+1\), the range for \(a\) is exactly the integers \(-w<a<w\). For \(\gcd(N,w)=1\) and odd \(N\) there is one solution in this range, because \(N\) is invertible modulo \(2w\) and the solution cannot be congruent to \(w\). It is nonzero. For even \(N\), \(w\) is odd and the solutions are \(a,a-w\) for one \(1\le a<w\). The quotient \(W_{N,(a-w)N}(\zeta)/W_{N,aN}(\zeta)=(-1)^{pN/2}\). The sum of the two multipliers in (1) therefore has absolute value \(\left|a-(a-w)(-1)^{pN/2}\right|\), which equals \(w\) or \(|2a-w|\). In both parity cases the total multiplier has absolute value between \(1\) and \(2w\). This proves the coprime limit for \(d\ge2\).

## The derivative on noncoprime colors

In this section write \(W_n=W_{N,n}(\zeta)\). When \(\gcd(N,w)>1\), no term has \(N\mid n\) because \(n\equiv1\bmod w\). Fold each signed color as \(n=aN+h\) with \(-N/2<h\le N/2\), and let \(r=|h|\). Thus \(-w\le a\le w\) and \(1\le r\le N/2\). Formula (2) gives \(J_{|n|}(E;\zeta)=J_r(E;\zeta)\), since \(|n|\ge r\) and a factor at \(s=r\) vanishes.

Let \(S_j=\prod_{s=1}^j 2\sin(\pi s/N)\) for \(0\le j<N\), including \(S_0=1\), and write \(P_\ell=\prod_{s=1}^\ell(X_{|n|}-X_s)\). At the root and for \(\ell<r\) we have \(P_\ell=(-1)^\ell U_\ell\), where
\[
 U_\ell=\frac{S_{r+\ell}S_{N-r+\ell}}{N(2\sin(\pi r/N))}.
\tag{3}
\]
This follows from \(X_r-X_s=\{r+s\}\{r-s\}\), \(S_{N-1}=N\) and \(S_{N-1-j}=N/S_j\).

If \(0<r<N/2\) and \(a\ne0\), the lengths \(\ell=r,\ldots,N-r-1\) all occur in (2). Only the factor at \(s=r\) vanishes there. Its derivative is \(aN(q^h-q^{-h})\), also for negative \(n\), since \(X_{|n|}=X_n\). The product with that factor omitted has sign \((-1)^{r-1}\) and absolute value
\[
 \frac{S_{\ell-r}S_{\ell+r}}{(2\sin(\pi r/N))(2\sin(2\pi r/N))}.
\]
This follows by multiplying the remaining \(\{r+s\}\) and \(\{r-s\}\) in the factorization above. At \(\ell\ge N-r\) there are at least two zero factors, so the derivative vanishes. When \(a=0\), (2) has no terms of length at least \(r\). At \(r=N/2\) the zero factor itself has zero derivative. In all cases the terms of length \(\ell<r\) are called the short terms below.

Multiplying the single-zero contribution by \(W_n\{n\}\,dJ_r(E;\zeta)^{d-1}\) and dividing by \(-N\) gives the long part of the cable value:
\[
 d\sum_{\substack{n\\0<r<N/2}} a(-1)^{a+r-1} W_n
       J_r(E;\zeta)^{d-1}\sum_{\ell=r}^{N-r-1}S_{\ell-r}S_{\ell+r}.
\tag{4}
\]
Here the outer sum follows the signed color range, and the terms with \(a=0\) have coefficient zero. In particular the signs in (4) include the sign \((-1)^a\) from \(\{n\}=(-1)^a\{h\}\).

### Short terms are negligible

Set \(t_0=5/6\), \(j_0=\lfloor Nt_0\rfloor\), \(B_N=S_{j_0}^2\), and \(\alpha=3/5\). We use the following estimate, uniform for \(0\le j<N\):
\[
 S_j/S_{j_0}\le N^C\exp\big(-c(j-Nt_0)^2/N\big)
\tag{5}
\]
for some \(C,c>0\). Indeed \(\log S_j=N F(j/N)+O(\log N)\) with \(F(t)=\int_0^t\log(2\sin(\pi x))\,dx\). To get this error, split the integrand into \(\log x+\log(1-x)\) and a smooth function on \([0,1]\). For each monotone logarithm, compare the Riemann sum and integral using the endpoint rectangles away from the singularities and bound the first or last interval directly. The derivative \(F'\) changes sign at \(1/6\) and \(5/6\), and \(F(1)=F(0)=0\) by the log-sine integral. Thus \(t_0\) is the unique global maximum. With \(F''(t_0)=-\pi\sqrt3\), the ratio \((F(t_0)-F(t))/(t-t_0)^2\) has a positive lower bound on \([0,1]\) by continuity. This proves (5). Also \(T_N=\sum_{\ell=0}^{N-1}S_\ell^2\). The factors of \(S_\ell\) are below one before \(N/6\), above one between \(N/6\) and \(5N/6\), and below one afterwards. Since \(B_N\) grows exponentially by the preceding estimate for \(\log S_{j_0}\), the maximum is \(B_N\) for large \(N\). Consequently \(B_N\le T_N\le NB_N\) and \((2\pi/N)\log B_N\to V\).

For the short terms, write \(A_\ell=DP_\ell/P_\ell\) at the root. It is the sum of the logarithmic derivatives of the factors up to \(\ell\). Each nonzero factor in the short product has absolute value at least \(c'N^{-2}\) by the factorization in (3). Each differentiated factor is \(O(N)\) because \(|n|\le wN\). Thus \(A_\ell=O(N^4)\). Equations (3) and (5) bound the total short terms outside
\[
 |r-N/2|\le N^\alpha,\qquad |\ell-N/3|\le N^\alpha
\]
by \(N^{O(1)} B_N \exp(-c' N^{2\alpha-1})\), uniformly in \(n\). Indeed, the sum of the squared deviations of \(r+\ell\) and \(N-r+\ell\) from \(Nt_0\) is \(2(r-N/2)^2+2(\ell-N/3)^2\).

Inside this rectangle use alternating summation at fixed \(r\). The full \(\ell\) interval \(|\ell-N/3|\le N^\alpha\) lies below \(r\) for large \(N\). Put \(R_{\ell+1}=2\cos(2\pi(\ell+1)/N)-2\cos(2\pi r/N)\), so \(U_{\ell+1}=R_{\ell+1}U_\ell\). Uniformly on the interval enlarged by any fixed number of terms, \(R_{\ell+1}-1=O(N^{\alpha-1})\) and the \(j\)-th forward difference of \(R\) is \(O_j(N^{-j})\) for \(j\ge1\). Induction using the product rule for differences in \(\Delta U=(R_{\ell+1}-1)U_\ell\) gives
\[
 |\Delta^j U_\ell|\le C_j N^{-j(1-\alpha)}\max U .
\]
For the induction, a positive-order difference of \(R-1\) of order \(i\) contributes \(N^{-i}\), which is at most \(N^{-(i+1)(1-\alpha)}\) since \(\alpha>1/2\). The maximum is taken on the enlarged interval and is at most \(N^C B_N\) with \(C\) independent of \(j\). On this interval the factors \(X_n-X_s\) for \(s\le\ell\) have denominators bounded away from zero. Their logarithmic derivatives are \(N\) times functions of \(s/N,r/N,n/N\) with bounded derivatives in \(s/N\) of each fixed order. It follows that \(A_\ell=O(N^2)\) and \(\Delta^i A_\ell=O_i(N^{2-i})\) for \(i\ge1\), using the last summand for \(\Delta A\). Thus the same difference estimate applies to \(U_\ell A_\ell\) with an additional \(N^2\).

For any sequence \(u_\ell\), its alternating sum from \(L\) to \(R\) equals half the sum of its signed endpoint terms minus half the alternating sum of \(\Delta u_\ell\) from \(L\) to \(R-1\). Iterating a fixed number \(j\) of times bounds the interior by \(N^{C+3-j(1-\alpha)}B_N\). The endpoint corrections are exponentially suppressed by (5), including the finitely many adjacent terms that appear after differencing. Hence the short sum of derivatives is \(O(B_N N^{-A})\) for every fixed \(A>0\), uniformly in \(n\). The derivatives falling on the prefactors \(W_{N,n}\) and \(\{n\}\) only multiply the undifferentiated \(J_r(E;\zeta)^d\) and are polynomially bounded by Hang's \(|J_r|\le N^2\). Taking \(A\) large also absorbs this bound on the factors \(J_r^{d-1}\) in the short derivative contribution, all the prefactors, and the \(N\) colors. The cable value equals (4) plus \(o(NB_N)\).

### The Gaussian and its coefficient

In (4), (5) restricts the contributing region to \(r\le N^\alpha\) and \(|\ell-Nt_0|\le N^\alpha\), up to another \(o(NB_N)\) by Hang's polynomial bound on \(J_r\). In this region each nonconstant factor in (2) for color \(r\) is \(O((r/N)^2)\), so \(J_r(E;\zeta)=1+O(N^{2\alpha-2})\) by the geometric series bound. Taylor expansion of \(\log(2\sin(\pi s/N))\) at \(s/N=t_0\) and summation between \(j_0\) and \(j\) gives
\[
 \log(S_j/S_{j_0})=-\frac{\pi\sqrt3}{2N}(j-Nt_0)^2+O(N^{3\alpha-2}+N^{\alpha-1})
\]
for \(|j-Nt_0|\le 2N^\alpha\). The linear term sums to the displayed square with an \(O(N^{\alpha-1})\) rounding error, and the quadratic error sums to \(O(N^{3\alpha-2})\). In particular \(S_{\ell-r}S_{\ell+r}/B_N\) is asymptotic, uniformly with relative error \(o(1)\), to
\[
 \exp\left(-\pi\sqrt3\frac{(\ell-Nt_0)^2+h^2}{N}\right).
\]

The residue condition for \(h\) is \(h\equiv b-aN\bmod 2w\). Factoring out \(Q_N=\zeta^{-pw(N^2-1)/4-p/(4w)}\), the remaining phase of \(W_n\) is
\[
 e^{\pi i p a^2N/(2w)} e^{\pi i p a h/w} e^{\pi i p h^2/(2wN)} .
\]
The first two factors combine to \(e^{\pi i p(2ab-Na^2)/(2w)}\). The sign in (4) equals \((-1)^{b-1+(1-N)a}\) since \(r\equiv h\bmod 2\). Within the saddle region, \(a=-w\) allows only \(h\ge w+1\) and \(a=w\) only \(h\le1-w\). All other \(a\) allow both signs. Apply Gaussian Riemann sums in \(h/\sqrt N\) and \((\ell-Nt_0)/\sqrt N\) on each fixed residue of \(N\bmod 4w\). The step sizes are \(2w/\sqrt N\) and \(1/\sqrt N\), and both half-lines give half the full complex Gaussian because it is even. Convergence on bounded domains and the Gaussian tail bound give
\[
 J_N(L;\zeta)=d Q_N N B_N \left(\frac{I}{2w} A_N+o(1)\right),
 \quad
 I=\int_{\mathbb R^2}\exp\left(-\pi\sqrt3(x^2+y^2)+\frac{\pi i p}{2w}x^2\right)\,dx\,dy ,
\tag{6}
\]
where
\[
 A_N=(-1)^{b-1}\sum_{a=-w}^w \omega_a a f(a),\qquad
 f(a)=(-1)^{(1-N)a}e^{\pi i p(2ab-Na^2)/(2w)},
 \qquad \omega_{-w}=\omega_w=\tfrac12,\quad \omega_a=1\ (|a|<w).
\tag{7}
\]
The integral is nonzero by the Gaussian integral with complex parameter of positive real part. There are only \(4w\) residue classes, so the approximation holds uniformly across the noncoprime colors for fixed \(p,w,d\).

### Nonvanishing on every noncoprime class

Let \(g=\gcd(N,w)>1\), \(l=2w/g\), and \(z=e^{2\pi i p/g}\), a primitive \(g\)-th root. Since \(l\) is even and \(b\equiv1\bmod g\), substitution in (7) gives \(f(a+l)=zf(a)\) and hence \(f(a+2w)=f(a)\). The two endpoint contributions in (7) cancel because \(f(-w)=f(w)\). Put \(P=\sum_{j=0}^{l-1} f(-w+j)/f(w)\), an algebraic integer. Sum in groups \(a=-w+j+il\) for \(0\le j<l,\ 0\le i<g\), use \(\sum z^i=0\) and \(\sum iz^i=g/(z-1)\), then add \(wf(w)\) for the endpoint correction. This gives
\[
 \sum_{a=-w}^w\omega_a a f(a) = w f(w)\left(1+\frac{2P}{z-1}\right).
\]
If the expression vanishes, \(P=(1-z)/2\). For \(g>2\) all conjugates of \((1-z)/2\) have absolute value strictly below one. Its nonzero norm in \(\mathbb{Q}(z)\) would have absolute value strictly between zero and one, contrary to algebraic integrality.

For \(g=2\), \(w\) is even, \(p\) odd, and \(N=2v\). The parity factor in (7) cancels the factor \(e^{\pi i p a}\) from \(b=1+w\), giving \(f(a)=e^{\pi i p(a-va^2)/w}\). Thus \(f(-w+j)/f(w)=f(j)\) and \(P=\sum_{j=0}^{w-1}f(j)\). In residue characteristic two the image of \(e^{\pi i/w}\) has order dividing the odd part \(u\) of \(w\), since in a field of characteristic two \(X^{2^s u}-1=(X^u-1)^{2^s}\). Reduce modulo a prime above two in \(\mathbb Z[e^{\pi i/w}]\). The summands have period \(u\) in the residue field and each block occurs \(w/u\) times, an even number. Therefore \(P\) reduces to zero and cannot equal \((1-z)/2=1\). This proves \(A_N\ne0\) in both cases. Equations (6) and (7) and the growth rate of \(B_N\) prove the noncoprime limit.

## Many accumulation points on one prime satellite knot

Choose distinct primes \(w_1,\ldots,w_k\) and set \(d_i=1+2^{i-1}\). Let \(L_i=C_{1,w_i}(E^{\#d_i})\) and \(B=L_1\#\cdots\# L_k\). Connected-sum multiplicativity and the theorem show that the normalized logarithmic growth rate of \(B\) tends to
\[
 \left(k+\sum_{i\in S}2^{i-1}\right)V
\]
along colors for which \(w_i\nmid N\) precisely at indices \(i\in S\). Each pattern occurs on an infinite arithmetic progression by the Chinese remainder theorem.

For an additional prime \(W\) distinct from the \(w_i\), set \(K=C_{1,W}(B^{\#R})\) with \(Rk>\max_i d_i\). We use the reduced cyclotomic expansion for any knot \(H\),
\[
 J_m(H;q)=\sum_{\ell=0}^{m-1} c_\ell(H;q)\prod_{s=1}^{\ell}(X_m-X_s),
\]
with Laurent polynomial coefficients independent of \(m\). This is the specialization in [Habiro, equations (7.1) and (7.2)](https://arxiv.org/abs/math/0605314). When \(N\mid m\), the factors at \(q=\zeta\) coincide with those for \(m=N\) and all terms of length at least \(N\) vanish. Thus \(J_m(H;\zeta)=J_N(H;\zeta)\).

For fixed \(c\) and \(1\le m\le cN,\ N\nmid m\), the signed cabling formula gives \(J_m(L_i;\zeta)=O(N^C)\). In fact the terms with \(N\mid n\) vanish due to \(\{n\}=0\), the others are polynomial by Hang's bound, and \(|\{m\}|\ge 2\sin(\pi/N)\). Differentiating the same formula gives \(DJ_m(L_i;\zeta)=O(N^C T_N^{d_i})\). At the multiples of \(N\) only the quantum dimension can be differentiated, and at the other colors at most one factor of \(E\) is differentiated. The derivative of the denominator in the quotient rule costs a polynomial factor. Consequently, at such \(m\), \(J_m(B^{\#R};\zeta)=O(N^C)\) and \(DJ_m(B^{\#R};\zeta)=O(N^C T_N^{\max_i d_i})\), again by differentiating a single factor.

On each of the arithmetic progressions above add the condition \(W\nmid N\). The multiples of \(N\) in the outer cabling sum then give \(J_N(B;\zeta)^R\) times the same bounded nonzero coefficient from (1). The remaining terms give \(O(N^C T_N^{\max_i d_i})\). The latter have strictly smaller exponential rate by the choice of \(R\), so \(K\) has the \(2^k\) distinct rates \(R(k+\sum_{i\in S}2^{i-1})V\) on these progressions. The companion \(B^{\#R}\) is nontrivial by its positive growth on these progressions, and its cable of winding \(W>1\) is a prime satellite. [Schubert, p. 250, Satz 4](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5785-11511_2006_Article_BF02392437.pdf#page=120)

## Prior work and exact checks

Lê and Trần proved the volume limit for winding-two cables of a single figure-eight knot with arbitrary odd meridian coefficient in [Theorem 4](https://arxiv.org/abs/0907.0172) and used a two-dimensional Gaussian in Section 4.1.1. We use that saddle and establish nonvanishing for every winding and noncoprime class by summing the cabling phases in (7). Kakuta studies generalized figure-eight and Borromean-rings asymptotics as both color and root order vary in [arXiv:2604.10472v3](https://arxiv.org/abs/2604.10472v3). The Andersen–Kashaev results of [Ben Aribi and Wong](https://arxiv.org/abs/2410.10776v2) and [Ben Aribi, Guilloux and Wong](https://arxiv.org/abs/2512.17437v1) use Teichmüller TQFT, and [Kalfagianni, Marasinghe and Wong](https://arxiv.org/abs/2612.03121v1) study Turaev–Viro asymptotics. See [prior-work.md](prior-work.md) for the automated search record.

Run the exact finite consistency checks with Python 3.

```sh
python3 -E -B -O experiments/colored-jones-cable-growth-rates/verify.py
python3 -E -B -O experiments/colored-jones-cable-growth-rates/verify_phase_trace.py
```

The first verifier uses integer polynomial arithmetic in cyclotomic quotients. It compares the differentiated generic cabling identity with the short and long terms, and checks the coprime multipliers and the phase formula in (7). The options `--control reverse-long-sign` and `--control reverse-phase` each change one of these formulas and must exit with status 1.

The second verifier obtains the phases from the signed color progression and sums the squared absolute values over the primitive roots. This trace is a nonnegative integer and vanishes exactly when the phase sum vanishes. The option `--omit-endpoint` removes one endpoint weight and must exit with status 1. The limiting and nonvanishing arguments above apply for arbitrary fixed windings.
