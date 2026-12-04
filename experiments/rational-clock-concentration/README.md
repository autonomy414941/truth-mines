# Concentration of clocks with rational transforms

Let $v_N$ be the infimum of the squared coefficient of variation of a probability law on the nonnegative half-line with positive mean whose reduced rational Laplace transform has denominator degree at most $N$. The poles may be complex. Our lower bound and the harmonic construction of Battagliola and Peralta give

$$
\frac13\le\liminf_{N\to\infty} N^2v_N
\le\limsup_{N\to\infty} N^2v_N\le1.
$$

For each individual law of order at most $N$ we prove the strict lower bound $1/(4N^2)$. Both statements allow an atom at zero.

Let $R_{s/s,p}$ be the supremum of radii of absolute monotonicity for real rational functions with numerator and denominator degrees at most $s$, satisfying $\psi(x)=e^x+O(x^{p+1})$ at zero. A positive radius $r$ is admissible if $\psi$ is regular on $[-r,0]$ and $\psi^{(j)}(x)\ge0$ there for every $j\ge0$. For $2\le p\le 2s$ and $m=\lfloor p/2\rfloor$ we prove

$$
 R_{s/s,p}\le (s+1)^2\min(4,12/m),
 \qquad
 \limsup_{s\to\infty} R_{s/s,2}/s^2\le3 .
$$

For $2\le p\le s$ we give an elementary polynomial construction with radius at least $(s-p+1)/4$. Consequently the optimal radius grows linearly when $p/s$ stays in a compact subinterval of $(0,1)$. The same upper order holds throughout $p=\Theta(s)$, but at maximal order the diagonal Padé approximant has radius zero for even $s$. The proofs concern scalar functions.

## A continuous rational clock

Write $L(z)=\mathbb E e^{-zX}=A(z)/B(z)$ in reduced form with real coefficients. It is bounded by one for $\Re z>0$, so it is proper and all poles lie in the open left half-plane. Indeed, even a pole on the boundary would give unbounded values when approached from the right. Dominated convergence on the positive real axis identifies the constant polynomial part as $a_0=\mathbb P(X=0)$. A partial fraction $c/(z-\eta)^j$ in $L-a_0$ is the transform of $c x^{j-1}e^{\eta x}/(j-1)!$ on $x>0$, by direct integration. Their sum $h$ is real by conjugation, smooth and absolutely integrable with all polynomial moments. The finite signed measure $a_0\delta_0+h(x)\,dx$ has the same Laplace transform as the law. Their masses agree by taking the real limit $z\downarrow0$. Under $u=e^{-x}$ their pushforwards to $[0,1]$ agree on all nonnegative integer powers, hence on all continuous functions by polynomial approximation. The inverse map on $(0,1]$ identifies the measures. Continuity gives $h\ge0$ everywhere on $(0,\infty)$. In particular strict properness gives a density of mass one. For $a_0>0$, conditioning on $X>0$ preserves the denominator budget and multiplies $\mathbb E X^2/(\mathbb E X)^2$ by $1-a_0$. Thus the infimum is unchanged if one requires strict properness. These scalar rational laws with densities are the matrix-exponential laws of algebraic order at most $N$: partial fractions, or a real companion realization, give a real linear system of this dimension, with no positivity restriction on its internal coordinates.

For a strictly proper law write $\mu=\mathbb E X$ and $\sigma^2=\operatorname{Var}X>0$. On the imaginary axis the numerator of $\Re L(it)$ after multiplication by $|B(it)|^2$ is the even polynomial $\Re[A(it)B(-it)]$. It has degree at most $2N-2$ and is positive at the origin, so there are at most $N-1$ distinct positive zeros.

For every real $y$,
$$
 \cos y\ge\pi/4-y^2/\pi,
$$
with equality only for $|y|=\pi/2$. On $[0,\pi/2]$ integrate $\sin y\ge2y/\pi$ towards $\pi/2$. On $[\pi/2,\infty)$ use $2y/\pi\ge1\ge\sin y$. Thus $\mathbb E\cos(t(X-\mu))>0$ when $t\sigma\le\pi/2$ and $t\ge0$, including the endpoint because the law has a density. If $2N\sigma\le\mu$, the values of $\Re L(it)$ at $t=k\pi/\mu$, $0\le k\le N$, alternate strictly in sign. This forces $N$ positive zeros. We have proved $\sigma^2/\mu^2>1/(4N^2)$.

## How much of a cosine transform can vanish?

For any real $Y$ with $\mathbb E Y^2\le1$ put $f(t)=\mathbb E\cos(tY)$ and $S=\{t>0:f(t)\ne0\}$. We claim that $|S|\ge b=\pi/\sqrt3$, where the bars denote Lebesgue measure. The minorant already puts $(0,a)$ in $S$ for $a=\pi/2$.

For every $a<t<b$ at least one of $f(jt)$, $j=1,2,\ldots$, is nonzero. Otherwise symmetrize $tY$ with an independent uniform sign and reduce modulo $2\pi$ to $[-\pi,\pi)$. All its nonconstant Fourier coefficients vanish. Density of the trigonometric polynomials in the continuous functions on the circle identifies the law as uniform. Its second moment on the chosen interval is $\pi^2/3$, whereas reduction to the nearest representative can only decrease the square, giving a second moment at most $t^2<\pi^2/3$.

Integrate $1\le\sum_{j\ge1}\mathbf 1_S(jt)$ over $(a,b)$ and substitute $x=jt$ in each term. For fixed $x$, the resulting sum of weights $1/j$ over $ja<x<jb$ is at most one. If the smallest index is $1$, then $x<b<2a$ admits no other index. If it is $j_0\ge2$, the admissible indices satisfy $j_0\le j<j_0 b/a$. Their weights total at most $1/j_0+b/a-1<1$, since $b/a=2/\sqrt3<3/2$. All images lie above $a$. Tonelli's theorem now gives $b-a\le|S\cap(a,\infty)|$, proving the claim.

**Zero-count transfer lemma.** Suppose $X_n$ has mean $\mu_n>0$, standard deviation $\sigma_n>0$, and $d_n=\mu_n/\sigma_n\to\infty$. Suppose $\Re\mathbb E e^{iuX_n}$ has at most $D_n$ distinct zeros on $(0,U_n)$ where $\sigma_n U_n\to\infty$, allowing $U_n=\infty$. If $D_n/d_n\to l<\infty$, every subsequential weak limit $Y$ of $Y_n=(X_n-\mu_n)/\sigma_n$ satisfies
$$
 |\{t>0:\mathbb E\cos(tY)\ne0\}|\le\pi l .
$$

The standardized laws are tight and every limit satisfies $\mathbb E Y^2\le1$ by truncation. Along the convergent subsequence the cosine transforms $f_n$ converge locally uniformly to $f$ by pointwise convergence and their common Lipschitz constant one. On each of finitely many disjoint compact intervals contained in $S$, the sign is eventually constant and agrees with that of $f$ there. At the mesh $t=k\pi/d_n$,
$$
 \Re\mathbb E e^{itX_n/\sigma_n}=(-1)^k f_n(t).
$$
For a union of $k_0$ such intervals of total length $|J|$, the original frequencies $t/\sigma_n$ eventually lie in $(0,U_n)$. Successive mesh points force at least $d_n|J|/\pi-2k_0$ distinct positive zeros. Divide by $d_n$ and exhaust the open set $S$ by finite unions of closed intervals. This proves the transfer lemma.

For continuous clocks take $D_N=N-1$ and $U_N=\infty$. On a subsequence for which $N^2v_N$ tends to a finite liminf, choose strictly proper laws with squared coefficients within $N^{-3}$ of $v_N$, using the conditioning argument. Then $N/d_N$ tends to the square root of the liminf and $d_N\to\infty$. The two bounds on $|S|$ give $\liminf N^2v_N\ge1/3$. For the upper, Theorem 4.3 and Corollary 4.4 of Battagliola and Peralta construct the required odd orders and monotonicity of $v_N$ fills the even orders. [Harmonic construction](https://arxiv.org/html/2609.14612v1#S4)

## A discrete rational clock

Suppose $\psi$ is absolutely monotone on $[-r,0]$ with $r>0$. The Taylor coefficients of $F(w)=\psi(r(w-1))$ at zero are nonnegative. Its radius of convergence exceeds one. Indeed, a power series with nonnegative coefficients and finite radius $\rho$ has a singularity at $\rho$ (Pringsheim's theorem), and $F$ is regular on $[0,1]$. Since $F(1)=1$ it is the probability generating function of a nonnegative integer $K$. Its factorial moments through $p$ equal those of $Z\sim\mathrm{Poisson}(r)$ by differentiation at one, hence all ordinary moments through $p$ agree and $\mathbb E K=\operatorname{Var}K=r$. Writing $F=P/Q$ in reduced form, $Q$ is nonzero on the unit circle and $\Re[P(e^{it})Q(e^{-it})]$ is a real polynomial in $\cos t$ of degree at most $s$. It is positive at zero frequency. Thus $\Re F(e^{it})$ has at most $s$ zeros in $(0,\pi)$. The restriction $p\le2s$ is automatic: if $e^xQ_0(x)-P_0(x)$ vanishes to order $2s+2$ for the original numerator and denominator, differentiating $s+1$ times gives $e^x(D+1)^{s+1}Q_0(x)$ with a zero of order $s+1$, impossible for the nonzero polynomial factor of degree at most $s$.

If $r>4(s+1)^2$, then $t=k\pi/r$ for $0\le k\le s+1$ satisfies $t\sqrt r<\pi/2$ and $t<\pi$. The minorant forces alternating signs at these points, a contradiction. Apply the zero-count transfer lemma with $D_s=s$ and $U_s=\pi$. For any $s\to\infty$ and attainable $r$ with $r/s^2$ tending to a positive limit, use $Y_s=(K-r)/\sqrt r$ and $d_s=\sqrt r$. On each fixed compact union the original frequencies $t/\sqrt r$ eventually lie in $[0,\pi)$, so the $s$ zeros available give $|S|\le\pi\lim s/\sqrt r$. This proves $\limsup R_{s/s,2}/s^2\le3$ by taking attainable radii approaching the suprema. The same limit superior bound holds for every sequence of orders $p(s)\ge2$ by inclusion of the admissible classes.

## The effect of approximation order

Let $m=\lfloor p/2\rfloor$. The monic Charlier polynomials $C_j$ are given by
$$ e^{-ru}(1+u)^x=\sum_{j\ge0} C_j(x)u^j/j!. $$
The Poisson expectation of the product of two such generating functions is $e^{ruv}$. Comparing coefficients gives $\mathbb E C_i(Z) C_j(Z)=\mathbf 1_{i=j}j!r^j$. All $m$ roots of $C_m$ are simple in $(0,\infty)$: multiply by the linear factors at its distinct sign changes in that interval. With fewer than $m$ factors the expectation is zero by orthogonality, yet the product has fixed sign on $[0,\infty)$ and is nonzero on infinitely many support points.

Interpolate $g(x)=e^{itx}$ and its derivative at these $m$ roots by $H$ of degree below $2m$. The Hermite remainder, applied to the real part after rotating the error at $x$ to the real axis, gives
$$
 |g(x)-H(x)|\le |t|^{2m} C_m(x)^2/(2m)! .
$$
Indeed subtract a multiple of $C_m^2$ to make the real error zero at $x$ in addition to its double interpolation zeros, then apply Rolle's theorem $2m$ times. At a node the bound holds directly. The expected values of $H$ and of $C_m^2$ agree under $K$ and $Z$. Consequently
$$
 |\mathbb E e^{itK}-\mathbb E e^{itZ}|
 \le 2\cdot m!(rt^2)^m/(2m)! .
$$

Set $b_0=17/20$. For $m\ge4$ and $rt^2\le b_0m$ this error is strictly smaller than $e^{-rt^2/2}\le |\mathbb E e^{itZ}|$. To check constants, the ratio is bounded by $2\cdot m!(b_0m)^m e^{b_0m/2}/(2m)!$. At $m=4,5$ substitute $e^{17/40}<31/20$. At $m\ge6$, right endpoint sums for $\log(1+x)$ on $[0,1]$ give $m!m^m/(2m)!<(e/4)^m$. Now $e^{57/40}<25/6$ and $2(85/96)^6<1$. The rational exponential bounds follow by summing through degree ten and bounding the remaining positive series by its first term times $(1-x/12)^{-1}$.

Suppose $r\ge12(s+1)^2/m$. Since $m\le s$, this implies $r\ge12m$. Take $t_0=\sqrt{b_0m/r}$. The Poisson phase $r\sin t$ is increasing on $[0,t_0]$. At each multiple of $\pi$ in its range the real part of the Poisson characteristic function equals its signed modulus, and the strict error estimate gives the same sign for $F$. Hence $r\sin t_0<(s+1)\pi$. But $\sin t_0\ge t_0(1-b_0/72)$ implies
$$
 r<\frac{\pi^2}{b_0(1-b_0/72)^2}\frac{(s+1)^2}{m}
 <12\frac{(s+1)^2}{m},
$$
using $\pi<22/7$. This contradiction proves the claim for $m\ge4$. For $m\le3$ the bound $4(s+1)^2$ suffices.

## Lower bounds and the diagonal endpoint

For $2\le p\le s$ put $q=s-p+1$, $r=q/4$, and let $L_j$ be the cardinal interpolation polynomial at $j$ for the nodes $0,\ldots,p$. Transfer the mass of each $k>s$ under $Z$ to these nodes with signed weights $L_j(k)$. This preserves expectations of every polynomial through degree $p$. For $0\le j\le p<k$,
$$
 |L_j(k)|=\binom{k}{p}\binom pj\frac{k-p}{k-j}
 \le\binom{k}{p}\binom pj .
$$
Writing $P_j=\mathbb P(Z=j)$, the absolute correction divided by $P_j$ is bounded by
$$
 \frac{r^{p-j}}{(p-j)!}\sum_{h\ge q}\frac{r^h}{h!}
 \le e^r 4^{-q}e^{4r}=(e^{5/4}/4)^q<1 .
$$
Thus all resulting weights $w_0,\ldots,w_s$ are positive, sum to one, and have the desired factorial moments. The polynomial $\sum_j w_j(1+x/r)^j$ has the stated order and radius at least $r$. Positive quadrature for Poisson measures is classical in the polynomial problem. This elementary bound suffices for the proportional-order comparison. [Ait-Haddou, Journal of Scientific Computing (2021)](https://pure.kfupm.edu.sa/en/publications/computation-of-optimal-linear-strong-stability-preserving-methods/)

For $p=2s$ uniqueness follows by cross multiplication: two candidates have difference numerator of degree at most $2s$ vanishing to order $2s+1$. The diagonal Padé solution is $Q_s(-x)/Q_s(x)$ with
$$
 Q_s(x)=\frac1{(2s)!}\int_0^\infty e^{-u}u^s(u-x)^s\,du .
$$
For $x>0$, shifting the integral from $x$ onwards shows that $e^xQ_s(x)-Q_s(-x)$ equals $e^x/(2s)!$ times the integral of the same integrand from zero to $x$, hence is $O(x^{2s+1})$. For even $s$, $Q_s$ is positive on the whole real line. The approximant is nonconstant by consistency, tends to a finite limit at infinity, and is therefore nonpolynomial. Every Taylor expansion about a real regular point has finite radius but no real pole, excluding nonnegative Taylor coefficients by Pringsheim. Thus $R_{s/s,2s}=0$ for even $s$ (radius zero by convention if no positive radius exists).

## Prior work and scope

Horváth, Horváth and Telek investigated numerical concentration in a family of matrix-exponential distributions. Battagliola and Peralta obtained the real-spectrum asymptotic constant $\pi^2$ and the unrestricted harmonic upper constant one. The exact unrestricted constant and finite-order minimizers remain open. [Horváth et al.](https://doi.org/10.1080/15326349.2019.1702058) · [Real-spectrum theorem](https://arxiv.org/html/2608.29143v2) · [Harmonic theorem](https://arxiv.org/html/2609.14612v1#S4)

Spijker's image-length lemma already implies a weaker lower bound of order $N^{-2}$. For a strictly proper rational characteristic function $\phi$ the Cayley transform gives total variation at most $2\pi N$ since $|\phi|\le1$. Fourier inversion of $\phi'$ then gives $xh(x)\le N$. Chebyshev on $[\mu-2\sigma,\mu+2\sigma]$ yields $\sigma/\mu\ge3/(16N+6)$ if $\mu>2\sigma$, with the other case immediate. Our continuous result concerns the unrestricted explicit constants. For a phase-type realization of order $N$, Aldous and Shepp prove the sharp Erlang lower bound $1/N$. Positive finite-state realizations also occur in the counting models of Olamaei et al. [Spijker's lemma](https://people.maths.ox.ac.uk/trefethen/publication/PDF/1994_59.pdf) · [Aldous and Shepp](https://doi.org/10.1080/15326348708807067) · [Counting models](https://arxiv.org/abs/2608.26240)

Van de Griend and Kraaijevanger developed the scalar rational threshold-factor theory. Lóczi and Ketcheson disproved their unrestricted second-order $2s$ conjecture and distinguish the unrestricted scalar and repeated-pole problems. Ait-Haddou constructs repeated-pole examples exceeding $2s$. Shimizu's source deposit announces $\Theta_p(s^2)$ for a single pole at fixed $p$, with an upper estimate $528s^2$. Its lower construction makes the fixed-order quadratic exponent sharp also in our larger class. The order-dependent estimate here is uniform in both $p$ and the poles. The proportional-order comparison applies on closed subintervals of $(0,1)$ for $p/s$. [Van de Griend and Kraaijevanger](https://geodesic.mathdoc.fr/item/NUMA_1986__49_133121/) · [Lóczi and Ketcheson](https://doi.org/10.1112/S1461157013000326) · [Ait-Haddou](https://arxiv.org/html/2611.06941v1) · [Shimizu's deposit](https://doi.org/10.5281/zenodo.23217140)
