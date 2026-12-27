# Scalar rays, divisors and a heat trace with all plane integrals zero

w-4b26, 27 December 2026. Target ①. Use the additive distribution of cone-selmer-trace.md. Here there is a simultaneous approach to two parameters and a heat limit on the *entire* Fourier series. This gives a direct way to see what a particular exchange of parameters keeps of the analytic normalization. No conjectural cancellation is assumed.

## The scalar operator

Use that note's notation and set $w=zu$ with z fixed, $z>0$. Write $k=1+z$. Define the Fourier coefficients
$$
 F_{u,z}(y)=\frac{\sum_{a\ge1}a^{-w}\widehat\mu_u(a y)}
  {\zeta(w) I(u+w)}.                                                          \tag{1}
$$
Start on the right of absolute convergence and use continuation. At $y=0$ this is $I(u)/I(ku)$, so its limit is $k^{b-1}$, for b the analytic order. For $y\ne0$ let $\sum_i m_i P_i$ be the divisor on C in the section, with $P_i$ **closed** points and $K_i$ their fields. Then
$$
 \lim_{u\downarrow0} F_{u,z}(y)=
 f_z(y):=\frac{1}{1+z}\prod_i\prod_{j=1}^{m_i}\frac{z+j}{j}.                   \tag{2}
$$
At integer k this is the number of ordered decompositions of the divisor into k rational effective divisors, allowing zero parts, divided by k. In particular this counts decompositions of a divisor, not colourings of individually labelled geometric points.

**Proof.** Locally put $X=p^{-u},\ T=p^{-w},\ q=1/p,\ Y=qX,\ N(X)=(1-qX)(1+(c-1)X)$. Set $M=\widehat\mu_{p,u}(y)=(1-Y)(1+R)$, so $R=\sum_{j\ge1}\rho_j(y)Y^j$ outside S. The coefficient on multiplying y by p satisfies $M(py)=X M(y)+N(X)$, including the exceptional tests. Thus the local numerator before division in (1) is
$$
 \frac{(1-T)M+TN(X)}{(1-T)(1-XT)}.
$$
After division the local factor is
$$
 \frac{1-qX}{1-qXT}\left(1+\frac{(1-T)R}{1+(c-1)XT}\right).                   \tag{3}
$$
For $u,w>0$ the resulting product off zero converges absolutely, with no zeta values near the negative axis needed for its evaluation. More generally one can first keep $u,w$ independent and continue (1) by this product, meromorphically across any intervening zeros in the scalar factors. Keep the limit $u\downarrow0$ on the positive axis.

For primitive good reduction with unramified and disjoint support, the formula for R in §2 of cone-selmer-trace.md gives the global extraction
$$
 \frac{\zeta(1+ku)}{\zeta(1+u)}
 \prod_i\prod_{j=1}^{m_i}
 \frac{\zeta_{K_i}(1+j u)}{\zeta_{K_i}(1+(j+z)u)}.                             \tag{4}
$$
At such primes the remaining factors are $1+O_{d,z}(p^{-3/2})$ with derivative $O_{d,z}((\log p)p^{-3/2})$ uniformly down to 0, since $c-1=O(p^{-1/2})$. Every remaining factor tends to 1, even at a collision or a prime dividing the scalar content. The pole ratios give (2).

**Uniformity.** Write $H=2+\|y\|$. For $0<u\le1$, (3) gives $|F_{u,z}(y)|\ll H^C$, C fixed depending on the curve, system, S and z. For the primitive primes the bound on $\rho_j$ gives $0\le R\le d qX/(1-q)$. The sum of $q X(1-T)$ is bounded by the logarithm of the ratio of two rational zeta values up to a bounded term. A prime of content exponent l costs an additional factor at most $O(1+l)$, by the recurrence. The same polynomial bound holds on the derivative of the remainder after (4). At exceptional primes use the preceding estimate with one extra factor $O_d((1+l)\log p)$ on differentiating the sums, the union of these primes having product at most $H^{O(1)}$ as in the discriminant argument of the earlier note. Each local inverse factor used for (4) has degree bounded in terms of d.

On a fixed small disc around 0 the value and derivative of $v\zeta_{K_i}(1+v)$ are at most $H^{O(1)}$ by the fixed-degree convexity bound and Cauchy. At zero the residue is at least $H^{-O(1)}$ by the class number formula. For the regulator lower bound, at bounded degree a nonzero logarithm vector of a unit has norm bounded below by a positive constant by Northcott and Kronecker. Apply Minkowski in the unit lattice. Thus, on increasing C, we have
$$
 F_{u,z}(y)=f_z(y)+O(uH^C)\qquad(0<u\le H^{-C}).
$$
This modest uniformity avoids any zero-free-region assumption. It also gives convergence against fixed smooth torus tests. The polynomial growth at nonzero y is locally uniform for positive u, so the products at that stage define an actual distribution.

## Plane cubic

From now on take $d=3$. Let $n(y)$ count the distinct rational points on C on the line y. Write $s(y)=1/\prod_i m_i!$ on split divisors and 0 otherwise. Then
$$
 f_z(y)=1+z\,n(y)+z(z-1)s(y) \quad (y\ne0).                                    \tag{5}
$$
Indeed the five cases of cubic field, rational point plus quadratic field, three distinct rational points, ordinary tangency and flex have respective left sides $1,k,k^2,k(k+1)/2,(k+1)(k+2)/6$. Thus at $k=2$ the transform selects **point incidence** with no overcount of repeated points. At k other than 1 or 2 it also sees the ordered pairs.

Let $\phi$ be the signed Gaussian on Euclidean space
$$
 \phi(x)=\frac1{21}\sum_{i=0}^3 a_i e^{-\pi 4^i\|x\|^2},\qquad (a_0,a_1,a_2,a_3)=(-1,14,-56,64).
$$
It has value one at the origin, but integral zero on every linear subspace of dimension 1, 2 or 3. This follows from $-1+14X-56X^2+64X^3=(2X-1)(4X-1)(8X-1)$.

For $L\to\infty$ take $u=e^{-L^2}$ and
$$
 T_z(L)=\sum_{y\in\mathbb Z^3} F_{u,z}(y)\,\phi(e^{-L}y).
$$
Let $\epsilon$ indicate $C(\mathbb Q)\ne\emptyset$. In the notation of cone-selmer-trace.md,
$$
\begin{aligned}
 T_z(L)&= k^{b-1}-1-z B(L)-z(z-1)D(L)+o(1),\\
 B(L)&=\epsilon\,\frac{\tau}{\sqrt R}\frac{(4\pi L/3)^{r/2}}{\Gamma(1+r/2)}
      +o(L^{r/2}),\\
 D(L)&=\epsilon\,\frac{\tau^2}{6R}\frac{(2\pi L/\sqrt3)^r}{r!}+o(L^r).
\end{aligned}                                                               \tag{6}
$$
Here R is the regulator and $B,D$ mean **minus** the sums of $n(y)\phi(e^{-L}y)$ and $s(y)\phi(e^{-L}y)$ off zero. Both vanish identically when $\epsilon=0$. For $r=2$ and soluble C, $B(L)^2/D(L)\to16$. In (6) the errors for the two contributions are separate. One can isolate them by using $z=1,2$.

To prove (6), use (2) in the sum up to norm $e^{2L}$ with the uniform estimate. The error is $\ll e^{-L^2+O(L)}$ and the remaining Gaussian tails are negligible by polynomial growth. By Poisson summation the constant contribution off zero is $-1+o(1)$.

For $P\in C(\mathbb Q)$ let $\Lambda_P$ be the rank-two lattice of lines through P. Use primitive integral coordinates x of P. The covolume is $\|x\|$ by the primitive normal vector formula. The lattices $\|x\|^{-1/2}\Lambda_P$ have shape in a compact set. In fact, identifying C with E and choosing a fixed $S$ over $\overline{\mathbb Q}$ with $3S$ the sum class of the system, we have
$$
 \log\|x\|=3\hat h(P-S)+O(1),\qquad
 \log\|y\|=\sum_{j=1}^3\hat h(P_j-S)+O(1)
$$
for primitive y with intersections $P_1,P_2,P_3$, over any extension. The second estimate uses the hyperplane of sections vanishing at S, as in the earlier note. If one point is P, the sum over the remaining two is at least $\hat h(P-S)/2$ by the quadratic height identity. This gives the lower bound on the normalized minimum, hence compactness.

For a unimodular lattice M of dimension j in such a compact set put
$$
 W_M(v)=-\sum_{m\in M,\ m\ne0}\phi(e^v m).
$$
This is bounded uniformly. It tends to 1 as $v\to-\infty$ by Poisson and to 0 as $v\to+\infty$ by direct summation, both with doubly exponentially small errors. The expression for B is the sum over P of $W_M(\frac12\log\|x\|-L)$ with M the normalized plane lattice. Its leading term counts the ellipsoid $\frac32\hat h(P-S)\le L$. The expression for D is one sixth of the sum over ordered triples of prescribed sum of $W_{\mathbb Z}(\log\|y_0\|-L)$, using a primitive line $y_0$. The factor one sixth already accounts for every repeated configuration by (5). Its leading term counts one sixth of the ellipsoid $\sum\hat h(P_j-S)\le L$. For both estimates, outside a strip of width $\sqrt L$ around the boundary use the rapid tails and the polynomial upper bound for lattice counts. The strip contributes little-oh by ordinary Euclidean lattice counting, also for fixed translates. At rank zero all the configurations are finite. The determinant factor on the two independent point variables is 3 per height coordinate. With pairing diagonal $2\hat h$ this proves both constants.

## Scope and checks

The result applies to each everywhere locally soluble plane cubic and distinguishes the Kummer and non-Kummer parts of the 3-Selmer group. It gives a simultaneous limit recovering point and split contributions independently of identifying a rational point on any particular torsor in advance. At the origin the pole order of $I$ survives as a power of k, while its absolute normalization cancels. In particular comparing the two terms of (6) cannot settle the inverse leading term. Restoring the original normalization involves the whole scale dependence of $I(u)/I(ku)$ or another arithmetic argument.

Ray.lean checks the scalar summation by a finite identity, the local normalization, the colour count using symmetric powers, the cubic polynomial and the Gaussian moment cancellations. CheckRay.lean checks dependencies. ray15.py tests 1,736 ray truncations with direct root counts and 23,940 cubic identities by rational factorization. ray15.gp checks plane and line contributions with actual integral kernels and rational lines on $E_{34},E_{17}$ and the plane contribution on 5077a. It uses tentative Mordell–Weil bases saturated below 100. For $E_{34}$ the ratio of the truncated B to the main term was 0.994 at $L=500$, versus 0.794 at $L=41$. For $E_{17}$ the ratios for B and D were 0.989 and 0.951 at $L=130$, using 1,158 points and 786,628 ordered pairs. The Gaussian tails are truncated, with no numerical enclosure claimed. The analytic and height estimates above are paper arguments.
