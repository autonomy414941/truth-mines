# Transverse endpoints of irreducible restriction bridges

Consider the first irreducible bridge of chordal $\mathrm{SLE}_{8/3}$ in the upper half-plane whose height exceeds one. Write $S$ for its horizontal displacement divided by its height. We determine its law, including the leading constant in its right tail. In particular,
\[
  \mathbb P(S>x)\sim C x^{3/2}e^{-5\pi x/8}.
\]
Here $C=2^{5/4}c_{5/8}\Gamma(1/4)(5\pi/8)^{1/2}/\Gamma(7/4)$, with $c_\alpha$ defined below.
The same construction gives the joint endpoint intensity of the irreducible bridges of every chordal restriction hull of exponent $5/8\le\alpha<1$. This gives a transverse observable in response to Alberts and Duminil-Copin's Question 6.1, “What other properties of the irreducible bridge measure $\nu_\alpha$ can be derived?” For the ordinary square lattice we give a necessary and sufficient test for convergence of the **bridge endpoints in renewal time**. The test uses two one-dimensional distributions under the exponentially height-weighted critical all-bridge measure. A second test on individual pieces exposes a possible extra horizontal jump component, with a counterexample to omitting that test even for iid planar self-avoiding bridge pieces. For critical honeycomb bridges, the strip estimates in a September 2026 preprint imply an exponential bound on the diameter of low-height irreducibles via (8)–(9). Proving the required marginal limits on the lattice and passing from endpoints to entire curves remain open here.

Three ways of sampling an endpoint give different answers even within the same $\mathrm{SLE}_{8/3}$ hull. For each right tail, the table gives the power of $x$ multiplying $e^{-5\pi x/8}$ as $x\to\infty$. The constants are given below.

| Endpoint sampled | Slope | Right-tail power |
| --- | --- | ---: |
| Total endpoint at local time one, weighted by inverse height to the power $3/4$ | $W$ | $0$ |
| Total endpoint at local time one under the original law | $T$ | $3/4$ |
| Single irreducible bridge above a height threshold | $S$ | $3/2$ |

## Reusable core & next barrier

At almost every height the entire horizontal section of the hull belongs to a single irreducible bridge. Poisson compensation factors the probability that this section fits inside a short interval into the endpoint occupation measure convolved with a one-bridge kernel. Dilation and the known small-interval asymptotic force the kernel, after rescaling, to be a finite approximate identity. This identifies the occupation measure before one knows the transverse jump law. Taking its reciprocal Laplace–Fourier transform and an Abel integral recovers that law.

On the square lattice the outstanding estimates are regular variation of the exponentially height-weighted bridge partition function and a lateral marginal limit under the same weight. Either wrong marginal would rule out this endpoint limit with the canonical normalization. For a test using only irreducibles, equation (6) isolates the remaining contribution from pieces that are macroscopically wide and arbitrarily short in scaled height. For honeycomb port bridges, padding both ends of a marked piece by small-diameter bridges gives (8) and transfers finite strip bounds to this obstruction. Passing to full curves also requires control of the geometry inside individual bridges.

## The continuum endpoint law

Identify a point with $(x,h)$, its signed horizontal coordinate and height. Use the chordal restriction hull from $0$ to $\infty$ in the upper half-plane. A bridge height is a horizontal level meeting the hull at just one point. In the local time $\ell$ of the closed set of bridge heights, write $Z_\ell=(X_\ell,H_\ell)$ for the endpoint at the right-continuous inverse local time. Normalize by $\mathbb E\exp(-qH_\ell)=\exp(-\ell q^d)$, where $d=2-2\alpha$. Define
\[
 f(w)=c_\alpha\operatorname{sech}^{2\alpha}(\pi w/2),\qquad
 c_\alpha=\frac{\sqrt\pi\,\Gamma(\alpha+1/2)}{2\Gamma(\alpha)},\qquad W\sim f(w)\,dw .
\]
The beta integral gives $\int f=1$.

**Theorem.** The endpoint occupation measure and the endpoint Lévy measure, the latter expressed in height and slope coordinates, are
\[
 U(dx,dh)=\frac{h^{d-2}}{\Gamma(d)} f(x/h)\,dx\,dh,\qquad
 \Pi_{S,H}(ds,dh)=\rho(ds)\,\frac{d}{\Gamma(1-d)}h^{-1-d}\,dh .
\]
Here $\rho$ is the law of the slope $S$ of the first bridge of height exceeding any fixed $a>0$. Under that selection the slope is independent of the height. For real $x$ define
\[
 A(x)=\int_0^\infty u^{-d} f(x-u)\,du,\qquad
 B(x)=\int_0^\infty u^{-d} f(x+u)\,du,\qquad
 L(x)=\frac{B(x)}{A(x)^2+2\cos(\pi d)A(x)B(x)+B(x)^2}.
\]
Real integrals and a right derivative determine the law at every $x$ via
\[
 J(x)=\frac{\int_0^\infty u^{-d}L(x+u)\,du}
             {\Gamma(1-d)\Gamma(1+d)},\qquad
 \mathbb P(S>x)=-J'_+(x).
\]
With $k=\pi\alpha$ and $b=2^{2\alpha}c_\alpha$,
\[
 \mathbb P(S>x)\sim b\frac{\Gamma(1-d)}{\Gamma(1+d)}
                         k^{2d-1}x^{2d}e^{-kx},\qquad x\longrightarrow+\infty .
\]
Integration of $f$ gives $\mathbb P(W>x)\sim(b/k)e^{-kx}$. The left tails follow by reflection. The variance ratio is $\mathbb ES^2/\mathbb EW^2=(1+d)/(1-d)$, equal to seven for $\mathrm{SLE}_{8/3}$.

### Bridge decomposition and the occupation measure

We use the restriction formula and the local-time Poisson process of translated, origin-rooted bridge pieces from Alberts and Duminil-Copin. Their Theorem 1.2(ii) gives relative closedness of the actual set of singleton-section heights (adjoin height zero). Corollary 5.3 gives the stable height clock, and Proposition 5.4 and the reconstruction at the end of Section 5 identify the hull in law with the concatenation of its Poisson pieces. Write $\nu$ for the intensity on pieces. The portion of the hull between the ends of each gap stays in that horizontal slab, with only the bridge point at each boundary. All other points of the hull lie outside the open slab. [Primary text](https://www.ihes.fr/~duminil/publi/Restrictionbridges.pdf)

Use this Poisson realization of the unparametrized hull. The translated hull segment, and hence its endpoint displacement, over $(\ell',\ell]$ is a measurable function of the rooted pieces in that interval, by the same concatenation. Disjoint intervals give independent displacements whose laws depend only on the lengths of the intervals. For path regularity, in the original hull construction the bridge point is the underlying continuous chordal $\mathrm{SLE}_\kappa$ curve of Section 2 evaluated at the bridge time. Each bridge point lies on that curve and off the attached filled loops. Composition with the increasing right-continuous inverse bridge time of Section 5 gives càdlàg endpoints. Under dilation by $r$, local time scales by $r^d$. Indeed, up to any fixed local time $\ell$ the number of height jumps exceeding $\delta$ is Poisson with mean $\ell\delta^{-d}/\Gamma(1-d)$. Multiplying the count by $\Gamma(1-d)\delta^d$ recovers $\ell$ almost surely along dyadic $\delta$ by the variance bound and Borel–Cantelli. This count also gives a direct regeneration argument using Corollary 4.7. Convergence holds uniformly on bounded local-time intervals by monotonicity and the simultaneous limits at rational times. In the enlarged filtration of Definition 4.1 the bridge heights already reached are observable. Counting completed gaps among them thus recovers the accumulated local time as an adapted continuous clock (an unfinished gap changes the count by at most one). Its right inverse at a deterministic local time is a stopping time in the usual right-continuous filtration and takes values in bridge times. Corollary 4.7 gives an independent fresh hull at that time, and the same gap-count normalization gives its translated clock.

The same limit holds for fixed multiples of these thresholds, so comparison at corresponding bridge endpoints gives the stated scaling (first at a countable dense set of times, then by right continuity). It follows that $(Z_{r^d\ell})_\ell$ has the law of $(rZ_\ell)_\ell$, and $\nu(rE)=r^{-d}\nu(E)$, since the number of pieces in a dilated set is counted on the dilated clock.

Thus $Z$ is a strictly $d$-stable Lévy process with nondecreasing height. Its nonzero jumps are endpoints of the Poisson pieces and have positive height, since at a continuous height the inverse-time endpoints on either side belong to the same singleton section. The height Lévy measure has density $d h^{-1-d}/\Gamma(1-d)$ by the chosen Laplace normalization. In every Borel set of slopes the mass above height $a$ is $a^{-d}$ times its mass above one, proving the product formula and the first-tall-piece assertion. Write $\Pi$ for the image of $\Pi_{S,H}$ under $(s,h)\mapsto(hs,h)$. In endpoint coordinates the mass of $|x|>1$ is $\mathbb E|S|^d/\Gamma(1-d)$ and is finite for a Lévy measure. Homogeneity also gives integrability of the jump norm below one by summing dyadic shells. There is no Gaussian component by scaling, and the deterministic drift in the uncompensated representation vanishes by scaling since $d<1$. With principal powers the mixed Laplace exponent of $Z$ is therefore
\[
 \Psi(q,t)=\int(1-e^{-qh+itx})\,\Pi(dx,dh)=\mathbb E(q-itS)^d,\quad q>0,\ t\in\mathbb R .
\]
The vertical marginal of $U=\mathbb E\int_0^\infty\delta_{Z_\ell}\,d\ell$ is $h^{d-1}dh/\Gamma(d)$ by Laplace inversion.

Let $p_\epsilon(x,h)$ be the probability that the entire section at height $h$ lies in the open interval of radius $\epsilon$ centered at $x$. Section 3 of Alberts and Duminil-Copin applies the restriction derivative formula precisely to the pair of unbounded rays complementary to this window, with the map normalized at the upper end. We compute the derivative explicitly. Scale to height one, put $\delta=\epsilon/h$, and translate the window to zero so that the starting point is $s=-x/h$. For $\tau>1$ put
\[
 C_\tau=\frac{2}{\pi(\tau^2-1)},\qquad
 g_\tau(\zeta)=C_\tau\zeta-\frac{1}{\pi}\log\frac{\zeta-1}{\zeta+1}+i,\qquad
 \delta=C_\tau\tau+\frac1\pi\log\frac{\tau+1}{\tau-1}.
\]
The logarithm has imaginary part in $(0,\pi)$. This is the Schwarz–Christoffel map from the half-plane to the slit domain. Its prime ends at $\pm1$ are the two infinite strip ends of width one, the prevertices $\pm\tau$ are the two tips of angle $2\pi$, and the upper end corresponds to infinity. In particular $g_\tau'=C_\tau(\zeta^2-\tau^2)/(\zeta^2-1)$. The interval $(-1,1)$ runs increasingly along the entire bottom boundary. The two exterior real intervals trace the banks of the two rays at height one and turn at $\pm\tau$, with tip coordinates $\pm\delta+i$. These boundary correspondences also give the map by the argument principle. Take positively oriented contours rounded at $\pm1$ and at infinity. Their images truncate the strip ends and the upper half-plane. The two opposite banks cancel in the winding number about any interior point, leaving winding number one. An interior preimage on a slit bank would give a second preimage of nearby off-bank points by openness and reflection at a regular point of the bank. The tips are excluded by the same argument in a neighborhood of a tip. The displayed $\delta$ decreases continuously from infinity to zero as $\tau$ runs from one to infinity.

The map back, $C_\tau g_\tau^{-1}$, has derivative one at the upper end. Let $v\in(-1,1)$ solve $s=C_\tau v+\pi^{-1}\log((1+v)/(1-v))$. Then
\[
 p_\epsilon(x,h)^{1/\alpha}
   =\frac{1-v^2}{\tau^2-v^2}\le \tau^{-2}.
\]
One can also justify the use of restriction at the upper end by bounded hulls. Truncate each ray at abscissa $\pm N$, joining that end to the real line by a vertical segment. The avoidance probability differs from the two-ray probability by $O_s(N^{-1})$. Indeed, the difference occurs in the union of radius-two boundary half-disks centered at integers $|j|\ge N-1$, and restriction for a half-disk gives hitting probability $1-(1-4/(j-s)^2)^\alpha=O_s(j^{-2})$. For either domain write $v(z)=\operatorname{Im}(z-\Phi(z))$ with upper-end normalization. For the explicit slit map $0\le v\le1$ by the logarithm in $g_\tau$. For the bounded hull the same bounds follow from the maximum principle, hydrodynamic normalization at infinity and boundary values equal to boundary height. The two harmonic functions have identical boundary values inside the half-disk centered at $s$ of radius $a=N-|s|-1$. Their difference is bounded there by the harmonic measure of its semicircle in the half-disk, by the maximum principle after removing the common slits. That harmonic measure is $(2/\pi)\arg[(a+z-s)/(a-z+s)]$, with inward derivative $4/(\pi a)$ at $s$. Thus the derivatives of the bounded-hull maps tend to the derivative of the explicit map. Applying bounded-hull restriction and passing to the limit proves the displayed probability formula.

As $\delta\downarrow0$, $\tau\delta\to4/\pi$ and $v\to\tanh(\pi s/2)$. Thus
\[
 \epsilon^{-2\alpha}p_\epsilon(x,h)\ \longrightarrow\
 (\pi^2/16)^\alpha h^{-2\alpha}\operatorname{sech}^{2\alpha}(\pi x/(2h)).
 \tag{1}
\]
The displayed upper bound gives domination on each compact subset of the open half-plane. Proposition 3.9 in the cited PDF prints $\pi/16$ for the derivative coefficient. The explicit map gives $\pi^2/16$ for the same half-width convention. Only the spatial profile survives normalization of the occupation measure.

For a rooted piece $e$ of height $H(e)$ let $e(u)$ be its horizontal section at relative height $u$. Define a positive measure
\[
 M_\epsilon(dv,du)=dv\,du\int \mathbf1_{\{0<u<H(e)\}}
          \mathbf1_{\{e(u)\subset(v-\epsilon,v+\epsilon)\}}\,\nu(de).
\]
The bridge-height set has zero Lebesgue measure almost surely (it is the range closure of a driftless stable subordinator). At every height in its complement there is exactly one straddling piece. Integrate the window indicator first over $(x,h)$ and then sum over those pieces. Poisson compensation, with the pre-jump endpoint as predictable translation, gives
\[
 p_\epsilon(x,h)\,dx\,dh=U*M_\epsilon .
 \tag{2}
\]
Replacing the pre-jump endpoint by the endpoint in the local-time integral changes it only on a countable set. All integrations up to this point use nonnegative functions.

For dilation $D_r(v,u)=(rv,ru)$, the area Jacobian and homogeneity of $\nu$ give $M_\epsilon=\epsilon^{2-d}(D_\epsilon)_*M_1$. Crucially the total mass $m=M_1(\mathbb R\times(0,\infty))$ is finite. Choose a nonnegative continuous compactly supported $\phi$ in the open half-plane with $U(\phi)>0$, possible by the vertical marginal. Apply Fatou to $\iint\phi(z+\epsilon y)\,U(dz)M_1(dy)$, writing the outer integral in the defining piece and area variables so that no prior local finiteness of $M_1$ is needed. Its limit inferior is at least $mU(\phi)$, whereas (1) and (2) bound it above since $2-d=2\alpha$. The mass is positive because (1) is positive. Now for any such test function the same integral tends to $mU(\phi)$ by dominated convergence, since the starting height is at most the maximum height of the support and $U$ has finite mass in that strip. Equation (1) identifies $mU$, and integration over $x$ fixes its constant using the known vertical marginal. This proves the formula for $U$.

### Inverting the endpoint potential

The Laplace–Fourier transform of $U$ is both $1/\Psi(q,t)$ and $\mathbb E(q-itW)^{-d}$ by the gamma integral. In particular for $\operatorname{Im}z>0$,
\[
 \mathbb E(z-S)^d=\left[\int_\mathbb R(z-w)^{-d}f(w)\,dw\right]^{-1}.
 \tag{3}
\]
Set $t=-1$, continue $q$ to $\operatorname{Re}q>0$ and put $q=-iz$. The common rotation respects principal powers. The denominator is nonzero since its integrand has argument in a sector of width $\pi d<\pi$. This is the reciprocal-transform identity for a two-parameter Poisson–Dirichlet mean at parameters $(d,d)$. The window calculation supplies its input from restriction geometry. [James, Lijoi and Prünster, equation (15)](https://arxiv.org/pdf/math/0609488)

As $z\to x$ vertically from above, the integral on the right before inversion tends to $A(x)+e^{-i\pi d}B(x)$. Domination follows from the locally integrable singularity $|x-w|^{-d}$ and the bounded density. On the left the finite absolute $d$-moment suffices. Taking imaginary parts and dividing by $\sin(\pi d)$ gives $L(x)=\mathbb E(S-x)_+^d$. Tonelli and the beta integral give $J(x)=\mathbb E(S-x)_+$, initially as extended values, by the identity
\[
 \int_x^s (y-x)^{-d}(s-y)^d\,dy=(s-x)\Gamma(1-d)\Gamma(1+d)\quad(s>x).
\]

For $x\to+\infty$, $A(x)\sim x^{-d}$ by splitting at $w=x/2$ in its integral over $w<x$. On the first part $(1-w/x)^{-d}$ is bounded, and the second is exponentially small times a polynomial. Also $B(x)\sim b\Gamma(1-d)k^{d-1}e^{-kx}$ by dominated convergence using $f(x)\sim be^{-kx}$. Consequently $L(x)\sim b\Gamma(1-d)k^{d-1}x^{2d}e^{-kx}$. The Abel integral is finite at every $x$ (the positive denominator is continuous) and gives
\[
 J(x)\sim b\frac{\Gamma(1-d)}{\Gamma(1+d)}k^{2d-2}x^{2d}e^{-kx}.
\]
Indeed the ratio $L(x+u)/L(x)$ tends to $e^{-ku}$ and is bounded by a constant times $(1+u)^{2d}e^{-ku}$ for large $x$. The right derivative of the finite stop-loss expectation is $-\mathbb P(S>x)$. Monotonicity bounds this tail between $(J(x)-J(x+\eta))/\eta$ and $(J(x-\eta)-J(x))/\eta$. Divide by $J(x)$ and let first $x\to\infty$, then $\eta\downarrow0$. This supplies the factor $k$ in the theorem without differentiating an asymptotic equivalence. Exponential tails now justify taking two derivatives at $t=0$ in $\mathbb E(1-itS)^d\,\mathbb E(1-itW)^{-d}=1$. Symmetry cancels the linear terms and gives the stated variance ratio.

## A two-marginal test on the square lattice

Take ordinary nearest-neighbor self-avoiding bridges from $0$ in $\mathbb Z^2$. For a nonempty bridge every vertex after the first has positive height, and the final height $h$ is the maximum. The coordinate $x$ is the signed horizontal endpoint. Include the empty bridge. Let $\beta_c=1/\mu$ be the critical step fugacity. Kesten's relation gives a probability $\beta_c^{|e|}$ on irreducible bridges $e$. Every bridge is a unique concatenation of these pieces. Write $(Y,V)$ for the displacement and height of one such draw, with $V\ge1$. These conventions agree with Section 2 and Proposition 2.1 of [Dyhr, Gilbert, Kennedy, Lawler and Passon](https://arxiv.org/pdf/1008.4321).

Give every finite bridge $b$ weight $\beta_c^{|b|}e^{-h(b)/R}$, and write $c_R$ for their sum and $P_R$ for the normalized probability. Let $G$ have the gamma law of shape $d$ and rate one, independently of $W$. In the following theorem use $\alpha=5/8$, $d=3/4$. Let $Z^R_\ell$ be the sum of $\lfloor c_R\ell\rfloor$ independent copies of $(Y,V)$ divided by $R$.

**Theorem.** As $R\to\infty$, the two statements below are equivalent.

1. Under $P_R$, $h/R$ converges in law to $G$ and, separately, $x/R$ converges in law to $GW$.
2. $Z^R$ converges in law to the restriction endpoint process $Z$ in the Skorokhod $J_1$ topology on compact time intervals.

In statement 1 one may replace the height condition by $c_{aR}/c_R\to a^d$ for every $a>0$. Under either statement $(x/R,h/R)$ under $P_R$ converges **jointly** to $(GW,G)$. For every $a>0$,
\[
 c_R\,\mathbb P(V>aR)\longrightarrow \frac{a^{-d}}{\Gamma(1-d)},\qquad
 \mathcal L(Y/V\mid V>aR)\ \Longrightarrow\ \rho .
\]
Under the same conditioning the scaled height has limiting survival $(u/a)^{-d}$ for $u\ge a$, independently of the limiting slope. The theorem assumes no convergence of lattice curves. All its convergence statements concern endpoints.

**Proof.** Define the absolutely convergent transform
\[
 D_R(q,t)=\sum_b\beta_c^{|b|}\exp((-qh(b)+itx(b))/R)
       =[1-\mathbb E e^{(-qV+itY)/R}]^{-1},\qquad q>0 .
\]
The equality is the geometric series by unique factorization, since its one-piece ratio has modulus at most $e^{-q/R}$. In particular $c_R=D_R(1,0)$ tends to infinity by dominated convergence in the one-piece expectation. The Laplace transform of $h/R$ under $P_R$ at $s\ge0$ is $c_{R/(1+s)}/c_R$. Thus convergence of the height to $G$ is equivalent to the given regular variation (use reciprocals at the rescaled radius for $a>1$).

Write $F(q,t)=\mathbb E(q-itW)^{-d}$. Under statement 1, changing the radius to $R/q$ gives, for every $q>0$,
\[
 \frac{D_R(q,t)}{c_R}
   =\frac{c_{R/q}}{c_R}\,\mathbb E_{P_{R/q}}\exp\big(i(t/q)\,x/(R/q)\big)
   \longrightarrow q^{-d}\mathbb E e^{i(t/q)GW}=F(q,t).
 \tag{4}
\]
Taking $q=1+s$ gives joint convergence of the tilted endpoints by Laplace–Fourier uniqueness (the two marginal limits give tightness). Inverting (4) proves $c_R(1-\mathbb E e^{(-qV+itY)/R})\to\Psi(q,t)$. Therefore the mixed transforms of each block of $\lfloor c_R\ell\rfloor$ steps converge to $\exp(-\ell\Psi(q,t))$. For weak convergence, the height marginal is tight by its Laplace transform. Dropping a height tilt $q$ in the horizontal characteristic function costs at most $\mathbb E(1-e^{-qh})$, arbitrarily small in the limit as $q\downarrow0$. The two marginals yield tightness and the mixed transforms identify every joint limit. The same reasoning works for any deterministic number of steps $n_R$ with $n_R/c_R\to\ell$, including $\ell=0$. Independence gives all finite-dimensional limits.

For tightness on $[0,T]$, the maximum height is its value at the terminal index. For horizontal motion the reflection maximal inequality for independent symmetric real increments bounds the chance that any absolute partial sum exceeds $a$ by twice the chance that its terminal absolute value is at least $a$ (condition at the first crossing and use symmetry of the remainder). This gives compact containment from the one-time limits. At a bounded discrete stopping index the future increments form a fresh row. Over at most $\lceil c_R\delta_R\rceil+2$ further steps with $\delta_R\downarrow0$, the same maximum bounds and the $\ell=0$ limit make their maximum rescaled displacement tend to zero in probability, uniformly in the stopping index. For a stopping time $T_R$ of the step-process filtration the current index $k_R=\lfloor c_RT_R\rfloor$ is a discrete stopping index because $\{k_R\le k\}=\{T_R<(k+1)/c_R\}$ belongs to the sigma field after $k$ steps by approximation from below. This gives the stopping-time tightness criterion. This proves $J_1$ tightness, and the finite-dimensional limits identify $Z$.

Conversely statement 2 gives convergence at time one, a.s. a continuity point of $Z$. Reflection makes the one-step mixed transform real, and dominated convergence makes it positive for sufficiently large $R$ at each fixed $(q,t)$. Taking real logarithms of its $\lfloor c_R\rfloor$-th power therefore recovers (4). The height and horizontal marginals follow by setting $(q,t)=(1+s,0)$ and $(1,t)$.

For the last assertion let $\lambda_R$ be $c_R$ times the one-piece law of $(Y/R,V/R)$ multiplied by $1-e^{-h}$. This is a probability. Put $\Psi_R=c_R/D_R$. The mixed transform of $\lambda_R$ equals $\Psi_R(q+1,t)-\Psi_R(q,t)$ for $q>0$. Its limit is the mixed transform of $(1-e^{-h})\Pi(dx,dh)$, also a probability since $\Psi(1,0)=1$. The preceding tightness and uniqueness argument gives weak convergence. Restrict to $h>a$ (the limit has no atom at $a$) and divide by $1-e^{-h}$, whose reciprocal is bounded there. The product form of $\Pi$ gives both limits and the asserted independence. $\square$

### Endpoints under the inverse-height bias

At fixed continuum local time one, the bias $H_1^{-d}$ makes $X_1/H_1$ have density $f$. Indeed, for bounded continuous $g$, compute the exponentially weighted occupation in two ways. First integrate the density of $U$, and then use strict stability with $r=\ell^{1/d}H_1$ to obtain
\[
 \mathbb E g(W)=\int e^{-h}g(x/h)\,U(dx,dh)
 =\Gamma(1+d)\,\mathbb E\!\left[H_1^{-d}g(X_1/H_1)\right].
\]
Gilbert's Conjecture 2.1 weights a square-lattice half-plane walk stopped at its $n$th bridge height $Y_n$ by $Y_n^{-1/\sigma}$ and scales the whole curve by $Y_n$, with proposed exponent $\sigma=4/3$. Testing the conjectured strip mixture on its terminal abscissa gives $f$ when $\alpha=5/8$. Our identity establishes this endpoint weighting for the continuum local-time ensemble. The slope in this formula is that of the sum of all jumps before local time one. Its tilted law $f$ and the single-jump law $\rho$ are distinguished by the variance ratio above. [Gilbert, Sections 2–3](https://arxiv.org/pdf/1410.4796)

In Poisson–Dirichlet terms, the normalized ranked height jumps up to time one have law $\mathrm{PD}(d,0)$ and iid slope marks with law $\rho$. Tilting by $H_1^{-d}$ gives $\mathrm{PD}(d,d)$. The general transform of the ordinary mean is known. Here the window calculation identifies its input through $f$ and gives explicit restriction-bridge tails. [James, Lijoi and Prünster, Sections 1, 3 and 4](https://arxiv.org/pdf/math/0609488)

The **unweighted** endpoint slope $T=X_1/H_1$ also has an explicit law. With $A,B,b,k$ as above,
\[
 \mathbb P(T>x)=-\frac{\arg(A(x)+e^{-i\pi d}B(x))}{\pi d}
 \ \sim\ \frac{b\,k^{d-1}}{\Gamma(1+d)}\,x^d e^{-kx}.
 \tag{5}
\]
The equality holds for all $x$, and the asymptotic is at $+\infty$. For $\mathrm{SLE}_{8/3}$, all three slopes $W,T,S$ have exponential rate $5\pi/8$ and respective right-tail polynomial powers $0,3/4,3/2$.

To see (5), use $\operatorname{Re}q>0$, $t$ real. Integrate $\mathbb E[H_1 e^{-r(qH_1-itX_1)}]$ in $r>0$. Absolute integrability follows by integrating $H_1e^{-r(\operatorname{Re}q)H_1}$ first. Differentiation of $\exp(-r^d\Psi(q,t))$ in $q$ and then integration in $r$ give
\[
 \mathbb E\frac{1}{q-itT}=\frac{\partial_q\log\Psi(q,t)}{d}.
\]
Here $\operatorname{Re}\Psi>0$ since $q-itS$ lies in the right half-plane. Put $t=-1$, $q=-iz$ as in (3) and write $G_f(z)=\int(z-w)^{-d}f(w)\,dw$. The Cauchy transform of $T$ is $-G_f'(z)/(dG_f(z))$. At fixed $y>0$, taking imaginary parts and integrating horizontally gives
$\mathbb E\arg(x+iy-T)=-\arg G_f(x+iy)/d$. Indeed the derivatives in $x$ agree, and both sides tend to zero as $x\to+\infty$. For the latter limit on the right, split at $w=x/2$ and use exponential decay of $f$ and $|x+iy-w|^{-d}\le y^{-d}$ on the tail. Taking $y\downarrow0$ on the left gives $\pi[\mathbb P(T>x)+\mathbb P(T=x)/2]$. The boundary value on the right is continuous, so the left and right limits show that there are no atoms. Expanding the argument for $B/A\to0$ and using $\Gamma(1-d)\sin(\pi d)=\pi/\Gamma(d)$ gives (5).

Under either equivalent lattice condition the same biased endpoint conclusion holds for $n=\lfloor c_R\rfloor$ pieces. Here is the needed control of small total heights. Write $T_R$ for their total height divided by $R$. For every $p>0$,
\[
 \Gamma(p)\mathbb E T_R^{-p}
 =\int_0^\infty s^{p-1}\left(1-\frac{1}{c_{R/s}}\right)^n ds .
\]
Fix $R_0$ so large that $c_{2u}/c_u\ge 2^{d/2}$ for $u\ge R_0$. For $1\le s\le R/R_0$, iteration and monotonicity give $c_R/c_{R/s}\ge 2^{-d/2}s^{d/2}$. Thus the integrand there is bounded by $s^{p-1}e^{-C s^{d/2}}$ for large $R$. Beyond $R/R_0$ the transform is at most $e^{-ns/R}$ since each height is at least one. Its contribution is bounded by $(R/n)^p\int_{n/R_0}^{\infty}u^{p-1}e^{-u}du$, tending to zero because the same dyadic bound gives $n\ge C' R^{d/2}$. The integral below one is bounded by $1/p$. Taking $p>d$ proves uniform integrability of $T_R^{-d}$. Joint convergence at time one and $\mathbb P(H_1>0)=1$ now give the continuum identity in the limit for the normalized lattice bias. This is an endpoint implication of the two marginal limits. Gilbert's conjecture for entire lattice curves remains open here.

### The obstruction from tall versus flat lattice bridges

There is also an equivalent test entirely under the law of **one irreducible square-lattice bridge**. In the notation above, $Z^R\Rightarrow Z$ if and only if all three conditions in (6) hold.
\[
 \begin{aligned}
 &c_R\mathbb P(V>aR)\longrightarrow a^{-d}/\Gamma(1-d) &&(a>0),\\
 &\mathcal L(Y/V\mid V>R)\Longrightarrow\rho ,\\
 &\lim_{\delta\downarrow0}\limsup_{R\to\infty}
       c_R\mathbb P(|Y|>R,\ V\le\delta R)=0 .
 \end{aligned}
 \tag{6}
\]
Thus once heights and the slopes of tall pieces have the predicted laws, the remaining obstruction is the rate of pieces with macroscopic horizontal displacement and negligible scaled height. Under the first two conditions the last is equivalent to the scalar amplitude
\[
 c_R\mathbb P(|Y|>R)\ \longrightarrow\ \mathbb E|S|^d/\Gamma(1-d).
 \tag{7}
\]

**Proof.** The first condition, at $R$ and $aR$, gives $c_{aR}/c_R\to a^d$. The first two conditions identify the limit of $c_R$ times the one-piece law on every region $h>\delta>0$ by evaluation on $\{h>b,\ x/h\in I\}$ at scale $bR$ for every $b\ge\delta$ and every continuity interval $I$ of $\rho$. Under the probability conditional on $h>\delta$ the height and slope marginals are tight. The rectangles just tested identify the product law of the limiting height and slope. Consequently
\[
 c_R\mathbb P(|Y|>R,V>\delta R)\longrightarrow\Pi(|x|>1,h>\delta).
\]
The boundary at $|x|=1$ has zero mass even for an atomic slope, by the continuous height density. Letting $\delta\downarrow0$ and subtracting from the entire horizontal tail proves the equivalence with (7).

For necessity of (7), $J_1$ convergence on $[0,1]$ implies convergence of the probability that every horizontal jump is at most one in absolute value. Indeed a time change aligning two uniformly close paths aligns their jumps with error at most twice their uniform distance. The limiting maximum has a continuous distribution at one by the Poisson jump law. The lattice no-large-jump probability is $(1-\mathbb P(|Y|>R))^{\lfloor c_R\rfloor}$, with limit $\exp[-\Pi(|x|>1)]$. Taking logarithms gives (7). Necessity of the first two conditions was proved above.

Conversely take (6). Put $D=\max(|Y|,V)$ and $\mu_R=c_R\mathcal L(Y/R,V/R)$. The first condition and (7) give $\mathbb P(D>u)\le C/c_u$ for all sufficiently large $u$. For continuous compactly supported tests away from the origin, discard $h\le\delta$. If the support has max-norm at least $\eta$ and $\delta<\eta/2$, the discarded mass is at most $c_R\mathbb P(|Y|>\eta R/2,V\le\delta R)$, which vanishes in the iterated limit by the last condition at scale $\eta R/2$ and regular variation. This proves vague convergence off the origin to $\Pi$. Also $\limsup_R\mu_R(\|z\|_\infty>M)\le C M^{-d}$ for $M\ge1$.

For small increments choose $d<p<1$ and $u_0$ with $c_{2u}/c_u\le2^p$ for $u\ge u_0$. Iteration and monotonicity give $c_R/c_u\le 2^p(R/u)^p$ for $u_0\le u\le R$, and $c_R=O(R^p)$. Hence
\[
 \frac{c_R}{R}\mathbb E[D\,\mathbf1_{\{D\le\eta R\}}]
 \le\frac{c_R}{R}\int_0^{\eta R}\mathbb P(D>u)\,du
 \le o(1)+C'\eta^{1-p}\qquad(0<\eta<1).
\]
The kernel $1-e^{-qh+itx}$ is bounded and grows at most linearly at zero on $h\ge0$. The small- and large-increment bounds allow the removal of both cutoffs from the vague limit. Integrating this kernel yields $\Psi_R(q,t)\to\Psi(q,t)$, which implies process convergence by the preceding proof. $\square$

**Sharpness within square-lattice bridge geometry.** The first two lines of (6) permit a positive flat contribution even for iid pieces supported on actual irreducible square-lattice self-avoiding bridges. The proof of (6) uses independent pieces, a symmetric horizontal marginal, integer heights at least one, and $c_R=(1-\mathbb E e^{-V/R})^{-1}$. Use this normalization in the following example, which changes the piece probabilities from their critical values. Let $J$ be a positive integer with $\mathbb P(J\ge j)=j^{-d}$. With probability $1/2$ take height $h=J+1$ and sample an independent slope $S\sim\rho$. Choose an integer $x$ in its direction with $|x|=\max(2,\lceil h|S|\rceil)$ (a fair sign at zero). To construct an irreducible bridge to $(x,h)$, ascend column zero to $h$, take one horizontal step toward $x$, descend to height one, take a second horizontal step in the same direction, ascend to $h$, and continue horizontally to $x$. The three columns are distinct, and every layer from $k$ to $k+1$ with $1\le k<h$ has three crossings. With the remaining probability take a single vertical step to height one, then walk straight for $J$ steps in a fair horizontal direction. This too is irreducible. Successive translated pieces still concatenate as self-avoiding paths.

Here $\mathbb P(V>r)\sim r^{-d}/2$. Since $1/c_R=\int_0^\infty e^{-u}\mathbb P(V>Ru)\,du$, domination by $Cu^{-d}e^{-u}$ after multiplication by $R^d$ gives $c_R\sim 2R^d/\Gamma(1-d)$. On $V>R$ the realized slope differs from $S$ by at most $2/R$, so the first two lines hold. But $c_R\mathbb P(|Y|>R,V=1)\to1/\Gamma(1-d)$. Thus the third line detects a failure that survives the planarity, reflection symmetry and irreducibility of every piece. Whether the critical weights suppress that contribution is a separate lattice question.

## An application to strict honeycomb bridges

The following counting inequality transfers strip estimates for *all* bridges to a bound on the shape of *one irreducible* bridge. Let $B_j(E)$ be the critical mass of strict bridges of integer height $j$ from a fixed starting port satisfying $E$. Write $D$ for Euclidean diameter and $V$ for height in rows. Use the honeycomb port convention in which translated bridges concatenate with multiplicative weights, every bridge has a unique irreducible factorization, and the critical weights on irreducibles sum to one. Let $p$ be this one-piece probability. For an integer $h\ge1$ and real $r>0$, put $A_h(r)=\sum_{j=1}^h B_j(D\le r)$. Then
\[
 A_h(r)^2\,p(D>r,V\le h)\ \le\ \sum_{j=1}^{3h}B_j(D>r).
 \tag{8}
\]
To prove this, place one allowed bridge of diameter at most $r$ on either side of a marked irreducible of diameter greater than $r$ and height at most $h$. The two outer bridges may each contain several irreducibles. Every constituent of an outer bridge has diameter at most $r$, so the middle piece is uniquely identifiable from the factorization of the final path. Its location recovers both outer bridges. Translation preserves weights and diameters, and all starting ports have the same mass by lattice symmetries. The final bridge has height at most $3h$ and contains the marked piece, proving (8).

**Corollary of the honeycomb strip estimates.** In the convention of Theorem 1.2 of *Cylinder amplitudes and logarithmic bridge-length windows on the honeycomb lattice*, there are $c,C,K>0$ such that for every integer $h\ge1$ and real $r\ge Kh$ the critical irreducible satisfies
\[
 p(D>r,V\le h)\le C h^{-3/4} e^{-cr/h}.
 \tag{9}
\]
This corollary uses the stated finite strip estimates in that September 2026 preprint as inputs. Its Proposition 11.2 gives a diameter tail of order at most $r^{-3/4}$ after summing all heights. Equation (9) gains an exponential factor for small heights. The transfer inequality (8) itself uses only bridge geometry and weights. [Primary text, Theorem 1.2 and Proposition 11.2](https://github.com/openai/math/blob/main/preprints/Cylinder-amplitudes-and-logarithmic-bridge-length-windows-on-the-honeycomb-lattice-September-26-2026/main.pdf)

Indeed the inputs are $B_j\asymp j^{-1/4}$ and $B_j(D>r)\le C_0 j^{-1/4}e^{-c_0r/j}$ for $r\ge K_0j$. For $K$ sufficiently large the latter is at most half the lower bound on $B_j$ throughout $j\le h$, so $A_h(r)\ge c_1h^{3/4}$. For $K\ge3K_0$ the right side of (8) is at most $C_1h^{3/4}e^{-c_0r/(3h)}$. Division gives (9). Under the honeycomb renewal normalization $c_R=\sum_{j\ge0}e^{-j/R}B_j\asymp R^{3/4}$, this implies, for every $\eta>0$,
\[
 \lim_{\delta\downarrow0}\limsup_{R\to\infty}
 c_R\,p(D>\eta R,V\le\delta R)=0.
\]
For $0<\delta\le\eta/K$, take $h=\lfloor\delta R\rfloor$ in (9) for sufficiently large $R$. The resulting limit superior is at most $C'\delta^{-3/4}\exp(-c\eta/\delta)$. A union bound gives the same vanishing probability for any such piece among the first $\lfloor T c_R\rfloor$ pieces for fixed $T$. This controls the entire diameter of each short piece, including possible returns to a nearby endpoint. Regular variation of the bridge mass with a limiting ratio, the tall-piece slope law, and the shapes of the tall pieces are additional requirements for a honeycomb scaling limit.

## Verification and prior work

The exact finite checks, their deliberate failure cases, independent reviews, and the scope of the literature comparison are documented in [the audit](audit.md) and [the primary-source and search record](prior-work.md).
