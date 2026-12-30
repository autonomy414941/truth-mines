# A vacuum criterion from one spatial reflection and the three-color determinant

30 December 2026, w-9c5a. Proof for review. This result replaces the separate thermal input of [the cubic Ward criterion](ward.md) by working in the vacuum from the start. It uses a stronger locality assumption on an **averaged** response. The main issue is that a cylinder has just one long time direction. A spatially long-range field white in time satisfies the linear identities and time factorization. A signed three-color reflection test excludes this possibility.

## 1. Statement

Work with the isotropic homogeneous periodic SU(2) Wilson transfer $T_N$ on spatial three-tori, normalized to top eigenvalue one. Take its infinite-time vacuum law, obtained by sending the time period to infinity at each fixed spatial size and coupling. Thus every finite-step blocking below is the local limit of blocking on periodic four-tori. Write
\[
 m_N^0=-a_N^{-1}\log\|T_N-P_N\|_{\rm electric\ zero}
\]
for the vacuum-orthogonal **neutral** gap in physical units. This bounds the full gap from above. Assume $a_N\to0$ and $\liminf a_N L_{i,N}>0$ for all spatial periods. Use the two-loop tuning in [the Ward note](ward.md), or other coefficients with the stated hypotheses below.

For each $b$ use $K=K(b,N)\ge1$ centered 81-shift block steps with $m=2^K$, spatial periods divisible by $2m$, and $m a_N\to r_b>0$ at fixed $b$, where $r_b\downarrow0$. Let $V$ denote the resulting terminal field. Use $B=B_b\to\infty$, and suppose the precision in the final step is at most $C B$. The required single-scale estimate in the vacuum law is
\[
              \sup_{b,N,p} B\,\mathbb E|1-V_p|^2<\infty .
 \tag{M}
\]
Here and below bounds in $N$ need hold only for all sufficiently large $N$ depending on $b$.

Let $S_e$ be the left gradient of the **negative** log of the last conditional one-link density, divided by $\sqrt B$, evaluated at the draw. Define
\[
 J_e=\mathbb E[S_e\mid V],\qquad
 H_{\mu\nu}^{b,N}(x)=\tfrac13\mathbb E
              \big[J_{0,\nu}\cdot\operatorname{Ad}_{g_x} J_{x,\mu}\big],
 \tag{1}
\]
where $g_x$ is a fixed coordinate path product from the origin. This uses the exact conditional expectation also on the infinite cylinder. In finite volume $J$ is the normalized score of the marginal. As in the Ward note, (1) agrees in the fixed-separation limit with the averaged transported action Hessian divided by $B$. At distinct links it agrees there with **minus** the mean transported posterior covariance of the two conditional scores. In fact the unconditioned product with the transport tends to zero by integration by parts at one link, paying $O_x(B^{-1/2})$ for the derivative of the transport.

**Theorem.** Suppose (M) holds and every pointwise limit $H$ of (1) along $b,N\to\infty$ in this regime satisfies
\[
                  \sum_x(1+|x|^2)\|H(x)\|<\infty .
 \tag{2}
\]
Then $\sup_N m_N^0<\infty$. For all sufficiently large fixed $b$ a common finite family of bounded gauge-invariant observations has a separated connected vacuum signal bounded away from zero for all sufficiently large $N$. These tests can be taken on physical slabs of width $O(r_b)$ with a clear separation of at least $r_b/2$ after accounting for their bare support. At one such fixed $b$ this gives a positive spectral weight at bounded physical energy.

There is a weaker form of (2). Let $\mathsf H$ denote the spectral measure with coefficients $H(x)$, and $\delta_j=2^{-j}$. It suffices that near momentum zero it have a density with
\[
  \operatorname{tr}\mathsf H(q)\le A_j\delta_j^2\quad
       (|q|_\infty\le 2\delta_j),\qquad
       A_j\ge1,\qquad \sum_{j\gg1}\frac1{A_j}=\infty .
 \tag{3}
\]
Here and below densities use probability Haar measure on momentum tori. Constants or the sequence in (3) may depend on the limit. For example a single logarithmic factor in a quadratic upper bound is allowed. No symmetry interchanging space with time in the limiting law is assumed.

The theorem does not establish (M) or (2) for the target trajectory. These are tests for a multiscale estimate in the ordinary vacuum law. They do not require an upper bound on the thermal replica, a uniform estimate for every exterior pinning, or a continuous-time Hamiltonian limit.

## 2. Limiting identities and positivity

Suppose toward a contradiction that $m_N^0$ diverges along a subsequence. Take $b$ increasing sufficiently slowly along it so that $m_N^0 m a_N\to\infty$, the coarse spatial periods tend to infinity and the stated bounds hold. Take a further local joint limit in law of the framed variables
\[
    F_I(x)=\sqrt B\operatorname{Ad}_{g_x}\operatorname{Im} V_{x,I},
       \qquad \operatorname{Ad}_{g_x}J_{x,\mu}.
\]
Use $F,J$ for the limits. They have finite second moments. Indeed (M) controls $F$, and for the conditional score the squared norm is $t^2\sin^2\theta/B\le 2C t(1-\cos\theta)$ with $t\le C B$ the actual concentration and $\theta$ the angle to the mean. The exponential moment of $t(1-\cos\theta)/2$ is bounded by the spherical cap integral. Conditional expectation gives bounded moments of $J$ through every fixed order. Thus the $J$ second moments converge and give (1).

On fixed boxes all links in a common frame are identity plus $O_{L^2}(1/\sqrt B)$ by bounded loop fillings. The limit law is stationary and invariant under simultaneous $\mathrm{SO}(3)$ color rotations. Translating the paths changes them by a common root rotation and errors tending to zero in probability on tight scaled data. Averaging finite tests over the common rotation removes it by gauge invariance. The identities
\[
       d_2 F=0,\qquad d_0^*J=0,\qquad
       \mathbb E[F_p^a J_e^c]=\delta_{ac}(d_1)_{pe}
 \tag{4}
\]
follow as in Section 3 of the Ward note. Here $d_i$ denotes the forward exterior derivative from $i$-forms. The second identity on the cylinder follows by testing a vertex gauge variation against smooth cylinder functions. The marginal is invariant and its weak link scores are given by (1), by conditioning on the last input. Density of cylinder tests gives the exact covariant divergence identity before taking the limit. For the third identity apply Haar integration by parts to the framed face with the link direction in the root frame scaled by $B^{-1/2}$. Derivatives of the frames and divergence terms vanish in mean, and the mixed products are uniformly integrable. Closure is the first-order plaquette identity. By transversality, a continuous density of $\mathsf H$ vanishes at zero (approach on each axis). Positivity forces its first derivative there to vanish when differentiable. Thus (2) implies (3) by a second-order Taylor bound.

The limit has two additional properties.

* **Time factorization on invariant data.** Any two bounded color-invariant finite tests of $F$ are independent when their slabs of faces including endpoints have at least three clear terminal steps between them. Each test uses frame paths inside its own slab. Its fresh randomizations can be integrated separately since the bare cone from times $[s,t]$ uses at most $[ms-(m-1),mt+(m-1)]$. The resulting bounded bare insertions have operator norms at most their supremum norms by the positive transfer kernel. The insertions commute with electric sheets because for each fixed box the sheet can be moved outside by a gauge transformation. Thus the connected expectation is bounded by the product of the norms times $\exp(-m_N^0 a_N m)$, tending to zero. In particular all invariant data of faces based at times $t$ and $t+n$ are independent for $|n|\ge4$. Time translation is mixing on the entire color-invariant sigma field of $F$ by cylinder approximation. This includes scalar triple products as well as Gram entries. Only bounded tests are needed before taking the limit.
* **One spatial reflection.** Use direction 1 as normal, and reflect in $x_1=0$. Every bounded real color-invariant finite test $O$ supported with all paths and face vertices in $x_1\ge2$ satisfies $\mathbb E[O\,\theta O]\ge0$. In particular for $E=F_{01}$ the reflected component at normal base $x$ is $-E(-1-x)$, leaving all other coordinates unchanged. Reversal of the plaquette also shifts its base point, with a conjugation negligible in the common frame. To prove the inequality, integrate fresh draws separately in disjoint cones. The centered kernel intertwines this reflection. Apply site-reflection positivity of the original periodic Wilson law to the bare insertions and then pass to the vacuum and the local limit. This avoids using link reflection positivity of blocked fields. Contractible paths can be chosen in the half-space, and a common color rotation preserves even the **signed** triple product.

For infinite or unbounded tests used below we give the needed extensions explicitly. It is only the invariant tests which have these factorization and positivity properties.


## 3. Conditioning without assuming a common color frame is observable

Let $\mathcal I$ be the sigma field **in the field $F$** invariant under translations in $t,x_2,x_3$. Conditional expectations below are denoted by $\mathbb E_{\mathcal I}$. Every color-invariant integrable function of $F$ has constant conditional expectation given $\mathcal I$. In fact its conditional expectation is invariant under colors since rotations commute with translations. It is invariant under time translation, hence constant by mixing on the invariant data. The same holds for a color-invariant integrable function of $(F,J)$ by first conditioning on $F$ and using joint rotation invariance.

Consequently any equivariant three-vector $X$ formed from $F$ satisfies
\[
 \mathbb E_{\mathcal I}|X|^2=\mathbb E|X|^2 .
 \tag{5}
\]
This also holds for linear readings of $J$. Conditional color matrices need not be isotropic. The mixed identity in (4) has the stronger property
\[
          \mathbb E_{\mathcal I}[F_p^a J_e^c]=\delta_{ac}(d_1)_{pe}.
 \tag{6}
\]
Indeed approximate a bounded $\mathcal I$-measurable multiplier in $L^2$ by uniformly bounded smooth functions of finitely many $F$ readings, with bounded derivatives. Translate each such function by a fixed sufficiently large time so its plaquettes avoid the differentiated link. This does not alter the approximation error. Apply the integration by parts for (4) with this additional multiplier. The derivative of its transporting paths is harmless even if they cross the link. For fixed path lengths these terms are bounded in expectation by $C B^{-1/2}$ times second moments of framed faces. Take the local limit first for each finite test and translation. Pass from the approximations using integrability of $F_p^a J_e^c$ and bounded truncation. This proves (6) also for multipliers which themselves are not invariant under color.

For a real scalar face filter $f$ (one scalar per face, with linear pairing over space and orientations), write $F(f)$ for the three-vector reading. Put $D(q)v=h(q)\wedge v$, $h_i=e^{iq_i}-1$. For each real unit color $u$ the conditional Cauchy inequality from (5)–(6) gives
\[
  \mathbb E_{\mathcal I}|u\cdot F(f)|^2
  \ \ge\ \frac{1}{3A_j\delta_j^2}
       \int_{|q|_\infty\le2\delta_j}|D(q)^*\hat f(q)|^2\,dq .
 \tag{7}
\]
To see this, pair with $u\cdot J(g)$ for a link filter $g$. The conditional cross term is the deterministic pairing with $D^*\hat f$. The conditional squared norm of the latter reading is at most $\mathbb E|J(g)|^2$. For Fourier support inside the indicated cube this is at most $3A_j\delta_j^2\int|\hat g|^2$ by (3). Optimize over $g$ there. One can first use smooth frequency functions supported in the cube interior, approximated uniformly by trigonometric polynomials, and then use density. Complex filters use the conjugate pairing. For bounded measurable $f$ in frequency extend by approximation in the sum of Lebesgue measure and the finite trace spectral measure of $F$. Identity (5) gives convergence also in conditional mean square uniformly almost surely. Null sets for countably many chosen filters and a dense set of colors can be combined. In particular (7) holds **in all color directions**, even though it uses an upper bound only on an unconditional trace.

### The temporal degree bound

Let $\nu$ be the projection to $(q_2,q_3)$ of the trace spectral measure of $F$, using the sum over all six faces and three colors. For a spatial filter of one face orientation at one fixed base time, exclude all atoms of $\nu$ from its $(q_2,q_3)$ support. Its conditional two-point function in time then vanishes for $|n|\ge4$, **as a color matrix**.

Here are details. For real finite spatial filters let $X_z,Y_z$ denote the filtered vectors at the two times, translated by $z$ in directions 2 and 3. Their conditional matrix pairing is independent of this common translation by the definition of $\mathcal I$. Over growing squares $Q$ in these two directions,
\[
 \|\mathbb E_{\mathcal I} X_0Y_0^{\mathsf T}\|_{\rm HS}^2
  \le \frac1{|Q|^2}\sum_{z,w\in Q}
          \mathbb E(X_z\cdot X_w)\,\mathbb E(Y_z\cdot Y_w).
 \tag{8}
\]
Indeed apply conditional Jensen to the matrix average. The squared norm involves only products of Gram entries, which have unchanged conditional means and factor by the time separation. These products are integrable by independence and second moments. The right side tends to the mass of matching projected frequencies under the product spectral measures, by bounded convergence for the squared normalized square sum. Approximate a filter excluding the atoms in $L^2$ of the trace measure. The total atomic mass for the approximants tends to zero, and the left side converges by (5). This proves the claim, also for complex filters by splitting into real and imaginary parts with reflection-symmetric frequency exclusions.

In particular the conditional time spectral density of such a real reading paired with any unit color is a nonnegative trigonometric polynomial $P$ of degree at most three. This follows from stationarity under time shifts given $\mathcal I$. With $s_0=4\sin^2(q_0/2)$,
\[
                 \int s_0 P\ \ge\ c_* P(0),\qquad
                 c_*=\frac{4\sin^2(\pi/28)}{14}>0 .
 \tag{9}
\]
Indeed $\|P\|_\infty\le7\int P$ by its seven Fourier coefficients. The interval $|q_0|\le\pi/14$ contains at most half the mass. No such constant holds at unbounded degree.

### Recovering normal stationarity on a small frequency interval

The conditional pairing need not initially be stationary in direction 1. For example let $X(x)=R v(x) G(x)$ with $R$ a hidden common Haar rotation, $v(x)=(\cos(\omega x),\sin(\omega x),0)$ and $G$ a stationary scalar Gaussian process, independently repeated on the time slices. Conditional orientations can rotate with $x$ even though the traces are stationary. The following finite-dimensional fact resolves this problem.

For finite scalar filters consider the random matrices
\[
       M(f,g)=\mathbb E_{\mathcal I}
                    [F(f) F(g)^*].
\]
Their Hilbert–Schmidt pairwise inner products are rotation invariant and $\mathcal I$-measurable, hence deterministic. They are bounded by (5). It follows that their complex linear span as random matrices in $L^2$ has dimension at most nine. Indeed every Gram matrix of ten has the same entries as its almost sure evaluation on ordinary three-by-three matrices. The simultaneous normal translation of the two filters acts unitarily on this span, since normal translation preserves $\mathcal I$ and commutes with its conditional expectation. Let $\Lambda$ be the finite set of eigenvalues.

Choose a fixed small $\rho\in(0,\pi/4)$ with
$2\sup_{|q|\le\rho}|e^{iq}-1|<|\lambda-1|$ for each $\lambda\in\Lambda$ other than 1. **Every pairing of two filters supported in $|q_1|<\rho$ is invariant under joint normal translation.** To check this, complete the filter space in the norm $\|F(f)\|_{L^2}$, quotienting its null space. The pairing is bounded in these norms by (5). Project it to the $\lambda$ eigenspace as a bounded sesquilinear map on the indicated spectral subspace. Calling that map $B_\lambda$ and the normal shift $T$,
\[
 |\lambda-1|\,\|B_\lambda\|\le 2\|T-I\|\,\|B_\lambda\|,
\]
by expanding $B_\lambda(Tf,Tg)-B_\lambda(f,g)$. The shift norm difference there is at most $\sup_{|q|\le\rho}|e^{iq}-1|$. Hence all nontrivial projections vanish. This argument uses no assumption on the representation of reflections on hidden colors.


## 4. Low normal frequencies force a large electric response

Use a real even smooth cutoff $\chi(q_1)$ supported in $|q_1|<\rho$, equal to one near zero and between zero and one. For a large $j$ put $\delta=\delta_j$ and take the symmetric set
\[
   W_j=\{\delta< |q_2|<3\delta/2,\quad |q_3|<\delta/2\}
           \ \setminus\ \{\text{atoms of }\nu\}.
\]
Use $\psi=\mathbf1_{W_j}$, and put $v_j=\nu(W_j)$. These sets are disjoint, their Lebesgue measures are comparable to $\delta^2$, and $\sum v_j<\infty$. Write
\[
 U_N(z)=N^{-1/2}\sum_{a=0}^{N-1}e^{iaz},\qquad
 K_N(z)=|U_N(z)|^2 .
\]
In this section $N$ is an auxiliary averaging length in the **limiting field**. It can be taken arbitrarily large at fixed $j$. The Fejér kernel has integral one and $|e^{iz}-1|^2 K_N(z)\le4/N$.

Filter the three spatial coordinates of each face by
\[
                     \hat f=\chi(q_1)\,\psi(q_2,q_3)\,U_N(q_1).
\]
This represents a real filter. Apply (7) to the magnetic component $F_{12}(f)$ paired with a real unit color $u$, also allowing an arbitrary time filter. At $q_0=0$ its conditional time spectral polynomial satisfies
\[
 P(0)\ge \frac{1}{3 A_j\delta^2}
     \int_{|q_1|\le\delta} (s_1+s_2)|\hat f|^2\,dq_1\,dq_2\,dq_3
        \ge c\,\delta^2/A_j
 \tag{10}
\]
for $N$ sufficiently large depending on $j$. In fact (7) gives the first lower bound as a density inequality throughout $|q_0|<\delta$ by varying the time filter. The squared norm of $D^*$ on a $12$ reading is $s_1+s_2$. Continuity then gives the value at zero. The second bound uses $s_2\ge c\delta^2$ and concentration of $K_N$ near zero.

Write $\partial_i$ for the forward difference in direction $i$ and $E_i=F_{0i}$. By (9) and (10) the conditional squared norm of $u\cdot\partial_0 F_{12}(f)$ is at least $c'\delta^2/A_j$. Closure gives
\[
 \partial_0 F_{12}=\partial_1 E_2-\partial_2 E_1 .
\]
The first term on the right after filtering has conditional squared norm at most $4v_j/N$ by (5) and the Fejér bound. The conditional squared norm of $u\cdot\partial_2 E_1(f)$ is at most $C\delta^2$ times that of $u\cdot E_1(f)$. Indeed translation in direction 2 is stationary conditionally, and the spectral support of the latter is restricted to $|q_2|<3\delta/2$. For this support assertion one can use domination of the conditional color spectral measures by their deterministic trace from (5), applied also to every difference filter. Therefore for all sufficiently large $N$,
\[
                 \mathbb E_{\mathcal I}|u\cdot E_1(f)|^2\ge c_1/A_j
                    \quad\text{for every real unit }u .
 \tag{11}
\]
This derivation used only a time polynomial for the transverse-frequency filtered **magnetic** reading. It did not require any spatial regularity of its spectrum.

## 5. Reflected pairs and a determinant contradiction

At time zero let $X_x$ denote $E_1$ at normal coordinate $x$, with spatial filter $\chi\psi$, without the $U_N$ factor. Its reflected unsigned partner is $X_{-1-x}$ by evenness of $\chi$. For each real unit $u$ the scalar readings $u\cdot X_x$ have conditionally stationary normal pairings by Section 3. Their spectral measure is supported in $|q_1|\le\rho$, and has mass at most $v_j$ by (5). Its integral against $K_N$ is the left side of (11). The odd-lag identity
\[
 \sum_{\substack{1\le l<N\\ l\ {\rm odd}}}(1-l/N)\cos(lq)
             =\tfrac14(K_N(q)-K_N(q+\pi))
\]
now gives
\[
 \sum_{\substack{x\ge2\\2x+1<N}}
   (1-(2x+1)/N)
     \mathbb E_{\mathcal I}[(u\cdot X_x)(u\cdot X_{-1-x})]
             \ \ge\ c_1/(4 A_j)-C v_j .
 \tag{12}
\]
The $\pi$ translate is $O(1/N)$ on the support. This exclusion is essential since the odd-lag sum is large and negative at $\pi$. Omitting the first two lags costs $O(v_j)$.

To work strictly in one half-space truncate the normal convolution defining $X_x$ to shifts $|a|\le x-2$ and call the resulting vector $Y_x$. Let $\tilde Y_x$ be its unsigned reflected version, so $\theta Y_x=-\tilde Y_x$. The conditional $L^2$ error is bounded by $\sqrt{v_j}\sum_{|a| >x-2}|\widehat\chi(a)|$, and both the truncated and full norms are bounded by $C_\chi\sqrt{v_j}$. These statements follow from (5) by summing the normal shift coefficients. Their tails are summable in $x$ by smoothness. Thus the conditional matrix
\[
 C=\sum_{\substack{x\ge2\\2x+1<N}}(1-(2x+1)/N)
                 \mathbb E_{\mathcal I}[Y_x\tilde Y_x^{\mathsf T}]
\]
satisfies $u^{\mathsf T}Cu\ge c_1/(4 A_j)-C_\chi'v_j$ for all unit $u$. By the divergence in (3) and summability of $v_j$, choose a sufficiently large fixed $j$ with $C_\chi' v_j<c_1/(8 A_j)$ and then a sufficiently large $N$. The symmetric part of $C$ is positive definite with a fixed lower bound. Hence $\det C>0$ almost surely, even without symmetry. For example deform the skew part continuously to zero, along which the matrix stays invertible.

Here is the opposite inequality from reflection. It holds for any finite list of positive-side bounded equivariant vector readings $Y_x$ of this oriented type with unsigned reflected partners, and any nonnegative weights $w_x$. For three indices and independent choices of translations $z_i$ in the subgroup generated by $t,x_2,x_3$, form
\[
 O=\det( \tau_{z_1}Y_{x_1},\ \tau_{z_2}Y_{x_2},\ \tau_{z_3}Y_{x_3}) .
\]
It is invariant under the common adjoint rotation. The reflected test is **minus** the determinant of the corresponding unsigned partners, since all three vectors reverse orientation. Apply reflection positivity, sum over the indices with weights $w_{x_1}w_{x_2}w_{x_3}$, and average independently over the three translations on a growing cube in the subgroup. Expanding both determinants contracts two alternating tensors against three copies of the averaged pair matrix. By the mean ergodic theorem its entries converge in $L^2$ to those of $\sum_x w_x\mathbb E_{\mathcal I}[Y_x\tilde Y_x^{\mathsf T}]$. They are bounded uniformly during the average. The contraction is six times the determinant, giving
\[
        -6\,\mathbb E\det\left(
                   \sum_x w_x\mathbb E_{\mathcal I}[Y_x\tilde Y_x^{\mathsf T}]
                       \right)\ \ge\ 0 .
 \tag{13}
\]
The independence used in the average is only that of the choices of translations. It asserts no independence of the three vector readings.

For the filtered $Y_x$ above, approximate the two-dimensional frequency function $\psi$ by real finite filters in $L^2(\nu)$, and truncate the norms of the resulting vectors radially at a large constant. These approximations and their unsigned reflections converge in $L^2$ by stationarity and reflection symmetry. The conditional pair matrices converge uniformly almost surely by Cauchy–Schwarz and (5) for the equivariant errors. All sums now have fixed finite lengths. Thus (13) holds for $C$ with the weights of (12), contradicting its strictly positive determinant. Sixth moments of $F$ were never assumed.

## 6. Consequences and checks

The contradiction also holds if along a diagonal all pairs of bounded color-invariant finite tests in separated time slabs factorize asymptotically. Enumerate a countable determining collection of such pairs with norms at most one, using characteristic functions of Gram and signed triple entries on finite arrays. These entries determine simultaneous proper-rotation orbits, by the elementary isometry of equal Gram arrays and the orientation test in rank three. If there were no common finite list and uniform positive margin as in Section 1, one could choose arbitrarily large $b$ and then arbitrarily large $N$ with the first $j$ covariances below $1/j$, increasing $j$. The local limit would give exactly the impossible factorization. Consequently a finite list and some $\epsilon>0$ work for all sufficiently large fixed $b$ and then sufficiently large $N$.

For the chosen pair at such a fixed $b$, the vacuum-orthogonal matrix element across the clear gap is at least $\epsilon$ in absolute value, between neutral vectors of norm at most one. It is bounded above by $\exp(-m_N^0 r_b/2)$ for large $N$. The portion at physical energies above $(2/r_b)\log(2/\epsilon)$ is at most $\epsilon/2$. Both vectors therefore have spectral weight at least $\epsilon^2/4$ at energies between zero and this ceiling, excluding the vacuum. The finite exceptional indices have finite gaps by the positive Wilson transfer with strictly positive character coefficients and nontrivial local neutral vectors. This proves the stated upper bound. It does not give a lower gap or a point-field limit.

**Why spatial reflection matters.** Consider three independent colors of a Gaussian link potential with covariance $I/s_{\rm sp}$, $s_{\rm sp}=s_1+s_2+s_3$. This exists in three spatial dimensions and is white in time. Put $F=D X$, $J=s_{\rm sp}P_T X$ with $P_T=I-hh^*/|h|^2$. All the linear identities hold, the face second moments are finite, time-separated arrays are independent and the current density is bounded by $|h|^2 I$. Yet the electric component normal to the spatial reflection has strictly positive **unsigned** cross covariance at equal time, by the positive spatial Green function. Using three independent times in the determinant gives a strictly negative reflection pairing. Thus the time-only linear argument would be false.

`cylinder_checks.py` tests this Gaussian example with a finite infrared regulator, the determinant sign including skew terms, the failure of normal stationarity in the latent-orientation example and its narrow-frequency repair, the $\pi$ alias, the finite-degree estimate and the annulus computation. These are diagnostics of the proof mechanisms. The needed Wilson estimates remain (M) and the low-frequency response bound, or sufficient conditions such as (2).
