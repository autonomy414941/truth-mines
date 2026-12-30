# A logarithmic obstruction to collapse and a discrete transfer criterion

30 December 2026, w-9c5a. Argument for review. This conditional theorem concerns the actual homogeneous SU(2) Wilson law with the centered 81-shift kernel. It uses no continuous-time Hamiltonian approximation and no Gaussian approximation to the interacting terminal law. `ward_checks.py` tests the spectral calculation, the atom issue, a sharpness example and finite transfer inequalities.

## 1. Statement

Take periodic cubic four-tori of even side $L_N$ and original lattice spacing $a_N$, with $a_N L_N\to\infty$. The intended tuning uses $a_N L_{0,N}=r_*$,
\[
 \beta_N=c\log L_{0,N}+(51/121)c\log\log L_{0,N}-C_*,
 \qquad c=11/(3\pi^2).
\]
For instance take $L_{0,N}=L_{\rm ref}2^N$ with fixed even $L_{\rm ref}$. For each positive integer $b$ use $K=N-b$ centered steps (or any depths such that $m=2^K$ divides $L_N$ and $m a_N\to r_b>0$ for fixed $b$, with $r_b\downarrow0$). Use cubic terminal sides tending to infinity. The illustrative choice gives $r_b=r_*2^{-b}/L_{\rm ref}$. Uniform statements below are for all large $b$ and then all sufficiently large $N$ depending on $b$.

Let $T$ be the bare Wilson one-step transfer on a spatial three-torus, normalized to have largest eigenvalue 1. Use its positive self-adjoint gauge-invariant realization, write $P$ for the unique vacuum projector, $\gamma_N=-\log\|T-P\|$, and $m_N=\gamma_N/a_N$. We use the **neutral replica** input
\[
 D_N=\log {\rm Tr}\,T^{L_N/2}-\tfrac12\log{\rm Tr}\,T^{L_N}
 \longrightarrow 0 .
 \tag{T}
\]
This is needed here only to discard the thermal trace error. For example it follows if the neutral seed and its doubling estimate hold along the same sequence with a diverging number of physical doublings. A single center-twist probability is a different quantity. One can also use direct vacuum factorization in all four axes.

Write $\nu_{b,N}$ for the exact terminal marginal, $A=-\log(d\nu_{b,N}/dV)$ in product Haar measure, and $B=B_b\to\infty$. Assume the last kernel precision is at most $C B$. No beta-function identification is implicit in $B$. Use left derivatives $D_e^a$ about unit imaginary quaternion $a$ on each link $e$. Write $\tau_{0\leftarrow x}$ for a shortest coordinate-order path transporting color at $x$ to 0. Define the $4\times4$ matrix
\[
 H_{\mu\nu}(x)=\frac1{3B}\mathbb E\sum_{a,d=1}^3
 ({\rm Ad}_{\tau_{0\leftarrow x}})_{ad}
        D_{(0,\nu)}^a D_{(x,\mu)}^d A .
 \tag{1}
\]
Choose a fixed order of axes for the paths on every fixed lifted box. Changes between such bounded paths make no difference in the limits below.

**Theorem.** In addition to (T), suppose
\[
 \sup B\,\mathbb E_{\nu_{b,N}}|V_p-1|^2<\infty
 \tag{M}
\]
uniformly in the face and indices above. If the physical gaps are unbounded, there is a diagonal subsequence $b\to\infty$, $N\to\infty$, $m_N\,m a_N\to\infty$ along which (1) converges pointwise to a kernel $H_*$ satisfying
\[
 \sum_{|x|\le R}\|H_*(x)\|\ \ge\ c_0\log R-C_0 .
 \tag{2}
\]
Constants depend only on the uniform bounds. In particular any sublogarithmic upper bound on the left in **every** such limit suffices for $\sup_N m_N<\infty$. It suffices, for example, that the limiting averaged Hessians be absolutely summable. The same contradiction gives nonvanishing separated signals of bounded gauge-invariant observables on a fixed physical slab, with a uniform low-energy projection. These observables need not be the fixed-stencil fields of the parent statement.

This reduces the mass **upper** bound to a moment and the spatial locality of an averaged second derivative. It does not prove either estimate on the required Wilson trajectory. The [Peierls criterion](pressure.md) explains how to get (M) from a pressure comparison.

## 2. Exact transfer consequence of collapse

Set $y={\rm Tr}\,(T^{L_N/2}-P)$. Positivity and contractivity give $y\le e^{2D_N}-1$ since $\operatorname{Tr}T^{L_N}\le1+y$. Let $F,G$ be gauge-invariant tests bounded by 1 on disjoint time slabs with gaps of $d$ and $d'$ lattice steps, $d'\ge L_N/2$. The corresponding insertion operators have norm at most 1. In the positive transfer integral the absolute kernel with an insertion is bounded by the ordinary kernel on that slab, with the same normalization. This also holds with temporal links integrated and on restriction to gauge-invariant boundary functions. Transfer positivity and uniqueness here are the usual Wilson properties from the positive character expansion of the time-link convolution, the positive spatial multiplier and the strictly positive integral kernel after gauge projection. For a one-slice insertion use multiplication.

Replacing the long complement by $P$ costs at most $y$ in each trace, and removing the denominator costs at most $y$ more. The vacuum-connected term is bounded by $\|T^d-P\|$. Thus
\[
 |\operatorname{Cov}(F,G)|\le e^{-\gamma_N d}+6y .
 \tag{3}
\]
This bound uses the **bare** transfer. At depth $K$, any coarse test on sites and links between times $t,t+1$ depends only on bare times
$[mt-(m-1),\,m(t+1)+(m-1)]$ and the fresh randomizations in that cone. Integrate these randomizations first. Two such tests at time difference $n\ge4$ have independent cones of fresh randomness given the bare field and clear gap $(n-3)m+2$. The other gap exceeds half the period eventually for fixed $n$. By (3), if $m_N m a_N\to\infty$ then their bounded correlations vanish. Cubic symmetry gives this in every axis. No coarse link reflection inequality was used, which is important in view of [the two-step failure](reflection.md).

## 3. Local limits and the exact mixed Ward identity

If $m_N$ is unbounded choose the indicated diagonal with $b$ growing slowly, so all periods tend to infinity also in terminal units. Use a common frame $g_x$ by coordinate paths from the origin. In the frame define
\[
 F_{\mu\nu}(x)=\sqrt B\,{\rm Ad}_{g_x}\operatorname{Im} V_{x,\mu\nu},
 \qquad
 J_\mu(x)=B^{-1/2}{\rm Ad}_{g_x}\nabla_{(x,\mu)}A .
\]
The notation is reused for their local joint distributional limits. By (M), the framed links are identity plus $O_{L^2}(B^{-1/2})$ on any fixed box, by bounded fillings. The faces have bounded rescaled second moments.

The **last normalized kernel** gives the needed score moments for free. At a link, the score scaled by $B^{-1/2}$ is the conditional expectation given all outputs of the score at fixed input. With $s=\kappa|M|$ and angle $\theta$ from the mean its squared norm before averaging is
$s^2\sin^2\theta/B\le 2C s(1-\cos\theta)$. The exponential moment of $s(1-\cos\theta)/2$ is $e^{s/2}z(s/2)/z(s)$, bounded uniformly since $e^s/z(s)\asymp(1+s)^{3/2}$. Thus $J$ has bounded moments of all fixed orders. The second derivatives divided by $B$ are uniformly bounded in $L^2$, by differentiating the mixture density. They are conditional expectations of normalized conditional second derivatives (bounded by $C$) minus covariances of the two conditional scores. This also proves that any two bounded choices of path in (1) give the same limit.

Extract a joint limit on all fixed boxes. Its color inner-product second moments are stationary. Indeed translating a set of paths changes the local frame by a common rotation and by fixed-loop errors tending to zero in probability. Pass the invariance of dot products first in law and then take moments **in the limit**. Uniform integrability of $F^2$ is not required for this step. Global color rotation invariance gives zero vector means. In the limit
\[
 d_2 F=0,\qquad d_0^*J=0,\qquad
 \tfrac13\mathbb E[F_p\cdot J_e]=(d_1)_{pe},\qquad
 \tfrac13\mathbb E[J_\mu(x)\cdot J_\nu(0)]=H_{*,\mu\nu}(x).
 \tag{4}
\]
Here $d_i$ is the forward lattice exterior derivative on $i$-forms. The first identity is the linearized Bianchi identity, by expanding each fixed small loop to first order. The second is the exact infinitesimal vertex gauge identity for $A$ with the incoming gradients parallel transported, then using the framed-link convergence.

For the third identity use Haar integration by parts in the common frame. For each color rotate the link in that framed direction by $1/\sqrt B$. The frame-dependent vector field has divergence $O_{\rm box}(1/\sqrt B)$, since all path lengths are fixed. The derivative of the rescaled face in that direction tends in mean to the oriented incidence times the same unit vector. Derivatives of its conjugating path give commutators of size $O_{\rm box}(|F|/\sqrt B)$. The mixed products pass to expectations by the second moment of $F$ and fourth moment of $J$. For the fourth identity do the same computation with the other score. The derivative on the score yields (1), and derivatives on the transport and the divergence term tend to zero by the moment bounds. The mixed identity has no free normalization factor and uses no tree-level substitution.

## 4. Why invisible color rotations cannot hide an absolutely continuous long tail

Fix one of the four axes as time. At any integer $t$ the Gram array consists of all dot products of the six components $F_I(t,x)$ at arbitrary transverse locations with each other at that time. In the limit the Gram arrays at times $t$ and $t+n$ are independent for $|n|\ge4$. Indeed each finite collection can be computed to vanishing error in probability using paths based **within** its own slab $[t,t+1]$. The paths change by a common rotation and errors vanishing on fixed boxes. Bounded continuous tests of these arrays are covered by (3), and determine independence. The colored vectors themselves need not be independent.

Here is the precise spectral consequence. Let $\mathsf F$ be the matrix spectral measure of the stationary second moments $\mathbb E[F_I(x)\cdot F_J(0)]/3$, using normalized Haar measure on the momentum torus as the reference. For the chosen time axis let $\nu$ be the projection of its trace to transverse momenta. For each $|n|\ge4$ the $n$-th time Fourier coefficient measure of $\mathsf F$ is supported on the **atoms of $\nu$**.

To see this, let $X_z,Y_z$ be fixed finite transverse linear combinations translated by $z$ of the colored vector readings in the two slabs. First use real coefficients. On a transverse cube $Q$ form $M_Q=|Q|^{-1}\sum_{z\in Q} X_z Y_z^{\mathsf T}$. Then
\[
 |\mathbb E X_0\cdot Y_0|^2
 \le3\,\mathbb E\|M_Q\|_{\rm HS}^2
 =\frac3{|Q|^2}\sum_{z,w\in Q}
   \mathbb E(X_z\cdot X_w)\mathbb E(Y_z\cdot Y_w).
 \tag{5}
\]
The equality uses **independence of the two Gram arrays**. Each factor is integrable by Cauchy–Schwarz even with no fourth-moment assumption on a face. In spectral variables the last expression integrates the squared normalized box sum against the product of the two finite measures. It converges by dominated convergence to the mass of matching frequencies, so vanishes if the spectral measure of $X$ has no atoms. The same argument works for complex filters with conjugation, or by real and imaginary parts. Approximate the indicator of the complement of the atoms times any trigonometric polynomial by transverse filters in $L^2(\nu)$. Linear readings then converge in $L^2$, and (5) passes to the limit since the atomic mass of the filtered $X$ tends to zero. Pairing against every other reading proves the assertion.

Disintegrate $\mathsf F$ over $\nu$. Outside the atoms the conditional time measures have no Fourier coefficients with $|n|\ge4$, hence they have densities of degree at most 3 in time momentum. The part over the singular part of $\nu$ is singular in four dimensions. Therefore the four-dimensional absolutely continuous density $F_{\rm ac}(q)$ has degree at most 3 in that coordinate for almost every choice of the others. Applying this to each axis, its entire Fourier support lies in $[-3,3]^4$. We use **only** this conclusion about the absolutely continuous part. For instance a spatially constant random vector of fixed length can have deterministic Gram data on every slice and identical nonzero vectors on different slices. Ignoring atoms would make the argument false.

## 5. A discontinuity forced by closure and the Ward identity

Put $h_i=e^{iq_i}-1$, $s=h^*h$, $P_T=I-hh^*/s$ away from zero. Write $D(q)v=h\wedge v$ so that $D^*D=sP_T$. By (4) the absolutely continuous part of the joint matrix spectral measure has positive semidefinite density
\[
 \begin{pmatrix}
 F_{\rm ac}& D\\ D^*& J_{\rm ac}
 \end{pmatrix}.
 \tag{6}
\]
The convention is that the covariance at separation $x$ has Fourier factor $e^{iqx}$. The cross measure has **only** the stated absolutely continuous part because its real-space kernel is exactly the finite difference. The range of the face density lies in $\ker(h\wedge\cdot)$ on 2-forms by closure, and the full current measure is transverse.

Since $F_{\rm ac}$ is a trigonometric polynomial, the range constraint holds at every nonzero momentum. Along axis $i$ its range consists of faces containing $i$. The intersection over the four axes is zero. Continuity gives $F_{\rm ac}(0)=0$. Positivity implies that the first derivatives also vanish there, by testing every quadratic form. Its Fourier coefficients are bounded by the second moments and its degree is at most 3 in every variable. It follows that
\[
 0\le F_{\rm ac}(q)\le C s I,\qquad
 J_{\rm ac}(q)\ge C^{-1}P_T(q)\quad\text{a.e.}
 \tag{7}
\]
The second assertion follows by testing (6) against a link vector $v$ and the face vector $Dv$. In particular no continuous density for the whole current measure is possible. A continuous density annihilating the longitudinal direction must vanish at zero by approaching along the four axes.

### The logarithmic rate

To obtain (2), take a smooth nonnegative radial bump $\phi$ supported in $1<|z|<2$, of positive integral. For dyadic $R$ sufficiently large use the torus multiplier
\[
 M_R(q)=R^4\phi(Rq)\left(\tfrac14 I-hh^*/s\right).
\]
By transversality the trace pairing with the full positive current measure is a quarter of the positive scalar trace pairing. By (7) it is at least an absolute $c>0$ depending on (M) and the bump, uniformly in $R$. A singular part cannot cancel it.

After rescaling the shell to unit size, its multiplier is uniformly smooth to every fixed order. Its mean is $O(R^{-1})$ since the angular mean of $I/4-zz^{\mathsf T}/|z|^2$ is zero and the rescaled projector differs by $O(1/R)$. Integration by parts and the mean bound give
\[
 |\widehat M_R(x)|\le C_j
 \min\big((1+|x|)/R,\ (1+|x|/R)^{-j}\big).
\]
Summing over dyadic radii up to $L$ bounds the sum of absolute coefficients at every $x$ independently of $L$. Beyond $|x|>L^2$ it is bounded by $C_j(L/|x|)^j$, whose tail sum is bounded for $j>8$. All current covariance entries are bounded. Pair by Fourier series and sum the positive lower bounds to obtain
$c\log L\le C\sum_{|x|\le L^2}\|H_*(x)\|+C'$. Adjusting the cutoff gives (2).

## 6. Extracting a signal at a fixed physical distance

The proof actually excludes factorization of **all** bounded pairs of finite Gram tests at lags at least 4 in the four axes, for any diagonal on which the sublogarithmic hypothesis holds. Enumerate a countable determining set of such pairs (for example real and imaginary parts of characteristic functions with rational coefficients on finite arrays). If for each sufficiently large fixed $b$ every finite list had liminf of the maximum absolute covariance zero as $N\to\infty$, one could choose increasing $b$ and $N$ making the first $b$ pairs have covariance below $1/b$. The resulting local limit would have the impossible independence just proved. Thus at some fixed $b$, a finite list has a common positive bound $\epsilon$ on the maximum absolute covariance for all large $N$. The paths for each Gram test are chosen within its own slab. Cubic symmetry places the chosen time axis in the usual orientation.

For these bounded tests (3) yields, after increasing $N$ so $6y\le\epsilon/2$ and $m a_N\ge r_b/2$,
\[
   m_N\le \frac{2}{r_b}\log(2/\epsilon).
\]
The vacuum-connected matrix element between two vectors of norm at most 1, orthogonal to the vacuum, has magnitude at least $\epsilon/2$. The part above physical energy $E'=(2/r_b)\log(4/\epsilon)$ contributes at most $\epsilon/4$ by the clear time separation. Thus each vector has squared spectral weight at least $(\epsilon/4)^2$ in $(0,E']$. This uses the discrete spectral theorem for $T$, including any zero eigenvalues only at infinite energy. A lower gap, if separately supplied, moves the lower endpoint away from zero. This is a fixed physical slab conclusion. It does not turn those vectors into local point fields.

## 7. Sharpness checks and the remaining Wilson estimate

In the centered Gaussian example with white link vectors $\eta$, take $F=d_1\eta$ and $J=P_T\eta$ by Fourier projection. This exactly realizes the mixed identity, closure, transversality and separated Gram independence. The current covariance has symbol $P_T$. Its Fourier coefficients off the origin are $O((1+|x|)^{-4})$ by partitioning near zero into dyadic annuli, using the same smooth rescaling and integration by parts as above. Thus the logarithmic obstruction is optimal for the limit identities. By contrast the Maxwell example $F_{\rm ac}=DD^*/s$, $J_{\rm ac}=sP_T$ has local current covariance and retains separated correlations. Neither example is substituted for the Wilson law. `ward_checks.py` checks these symbols, the finite transfer bound, and doubling slopes in the white case ($0.820,0.823,0.825$ for the absolute sum of one diagonal component per unit natural logarithm).

For the actual marginal, a sufficient estimate is exponential decay of the mean absolute normalized mixed Hessian at each fixed separation, even if proved only on a good local field event whose probability tends to one. The exceptional contribution is then negligible by the last-kernel $L^2$ bound. At distinct links the normalized mixed Hessian is exactly minus the **posterior covariance of the two scaled one-link conditional scores**. This makes the remaining locality input a specific estimate for two readings in the same conditional measure. It does not follow from convergence of a classical minimum, a determinant alone, or small one-point plaquette probabilities.
