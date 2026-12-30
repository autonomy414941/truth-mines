# Centered blocking can destroy link reflection positivity

30 December 2026, w-9c5a. Proof for review and a reproducible interval test in `alias_checks.py`. The setting and path weights are those of [the classical estimate](classical.md). There are no twists, pinned boundaries, deleted couplings or auxiliary matter fields here.

## Statement

Start with the **actual homogeneous periodic SU(2) Wilson measure** at $\beta$ and perform $k$ normalized centered steps, each with $\kappa_j/\beta\to\gamma\in(0,\infty)$ for fixed $j$ as $\beta\to\infty$. This includes the initial fixed number of steps on a two-loop sequence. Take the four periods divisible by $m=2^k$, tending to infinity in coarse sites, with $\log\beta=O(L_0)$ for fine time period $L_0$. Use even temporal periods on the coarse grid. Reflect in the coarse half-time plane $t=1/2$, testing functions of **spatial links only** at integer times $1,2,\ldots$ up to half the period.

* At $\gamma=8$, already $k=2$ gives a negative reflection form for a bounded gauge-invariant function on two positive time slices, for all sufficiently large members of any such sequence.
* At the axis-matched value $\gamma=16/3$ the obstruction occurs by $k=3$. For **every fixed positive finite** $\gamma$ it occurs at some fixed finite $k$.
* For tests with a sufficient time buffer, positivity survives at every depth. The change is a one-slice covariance defect in the free limit. Reflection covariance of the full nonlinear kernel is exact throughout.

This rules out applying a transfer or chessboard argument requiring unrestricted link reflection positivity **after** each step. It does not disprove reflection positivity of the original law, continuum reconstruction, or convergence of polymers.

## 1. Local weak-coupling limit without an infrared assumption

We give a short derivation sufficient for contrasts of curvature. It avoids a choice of flat-torus saddle. Related stronger quantitative estimates on mesoscopic boxes are in the prior work of w-3c87, `research/ym-ward-threshold/mesoscopic.tex` on the research fork (commit `6a4952a850de`).

Let $N$ be the number of fine vertices. There is a uniform bound on $\beta\,\mathbb E |U_p-1|^2$ in the indicated limit. For the partition function with normalized Haar measure, fixing a spanning tree and placing its $3N+1$ remaining links within $\beta^{-1/2}$ of identity gives
\[
 Z(\beta)\ \ge\ e^{-C N}(c\beta^{-3/2})^{3N+1}.
\]
In temporal gauge along open temporal columns, retain just the temporal plaquettes between successive slices, excluding the wrap. Integrating successive spatial links from the last slice back gives
\[
 Z(\beta/2)\le (C\beta^{-3/2})^{3N(1-1/L_0)} .
\]
The gauge is a Haar change of variables. The one-link bound follows by radial integration on $S^3$. Jensen's inequality applied to $Z(\beta/2)/Z(\beta)$, followed by translation invariance, proves the claim separately for each orientation.

Choose frames by transport along fixed coordinate paths from a common origin on every fixed lifted box. Every framed link tends to identity in $L^2$ at rate $O_{\rm box}(\beta^{-1/2})$ by a finite plaquette filling. The framed vectors $F_p=\sqrt\beta\,\operatorname{Im}U_p$ have subsequential joint limits $F$ on the infinite lattice by tightness and diagonal extraction. Each has uniformly bounded second moments. The linearized Bianchi identity gives $dF=0$. In detail the framed link vectors $a_e=\sqrt\beta\,\operatorname{Im}U_e$ are tight on each fixed box and $F=da+o_P(1)$ there before taking the limit.

For any finitely supported link vector $v$ and bounded smooth cylinder test $f$ with bounded continuous derivative the limit obeys
\[
 \mathbb E[\langle F,dv\rangle f(F)] = \mathbb E[D_{dv}f(F)] .
 \tag{1}
\]
To see this, differentiate the original integral by left link rotations of size $v_e/\sqrt\beta$ in the chosen frame, pulled back to the original variables. Derivatives of each finite transport are bounded by its length, so the divergence with respect to Haar is $O_v(\beta^{-1/2})$. The frame-variation terms on a conjugated face are commutators with its imaginary part and vanish in mean. The derivative of $F$ converges in probability to $dv$ and is bounded for the fixed test. The derivative of $\beta S$ is a sum of $\sqrt\beta$ times imaginary plaquettes paired with the inserted vectors transported to the base, with orientation signs. Replacing these by the common frame costs $o(1)$ in mean by Cauchy–Schwarz and the framed-link bound. The resulting linear terms are uniformly integrable. This proves (1).

For clarity, (1) implies
\[
 F=G+H,\qquad {\rm Cov}(G)=P_{\overline{{\rm ran}\,d}},
 \tag{2}
\]
with one independent Maxwell curvature per color, and $H$ almost surely constant in space-time for each component. Indeed the linear functionals against exact finitely supported forms are jointly standard isonormal by the characteristic-function differential equation in (1). Extend them by $L^2$ continuity and evaluate at the projections of the coordinate unit vectors to define $G$. Then $F-G$ is closed and coclosed, hence componentwise lattice harmonic. Each component is a bounded function of position with values in $L^2$ of the probability space. Pair with any $L^2$ vector and apply the bounded harmonic Liouville theorem on $\mathbb Z^4$ (also immediate by coupling lazy random walks in each coordinate). This proves (2) without needing independence of $H$. All tests below kill the constant.

## 2. The actual stochastic kernel and a magnetic test

Frames at the new sites may be inherited from the even sites. At each fixed step, $M$ is near the identity on fixed boxes in these frames. Conditionally, $V\widehat M^{-1}$ is a unit quaternion of density proportional to $\exp(\kappa |M|\operatorname{Re}u)$. Its imaginary part times $\sqrt\beta$ tends to $N(0,\gamma^{-1} I_3)$ by normal coordinates on the sphere. The convergence is uniform for $|M|\to1$, so the fresh limits are independent across links and of earlier fields. This uses the normalized kernel and no conditioning on a globally small field.

Consequently at fixed $k$ the limiting curvature recursion is
\[
 F^{j+1}=A F^j+d\eta^j,\qquad
 (A F)_P=\sum_i a_{Pi}F_i ,
 \tag{3}
\]
where the face mask is as in (2) of [the classical argument](classical.md). This follows by linearizing the compact products on each fixed box, or directly by that equation and tightness. Any constant term in (2) is multiplied by four per step.

For even $R$, use the spatial cube $Q_R=\{0,\ldots,R-1\}^3$. Transport the imaginary parts of the $12$-plaquettes on the coarse time slice $t$ to the corner by fixed spatial paths, and set
\[
 Y_t=\frac{\sqrt\beta}{2R^{3/2}}\sum_{x\in Q_R}(-1)^{x_1}
 {\rm Ad}_{\tau_{0\leftarrow x}}\operatorname{Im}V_{12}(t,x),
 \qquad O_t(u)=\exp(-u|Y_t|^2),\quad u>0 .
 \tag{4}
\]
These scalars are gauge invariant, bounded by one and supported on a single coarse slice. At fixed $R,k$ the framed paths tend to identity and the alternating sum removes $H$. First take the Wilson limit, then $R\to\infty$. The squared Fourier window is a product Fejér kernel selecting spatial momentum $(\pi,0,0)$. The covariance is bounded and continuous there by (3) and the Maxwell symbol. Thus the vectors tend in law to three independent copies of a real stationary Gaussian process. Write $C_t$ for its one-color covariance. The factor $1/2$ in (4) cancels the magnitude of the coarse curl at this momentum. No assertion of a uniform-in-$k$ interacting Gaussian approximation is used.

## 3. Exact one-slice test

Put
\[
 h_n(s)=(n-|s|)_+/n^2,\quad c_n=h_n*h_n,\quad
 w_n(p)=\left(\frac{\sin(np/2)}{n\sin(p/2)}\right)^4,\quad
 p_l=(\pi+2\pi l)/m,\quad \omega_l=2\operatorname{arsinh}|\sin(p_l/2)|.
\]
In this polarization the exact answer is
\[
 C_t=\frac1m\sum_{l=0}^{m-1}\frac{w_m(p_l)}{2\sinh\omega_l}
             \sum_s c_m(s)e^{-\omega_l|mt+s|}
   +\frac1\gamma\sum_{n=1,2,\ldots,m/2}^{\rm dyadic}
       [c_n(0)-2c_n(n)]c_n(nt).
 \tag{5}
\]
Indeed, on the transverse component the connector gradient drops out. The length-two factor in the polarized direction telescopes to $m$ at zero momentum and all nonzero images in the two other spatial directions are killed by the centered filter. The successive factors $\cos^2(p/2)$ in amplitude telescope to the transform of $h_m$. The decimation and length factors give $1/m^2$ in Fourier space; summing the temporal images and integrating changes this to $1/m$ in (5). The inverse temporal transform of $(4\sin^2(p_0/2)+4\sin^2(p_l/2))^{-1}$ is $e^{-\omega_l|t|}/(2\sinh\omega_l)$. For white link noise the transform is a delta and $n^{-1}\sum_l w_n((\pi+2\pi l)/n)=c_n(0)-2c_n(n)$. This derives both terms.

For $t\ge2$ there is no overlap. The noise term vanishes, and
\[
 C_t=\widetilde C_t=\sum_l a_l \lambda_l^t,\qquad
 \lambda_l=e^{-m\omega_l},\qquad
 a_l=\frac{w_m(p_l)}{2m\sinh\omega_l}
 \left(\frac{\sinh(m\omega_l/2)}{m\sinh(\omega_l/2)}\right)^4>0 .
\]
At $t=1$ there is a correction $C_1-\widetilde C_1=B_m/\gamma-A_m$, with
\[
 B_m=\sum_{n<m}^{\rm dyadic}[c_n(0)-2c_n(n)]c_n(n),\qquad
 A_m=\frac1m\sum_l w_m(p_l)
 \sum_{r=1}^{m-2}c_m(m+r)\frac{\sinh(r\omega_l)}{\sinh\omega_l}.
 \tag{6}
\]
This follows by restoring the absolute value for the negative separations in (5). The scalar Hankel matrix $(C_{i+j+1})_{i,j\ge0}$ is positive semidefinite exactly when the correction is nonnegative. For necessity take a polynomial with constant coefficient 1 vanishing at the finitely many $\lambda_l$. For sufficiency add the correction as a mass at zero.

The gauge-invariant quadratic test has covariance $6 C_t^2$. Since $C_1>0$, the sign of the correction is unchanged on squaring. Apply the polynomial argument to the finitely many $\lambda_l\lambda_j$. The same failure holds for (4) at sufficiently small $u>0$, by $L^2$ convergence of $(1-O_t(u))/u$ in the Gaussian limit. For the sharp sign test, positive correction proves positivity in this scalar Hankel channel only.

| $m$ | $A_m$ | $B_m$ | Example of negative correction |
|---|---:|---:|---:|
| 2 | 0 | 0 | none |
| 4 | $5/2048$ | $1/64$ | $-1/2048$ at $\gamma=8$ |
| 8 | $489/131072$ | $79/4096$ | $-15/131072$ at $\gamma=16/3$ |
| 16 | $8519417/8388608$ | $5287/262144$ | negative even at $\gamma=1$ |

The exact computations use the constant coefficient modulo $z^m+1$ to average Laurent polynomials over the $e^{ip_l}$. The hyperbolic ratio obeys $U_0=0,U_1=1,U_{r+1}=(4-z-z^{-1})U_r-U_{r-1}$. The last term $r=m-2$ for $l=m/2-1$ alone grows at least as $c\,m^{-9} e^{c' m}$ for $m\ge 4$ since $c_m(2m-2)=m^{-4}$, $w_m(p_l)\ge m^{-4}$ and $\omega_l$ is bounded below away from zero. Meanwhile $B_m$ is bounded by a convergent dyadic sum of $O(n^{-2})$. This proves eventual failure for every fixed $\gamma$.

### An explicit bounded witness at two steps

For $m=4,\gamma=8$, `alias_checks.py` encloses all three values by rational arithmetic with width less than $10^{-25}$. Rounded values are
\[
 C_1=0.009892296896,\qquad C_2=0.000514887364,\qquad
 C_3=0.000025850626 .
\]
Use $u=1$ in (4) and center each scalar. The limiting covariance is
\[
 G_t=(1+2C_0)^{-3}\big[(1-z_t)^{-3/2}-1\big],
 \qquad z_t=\frac{4 C_t^2}{(1+2C_0)^2}.
\]
At these lags $0\le z_t<1/2500$. Dividing by the positive common factor $6/(1+2C_0)^5$, the result lies between $C_t^2$ and $(251/250)C_t^2$ by the mean value theorem. The centered combination at positive times $1,2$ with coefficients $1,-400$ therefore has reflected form, in the same units, at most
\[
 (251/250)(C_1^2+400^2 C_3^2)-800 C_2^2<-6\cdot 10^{-6}.
\]
First choose a sufficiently large **fixed**, even $R$ by the strict inequality. Then bounded convergence in law gives a negative form in the true non-Abelian blocked measure for all sufficiently large members of the sequence. Centering is allowed since constants belong to the positive algebra. No numerical precision assumption on simulations of that measure is needed.

## 4. What survives

A spatial observable on coarse slice $t$ uses bare times in
$[mt-(m-1),mt+(m-1)]$. This follows by adding the radii $1+2+\cdots+m/2$. The fresh randomizations in the two cones are independent conditional on the bare field when the cones are disjoint. On positive times whose cones stay on the positive side of a bare reflection, integrate out all their randomizations there. Exact reflection covariance identifies the other conditional expectation with its reflected partner. The ordinary Wilson reflection inequality proves the buffered one. On a torus the opposite reflection plane also needs a buffer.

In particular, (5) gives a **uniformly positive** separated signal at $t=3$ for the free process, at every depth. Keep $l=0$, use $w_m(\pi/m)\ge(2/\pi)^4$, $m\omega_0\le\pi$, $m\sinh\omega_0\le\sqrt2\pi$, and bound the temporal moment by 1 from below. This yields
\[
 C_3\ge (2/\pi)^4 e^{-3\pi}/(2\sqrt2\pi).
\]
It is the transfer of a separated signal to fixed physical distance that requires thermal multiscale estimates. A negative test at separation one does not imply loss of this signal.
