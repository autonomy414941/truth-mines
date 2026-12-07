# The first relativistic correction to the Lorentz-scalar Dirac Keller minimum

For every dimension $d\ge2$, every finite $p>d$ and every mass $m>0$, we compute the first two nonconstant terms of the globally optimized Dirac gap edge as the potential budget tends to zero. The correction to the Schrödinger prediction is strictly positive. We also determine the asymptotic peak height and profile of **every** optimizing potential, allowing signed potentials and imposing no symmetry.

## Reusable core & next barrier

Squaring the Dirac operator gives uniform compactness on the Schrödinger length scale *before* the scaled potentials have any uniform height bound. The optimality equation then upgrades that compactness to uniform convergence of the potentials. This allows one to use the exact lower-component Schur complement at a moving optimizer. Its leading term has a global variational lower bound, so its next term can be evaluated at the limiting Schrödinger state without differentiating a branch of optimizers.

In particular, all weak-coupling optimizers satisfy $\|V\|_\infty<m$, the mass-gap condition singled out in Remark 4.6 of Gontier–Van Den Bosch. Their sign is positive on each fixed ball in the centered, rescaled variables once the budget is small enough. The limiting profile decays to zero at infinity. A sign or symmetry theorem on the entire space is left open here, since convergence in the uniform norm gives no relative error bound there. This argument leaves the finite-budget optimization and the three-dimensional zero-mode conjecture open.

## Constants and theorem

Use Hermitian Dirac matrices with the usual Clifford relations. Write $D=-i\boldsymbol\alpha\cdot\nabla$ and $H_V=D+(m-V)\beta$ on $\mathbb R^d$. The budget is $\|V\|_p\le\alpha$ for real $V$. Put

$$
\Lambda(\alpha)=\inf_{\|V\|_p\le\alpha}\operatorname{dist}(0,\sigma(H_V)),\qquad
a=(2m)^{-1},\qquad h=\alpha^{1/(2-d/p)},\qquad r=2p/(p-1).
$$

As in Gontier–Van Den Bosch, Remark 2.3, the infimum also gives the optimized positive edge. A negative eigenvalue can be made positive by reflecting both the operator and the potential and reversing the spectral sign. Put

$$
-E=\inf_{\|f\|_2=1}\{a\|\nabla f\|_2^2-\|f\|_r^2\},\qquad
W_*=\frac{Q^{2/(p-1)}}{\|Q^2\|_{p/(p-1)}^{1/(p-1)}} .
$$

Here $Q$ denotes the positive, centered, radial, $L^2$-normalized minimizer. In particular $\|W_*\|_p=1$ and $(-a\Delta-W_*)Q=-EQ$. The scalar compactness and uniqueness statements used below are Theorem 4.1 and Lemma 4.2 of Carlen–Frank–Lieb after a dilation. The exponent $r$ is strictly Sobolev-subcritical. Dilation of a trial function gives $E>0$ since $d/p<2$. The scalar equation gives bounded $Q,W_*$ and $Q\in H^2$ (equivalently use the regularity in the cited ground-state result). [Scalar variational theorem](https://arxiv.org/pdf/1301.5032)

**Theorem.** With these normalizations,

$$
\Lambda(\alpha)=m-Eh^2+Ch^4+o(h^4),\qquad
C=a^2\int_{\mathbb R^d}(E+W_*)|\nabla Q|^2\,dx>0 .
$$

For any choice of optimizing potentials $V_\alpha$ there exist centers $x_\alpha$ such that

$$
h^{-2}V_\alpha(x_\alpha+\cdot/h)\longrightarrow W_*
\quad\text{in both }L^p\text{ and }L^\infty .
$$

Consequently $\|V_\alpha\|_\infty=h^2(\|W_*\|_\infty+o(1))$, uniformly over the choice of optimizer. In particular the comparison with the optimal Schrödinger energy $m-Eh^2$ is strict for all sufficiently small positive budgets.

## Proof

**A trial state to fourth order.** Dilate space by $y=h x$. Then $V(x)=h^2 W(hx)$ has $\|V\|_p=\alpha\|W\|_p$. In the positive and negative $\beta$ eigenspaces write

$$
H=hD+(m-h^2W)\beta=
\begin{pmatrix}m-h^2W&hT^*\\ hT&-m+h^2W\end{pmatrix}.
$$

The Clifford identities give $T^*T=-\Delta$ on the upper space and $|T(Q\xi)|^2=|\nabla Q|^2$ pointwise for any constant upper unit spinor $\xi$, since $Q$ is real. Choose $W=W_*$, $u=Q\xi$, and the trial pair $F=(u,haTu)$. Put $\lambda_0=m-Eh^2$. Direct multiplication gives

$$
(H-\lambda_0)F=(0,h^3a(E+W_*)Tu).
$$

In $\|HF\|^2/\|F\|^2$ the squared residual is $O(h^6)$, and the cross term is $2\lambda_0 h^4 C/(1+h^2a^2\|Tu\|^2)$. Taking the square root bounds $\Lambda(\alpha)$ above by $m-Eh^2+Ch^4+O(h^6)$.

**Compactness from the squared energy.** Take any sequence $h\downarrow0$. Use the existence, domain and constrained Euler–Lagrange results of Gontier–Van Den Bosch (Theorem 1.1, Proposition 2.1, §4.2). For small $h$, an optimizer has norm exactly $\alpha$ and an eigenvalue with magnitude $\lambda=\Lambda(\alpha)\to m$, $0<\lambda<m$. If necessary apply the reflection in Remark 2.3 so the signed eigenvalue is positive. Reversing this reflection at the end preserves the radial limit and both norms. Write $\Psi=(u,v)$ for the dilated eigenspinor normalized in $L^2$, and $\|W\|_p=1$ for its dilated potential. All unlabelled inner products and norms below are in $L^2$. [Dirac variational results](https://arxiv.org/html/2610.36240v1)

Set $X=\|\nabla\Psi\|$ and $\theta=d/p<1$. Interpolation and Hölder give $\|W\Psi\|\le c X^\theta$ and $\left|\int W|\Psi|^2\right|\le cX^\theta$, the latter using $\|\Psi\|_r^2\le cX^\theta$. In the former use exponent $2p/(p-2)$. Expansion in the domain $H^1$ gives

$$
\frac{\lambda^2-m^2}{h^2}
=X^2-2m\int W|\Psi|^2-2h\,\mathrm{Re}\langle D\Psi,W\beta\Psi\rangle+h^2\|W\Psi\|^2 .
$$

The mixed kinetic/mass term vanishes by anticommutation. The left side is nonpositive and the right side is at least $X^2-cX^\theta-ch X^{1+\theta}$. This bounds $X$ uniformly for $h\le1$. The last two terms of the expansion are now $O(h)$. Define $F_0(\Psi)=aX^2-\|\Psi\|_r^2$. Applying the scalar bound to $|\Psi|$ gives $F_0(\Psi)\ge-E$. Consequently

$$
-E\le F_0(\Psi)\le aX^2-\int W|\Psi|^2
=\frac{\lambda^2-m^2}{2mh^2}+O(h)\le-E+O(h).
$$

Thus $e_h=(m-\lambda)/h^2\to E$. The functions $|\Psi|$ form a scalar minimizing sequence, and $X^2-\|\nabla|\Psi|\|^2\to0$. By scalar compactness we can translate and take a subsequence so $|\Psi|\to Q$ in $H^1$. The translated spinors are bounded in $H^1$ and tight in $L^2$ by this modulus convergence. Rellich compactness gives a strong $L^2$ limit $\Psi_0$ with $|\Psi_0|=Q$. Weak lower semicontinuity and the modulus inequality sandwich its gradient norm between $\|\nabla Q\|$ and $\lim X=\|\nabla Q\|$. Hence $\Psi\to\Psi_0$ strongly in $H^1$. The identity $|\nabla\Psi_0|^2=|\nabla Q|^2+Q^2|\nabla(\Psi_0/Q)|^2$ on compact sets gives $\Psi_0=Q\eta$ for a constant unit spinor $\eta$. Finally $(m+\lambda)v=hTu+h^2Wv$ implies $\|v\|=O(h)$. Thus $\eta=(\xi,0)$ is an upper spinor.

**Uniform bounds on moving optimizers.** The Euler–Lagrange equation with its multiplier eliminated by $\|W\|_p=1$ reads, with $p'=p/(p-1)$ and $b=1/(p-1)$,

$$
\rho=|u|^2-|v|^2,\qquad
W=\frac{\operatorname{sgn}(\rho)|\rho|^b}{\|\rho\|_{p'}^b}.
$$

Strong $H^1$ convergence gives $\rho\to Q^2$ in $L^{p'}$. The signed power is continuous from $L^{p'}$ to $L^p$, since $bp=p'$ and $0<b<1$. This already gives $W\to W_*$ in $L^p$.

To obtain a uniform estimate at points of large $|W|$, use the free resolvent *after* dilation. Multiplying the eigenvalue equation by $hD+m\beta+\lambda$ gives, distributionally,

$$
\Psi=(hD+m\beta+\lambda)(-\Delta+k_h^2)^{-1}(W\beta\Psi),
\qquad k_h^2=(m+\lambda)e_h\longrightarrow 2mE>0 .
$$

For $1<t<\infty$ the operator preceding $W\beta\Psi$ is bounded from $L^t$ to $W^{1,t}$ uniformly for small $h$, by the $W^{2,t}$ estimate for the scalar shifted Laplacian with $k_h$ in a compact subinterval of $(0,\infty)$. Starting from $\Psi\in L^s$ with $s=2$, apply this bound with $1/t=1/p+1/s<1$. Set $\delta=1/d-1/p>0$. If $1/s\ge\delta$, Sobolev embedding gives a new exponent $1/s_{\rm new}=1/s-\delta/2$ (also valid at $t=d$). After finitely many steps $1/s<\delta$, hence $t>d$ and $\Psi$ is uniformly bounded. One last application with $t=p$ gives a uniform $W^{1,p}$ bound and therefore a uniform Hölder bound. Combined with strong $L^2$ convergence this gives uniform convergence to $(Q\xi,0)$ because a discrepancy of fixed height would persist on a ball of fixed radius. The normalized signed power now gives $W\to W_*$ uniformly. The argument applies to every sequence of optimizers. Taking the infimum over translations of the sum of the two norm distances, and choosing approximate minimizing translations, yields the asserted centers for the full family.

**Matching lower coefficient.** Now $m+\lambda-h^2W=2m-h^2(e_h+W)$ is uniformly bounded away from zero. Eliminate $v=hTu/(m+\lambda-h^2W)$ from the two block equations, testing the first against $u$. For $U=u/\|u\|$ the resulting form identity is

$$
-e_h=\int\frac{|TU|^2}{2m-h^2(e_h+W)}-\int W|U|^2 .
$$

Expanding the reciprocal uniformly, using $\|TU\|=\|\nabla U\|=O(1)$, gives

$$
-e_h=a\|\nabla U\|^2-\int W|U|^2
+h^2 a^2\int(e_h+W)|TU|^2+O(h^4).
$$

The first two terms together are at least $-E$ for every $h$. On the convergent subsequence $TU\to T(Q\xi)$ strongly in $L^2$, $e_h\to E$, and $W\to W_*$ uniformly, so the coefficient of $h^2$ tends to $C$. This gives the matching lower limit of $(\lambda-m+Eh^2)/h^4$ along a further subsequence of every sequence. The trial bound completes the proof. Strict positivity follows from $E>0$ and $\|\nabla Q\|>0$.

## Primary-source comparison and checks

Gontier–Van Den Bosch establish attainment at all budgets for $p>d$, describe the stationarity equation before the zero-mode threshold, exclude zero modes in dimensions one and two and for radial potentials, and explicitly solve the one-dimensional optimization. Their Lemma 2.4 gives a linear lower edge bound. The two-term formula here concerns the *optimized* scalar-mass problem with dimension at least two, including the effect of varying the potential with the budget. [Theorems 1.1–1.2, Proposition 1.4 and Appendix A](https://arxiv.org/html/2610.36240v1)

Dolbeault–Gontier–Pizzichillo–Van Den Bosch treat the electrostatic perturbation $-VI$ and its leading nonrelativistic Keller limit in Proposition C.1. Boussaïd–Comech construct Soler solitary waves near the mass edge and control the spinor components on their branch. Our lower bound applies to global Lorentz-scalar optimizers regardless of which solution branch attains the minimum. [Electrostatic problem](https://arxiv.org/pdf/2210.03091) · [Soler solitary waves, Theorem 2.1](https://arxiv.org/pdf/1606.07308)

As a calibration, in one dimension let $\Delta=m-\lambda$. Expanding the exact budget integral in Appendix A of Gontier–Van Den Bosch gives $\alpha^p=\mathrm{const}\,\Delta^{p-1/2}(1+B\Delta/m+O(\Delta^2))$ with $B=1/4+p/[2(2p+1)]$. Inverting gives $mC/E^2=B/(p-1/2)$. The scalar equation in dimension one gives $Q=A\,\mathrm{sech}^{p-1}(kx)$, $k=\sqrt{E/a}/(p-1)$ and $W_*=pE\,\mathrm{sech}^2(kx)/(p-1)$ by substitution. Under $Q^2\,dx$ the variable $t=\tanh(kx)$ has density proportional to $(1-t^2)^{p-2}$. Thus the integral for $mC/E^2$ is half the mean of $t^2[1+p(1-t^2)/(p-1)]$, giving the same ratio $(4p+1)/(2(2p-1)(2p+1))$. The [exact verifier](verify_edge_correction.py) compares these routes, checks the scaled block identities and tests altered signs and denominators. The general theorem uses the analytic proof above. [One-dimensional budget integral](https://arxiv.org/html/2610.36240v1#A1)

See the [audit](audit.md), [opening prior-art search](opening-prior-work.md) and [final prior-art search](prior-work.md).
