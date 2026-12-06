# Critical-scale oscillation and Dirichlet energy in planar SQG

Any finite-time breakdown of smooth planar SQG with a uniform Hölder bound of positive exponent on the rescaled scalar gradient forces at least logarithmic growth of the squared $L^2$ norm of the scalar gradient. This covers both inviscid SQG and supercritical fractional dissipation. The estimate permits the point of largest gradient to move freely between scales. Smooth radial solutions show that the square-sum exponent in the underlying inviscid oscillation estimate is optimal.

For bounded smooth inviscid surface quasi-geostrophic flow, oscillations observed on shrinking balls at **different times** satisfy a square-sum bound by the scalar Dirichlet integral at **one later time**. The center moves with the velocity averaged at radius $T-t$. The bound allows arbitrary concentration of the gradient, spatially intermittent oscillations, and an exponentially decaying spatial weight on the later energy. A second estimate counts scales with fixed positive oscillation using energy in a single ball. For supercritical dissipation we prove a local square-sum estimate under a Type I gradient bound of arbitrary size. For exact inviscid similarity profiles we also identify the coefficient of logarithmic Dirichlet growth from a differentiable angular trace.

## Reusable core & next barrier

* A ball transported for one scale of time by an incompressible BMO drift has a quantitative tail relative to the mean-drift center. A stopped displacement estimate gives an exponential tail in the ratio of displacement to the time scale. Mean oscillations over concentric dyadic balls at the observation time are square summable in the planar Dirichlet integral. Combining these facts accommodates a different observation time in every slab.
* Under a Type I gradient bound, the whole transported ball stays inside a fixed dilate. Supercritical fractional diffusion changes the scalar along a characteristic by at most a constant times $(T-t)^{1-2\gamma}$.
* For a stationary similarity profile the outward similarity flow maps one large circle to every larger one. Its divergence determines the angular Jacobian even when angular derivatives of the velocity lack a uniform far-field bound.
* Dyadic Fourier localization gives the spatial square-sum bound even after optimizing the center at every scale. A scale-invariant Hölder bound on the gradient turns any breakdown into persistent oscillation on this sequence of balls.
* A singularity could concentrate gradient in cores whose scalar oscillation tends to zero, or accumulate the energy required by these estimates. Controlling either mechanism for smooth finite-energy initial data is the next barrier to continuation. No example attaining the profile growth law is known here.

## Setting

Write $\tau(t)=T-t$, $\Lambda=(-\Delta)^{1/2}$, and consider

$$
 \partial_t\theta+u\cdot\nabla\theta=-\nu\Lambda^\beta\theta,\qquad
 u=\mathcal R^\perp\theta,\qquad \nabla\cdot u=0
 \quad\text{on }\mathbb R^2,\quad T-R\le t<T .
$$

Use $\nu=0$ for inviscid SQG, or $\nu>0,\ 0<\beta=2\gamma<1$. Assume a classical solution with $|\theta|\le A$ and smooth complete flow on each compact time subinterval. Smooth decaying solutions on their classical lifespan are included. The endpoint Riesz transform of a bounded scalar is defined modulo spatial constants. Use nondimensional space and time. For every time take $u-\mathcal R^\perp\theta$ spatially constant in the quotient definition and fix a locally smooth representative giving the stated flow. All transport estimates allow time-dependent spatial constants when the center moves with that drift. Write $f_B=\fint_B f$,
$v_q(f,B)=(\fint_B|f-f_B|^q)^{1/q}$. Dirichlet energy means $\int|\nabla\theta|^2$.

Fix $K>0,\ h_j=2^{-j}R,\ I_j=[T-h_j,T-h_j/2]$. For a given center $a$, let

$$
 V_j=\max_{t\in I_j}v_2(\theta(t),B_{K\tau(t)}(a(t))).
$$

Write $s$ for any observation time $T-h_N/2\le s<T$. Constants are independent of $T,R,s,N$ and of the starting center.

## Theorem 1. Inviscid oscillation measured at different times

Let $\nu=0$ and $a'(t)=u(t)_{B_{\tau(t)}(a(t))}$. For every $m>0$,

$$
 \sum_{j=0}^N V_j^2\le C_{m,A,K}
 \int_{\mathbb R^2}\frac{|\nabla\theta(x,s)|^2}
 {(1+|x-a(s)|/R)^m}\,dx. \tag{1}
$$

The weight in (1) can also be taken to be $\exp(-c_{A,K}|x-a(s)|/R)$ with coefficient $C_{A,K}$. For each $\delta>0$ there are $L,C<\infty$, depending only on $A,K,\delta$, such that

$$
 \#\{0\le j\le N: V_j\ge\delta\}
 \le C\int_{B_{LR}(a(s))}|\nabla\theta(x,s)|^2\,dx. \tag{2}
$$

Both conclusions hold for a bounded passively transported scalar with smooth incompressible velocity of uniformly bounded spatial BMO seminorm generating a complete flow, with additional dependence on that seminorm. For SQG the classical endpoint estimate for the Riesz transform bounds it by $C A$. [Fefferman–Stein](https://doi.org/10.1007/BF02392215), [John–Nirenberg](https://doi.org/10.1002/cpa.3160140317).

In particular bounded local energy in the balls of (2) along a sequence approaching $T$, for every fixed dilate, forces $V_j\to0$. A positive lower density of slabs with $V_j\ge\delta$ forces local Dirichlet energy at least of order $\log(R/(T-s))$ as $s\uparrow T$. Equation (1) also detects oscillations of decreasing amplitude when their squared amplitudes have divergent sum.

### Spatial estimate

For concentric $D_i=B_{2^{-i}r}(z)$,

$$
 \sum_{i\ge0}v_4(f,D_i)^2\le C\int_{D_0}|\nabla f|^2. \tag{3}
$$

Indeed let $A_i=D_i\setminus D_{i+1}$, $b_i=f_{A_i}$, $e_i=\int_{A_i\cup A_{i+1}}|\nabla f|^2$. The planar Poincaré–Sobolev inequality on the fixed connected annuli of outer-to-inner radius ratios two and four, after rescaling, bounds $(\fint_{A_i}|f-b_i|^4)^{1/2}$ and $|b_{i+1}-b_i|^2$ by $C e_i$. On $A_k$ telescope from $b_k$ to $b_i$. Cauchy–Schwarz gives an upper bound $C(k-i+1)\sum_{d=i}^k e_d$ for $(\fint_{A_k}|f-b_i|^4)^{1/2}$. Square roots of the area fractions are at most $2^{-(k-i)}$. Using $\sqrt{\sum x_k}\le\sum\sqrt{x_k}$ and replacing $b_i$ by the ball average at cost at most two in norm yields

$$
 v_4(f,D_i)^2\le C\sum_{k\ge i}2^{-(k-i)}(k-i+1)\sum_{d=i}^k e_d.
$$

Summation uses $\sum_{l\ge0}2^{-l}(l+1)^2<\infty$ and double coverage of the annuli. The bound also holds with $v_2$.

### How far a material ball travels

Fix $t\in I_j,\ h=h_j$, and let $E=B_{K\tau(t)}(a(t))$. Its area is comparable to $h^2$, with constants depending on $K$. Denote its transported image at $s$ by $F$. For $p>2,\ b=2^l h\ge 2(K+1)h$, we claim

$$
 |F\setminus B_b(a(s))|/h^2
 \le C_{p,A,K}(1+l)^p\,2^{-(p-2)l}. \tag{4}
$$

Stop each particle at its first exit from the moving ball of radius $b$, or at $s$. Those ending outside have traveled at least $b-Kh$ relative to the center. Minkowski's integral inequality, incompressibility before stopping, and positivity give

$$
 (b-Kh)|F\setminus B_b(a(s))|^{1/p}
 \le \int_t^s\|u(v)-a'(v)\|_{L^p(B_b(a(v)))}\,dv.
$$

Only moving particles prior to their individual stopping times enter this integral. By John–Nirenberg and telescoping means on concentric balls, the integrand is at most
$C_p A\, b^{2/p}(1+\log(b/\tau(v)))$. Here $\tau(v)\le h\le b$ and $\int_0^h\log(h/\sigma)d\sigma=h$. This proves (4). On a compact preterminal interval the mean drift is smooth in space. Its growth at infinity is at most logarithmic, by comparison of two ball averages with a common containing ball and dyadic telescoping, so its center ODE is complete.

### Summation and localization

At time $s$ abbreviate $f=\theta(s)$ and $D_i=B_{2^{-i}R}(a(s))$ for all integer $i$. Transport preserves both $\theta$ and area. Test the variance on $E$ against the constant $c_j=f_{D_j}$. In $D_j$ the resulting integral divided by $|E|$ is at most $C_K v_4(f,D_j)^2$. On the shells $D_{j-l}\setminus D_{j-l+1}$, $l\ge1$, Cauchy–Schwarz bounds its contribution by

$$
 C_K \frac{|F\setminus D_{j-l+1}|^{1/2}|D_{j-l}|^{1/2}}{h^2}
       \left(\fint_{D_{j-l}}|f-c_j|^4\right)^{1/2}.
$$

The first factor including $C_K$ is bounded by $w_l=C_{p,A,K}(1+l)^{p/2}2^{-(p/2-2)l}$, by (4) for large $l$ and $|F|=|E|$ for the remaining finitely many shells. Set $w_0=C_{p,A,K}$. Adjacent ball averages differ by at most $C v_4(f,D_i)$ for $D_{i+1}\subset D_i$. Telescoping and Cauchy–Schwarz bound the final fourth-moment factor by $C(l+1)\sum_{i=j-l}^j v_4(f,D_i)^2$. The bound is uniform in the choice of $t$ in each slab. Summing over $j$, then using (3) starting at $D_{-l}$, gives

$$
 \sum_{j=0}^N V_j^2\le C\sum_{l\ge0} w_l(l+1)^2
                    \int_{D_{-l}}|\nabla f|^2.
$$

Choose $p>2m+6$. At a point at distance $d$ from $a(s)$, only $2^l R\ge d$ contributes. The sum of the corresponding weights is at most $C_{m,A,K}(1+d/R)^{-m}$, proving (1).

**Exponential localization.** In fact the weight in (1) can be replaced by $e^{-c|x-a(s)|/R}$ with positive $c,C$ depending only on $A,K$. Keep the two contributions to the stopped $L^p$ estimate separate. The John–Nirenberg exponential tail gives $(\fint_{B_b}|u-u_{B_b}|^p)^{1/p}\le C A p$ for $p\ge2$, while the mean difference costs $CA(1+\log(b/\tau(v)))$, independently of $p$. Thus, with $q=b/h\ge2(K+1)$,

$$
 |F\setminus B_b(a(s))| \le \pi b^2
       \left[\frac{CA(p+1+\log q)}{q-K}\right]^p .
$$

Here $C$ is absolute, independent of $p$. For each shell with sufficiently large $q$, choose $p=\lfloor q/(8C(A+1))\rfloor$, enlarging $C\ge1$ once if necessary. The bracket is at most $1/2$ and $p\ge \kappa_A q$ for a fixed $\kappa_A>0$. Consequently the squared-variance shell coefficient in the preceding argument is at most $C2^{2l}\exp(-c_A2^l)$, after adjusting constants for the inner boundary of the shell and small $l$. The sum of these coefficients times $(l+1)^2$ over $2^lR\ge d$ is at most $C\exp(-c d/R)$. This gives the claimed estimate with the same center and terminal time.

For (2) take $A>0,\ 0<\delta\le A$, since the other cases are immediate. On a ball with variance at least $\delta^2$, each of the positive and negative parts of $\theta-\theta_E$ has average at least $\delta^2/(4A)$, by the zero mean and $|\theta-\theta_E|\le2A$. Thus each of the two sets where the signed departure is at least $\delta^2/(8A)$ has area at least $|E|\delta^2/(16A^2)$. Choose a fixed dyadic $L$ so that (4) loses less than half this area outside $B_{Lh}(a(s))$. Each band retains at least half its area inside. Whichever side contains the terminal ball mean, the opposite band lies at distance at least $\delta^2/(8A)$ from it (if the mean is between the bands, choose the side across the original mean). Hence the terminal mean square oscillation on that ball exceeds a fixed positive constant. Sum (3) on the balls of radii $Lh_j$. This proves (2).

## Theorem 2. A material center with supercritical dissipation

Assume $\tau\|\nabla\theta(t)\|_\infty\le M<\infty$. Let $a$ be a material center, or any absolutely continuous center with $|a'-u(a,t)|\le D<\infty$ almost everywhere. For inviscid or supercritical dissipative SQG,

$$
 \sum_{j=0}^N (V_j-d_j)_+^2
 \le C_{A,M,K,D}\int_{B_{LR}(a(s))}|\nabla\theta(x,s)|^2\,dx,\quad
 d_j=\frac{C_\beta\nu A^{1-\beta}M^\beta}{1-\beta}h_j^{1-\beta}. \tag{5}
$$

Here $L=L(A,M,K,D)$, and $d_j=0$ in the inviscid case. In the displayed error, $C_\beta$ includes the spatial kernel factors $1/\beta+1/(1-\beta)$ and the fractional Laplacian normalization. The separate factor $1/(1-\beta)$ comes from time integration. The sequence of errors is square summable for every fixed $\beta<1$.

For the SQG kernel, whose size and first derivative are at most $C|z|^{-2}$ and $C|z|^{-3}$, respectively, odd cancellation gives

$$
 |u(x,t)-u(y,t)|\le C(M+A)+CA\log^+(|x-y|/\tau). \tag{6}
$$

To see this, set $\rho=\max(\tau,|x-y|)$ and split at a smooth radial cutoff of radius $2\rho$ around each evaluation point. In each near integral subtract the scalar at its center inside radius $\tau$ using oddness, at cost $CM$. The remaining annulus costs $CA(1+\log(\rho/\tau))$. The far kernel has $L^1$ gradient at most $C/\rho$, so its translated difference costs $CA|x-y|/\rho$. This last argument also defines the increment for nondecaying scalars.

For a trajectory from $E$ put $H=\max_{v\in[t,s]}|X(v)-a(v)|/h$. Integrating (6), using $\log^+(Hh/\tau(v))\le\log^+ H+\log(h/\tau(v))$, gives
$H\le K+D+C(M+A)+CA(1+\log^+H)$.
Consequently $H\le L$ uniformly. Along each particle the change of scalar has absolute value at most $d_j$. Indeed the fractional Laplacian integral against $\min(2A,\|\nabla\theta\|_\infty|z|)|z|^{-2-\beta}$ is bounded by $C_\beta A^{1-\beta}\|\nabla\theta\|_\infty^\beta$, and $\int_0^h \sigma^{-\beta}d\sigma=h^{1-\beta}/(1-\beta)$. Constant scalars are immediate. Test the original variance against the later mean on $B_{Lh}$. Minkowski, area preservation, and $F\subset B_{Lh}$ bound $V_j$ by $d_j+C_{K,L}v_2(f,B_{Lh})$. Equation (3) proves (5).

Bounded later local energy along a sequence therefore implies $V_j\to0$. The rescaled scalars are uniformly $M$-Lipschitz. A departure of fixed size from their mean at any point of $B_K$ persists on the intersection with a ball of fixed radius $0<r\le K$ about that point. This intersection contains a ball of radius $r/2$, contradicting vanishing rms oscillation. Thus pointwise oscillation also tends to zero on the same rescaled balls.

## Exact similarity profiles

Put $y=(x-x_*)/\tau,\ \sigma=-\log\tau$. An amplitude-preserving inviscid profile satisfies

$$
 Q_\sigma+(y+U)\cdot\nabla Q=0,\qquad U=\mathcal R^\perp Q .
$$

The chosen representative of the velocity is part of the profile equation.

**Corollary 3 (periodic profiles).** Suppose $Q,U$ are smooth, periodic in $\sigma$ with period $P>0$, and $Q,\nabla_y Q$ are uniformly bounded. If $Q$ is nonconstant, there exist $c>0,r_0<\infty$ such that $\int_{B_r}|\nabla Q(y,\sigma)|^2dy\ge c\log r$ for all $r\ge r_0$ and every phase. No integrability at spatial infinity is required.

Indeed at one phase a ball $B_K(0)$ has rms oscillation $\delta>0$ (a spatially constant solution is constant in time). This observation recurs once per period. Apply (5) on physical times $[-1,0)$ with center $x_*=0$ by translation, $M=\sup|\nabla Q|$, and $D=\sup_\sigma|U(0,\sigma)|$. The logarithmic velocity growth in (6) ensures completeness up to each preterminal time. Each dyadic slab spans $\log 2$ units of phase and contains at most $1+\lfloor(\log 2)/P\rfloor$ of the chosen observations. The number of distinct completed active slabs before $s=-e^{-S}$ is at least $c_P S-O_P(1)$. In two dimensions the later Dirichlet integral in $B_L$ is exactly that of $Q(\cdot,S)$ in $B_{Le^S}$. For a prescribed phase choose the largest $S$ at that phase with $Le^S\le r$. The loss in $S$ is less than $P$.

**Theorem 4 (stationary profiles).** Suppose $Q=\Theta(y)$ is smooth, bounded and globally Lipschitz, and $U(y)$ is a smooth representative of $\mathcal R^\perp\Theta$ satisfying the stationary profile equation. There is $H\in C^1(S^1)$ with

$$
 \Theta(r,\cdot)\longrightarrow H\quad\text{in }C^1(S^1),\qquad
 \lim_{r\to\infty}\frac{1}{\log r}\int_{1<|y|<r}|\nabla\Theta|^2\,dy
 =\int_0^{2\pi}|H'(\phi)|^2\,d\phi . \tag{7}
$$

The coefficient vanishes exactly for constant profiles. In particular, sublogarithmic energy even along one unbounded sequence excludes a nonconstant stationary profile.

By (6) at unit scale $|U(y)|\le C(1+\log^+|y|)$ including the fixed normalization at zero. Write $B=y+U$, $B_r=B\cdot e_r$, $B_\phi=B\cdot e_\phi$. Choose a fixed $r_*>1$ so $B_r\ge r/2$ beyond $r_*$. Along the forward orbit from angle $\alpha$ on this circle let $h_r(\alpha)$ be the angle at radius $r$ and $t_r(\alpha)$ the travel time. Uniqueness and backward passage to $r_*$ give circle diffeomorphisms for each $r$. The angular and time equations are

$$
 \frac{dh_r}{dr}=\frac{B_\phi}{rB_r},\qquad
 \frac{dt_r}{dr}=\frac1{B_r}.
$$

The first right side and the difference of the second from $1/r$ are $O((1+\log r)/r^2)$, uniformly in angle. Hence lifts of $h_r$ converge uniformly to $h_\infty$, and $t_r-\log(r/r_*)$ converges uniformly to a continuous $\ell(\alpha)$.

Since $\operatorname{div}B=2$, the area Jacobian of the fixed-time flow is $e^{2t}$. Take the determinant of the flow direction and the derivative in the starting angle. Adjusting time to hit the target circle adds a multiple of the flow direction and leaves this determinant unchanged. Thus

$$
 h_r'(\alpha)=\frac{r_* B_r(r_*,\alpha)e^{2t_r(\alpha)}}
                    {r B_r(r,h_r(\alpha))}
 \longrightarrow \frac{B_r(r_*,\alpha)}{r_*}e^{2\ell(\alpha)}
 \quad\text{uniformly}.
$$

The limit is positive everywhere. Each circle map has degree one by continuous deformation from the identity at the starting radius. Consequently $h_\infty$ is a degree-one $C^1$ diffeomorphism and the inverses converge in $C^1$. Transport gives $H=\Theta(r_*,\cdot)\circ h_\infty^{-1}$ and the claimed angular convergence. Also $r\Theta_r=-(B_\phi/B_r)\Theta_\phi=O((1+\log r)/r)$. In polar coordinates the energy is the integral against $dr/r$ of $\int[(r\Theta_r)^2+\Theta_\phi^2]\,d\phi$. Taking its logarithmic average proves (7).

If $H$ is constant, the transported data on $r_*$ and the whole exterior equal the same constant. An interior point with a different value would have a neighborhood of positive area on which values stay separated from that constant. Its forward flow stays in $B_{r_*}$ while its area grows by $e^{2t}$, an impossibility. This proves the rigidity assertion.

## Free centers and a lower bound at breakdown

**Theorem 5 (free choice of centers).** In the setting of (1) with finite later Dirichlet integral, replace $V_j$ by

$$
 W_j=\sup_{t\in I_j,\ x\in\mathbb R^2}v_2(\theta(t),B_{K\tau(t)}(x)).
$$

Then $\sum_{j=0}^N W_j^2\le C_{A,K}\|\nabla\theta(s)\|_2^2$. In the setting of (5) the analogous result is $\sum_{j=0}^N (W_j-d_j)_+^2\le C_{A,M,K}\|\nabla\theta(s)\|_2^2$. Centers at different scales may be arbitrarily far apart.

For this result use the global form of (3),

$$
 \sum_{i\in\mathbb Z}\sup_z v_4(f,B_{2^{-i}R}(z))^2\le C\|\nabla f\|_2^2. \tag{8}
$$

Rescale to $R=1$. For smooth dyadic Fourier projections $P_k$ onto $|\xi|\asymp 2^k$, set $b_k=2^k\|P_k f\|_2$. Plancherel and bounded overlap give $\sum b_k^2\le C\|\nabla f\|_2^2$. For $k\le i$, Bernstein's inequality bounds the oscillation by $2^{-i}C\|\nabla P_k f\|_\infty\le C2^{k-i}b_k$. For $k>i$ the normalized fourth moment on any ball, followed by recentering, is at most $C2^{i/2}\|P_k f\|_4\le C2^{(i-k)/2}b_k$. Both kernels are summable in $i-k$, so Young's convolution inequality proves (8). One may first use finite Fourier sums. For $f$ with finite Dirichlet integral the truncations converge modulo constants on each fixed ball in $L^4$ by gradient $L^2$ convergence and planar Poincaré–Sobolev. This gives (8) by finite subsums and passage to the limit.

Start the mean-drift path anew from any chosen $x,t$ in each slab of Theorem 1. Its endpoint at $s$ may depend on the slab and initial ball. The shell proof of (1) still applies before the summation, with each $v_4(f,D_i)$ bounded by its supremum over centers. Apply (8), and sum the weights $w_l(l+1)^2$ with any fixed $p>6$. The same restart with a material path in Theorem 2 and (8) proves the dissipative statement. All estimates are uniform in the finitely many choices, so the separate suprema may be taken.

### Optimal power for oscillation on smooth inviscid solutions

There are exact global smooth SQG solutions that realize the square-sum order in (1) and Theorem 5. Fix $K=1$. Choose a nonzero $g\in C_c^\infty((1/2,1))$ with $\int r g(r)\,dr=0$ (subtract two disjoint bumps with suitable weights). For arbitrary real $b_0,\ldots,b_N$ take

$$
 \theta_N(x)=\sum_{k=0}^N b_k g(|x|/h_k).
$$

This compactly supported smooth radial scalar is stationary in physical coordinates. Its radial stream function gives a tangential velocity, and the ball mean of the velocity about zero is zero. Thus $a(t)=0$ is a mean-drift center. Disjoint supports and polar integration give

$$
 \int|\nabla\theta_N|^2=2\pi\!\int r|g'(r)|^2\,dr\,\sum_{k=0}^N b_k^2,\qquad
 v_2(\theta_N,B_{h_j})^2=2\!\int r g(r)^2\,dr\,\sum_{k=j}^N4^{j-k}b_k^2 .
$$

The whole $k$-th shell is inside the ball for $k\ge j$, and its integral is zero. The observation at $t=T-h_j$ uses exactly this ball. The supports lie in $B_R$, where the weights in Theorem 1 are bounded below. Also $W_j\ge V_j$. Taking all $b_k=1$ gives $N+1$ active scales at energy proportional to $N+1$. Taking $b_0=1,\ b_k=N^{-1/2}$ for $1\le k\le N$ keeps the scalar amplitude and Dirichlet energy uniformly bounded, while $\sum_{j=0}^N V_j^q$ grows at least as $c_q N^{1-q/2}$ for every $0<q<2$. Hence the power two cannot be lowered with a bound depending only on the amplitude and Dirichlet energy at fixed geometry. These globally smooth examples test the estimates across data and scales. Sharpness of the rate at actual singularities is open.

### Theorem 6. Logarithmic Dirichlet growth at finite-time breakdown

Suppose a classical finite-energy solution from smooth $H^k(\mathbb R^2)$ data, for an integer $k\ge4$, has finite maximal $H^k$ existence time $T$. Allow either inviscid SQG or $0<\beta=2\gamma<1,\ \nu>0$. Choose $R>0$ so that the solution exists on $[T-R,T)$. Suppose for some $0<\alpha\le1$,

$$
 \sup_{T-R\le t<T}\tau(t)^{1+\alpha}[\nabla\theta(t)]_{C^\alpha}\le H<\infty. \tag{9}
$$

Here brackets denote the homogeneous Hölder seminorm, with the Lipschitz seminorm at $\alpha=1$. There are $c>0$ and $s_0<T$ such that

$$
 \|\nabla\theta(s)\|_2^2\ge c\log\frac R{T-s}\qquad(s_0<s<T). \tag{10}
$$

In particular a subsequence of sublogarithmic energy growth together with (9) implies continuation. No self-similarity, fixed center, or prescribed oscillation is assumed.

Take $A=\|\theta_0\|_\infty$, by transport or the fractional maximum principle. The constant $c$ may be chosen in terms of $A,H,\alpha$ alone. The onset time $s_0$ may also depend on $R,\nu,\beta$. Write $G=\|\nabla\theta\|_\infty,\ g=\tau G$. At each time the rescaled scalar $q(y)=\theta(\tau y,t)$ satisfies $\|q\|_\infty\le A,\ [\nabla q]_{C^\alpha}\le H$. A unit directional difference quotient gives $g\le 2A+H$, so (5) applies. Also for $0<\epsilon<1<L$,

$$
 \tau\|\nabla u\|_\infty
 \le C_\alpha H\epsilon^\alpha+C g(1+\log(L/\epsilon))+CA/L. \tag{11}
$$

Indeed apply the Riesz kernel to $\nabla q$. Subtract its central value on the near ball, bound the intermediate annulus by its supremum, and integrate by parts in the far kernel against $q$. A radial cutoff at $L$ gives $L^1$ norm $C/L$ for the derivative of the far kernel. Choose $L,\epsilon$ so the first and last terms total less than $1/4$. There is $\eta>0$ depending on $A,H,\alpha$ so (11) is at most $1/2$ whenever $g\le2\eta$.

Differentiation of the equation gives $D^+_t G\le\|\nabla u\|_\infty G$ with the Euclidean operator norm for the velocity derivative. Sobolev embedding of $H^k$ gives a continuous gradient vanishing at infinity, so a positive maximum is attained. The dissipative inequality follows by projecting onto the maximizing unit direction of the gradient and using the fractional maximum principle. The same bound follows on each smooth time interval by scalar comparison with the time integral of the stretching term. In $\sigma=-\log\tau$ this gives $D^+_\sigma g\le(-1+\tau\|\nabla u\|_\infty)g$. If $g\le\eta$ at any one time, the inequality keeps it below $2\eta$ thereafter and gives $G=O(\tau^{-1/2})$. Both Lipschitz norms are then time integrable. For the velocity this follows by the same three-region estimate in physical coordinates with radii $\tau^{(1+\alpha)/\alpha}$ and $1$ for $\tau<1$, giving $C_\alpha H+C_\alpha G(1+|\log\tau|)+CA$. The differentiated $H^k$ energy inequality has coefficient $C_k(\|\nabla u\|_\infty+G)$ by the transport commutator estimate and $L^2$ boundedness of the Riesz transform at derivative order $k$. Dissipation contributes a nonnegative term on the left, and the $L^2$ norm of the scalar is nonincreasing. Gronwall and local $H^k$ existence with lifespan bounded below on norm-bounded sets would extend the solution. Therefore a breakdown under (9) requires $g>\eta$ at every time in the interval.

In rescaled coordinates choose a point where a directional derivative of $q$ exceeds $\eta/2$. In a ball of some fixed radius $0<r\le1/4$ there, that derivative exceeds $\eta/4$, by (9). Two disks of radius $r/8$ centered at displacements $\pm(r/2)e$ in this direction lie in the ball. Pair their points by translation through $re$. Each paired scalar difference is at least $r\eta/4$. For any constant $c_0$, the sum of the squared departures from $c_0$ on a pair is at least half the squared difference. Thus the unit ball at this point has rms oscillation at least some $\delta(\eta,H,\alpha)>0$. In Theorem 5 with $K=1$, all $W_j\ge\delta$. For all sufficiently large $j$, $d_j\le\delta/2$ since $\beta<1$. At any time $s$ the number of completed such slabs is at least $\log_2(R/\tau(s))-O(1)$. Theorem 5 gives (10).

## Scope and reproducibility

Theorems 1, 2 and 5 concern solutions on their smooth lifespan. Theorem 6 gives a continuation test under (9). Its lower bound refers to the squared scalar gradient norm, which is generally not conserved. Corollary 3 and Theorem 4 allow infinite-energy similarity profiles and impose a global Lipschitz bound on the rescaled scalar. Equation (7) also follows for any smooth incompressible profile drift of logarithmic growth. These results give necessary energy costs. The existence of a nonconstant profile in this class, global regularity for general smooth data, and exclusion of all Type I breakdown remain open here.

The finite exact checks cover dyadic spatial summation, transport bookkeeping, the variable-time angular Jacobian, the free-center frequency summation and the supercritical diffusion defect. The analytic estimates and limiting arguments have proofs above. Run the following from the experiment directory.

```sh
python3 -E -B -O verify_oscillation.py
```

The [source comparison and audit](sources-and-audit.md) records the closest results, independent derivations and manuscript review. The [live prior-art report](prior-work.md) contains the unedited search output.
