# Modes and stationary sets of the elliptically symmetric angular Gaussian

Let $Y=X/\|X\|$ for $X\sim N(\alpha e,V)$ in $\mathbb R^d$, where $d\ge2$, $\alpha>0$, $\|e\|=1$, and $V$ is positive definite with $Ve=e$ and $\det V=1$. Consider the density $f$ of $Y$ relative to sphere surface area. A mode here is any point where $f$ attains a local maximum, including points on a ridge. Write $\rho_{\min},\rho_{\max}$ for the smallest and largest eigenvalues of $V$ restricted to $e^\perp$. Define
$$
M_j(b)=\int_0^\infty r^j e^{-r^2/2+br}\,dr,\qquad
H_d(b)=\frac{M_{d+1}(b)}{dM_{d-1}(b)}.
$$

**Theorem.** Every local maximum of $f$ is global, and every local minimum is global. Their locations are as follows.

| Extremum | Condition | Entire set of extremizers |
| --- | --- | --- |
| Maximum | $\rho_{\max}\le H_d(\alpha)$ | The north pole $e$ alone |
| Maximum | $\rho_{\max}>H_d(\alpha)$ | One northern latitude sphere over the largest transverse eigenspace |
| Minimum | $\rho_{\min}\ge H_d(-\alpha)$ | The south pole $-e$ alone |
| Minimum | $\rho_{\min}<H_d(-\alpha)$ | One southern latitude sphere over the smallest transverse eigenspace |

For an eigenspace $E_\rho$, its latitude sphere at $t$ means
$\{te+\sqrt{1-t^2}\,u:u\in E_\rho,\ \|u\|=1\}$.
Its latitude is the unique solution in the sign-change table below. If $\rho$ has multiplicity $m$, this is a copy of $S^{m-1}$. A simple supercritical largest variance therefore gives exactly two modes in any dimension. The thresholds satisfy $0<H_d(-\alpha)<1<H_d(\alpha)$. In dimension two the single transverse variance equals one, so both extrema are unique. In dimension three the two transverse variances have product one, so a supercritical top eigenvalue is simple and gives exactly two modes. In higher dimensions a repeated top eigenvalue can give infinitely many modes.

Paine, Preston, Tsagris and Wood conjectured that a locally maximal north pole is the unique global mode. The theorem proves this in every dimension. They also conjectured that a locally minimal north pole implies bimodality. In the ESAG family with nonzero mean that implication is vacuous: equation (4) below always gives a direction of strict descent from the north pole. What fails is the separate assertion in Proposition 1(ii) that the north pole becomes a local minimum above the threshold. Throughout that regime the pole is a saddle. The curvature computed in Appendix A.2 on the largest-variance meridian is the largest tangent curvature. When it is positive, a smaller-variance direction necessarily has negative curvature. The numerical prediction from the article's 729 three-dimensional examples, one mode up to the threshold and two above it, nevertheless holds throughout dimension three. [Original article, Section 2.2 and Appendix A.2](https://doi.org/10.1007/s11222-017-9756-4)

## Reduction to meridians

In the open strip $-1<t<1$ write $y=te+\sqrt{1-t^2}\,u$ with $u\in e^\perp$ a unit vector. Put $a=u^\top V^{-1}u$ and $D=a+(1-a)t^2$. Substitution of $x=ry$ in the Gaussian density, including the polar Jacobian $r^{d-1}$, gives $f(y)=C F_a(t)$, where $C=(2\pi)^{-d/2}(\det V)^{-1/2} e^{-\alpha^2/2}$ and
$$
J_j(t,a)=\int_0^\infty r^j e^{-D r^2/2+\alpha tr}\,dr,\qquad
F_a(t)=J_{d-1}(t,a).
$$
The original radial integral depends smoothly on $y$ even at the poles: its Gaussian precision is $y^\top V^{-1}y$, strictly positive on a neighborhood of the sphere. In the latitude coordinates the precision $D$ is bounded below by $\min(1,\lambda_{\min}(V^{-1}))>0$ for $|t|\le1$. Differentiating gives polynomial factors times a Gaussian with an integrable tail, uniformly on a neighborhood of each parameter pair under consideration, also at the endpoints. Thus
$$
\partial_a F_a(t)=-\tfrac12(1-t^2)J_{d+1}(t,a),\qquad
F'_a(t)=\alpha J_d(t,a)-(1-a)tJ_{d+1}(t,a).                 \tag{1}
$$
The prime denotes the latitude derivative. The first formula makes $F$ strictly decreasing in the Rayleigh quotient $a$ on every interior latitude. Its angular stationary directions are exactly the unit vectors in individual transverse eigenspaces of $V$. This also covers $S^0$ when $d=2$. The largest variance gives the highest density at each latitude, and the smallest gives the lowest.

Integration of the derivative of $r^j e^{-r^2/2+br}$ for $j\ge1$ yields $M_{j+1}=jM_{j-1}+bM_j$. In particular,
$$
H_d(b)=1+\frac{b M_d(b)}{d M_{d-1}(b)}
      =1+\frac{b^2+(d-1)b M_{d-2}(b)/M_{d-1}(b)}{d}.
$$
The moments in equation (11) of the original article equal $e^{-b^2/2}M_j(b)/\sqrt{2\pi}$. Their common factor cancels in the ratio. The first equality and positivity of the integral defining $H_d$ prove the claimed order of the thresholds. At the poles $F_a(\pm1)=M_{d-1}(\pm\alpha)$. Substituting the recurrence into (1) gives
$$
\frac{F'_a(1)}{F_a(1)}=d(aH_d(\alpha)-1),\qquad
\frac{F'_a(-1)}{F_a(-1)}=d(1-aH_d(-\alpha)).                \tag{2}
$$

## A strict sign change on each active meridian

For $v\in(0,1]$ and $\sigma=\pm1$, let $m_\sigma(v)=vJ_{d+1}(\sigma v,a)/J_d(\sigma v,a)$. Substituting $x=vr$ identifies $m_\sigma(v)$ with the mean of a random variable $Z>0$ of density proportional to
$$
x^d \exp\!\left[-(a/v^2+1-a)x^2/2+\sigma\alpha x\right].
$$
It tends to zero as $v\downarrow0$ by the original $J$ integrals. Differentiating the normalized expectation gives
$$
m'_\sigma(v)=\frac{a}{v^3}\operatorname{Cov}(Z,Z^2)>0.       \tag{3}
$$
Indeed twice the covariance is $\mathbb E[(Z-Z')^2(Z+Z')]$ for an independent copy $Z'$. The tilted density is positive throughout $(0,\infty)$, and its quadratic precision stays positive in a neighborhood of each $v\in(0,1]$.

At $t=\sigma v$, equation (1) has the sign of $\alpha-\sigma(1-a)m_\sigma(v)$. Thus for $a<1$ the density increases on the entire southern half and can turn only once in the north, from increasing to decreasing. For $a>1$ it increases on the entire northern half and can turn only once in the south, from decreasing to increasing as $t$ increases. At $a=1$ it increases strictly throughout. At the equator $F'_a(0)>0$ in all cases. Equations (2) and (3) now locate every interior stationary latitude. For each distinct transverse eigenvalue $\rho$, set $a=1/\rho$.

| Condition | Interior stationary latitude in $E_\rho$ | Meridian second derivative there |
| --- | --- | --- |
| $\rho>H_d(\alpha)$ | Unique $t=v>0$ solving $(1-a)m_+(v)=\alpha$ | Strictly negative |
| $\rho<H_d(-\alpha)$ | Unique $t=-v<0$ solving $(a-1)m_-(v)=\alpha$ | Strictly positive |
| $H_d(-\alpha)\le\rho\le H_d(\alpha)$ | None | |

Here the solutions have $v<1$. Strictness of the second derivative follows from (3) and the positive prefactor $J_d$ in (1). The two poles are always stationary since $t=\pm\cos s$ changes only to second order along any geodesic from a pole. Together with the latitude spheres this exhausts the stationary set.

## Hessians, equality and the determinant constraint

At an interior stationary sphere for $\rho$, write $n_<,n_>$ for the total multiplicities of transverse eigenvalues smaller and larger than $\rho$, and $m=\dim E_\rho$. A unit angular displacement from $u\in E_\rho$ toward a unit eigenvector of variance $\eta\ne\rho$ gives
$a(s)=\cos^2(s)/\rho+\sin^2(s)/\eta$.
The strictly negative $\partial_a F$ makes this direction negative in the Hessian for $\eta<\rho$ and positive for $\eta>\rho$. The angular Hessian is diagonal in an eigenbasis by this same Rayleigh-quotient formula. Mixed latitude-angular terms vanish because $d_u a=0$ there. At a stationary point, passing from $f$ to $\log f$ divides the Hessian by $f$. Hence the inertia of the intrinsic Hessian, in the order **(negative, positive, zero)**, is
$$
(n_<+1,n_>,m-1)\quad\text{in the north},\qquad
(n_<,n_>+1,m-1)\quad\text{in the south}.
$$
The null directions are exactly tangent to each stationary sphere.

At $\sigma e$ the unit-speed meridian toward a transverse unit eigenvector of variance $\rho$ has $t=\sigma\cos s$. Equation (2) gives
$$
(\log f)''(0)=d\big(1-H_d(\sigma\alpha)/\rho\big).          \tag{4}
$$
For a general unit tangent $u$, replace $1/\rho$ by $u^\top V^{-1}u$. Thus the negative, positive and zero multiplicities of the pole Hessian count the transverse variances below, above and equal to $H_d(\sigma\alpha)$, respectively.

If $\rho=H_d(\sigma\alpha)$, then $F'_a(\sigma)=0$. The sign change calculation still gives a strict sign for $F'_a$ immediately inside the interval. More precisely (3) at $v=1$ gives $F''_a(1)<0$ at northern equality and $F''_a(-1)>0$ at southern equality. Along any unit meridian in the null eigenspace the leading difference in log density is $s^4 F''_a(\sigma)/(8F_a(\sigma))$. In particular the largest-variance meridian is strictly increasing up to $t=1$ when $\rho_{\max}=H_d(\alpha)$. It bounds the density on every other meridian from above. This proves strict global maximality there. At $\rho_{\min}=H_d(-\alpha)$ the smallest-variance meridian is strictly increasing away from $t=-1$ and bounds all others from below. This proves strict global minimality there.

The transverse variances have product one. Their maximum is at least one and their minimum at most one. In the supercritical northern regime a variance greater than $H_d(\alpha)>1$ forces another below one, so (4) has both signs. The corresponding southern condition forces a variance above one alongside a variance below $H_d(-\alpha)<1$, again giving a saddle. For every $|t|<1$, the pointwise bounds are
$$
F_{1/\rho_{\min}}(t)\le f(y)/C\le F_{1/\rho_{\max}}(t).
$$
Equality on either side holds exactly for transverse unit vectors in its corresponding eigenspace. The upper envelope, with $a\le1$, either increases strictly up to the north pole or has a unique interior maximum strictly above both pole values. The lower envelope, with $a\ge1$, either increases strictly from the south pole or has a unique interior minimum strictly below both pole values. This proves the table of global extrema. The interior Hessian signatures and the pole classification preclude any further local extrema. The meridian calculation (1)–(4) itself only needs $Ve=e$. Dropping the determinant constraint allows every transverse variance to exceed $H_d(\alpha)$, making the Hessian at $e$ positive definite. For example, $d=3$, $\alpha=1$, $V=\operatorname{diag}(4,4,1)$ and $e$ the last coordinate give a strict local minimum there by the bound below.

For $\mu=0$ the mean axis is undefined. The polar integral gives $f(y)\propto (y^\top V^{-1}y)^{-d/2}$ for any positive definite covariance. Its stationary sets are the full unit eigenspheres. The largest and smallest eigenvalues give all maxima and minima, respectively, and the isotropic density is constant.

## Two exact examples

Take $\alpha=1$, $e$ the last coordinate vector and
$$
V_3=\operatorname{diag}(1/4,4,1),\qquad
V_4=\operatorname{diag}(1/16,4,4,1).
$$
Both determinants are one. For $R=M_d(b)/M_{d-1}(b)$, strict Cauchy–Schwarz under the positive density proportional to $r^{d-1}e^{-r^2/2+br}$ gives $R^2<d+bR$. At $b=1$, $R<3$ for $d=3,4$, so $1<H_d(1)<2$. In the three-dimensional example (4) is greater than $3/2$ in the variance-four direction and less than $-9$ in the variance-quarter direction. The pole is a saddle and the two northern modes are distinct. The four-dimensional example has a full circle of northern modes.

Yu and Huang's arbitrary-dimensional parameterization and regression models concern estimation; the two peaks discussed in Section 3.2 of their parameterization paper concern the distribution of a fitted parameter. Perdikis, Alharbi and Tsagris study mixtures and estimate the number of clusters. The classification here concerns the density of one ESAG component. [Yu and Huang (2024)](https://doi.org/10.1214/23-EJS2210) · [Yu and Huang (2025)](https://doi.org/10.1016/j.csda.2025.108167) · [Perdikis, Alharbi and Tsagris (2026)](https://arxiv.org/abs/2605.27496v2)

Supplementary material accompanying this proof includes the [verification record](audit.md) and the [ten-venue prior-art search](prior-work.md).
