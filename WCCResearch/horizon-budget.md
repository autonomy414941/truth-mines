# An area budget and a critical expansion obstruction for infinite-height terminal pasts

Research argument, 29 December 2026. The following result uses the actual spacetime of the initial data. It is independent of the late exterior optical estimates. It gives an open class of initial metrics and second forms on which **every compact-trace minimal terminal past has finite height**, including without smallness of the full curvature or the trace-free part of the second form. This does not exclude finite-height singularities or prove completeness of future null infinity.

## 1. Statement in dimension four

Work in the smooth vacuum setting of [horizon slope](horizon-slope.md) with $Y=\Sigma$ the marked slice. Use $k(X,Z)=-\mathbf g(\nabla_X T,Z)$ as usual in these notes. Suppose there exists a minimal terminal indecomposable past $Q$ of infinite height with compact trace, and put
$$
 B=Q\cap\Sigma,\quad E=\partial Q\cap\Sigma,\quad
 \theta=(-\operatorname{tr}_h k)_+,\quad a=\theta/3,\quad
 A_*=\int_E m\,d\mathcal H^2 .
$$
Here $m$ counts all future generator directions at the starting cut. In particular $A_*\ge\operatorname{Per}_h(B)>0$ on the connected noncompact slice. Write $V=|B|_h$, $M=\int_B\theta^3\,d\mu_h$, and let $I_h$ be the induced isoperimetric constant as in (13) of the slope note.

**Theorem 1.** For every nonnegative continuous weight $w$ on $[0,\infty)$,
$$
 A_*\int_0^\infty w(t)\,dt
    \ \le\ \int_{\partial Q\cap I^+(\Sigma)} w(\tau)\,d\tau\,dA
    \ \le\ \int_B\sup_{t\ge0} w(t)(1+a(x)t)^3\,d\mu_h(x),             \tag{1}
$$
where $\tau=d(\Sigma,\cdot)$. The middle term is the intrinsic null flux in §3 below. More precisely in the last term one may count only those $x$ whose normal hits the side while still maximizing from $\Sigma$, use the value at the hitting time, and replace the cubic bound by the actual normal volume Jacobian. On the left, under the local tidal condition the inequality is strict whenever $w$ is positive on a nonempty open interval in $(0,\infty)$ and the upper bound is finite.

In particular the following **trace-only** obstruction holds.
$$
 \boxed{\displaystyle
        \|\theta\|_{L^3(B)}
             \ \ge\ c_3\,\frac{A_*}{V^{2/3}}
             \ \ge\ c_3 I_h,\qquad
        c_3=2^{2/3}\frac{4\pi}{9\sqrt3}.}                             \tag{2}
$$
The first inequality is strict under the local tidal condition. This complements the bound involving the tangential part of $k$ in [the slope identity](horizon-slope.md). For example a maximal initial slice has no such infinite-height past, without any generic hypothesis. In the full critical topology the inequality
$$
                      \|\theta\|_{L^3(\Sigma)}<c_3 I_h               \tag{3}
$$
defines an open set excluding the infinite-height alternative. Indeed the weighted order-zero bounds give uniform metric comparison and continuity of the $L^3$ quantity by the integrable cube of the second-form weight. Uniform metric comparison in dimension three controls both area and volume for every fixed domain with constants tending to one, so it also controls the infimum $I_h$. The set contains flat data. Completeness of the spatial metric and global uniform comparison follow from positivity and the specified decay.

## 2. Expansion of the true side

We give a direct proof using a compact set in the product spacetime, following the product ideas of [Minguzzi, §8](https://arxiv.org/abs/2611.38933v1) and [Minguzzi, Ohanyan and Takahashi, §4](https://arxiv.org/abs/2612.21104v2). The required complete timelike rays in $Q$ and the clock $b$ have been constructed in [horizon slope, §5](horizon-slope.md) without assuming future timelike completeness elsewhere. Every escaping future sequence in $\overline Q$ has $\tau\to\infty$ by minimality.

At each Alexandrov point of the null boundary $N=\partial Q$ the future generator expansion is nonnegative. In the tidal case it is strictly positive, with a local strictly positive lower bound in the normalization by any fixed smooth observer field. Here are details to ensure the correct side of the test. Use Gaussian coordinates $(t,x)$ about a smooth spacelike slice through the point, with origin at the point. The horizon is $t=g(x)$ with the past set below it. Orient the last spatial axis in the generator direction, so $Dg(0)=dx_3$. The cut of $Q$ has $g>0$. The Taylor polynomial of $g$ through second order plus $\epsilon|x|^2$ gives a smooth upper support $u$ strictly above $g$ away from zero on a sufficiently small punctured ball. The hypersurface $u=0$ in the slice, with spatial normal pointing toward $u>0$, has future expansion tending to the asserted expansion as $\epsilon\downarrow0$. Indeed in this normalization the expansion is the tangential trace of $D_h^2 g-k$ at the point. This follows by differentiating the null normal to the time graph in the directions tangent to the cut. The expression for the smooth spatial support uses $|Du|=1$ at the point.

In $\Sigma_{\rm loc}\times\mathbb R_z$ at $t=0$ consider the compact solid
$$
       |x|\le\rho,\qquad |z|\le1,\qquad
                        u(x)\le\delta(1-2 z^2) .                    \tag{4}
$$
Here $\Sigma_{\rm loc}$ is the chosen local slice. Take $\rho$ small for fixed $\epsilon$ and $\delta>0$ sufficiently small afterwards. All projected points of this solid in $Q$ are away from the artificial edges. On $|x|=\rho$ the strict gap $u-g$ is uniform and on $|z|=1$ the upper bound is negative. There are projected points in $Q$ at $z=0$. Minimize $b(x)-z$ on (4), using value $+\infty$ outside $Q$. There is a finite minimum since $b$ diverges at the side. Every minimizer $(p,z_0)$ is on the smooth boundary of the solid, and the spatial feet of these minimizers converge to the contact point as $\delta\downarrow0$.

Lift a complete calibrated unit timelike ray from $p$ to $(\gamma(t),z_0+t)$. It generates from the solid. Indeed a projected point $x$ causally before $\gamma(t)$ belongs to $Q$. Then for $(x,z)$ in (4),
$$
           d(x,\gamma(t))\le b(\gamma(t))-b(x)\le t+z_0-z .
$$
The lifted ray is therefore a future null normal pointing outward from the solid, by first variation. An inward spatial component would give an immediate timelike shortcut from the solid. The affine interval is unbounded. The product null index estimate from §2 of the slope note shows nonnegative initial expansion, with the same strict gain under the tidal hypothesis. That estimate applies to any smooth codimension two surface near the foot, by the initial shape term in the index form. The outward normals and expansions in (4) converge to those of the vertical cylinder over $u=0$ as $\delta\to0$. The limiting expansion is the expansion of the spatial support. Now let $\epsilon\downarrow0$. This proves the assertion. The gain depends only on the normalized directions and a short spacetime collar, independently of the supporting surface. No conclusion on the *opposite* expansion is used.

## 3. The two sides of the flux estimate

At a differentiability point of $N$ take a positive generator tangent $K$ and a transverse screen area element. The measure denoted by $d\tau\,dA$ is $(K\tau)d\lambda\,dA$ in a parametrization with velocity $K$, independent of rescaling $K$. Equivalently its density on a basis $K,X_1,X_2$ of the tangent hyperplane is
$$
              (K\tau)\sqrt{\det(\mathbf g(X_i,X_j))}.
$$
Here $\tau$ restricts to a locally Lipschitz function on the portion with $\tau>0$. This follows from the standard regularity of the time separation from a smooth Cauchy surface, or by compactness of the maximizing initial normals on compact comparison regions, with short distance supports at the final ends. It increases strictly along the future generators above the slice. A maximizing timelike segment followed by a nonzero null piece has a corner improvement.

For the upper bound use the normal exponential $F(x,t)=\exp_x(tT)$ from the slice. Each event on this part of $N$ has a maximizing normal. Its foot belongs to $B$ since a timelike predecessor of a point of $\overline Q$ belongs to $Q$. The pairs $(x,t)$ with $F(x,t)$ on $N$ and $t=\tau(F(x,t))>0$ lie on a single graph $t=l(x)$ by achronality. The graph is locally Lipschitz on its projected pieces. Indeed if two nearby parameters had time difference larger than a uniform local constant times their spatial difference, the parameter segment between them would map to a timelike curve by timelikeness of $\partial_t F$ and a local bound on the other derivatives. Restrict to countably many small convex coordinate boxes. The sets are measurable by compact exhaustion of the regular flow domain and the closed graph conditions.

Critical pairs of the exponential on this graph have image of zero three-dimensional measure. To verify this, extend each local Lipschitz graph function and differentiate $F(x,l(x))$ at its almost everywhere density and differentiability points on the projected set. No image vector of that derivative can be timelike by achronality and approximation of directions by secants from the set. If the restricted derivative had rank three at a critical pair, its range would equal the full differential range there and would contain $\partial_tF$, impossible. The area formula gives the assertion. This is needed since a set of spacetime measure zero need not be negligible on a null surface.

At a regular pair the normal exponential gives local synchronous coordinates. The unit radial vector is $U=\partial_tF$ and $\mathbf g(U,\cdot)=-dt$. The local time coordinate agrees with $\tau$ on the image piece, hence their tangential derivatives agree almost everywhere there. Consequently the density pulled back from $N$ is $|\iota_U\mathrm{vol}_{\mathbf g}|=J(x,l(x))\,d\mu_h(x)$, where $J$ is the normal volume Jacobian. The graph derivative terms parallel to $U$ disappear. Different pieces of the images need not be disjoint, but counting all maximizing pairs only increases the bound. Raychaudhuri up to cut gives
$$
             J(x,t)^{1/3}\le 1-t\,\operatorname{tr}_h k(x)/3
                         \le 1+a(x)t
$$
by concavity, up to the first focal point by continuity. The graph and this inequality give the upper bound in (1). This is the hypersurface version of [terminal flux, §3](terminal-flux.md).

For the lower bound, take a slightly later smooth spacelike Cauchy slice $Y_1$ in a Cauchy foliation. Let $D\subset Y_1\cap N$ be the image on that slice of **all** the generators starting on $E$. Compactness follows from the compact direction relation and geodesic flow, with transversality to the later Cauchy level. Distinct starting directions give distinct points there. A crossing followed by continuation in the boundary would violate achronality unless the geodesics were identical. Normalize each generator from $x\in D$ by the original slice normal at its earlier foot and use affine parameter $\lambda$ starting at that foot. Write $j_x(\lambda)$ for its screen area factor relative to $Y_1$.

We recall precisely the regularity inputs. As in [terminal flux, §4](terminal-flux.md) and [affine limits, §1](affine-limits.md), use [Chruściel–Delay–Galloway–Howard, Theorems 5.1 and 5.6, Remark 5.7](https://arxiv.org/abs/gr-qc/0001003v2) on this closed achronal future-ruled null hypersurface. All points of $D$ are interior to generators. For almost every $x\in D$ the entire interior segment is Alexandrov regular with the optical equations and Jacobi propagation of its screen area. The area factor is positive there, extends to $\lambda=0$ with nonnegative limit and has nonnegative logarithmic derivative by §2. It is strictly increasing on regular intervals in the tidal case.

For the area formula, on a local slice the two cone supports from short prehistory and future intervals give a Lipschitz bound for the generator field along the corresponding pieces. Use a countable cover by patches with common positive lengths and bounded second derivatives of the supports. The past projection from $D$ to $E$ along the rays is therefore Lipschitz on these pieces by smooth finite flow and transversality. At density points its area Jacobian is $j_x(0)$, since changes in parameter add only multiples of the null tangent, orthogonal to the screen variations. Thus
$$
                    \int_D j_x(0)\,dA_1(x)=\int_E m\,dA=A_* .       \tag{5}
$$
The same argument in the forward and backward generator variables on compact regular prefixes pulls the flux on the swept interior back to
$$
         j_x(\lambda)\,\frac{d\tau}{d\lambda}\,d\lambda\,dA_1(x).
$$
The differentiations along Lipschitz pieces and the coarea change of variables use the ordinary screen Jacobian, as detailed in the two references above. A positive parameter cannot be a common interior point of distinct rays. Discarding other portions of $N$ only decreases the flux. On each ray $\tau$ is locally absolutely continuous for $\lambda>0$, goes from zero to infinity by cofinality, and is increasing. Use $j_x(\lambda)\ge j_x(0)$ and then (5) to get the lower bound in (1), with strictness as stated. No assumption that these null geodesics are affinely complete was needed.

## 4. Optimizing the critical estimate

For $\alpha>0$ take
$$
        w(t)=(1+(\alpha t)^{3/2})^{-2},\qquad
        C_3=\int_0^\infty (1+t^{3/2})^{-2}\,dt
            =\frac23\,\mathrm B(2/3,4/3)=\frac{4\pi}{9\sqrt3}.
$$
Hölder for the two entries of $(1,a/\alpha)$ and $(1,\alpha t)$ gives
$$
              \sup_{t\ge0} w(t)(1+a t)^3=1+(a/\alpha)^3 .            \tag{6}
$$
Equality occurs at $\alpha t=(a/\alpha)^2$. Thus
$$
                 C_3 A_*\le \alpha V+\frac{M}{27\alpha^2}.
$$
If $M=0$ take $\alpha\downarrow0$. Otherwise minimize at $\alpha^3=2M/(27V)$. This proves (2).

The constant is optimal for the information consisting of the two scalar bounds in (1) and the two moments $V,M$ alone. This has no implication about actual vacuum sharpness. On an abstract normal parameter space $t\in(0,\infty)$ take
$$
          d\mu_h=(1+t^{3/2})^{-3}dt,\quad l(t)=t,\quad a(t)=\sqrt t,\quad A_*=1 .
$$
Multiplying by $(1+a(t)l(t))^3$ gives exactly $dt$, so all weight inequalities hold. Direct beta integrals give $V=2C_3/3$ and $M=9C_3$. The optimizing $\alpha$ is one, and (2)'s first inequality is equality. Even bounded $a$ can approximate this moment efficiency. Keep the model up to $T$, then put $a=\sqrt T$ for $t>T$ and use density $(1+\sqrt T\,t)^{-3}$ there. This still gives exactly $dt$, and the two tail moments tend to zero as $T\to\infty$.

The corresponding calculation in spatial dimension $n\ge2$ uses $w=(1+(\alpha t)^{n/(n-1)})^{-(n-1)}$, $a=\theta/n$ and gives the coefficient
$$
 c_n=(n-1)^{(n-1)/n}\int_0^\infty(1+t^{n/(n-1)})^{-(n-1)}\,dt
$$
in front of $A_*/V^{(n-1)/n}$. In this note only the case $n=3$ is needed.

## 5. Cost of growth along individual generators

For $x\in D$ as in (5), let $j_x[t]$ denote the area factor at $\tau=t$. Along almost every such generator the budget (1) with weight $(1+t)^{-3}$ gives
$$
                   \int_1^\infty j_x[t]\frac{dt}{t^3}<\infty,
                      \qquad j_x[t]=o(t^2).                          \tag{7}
$$
The last implication uses monotonicity and integration from $t$ to $2t$. The argument works on any compact interior generator patch of a spacelike cut, using the flux in its own swept future. It also controls the area of moving cuts. On any later smooth Cauchy slice $Y$ count the generator directions based at $Y\cap N$ with $\tau\le t$, with multiplicity as above. Their area is $o(t^2)$ uniformly in the choice of $Y$ as $t\to\infty$. Indeed all such generators give disjoint flux above $\tau=t$ with nondecreasing area. Applying the projection and change of variables argument starting on $Y$ bounds their area times $\int_t^\infty(1+s)^{-3}ds$ by the tail of the finite flux. The bound also applies to a measurable subset of that cut. The common $o(t^2)$ follows for the fixed development. No uniform decay rate across an open set of developments is implicit.

There are distinct restrictions at finite and infinite affine length. Use affine velocity $K$, and along a regular interior generator put $\mathcal B$ for the screen shape, $\Theta=\operatorname{tr}\mathcal B$ and $\sigma$ for its trace-free part. Use a parallel orthonormal screen frame, and take affine parameter $\lambda$ from a regular starting point.
$$
             \mathcal B'=-\mathcal B^2-\mathcal R,\qquad
                   \Theta'=-|\mathcal B|^2,\qquad \Theta\ge0 .        \tag{8}
$$

* At a **finite** affine end $\ell$, the shape belongs to $L^2(d\lambda)$ through the end, the transverse Jacobi tensor with this shape has a finite invertible limit by the integrability of its logarithmic derivative, and $\mathcal R$ belongs to $(H^1_0(0,\ell))^*$. Indeed it is the derivative of an $L^2$ matrix plus an $L^1$ matrix. The unbounded timelike separation $\tau$ is reached within a finite affine interval. In particular its derivative there has infinite integral. This differs from [finite-height collapse](terminal-flux.md).
* At an **infinite** affine end, assume $\int_1^\infty\lambda|\sigma|^2\,d\lambda<\infty$. Then either the increasing transverse area tends to a finite positive limit or its ratio to $\lambda^2$ tends to a positive constant. In the latter case (7) forces
  $$
       \lim_{\lambda\to\infty}\frac{\tau(\lambda)}{\lambda}=\infty,\qquad
       \int_1^\infty \frac{\lambda}{(1+\tau(\lambda))^2}\,d\lambda<\infty .    \tag{9}
  $$
  This implies $\limsup \tau(\lambda)/(\lambda\sqrt{\log\lambda})=\infty$. In particular a common linear upper clock bound on such generators leaves only finite limiting area or divergent logarithmic shear energy.

For the second assertion let $y=\sqrt j$. It is positive nondecreasing and solves $y''=-q y$, $q=|\sigma|^2/2$. On a sufficiently late interval the operator with integral $\int_\lambda^\infty (s-\lambda)q(s)u(s)\,ds$ has norm less than $1/3$ on bounded functions. Subtract this integral from one to obtain by contraction a positive solution $u\to1$. A second independent solution $u\int^\lambda u^{-2}$ is asymptotic to $\lambda$. This gives the dichotomy. In the quadratic case (7) implies first the ratio limit and then (9) by integration by parts in $\int \lambda^2(1+\tau)^{-3}d\tau$. The boundary term at infinity vanishes by the ratio limit. The divergence of $\int^\infty d\lambda/(\lambda\log\lambda)$ proves the limsup assertion.

## 6. Scope

The [checks](check_horizon_area.py) test the gradient sign and double-cut coefficient, the sharp scalar optimization, strict expansion versus collapse, and borderline shear and clock profiles. The critical norm in (2) concerns only positive normal expansion, and (3) is stable in the actual topology. It has not been shown dense. Large purely local changes of a spacelike slice can change this norm substantially. The result remains available on every later compactly modified slice of the same development. A general construction of one such slice satisfying (3) would remove the infinite-height branch, but is not supplied here. Even that conclusion would leave the finite-height alternative and the global exterior argument.
