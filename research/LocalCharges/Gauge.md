# Divergence gauges at small Hölder distance

Use the product, reference and support hypotheses of the [theorem](README.md). All norms are in a finite smooth atlas with fixed reference norms over $D$. A stationary map has form $(t,x)\mapsto(t+u(x),X(x))$, where $x$ includes $s$. Denote the full gauged metric by $g_1$ with difference $h_1=g_1-g_0$, and put
$$
             L=\|h_1\|_{L^2},\qquad E=\|h_1\|_{H^1}.             \tag{3}
$$
We write $\eta=o(1)$ for positive quantities bounded uniformly by functions tending to zero with the assumed $C^{0,\beta}$ distance. Constants are independent of derivatives of the original change.

## 1. The two equations

First change time to $\tau=t+f(x)$, keeping the spatial variables fixed. Require $f|_{\partial D}=0$ and
$$
    \partial_i\left(\sqrt{|\det g|}\,
             \frac{g^{i\mu}\partial_\mu\tau}
                         {\sqrt{-g^{-1}(d\tau,d\tau)}}\right)=0 . \tag{4}
$$
All functions inside the divergence are stationary. This gives zero mean curvature of the new time slices, since the vector field before taking divergence with the volume is the negative unit normal. At $g=g_0$ the identity solves (4). The derivative in $f$ is the divergence operator with coefficients
$$
          \sqrt{|\det g_0|}\,N_0(g_0^{ij}+n^i n^j)
              =\sqrt{|\det g_0|}\,N_0\gamma_0^{ij},
$$
where $N_0=(-g_0^{-1}(dt,dt))^{-1/2}$ and $\gamma_0$ is the induced spatial metric. The Dirichlet operator is coercive.

Let $\widehat\gamma$ be the metric of the resulting slice. It is $C^{0,\beta}$ close to $\gamma_0$. In these variables find a spatial map $X$ equal to the identity on $\partial D$ by stationarity under variations of $X$ of
$$
   \int_D \big|dX\,\widehat\gamma^{-1} dX^t-\gamma_0^{-1}(X)
                       \big|_{\gamma_0(X)}^2\,d\mu_{\widehat\gamma}. \tag{5}
$$
Here $dX^t$ is the covector pullback. No minimization assertion is needed. The equation is of divergence form with a zeroth-order term, all fluxes and lower terms smooth functions of the point, $X,dX,\widehat\gamma$. At $(\gamma_0,\mathrm{id})$ the linearized form in the map has diagonal
$$
                  2\int_D|\mathcal L_Z\gamma_0|_{\gamma_0}^2\,d\mu_0 .
$$
It is strongly elliptic and coercive for zero Dirichlet data. In fact the principal symbol of the symmetric gradient is injective. The estimate up to $L^2$ follows by integration by parts or Korn's inequality, and the kernel is zero. A Killing field vanishing on the boundary has zero tangential derivatives there and hence zero full derivative by skew symmetry. Regularity and transport give zero everywhere. Compactness removes the $L^2$ term.

For both equations one may apply the inverse of the fixed linearization to the equation in a bundle chart at the identity. On data of the form divergence of $C^{0,\beta}$ fluxes plus $C^{0,\beta}$ terms the zero Dirichlet inverse is bounded to $C^{1,\beta}$, by coercivity and the divergence-form Schauder estimates. The resulting map on zero-boundary $C^{1,\beta}$ unknowns is continuously differentiable in the unknown and the $C^{0,\beta}$ coefficients, with identity derivative in the unknown. In (5) the rough metric is evaluated only in the source, so no composition derivative of rough coefficients is used. The implicit function theorem gives solutions tending to zero and to the identity, respectively, in $C^{1,\beta}$. For smooth inputs the solutions are smooth up to the smooth boundary by elliptic regularity. One may differentiate tangentially using difference quotients and solve for the double normal derivatives by ellipticity. Both maps are diffeomorphisms for small data. The time shift is explicit and the spatial map is a near-identity map fixing the boundary.

Call the combined inverse map $F$ and put $g_1=F^*g$. Its time slices are maximal. If $\gamma_1$ is its spatial metric then $q_1=\gamma_1-\gamma_0$ satisfies
$$
      |\operatorname{div}_0 q_1|\le C|q_1||D q_1| ,               \tag{6}
$$
with $D$ the reference spatial covariant derivative. To see this, vary $X$ by postcomposition by a target vector field $Z$ vanishing at the boundary. In the target coordinates covariantly differentiate $dX\,\widehat\gamma^{-1}dX^t$ along the variation. The two differentiated factors give the action of $D Z$ on the two slots of $\gamma_1^{-1}$ and the reference inverse is parallel. The reference target norm is parallel as well. The source volume does not vary. After changing variables the first variation is therefore
$$
          4\int_D
          (\gamma_1^{-1}-\gamma_0^{-1})^{ij}
          (\gamma_0)_{ia}(\gamma_0)_{jb}
          (D_k Z^a)(\gamma_1^{-1})^{kb}\,d\mu_{\gamma_1}.
$$
Its leading term is $-4\int q_1^{ka}D_kZ_a\,d\mu_0$, raising with the reference. The remainder has a coefficient tensor quadratic in $q_1$ with parallel algebraic dependence on the reference, giving (6).

## 2. The buffer

Choose a fixed connected collar of $\partial D$ disjoint from $K$, reducing it slightly so that $F$ maps it into the region of equality. In this collar $g_1=F^*g_0$. Write $F$ by its time offset and the spatial exponential chart at the identity, denoting the full stationary displacement by $V$. Then
$$
                h_1=\mathcal L_V g_0+O((|V|+|\partial V|)^2),
                \qquad \|V\|_{C^1}\le\eta .
$$
There is a Korn estimate $\|V\|_{H^1}\le C\|\mathcal L_V g_0\|_2$ on this collar for stationary $V=0$ at the outer boundary. Indeed for the covector $(g_0)_{\mu\nu}V^\nu$ the spatial symmetrized derivatives give the ordinary Korn estimate up to $L^2$, and the mixed terms give all spatial derivatives of its time component up to $L^2$. A limiting kernel field is Killing, smooth up to the boundary by Killing transport and zero by the same boundary argument as above. The background is nondegenerate and no positivity of $g_0(T,T)$ is required. Thus $\|V\|_{H^1}\le C L$ there.

On a smaller collar still reaching the boundary one has
$$
                  \|V\|_{H^2}+\|h_1\|_{H^1}\le C L .             \tag{7}
$$
Here are details about coefficient regularity in this step. On the collar use the pure pullback in the maximal equation and the Euler equation of (5), expressed as (6) with its exact smooth coefficients. Both equations are linear in second derivatives of $V$, with coefficients smooth in $x,V,\partial V$, and lower terms vanishing at $V=\partial V=0$. The linearization is triangular. Its first equation depends only on the time shift, with the principal matrix of (4) up to sign and a positive factor, since a spatial change alone preserves maximality. The second equation in the spatial displacement has the principal part of $\operatorname{div}_0\mathcal L_Z\gamma_0$, with a possible second derivative of the time shift as forcing. Use the fixed linearized $H^2$ Dirichlet estimates, first for the scalar and then for the spatial system, on a collar cutoff of $V$ vanishing near the inner edge. The difference in principal terms is bounded by $C\eta$ times the $H^2$ norm of the cut-off displacement plus $C\|V\|_{H^1}$. Derivatives of the cutoff give only the latter bound. Absorb the small term. Differentiating $F^*g_0$ now proves the metric bound. This argument never differentiates an uncontrolled coefficient of the perturbed metric.

## 3. Compact gauge for the integral identities

In a subcollar of (7) cut the displacement smoothly to zero toward the boundary, leaving $F$ unchanged farther inside. Extend the resulting map $\Psi$ by the identity outside $D$. It is still a stationary diffeomorphism tending to the identity in $C^1$. Denote the compactly supported difference by $h=\Psi^*g-g_0$. Then
$$
       \|h\|_{C^0}\le\eta,\qquad \|h-h_1\|_{H^1}\le C L,\qquad
       \|h\|_2\le C L.                                         \tag{8}
$$
With $q$ its spatial part, $k$ the second fundamental form of the new metric and $\kappa$ its trace in that metric, (6)–(7) give
$$
                \|\operatorname{div}_0q\|_2+\|\kappa\|_2
                                  \le C(L+\eta E).               \tag{9}
$$
All gauge-independent constraints and curvature identities still hold for the metric in the compact gauge, with the Einstein tensor pulled along by $\Psi$. Its $L^1$ norm is bounded by $C J$ by change of variables. Only the compact gauge is used for integrations by parts in [Energy](Energy.md). The full gauge is used for [the limiting kernel](Linear.md).
