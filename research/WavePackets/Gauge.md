# An elliptic gauge compatible with stationary packets

We need a fixed analytic atlas in which regularity of the unknown coefficients can be estimated, with the known boundary region still analytic. It is insufficient to declare arbitrary smooth coordinates analytic and assume that the metric has remained analytic near the boundary. We construct coordinates by an elliptic equation whose right side is analytic on a fixed target.

## 1. The target and source adjustment

Enlarge $B$ slightly to a smooth compact spatial domain $B_+$ in the stationary product, with $B$ in its interior. We can take it in the region where $dt$ is temporal. Embed $B_+$ as a domain of a closed smooth four-manifold $N$, for example by doubling a larger domain. Give $N$ a compatible real analytic structure and an analytic Riemannian metric by the classical real analytic structure and embedding theorems for smooth manifolds. Use the stationary product connection $\nabla^*$ on $\mathbb R\times N$ using this metric and the flat time connection. We use the following density consequence. Smooth stationary vector fields on the target can be approximated in any fixed finite $C^k$ norm by analytic stationary fields. Indeed use an analytic Euclidean embedding of the compact target base. Extend ambient components smoothly to a tube with compact cutoff, approximate by Gaussian convolution and project the spatial part by analytic orthogonal projection onto the tangent spaces. The temporal component is a scalar on the base.

For stationary maps $\Psi(t,y)=(t+f(y),X(y))$ close to the identity on the spatial domain define $\tau=t+f$ and
$$
   H^{ab}=g^{ab}+
      \frac{2\,\nabla^a\tau\nabla^b\tau}{-g^{-1}(d\tau,d\tau)} .
$$
The tensor is positive definite on covectors. Seek an analytic stationary target vector field $b$ and a stationary diffeomorphism to its image satisfying
$$
     H^{ab}(\nabla d\Psi)_{ab}= b\circ\Psi, \tag{1}
$$
with the domain and target connections of $g$ and $\nabla^*$ respectively. The time component of $\Psi$ is affine in $t$ with slope one. In particular this equation on the spatial domain has scalar positive definite principal matrix $H^{ij}$ at the identity, and in a neighborhood of it, because $H$ depends only on the first derivatives of $\tau$. Latin indices $i,j$ below denote spatial directions.

At the identity the left side defines a smooth stationary target field on $B_+$, extendible to a smooth field $b_0$ on the target by using the given collar and a cutoff. Use the identity Dirichlet condition on $\partial B_+$. The linearization in $\Psi$ of the difference in (1) at $(\mathrm{id},b_0)$ is a second-order elliptic system with diagonal scalar principal part $H^{ij}\partial_i\partial_j$ and smooth lower terms. Its Dirichlet realization from $H^{k+2}\cap H^1_0$ sections to $H^k$ sections is Fredholm for any fixed large integer $k$, by the ordinary elliptic Dirichlet estimates and Fredholm theorem. For example one can start from an invertible shifted bundle divergence operator with this principal matrix, using any positive bundle metric, and the difference has order at most one and is compact between these spaces.

Choose finitely many analytic stationary fields $b_1,\ldots,b_a$ whose restrictions span the cokernel. This is possible by density, since smooth sections on the compact domain are dense in $H^k$ and can be approximated first by restrictions of smooth extensions. Use
$$
          b=\widetilde b+\sum_{\ell=1}^a t_\ell b_\ell .
$$
The derivative in the map and the real parameters $t_\ell$ is now onto and has a closed complement to its kernel. Apply the implicit function theorem on such a complement, taking $\widetilde b$ as parameter near $b_0$ and using a smooth bundle chart for maps near the identity. This is a $C^1$ equation with the indicated Sobolev spaces, for instance with $k\ge6$ and the parameter fields in $C^{k+4}$, by the product and composition rules and Sobolev embedding. Take $\widetilde b$ analytic sufficiently close to $b_0$. This gives an analytic right side and a solution arbitrarily close to the identity in $C^1$. It is a diffeomorphism onto its image by openness of embeddings on the compact spatial domain and the stationary time form. Smoothness in the interior follows by ordinary elliptic bootstrapping.

On any neighborhood in the analytic locus of $g$, the original $T$ is analytic in its analytic charts. This follows from the Killing transport equation with analytic coefficients along radial lines. It is nonzero in this product, so take local analytic flow coordinates. Then (1) for the spatial map and the time offset in those coordinates is an analytic quasilinear elliptic system, since the full $H$ is positive, $\tau$ has timelike differential and the target data are analytic. Interior analytic elliptic regularity (Morrey's theorem) gives analyticity of the map there. Thus the known local analytic region remains analytic in the new coordinates. In the remainder we work in the image of $B$ with its boundary collar in the larger image. The time coordinate is now $\tau$ and $T=\partial_\tau$.

## 2. The two principal parts

In these coordinates use a finite collection of analytic target charts. Define a finite array $u$ of metric variables consisting of $g_{ab}$, $g^{ab}$ and $(-g^{00})^{-1}$, with index zero for $\tau$. Write $v$ for the components of the covariant Riemann tensor. Under the spatial chart transitions these arrays each transform linearly with analytic coefficients, including the scalar in $u$. There is no nonlinear change of dependent variables at an overlap.

Use the sign of the Riemann tensor for which the coordinate second derivatives in $R_{a c b d}$ are
$$
 \tfrac12(\partial_c\partial_b g_{ad}+\partial_a\partial_d g_{cb}
           -\partial_c\partial_d g_{ab}-\partial_a\partial_b g_{cd}).
$$
In the new coordinates (1) says
$$
       H^{cd}\Gamma^e_{cd}(g)=H^{cd}(\Gamma^*)^e_{cd}-b^e .
$$
Thus in $2 H^{cd}R_{a c b d}$ the second derivatives apart from $-H^{ij}\partial_i\partial_j g_{ab}$ can be replaced by derivatives of the contracted lower Christoffels $g_{ae}H^{cd}\Gamma^e_{cd}(g)$ and the corresponding expression with $a,b$ interchanged, up to first-derivative products. This uses that $H$ is algebraic in $u$ in the new coordinates. The result is
$$
       H^{ij}\partial_i\partial_j u
            = A(y,u)v+B(y,u,\partial u), \tag{2}
$$
also for the inverse components and scalar inverse by twice differentiating the inverse identities. Here and below the coefficients are polynomials in the displayed dependent fields with analytic spatial coefficients. $B$ has total derivative count at most two and contains no second derivative. $H^{ij}$ is uniformly positive definite on each compact chart region.

In vacuum the contracted Bianchi identity and commutation give $\Box_g\mathrm{Rm}=\mathrm{Rm}*\mathrm{Rm}$. Its coordinate expansion for the stationary array $v$ is
$$
       g^{ij}\partial_i\partial_j v
           = C(y,u)\partial u\,\partial v+
             D_1(y,u)\partial^2 u\,v+
             D_2(y,u)(\partial u)^2 v+
             D_3(y,u)v\,v . \tag{3}
$$
Products in (2)–(3) allow sums and contractions. The Lorentzian derivatives in this computation include the connection along time. Ordinary time derivatives of the components vanish, so no ellipticity of $g^{ij}$ is assumed. The important counts are the absence of second derivatives of $v$ on the right, its scalar principal part, and the two powers of frequency available for $u$ in (2). All coefficients can use the listed metric variables, with no reciprocal of a component that might vanish in the ergoregion.
