# Gaussian normal coordinates from the original asymptotically flat Cauchy surface to the outgoing cone

**Paper theorem for audit.** The unit geodesics orthogonal to the original initial surface give genuine Gaussian normal coordinates on the whole sufficiently far **known exterior**, through its inner outgoing null boundary. This assertion is unconditional in the smooth four-dimensional asymptotically flat vacuum class below. The map at the crossing has asymptotically isometric spatial differential in a natural product metric, and the electric primitive is small even in absolute integral on the entire long segment. We need these statements at the actual fixed optical boundary, where simply taking a flat limit at the scale of the initial radius does not give the estimates.

## 1. Statement

Take smooth complete vacuum constraint data on $\Sigma=\mathbb R^3$ with
$$
      g-I=O_8(|x|^{-\lambda_0}),\qquad k=O_7(|x|^{-1-\lambda_0}),
                          \qquad \lambda_0>1/2
$$
in the initial Cartesian end, gaining the extra inverse power per derivative. Use the smooth maximal globally hyperbolic development $(M,\mathbf g)$. Use the optical exterior of ObliqueExterior.md §1 with the fixed sufficiently far out initial sphere, with a margin, relying on [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) as detailed there and in ExteriorDelay.md §2. Write
$$
 \begin{gathered}
   u|_\Sigma=-w,\qquad v|_\Sigma=w,\qquad
       C_0=\{u=-w_b\},\qquad e_3=-2\nabla v,\qquad e_4=-2\Omega^2\nabla u,\\
   T_o=e_4+e_3/4,\qquad G_U=\mathbf g+2U^\flat\otimes U^\flat
 \end{gathered}
$$
for $w$ initial area radius and $U$ future unit timelike. Let $\Theta$ be the incoming marking by the initial Cartesian direction transported along $e_3$. Write $\gamma$ for the metric on $v$ sections of $C_0$. For a tangent to $C_0$ use $P$ for its angular projection parallel to $e_4$, so $\mathbf g$ there has quadratic form $\gamma(P\,\cdot,P\,\cdot)$. Choose the small optical losses with a fixed $\xi>0$ as small as needed and below $1/10$.

Write $\rho=|x|$ on the initial end and let $N_x(s)$ be the geodesic with initial future unit normal $T_\Sigma$, in proper time $s$. Let $\mathcal L(x)$ be its maximal future proper time. All assertions about representations below concern this family with **sufficiently large** initial radii and stop at the first crossing unless indicated otherwise.

**Theorem.** Every such observer reaches $C_0$ exactly once, at proper time $s_0(x)$ and point $Q(x)$, with
$$
         s_0=\rho+o(\rho),\qquad v(Q)=2\rho+o(\rho),\qquad
                           \Theta(Q)=x/\rho+o(1).                  \tag{1}
$$
On its segment up to the crossing, writing $T$ for its velocity, in any parallel rest frame for its electric tidal matrix $\mathcal R$,
$$
 \begin{aligned}
    |T-T_o|_{G_{T_o}} &= o(1),\\
    \int_0^{s_0}|\mathcal R|\,ds &\le C\rho^{-1+\xi},\qquad
    \int_0^{s_0}(s_0-s)|\mathcal R|\,ds=o(1).
 \end{aligned}                                                       \tag{2}
$$
The first estimate is uniform along the segment. For the spatial differential $J_X=d_xN_x(s)X$ at fixed $s$, with parallel transport $\mathcal P_s$ along that observer,
$$
 \begin{aligned}
       \mathbf g(J_X,T)&=0,\qquad
       |J_X-\mathcal P_s X|_{G_T}=o(1)|X|,\qquad
             |\nabla_T J_X|_{G_T}\le C\rho^{-1+\xi}|X| .
 \end{aligned}                                                       \tag{3}
$$
At the crossing in operator norm relative to the initial Euclidean metric,
$$
 \begin{gathered}
       ds_0=d\rho+o(1),\qquad d(v\circ Q)=2d\rho+o(1),\\
       |P\,dQ(X)|_\gamma^2=|X|^2-d\rho(X)^2+o(1)|X|^2 .            \tag{4}
 \end{gathered}
$$

The map $(s,x)\mapsto N_x(s)$ restricted to points with $v$ sufficiently large and $-v\le u\le-w_b$ on the indicated segments gives a diffeomorphism onto that part of the known exterior, including its faces. In these coordinates
$$
    -T^\flat=ds,\qquad |\nabla T|_{G_T}\le C v^{-1+\xi} .
                                                                    \tag{5}
$$
In particular $Q$ is a diffeomorphism of ends after restriction over sufficiently large $v$. The images of all sufficiently large initial spheres $\rho=R$ are graphs
$$
        v=G_R(\Theta),\qquad G_R=2R+o(R),\qquad
                  |D_\sigma G_R|=o(R)                              \tag{6}
$$
using the round unit metric $\sigma$. The angular diffeomorphisms from the initial unit sphere to these markings have pullback metrics converging uniformly to $\sigma$. The assertions with small error are uniform at infinity. These estimates give no fixed additive estimate on $s_0-\rho$.

## 2. The long timelike segments

Fix $\rho=R$. For a small fixed $\varepsilon>0$, in scaled variables through $u=-\varepsilon R$ one has the convergence through the necessary fixed orders of ObliqueExterior.md §4. Indeed the entire flat segment up to that level lies in the domain of dependence of an initial annulus with positive inner radius at this scale, with room to spare after decreasing the inner radius. The scaled data there converge to Euclidean zero-curvature data, so the wave-gauge Cauchy stability and regular optical comparisons of that proof apply. The corresponding flat observer is at rest at $R x/\rho$ in unscaled coordinates, with $u=t-R$, $v=t+R$. It reaches that level transversely at $t=(1-\varepsilon)R$. Thus up to and including that first hit, $T$ differs by $o_\varepsilon(1)$ from $T_o$ (for fixed $\varepsilon$ as $R\to\infty$). At the hit $s/R=1-\varepsilon+o_\varepsilon(1)$, $v/R=2-\varepsilon+o_\varepsilon(1)$ and $\Theta=x/\rho+o_\varepsilon(1)$. Curvature on the segment is $o_\varepsilon(R^{-2})$ in bounded-boost frames. In a frame parallel from the initial surface, at this hit the null fields have components differing by $o_\varepsilon(1)$ from
$$
                 e_4=(T+\widehat X)/2,\qquad e_3=2(T-\widehat X) ,
$$
with $\widehat X$ the parallel transport of the outward initial unit radial vector. Replacing the latter initially by the Euclidean radial vector costs $o(1)$.

Continue through $w_b\le y=-u\le\varepsilon R$. Bootstrap bounded relative boost, say $-\mathbf g(T,T_o)\le2$, and $R\le v\le 4R$. Then both $du/ds$ and $dv/ds$ are bounded above and below by positive constants since $\Omega$ and its reciprocal are bounded and both optical gradients are nonzero null with controlled normalization. The parameter length remaining to $C_0$ is $O(y)$. The integral along this layer of $|\nabla T_o|_{G_{T_o}}$ and of both optical frame derivatives in ObliqueExterior.md (5) is at most
$$
                  C\int_{w_b}^{\varepsilon R}
                       R^{-1}(R/y)^\xi\,dy\le C'\varepsilon^{1-\xi}.
$$
This controls the variation of relative energy, and also of $e_3,e_4$ in the first parallel frame. The variations of $v/R$ and $\Theta$ cost at most $C\varepsilon$ by the angular comparison, $e_3\Theta=0$ and the outgoing marking estimate there. The bootstrap closes for small fixed $\varepsilon$ and sufficiently large $R$. Smooth continuation to $C_0$ follows in the finite optical triangle by the velocity bound. A second crossing is impossible by achronality. Letting $\varepsilon$ decrease proves (1) and the uniform frame comparisons through $C_0$, including $T=T_o+o(1)$ by the energy identity for two future unit velocities.

For (2) use the proof of ObliqueExterior.md (9) with $K=T$. All the contraction bounds there remain valid since the carrier is causal, in fact here $dv/ds$ has a positive lower bound. The two mixed extreme-component norms of (6) there and the pointwise middle estimate imply
$$
 \int_{\rm layer}|\mathcal R|\,ds\le C R^{-1+\xi},\qquad
 \int_{\rm layer}y|\mathcal R|\,ds\le C\varepsilon^{1-\xi}.
$$
For clarity, on $Y\le y\le 2Y$ the extreme with two $e_3$ arguments costs at most $CR^{-1}(R/Y)^\xi$ in the first integral by Cauchy–Schwarz in $y$. The other costs at most $C\sqrt{Y}R^{-3/2}(R/Y)^\xi$ by the same argument in $v$. The middle costs $CY R^{-2}(R/Y)^{1/2+\xi}$. All estimates are before taking any signed primitive. Sum with weights one and $2Y$, respectively. Using $s_0-s\le C y$, compact scaled convergence earlier, and taking $\varepsilon$ arbitrarily small proves (2). In the absolute first integral fix just one admissible $\varepsilon$.

## 3. The differential and the physical radii

For $X\in T_x\Sigma$ the initial data of its variation satisfy
$$
             J_X(0)=X,\qquad
             \nabla_TJ_X(0)=\nabla_X T_\Sigma,\qquad
             |\nabla_X T_\Sigma|\le C R^{-1-\lambda_0}|X| .
$$
Orthogonality follows by the unit condition and commutation throughout. In parallel components the integral equation for $J$ now bounds
$$
   \sup |J|\le |X|(1+O(R^{-\lambda_0}))
          +\sup |J|\int_0^{s_0}(s_0-s)|\mathcal R|\,ds .
$$
The second term absorbs by (2), and the same equation with $X$ subtracted gives the small difference in (3). Integration of the velocity equation with the other bound in (2) proves the last estimate in (3). Thus the normal map on the whole domain up to these crossing times is locally a diffeomorphism. Orthogonality of the variations gives the formula for $ds$. The derivative of $T$ is given by $\nabla_{J_X}T=\nabla_TJ_X$ and $\nabla_TT=0$, with uniformly invertible comparison in (3). This gives (5) since $v\asymp R$.

Differentiate the crossing by $Q$ to obtain
$$
      dQ(X)=J_X+T ds_0(X),\qquad
      ds_0(X)=-\mathbf g(e_4,J_X)/\mathbf g(e_4,T).
$$
Use the parallel-component limits of §2 and (3). The quotient equals $d\rho(X)+o(1)|X|$. Also $dv=-\mathbf g(e_3,\cdot)/2$, giving the second assertion of (4). The squared length of $dQ(X)$ is the squared length of $J_X$ minus $ds_0(X)^2$, giving the last assertion. In particular the crossing map has invertible differential with both norms uniformly bounded in the section product metric $dv^2/4+\gamma(P\,\cdot,P\,\cdot)$.

On an initial sphere the full differential into the marked sphere satisfies
$$
     (v/2)^2 |d(\Theta\circ Q)(X)|_\sigma^2=(1+o(1))|X|^2 .
$$
Indeed ObliqueExterior.md (10) gives this for the angular portion and the $e_4$ contribution is smaller by its (5). Thus this map is locally a diffeomorphism and is a global one by compactness and simple connectivity of the target. Equations (1),(4) now give (6).


## 4. No overlapping sheets on the known end

Start with all labels $\rho>R_0$ for a fixed sufficiently large $R_0$ and $0\le s\le s_0(x)$. The estimates hold with a margin at $\rho=R_0$. The target is the closed optical region $-v\le u\le-w_b$ restricted to $v>V_0$, with $V_0$ so large that none of the observers with $\rho=R_0$ enters it on the prescribed segments. Restrict the domain to the inverse image of this region. The map is a proper local diffeomorphism of manifolds with boundary. Indeed at the initial face and final face the segments are transverse and the local diffeomorphism statement extends on the indicated side. For compact target subsets $v$ is bounded, hence $\rho$ and $s$ are bounded, with a margin from $R_0$ by the choice of $V_0$. Ordinary continuity of the normal map and of its transverse crossing time on these compact label ranges proves properness.

The target is connected, the image is both open and closed, and the number of preimages is locally constant by proper local invertibility. Each initial point in the target has exactly one preimage, since a positive-time normal cannot return to the initial Cauchy surface. This proves the asserted diffeomorphism. It applies to the known-side strips through every fixed negative time from the crossings and even of thickness any fixed multiple of $v^\alpha$ for $\alpha<1$, by (1) and the optical time comparisons. Smooth continuation of each geodesic individually also gives $\mathcal L(x)>s_0(x)$.

There is a useful interpretation of this clock. On the sufficiently late known side the normal gives a smooth proper-time function with unit timelike differential. Formula (5) does not assert a global Gaussian gauge or maximality for all its continuations past $C_0$. The proof has used the actual data, domain and vacuum fluxes, without a rate assumption for any inner continuation.
