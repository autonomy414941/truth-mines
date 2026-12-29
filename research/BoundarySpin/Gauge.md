# An elliptic gauge adapted to the symmetry directions

Throughout, the torus acts spatially and all fields and operators are stationary. We work per unit coordinate time. Use the setting of [the theorem](README.md).

## 1. Frame and linear gauge

We can and do arrange
$$
        U_0=\frac{X+\alpha T}{\sqrt{-g_0(X+\alpha T,X+\alpha T)}},
                  \qquad g_0(T,U_0)<0 .                         \tag{4}
$$
If $T$ is causal it is future directed. If it is spacelike and (1) holds, decrease $\alpha$ into the lower half of the open timelike interval on the line $X+\mathbb R T$. All its timelike elements are future, since the line has spacelike direction and contains a future timelike vector, or equivalently by taking the orthogonal projection of that vector to $T^\perp$. Both requirements on $\alpha$ are open and convex. Take a smooth choice by partition of unity and average it. This changes no flux in (2).

Split the tangent bundle into the line $e_0=U_0$ and its reference orthogonal complement $S$, with local orthonormal frame $e_i$ on $S$. Use stationary frames and a reference derivative $D$ preserving the splitting and metric, invariant under the torus. For instance project the reference Levi-Civita derivative onto the two summands. Write $D_a=D_{e_a}$ in components. Commutations of derivatives below cost at most one derivative, including all frame terms. $D_T$ on stationary tensors is zeroth order. The spatial derivatives $D_i$ control all first derivatives up to order zero, since $T$ has nonzero component along $U_0$. Also $D_0$ on invariant tensors is zeroth order by (4) and invariance under $X$.

For a stationary spacetime tensor $b$ write $u=b_{00}$, $v_i=b_{0i}$, $q_{ij}=b_{ij}$, $z=\sum q_{ii}$. Set
$$
          \mathcal D b=(s,d),\qquad
          s=\tfrac12 D_0 z-D_i v_i,\qquad d_j=D_i q_{ij}.         \tag{5}
$$
All repeated spatial indices are summed. Applied to $\mathcal L_Zg_0$, the principal parts for the covariant components of $Z$ are
$$
                      -D_iD_i Z_0,\qquad
                   D_iD_i Z_j+D_jD_i Z_i .                      \tag{6}
$$
In particular the second derivatives of $Z_i$ cancel in the first equation. After reversing the spatial output sign this is strongly elliptic on stationary variables, also at fixed points of the action. Indeed $\sum_i\xi(e_i)^2>0$ for any real nonzero covector annihilating $T$. The split time direction in (5) has no assumed integrability.

On a smooth relatively compact invariant domain with boundary, use zero Dirichlet values for $Z$. There is a torus equivariant finite-rank operator $C$ from tensors to smooth pairs, given by fixed smooth volume pairings, such that
$$
              Z\longmapsto(\mathcal D+C)(\mathcal L_Zg_0)          \tag{7}
$$
is a Dirichlet isomorphism. Here and below, each connected component must have boundary. To verify the assertion identify the domain fibers with output fibers using the split duality and sign in (6). Up to order one the signed operator is a self-adjoint coercive divergence system, using the squares of $D_i Z_0,D_i Z_j,D_i Z_i$ (the last as the square of the spatial divergence) and adding a positive zeroth-order term. Its index is zero from $H^2\cap H^1_0$ to $L^2$. The lower-order difference is compact there. The same proof works on each torus character after complexification, since the self-adjoint inverse is equivariant. Thus kernel and cokernel are isomorphic as torus representations, also over the reals by pairing conjugates. Both consist of smooth fields by the elliptic boundary estimates. The map $Z\mapsto\mathcal L_Z g_0$ is injective on the kernel. A Killing field zero on the boundary cylinder has derivative zero there by skew symmetry and hence is zero by transport. Project onto the strains of this kernel in a fixed invariant positive $L^2$ metric and map that space equivariantly and isomorphically to the cokernel, undoing the sign convention. This gives $C$. Projection of (7) to the cokernel fixes the strain pairings, and solving on the range then adjusting the kernel yields the claimed inverse.

## 2. Solving with rough coefficients

For a given stationary metric $g$ near $g_0$, let $A(t,x)=(t+f(x),a(x))$ be a forward coordinate map fixing the boundary, $F=A^{-1}$, and require
$$
                  (\mathcal D+C)(F^*g-g_0)=0 .                    \tag{8}
$$
Use exponential coordinates from an invariant Riemannian metric on the spatial manifold for maps near the identity.

Here are details of the implicit function argument. Pair (8) in target coordinates against arbitrary zero-boundary test sections, using fixed smooth metrics and density. Move all first derivatives of $F^*g-g_0$ to the tests and smooth coefficients. Change variables to the source by $A$. The tensor at $A(x)$ uses only $g(x)$ and the matrix $(dA(x))^{-1}$, and the volume factor is a smooth function of $x,A,dA$. Transport the test at $A(x)$ to the test bundle at $x$ by smooth identifications near the diagonal. Each differentiated target test then uses at most one derivative of the source test and first derivatives of $A$. The finite-rank pairings transform in the same way, with no test derivatives. Stationary time shifts do not change integration per unit time.

The result is in divergence form with fluxes and lower terms smoothly dependent on $x,A,dA,g(x)$ and finitely many integrals of such functions. It is a smooth map for $C^{1,\beta}$ displacements and $C^{0,\beta}$ input metric, with values in sums of $C^{0,\beta}$ functions and divergences of $C^{0,\beta}$ fluxes. One can give this last space the quotient norm of the data. At $(\mathrm{id},g_0)$ its derivative in the map is minus (7), up to invertible fixed smooth identifications. The derivative of the test change contributes nothing at zero residual. The fixed Dirichlet inverse maps these data boundedly into $C^{1,\beta}$ by divergence-form Schauder estimates and (7). Indeed one can first use the coercive inverse, with the order-one and finite-rank differences compact after inversion by the $C^{2,\beta}$ estimate. A kernel element is smooth by bootstrapping.

The implicit function theorem gives a unique small solution, tending to the identity in $C^{1,\beta}$, a diffeomorphism for sufficiently small data. For smooth $g$ it is smooth up to the boundary by elliptic regularity. For clarity, the principal system in the forward displacement is a uniformly small perturbation of the signed (6) with smooth dependence on the first derivatives. Difference quotients give local $H^2$ and the differentiated divergence estimates give $C^{2,\beta}$ for smooth input. At a boundary one uses tangential differences and recovers the double normal derivatives by the invertible normal symbol. Iteration gives smoothness, without claiming uniform high norms from this step. The constants in the finite-rank terms are just parameters. An invariant input gives an equivariant map by uniqueness.

In the next steps $g_1=F^*g$ will refer to the full solution in a fixed domain, after a preliminary coordinate change in a collar. The first-order condition (8) is **exactly linear** in $g_1-g_0$, so the average and its complement satisfy it separately.
