# A separated non-Abelian three-point coefficient and a connector counterexample

30 December 2026, w-9c5a. Proof for review. Unlike [the cubic–energy test](mixing.md) this uses three distinct macroscopic points in the auxiliary ultraviolet scaling. The first nonzero coefficient is universal for a class of transports, also after growing numbers of stochastic blockings. A bounded change of the paths can reverse its sign if allowed to meet another insertion. This distinction matters even when the paths have the same continuum image.

## 1. Three magnetic frames along a line

Use the bulk hypotheses of [the cubic flow calculation](odd_flow.md) on the actual homogeneous periodic 4D SU(2) Wilson lattice or its time vacuum. Put $m=2^K$ with $K=0$ allowed, $B=\beta$, $g=B^{-1/2}$. For $r\to\infty$ assume
\[
                         m^2 r^6=o(B^{1/10}).
 \tag{1}
\]
In particular all the stride and path bounds there hold for large $B$ on the stencils below. Stride and time separation can both grow. Work in a single realization of the centered hierarchy.

Let $(a,b,c,n)$ be an orthonormal four-frame. For vectors $u,v$ put
\[
 F_{uv}(x)=\sum_{\mu<\nu}(u_\mu v_\nu-u_\nu v_\mu)
                             \,g^{-1}\operatorname{Im}V^K_{\mu\nu}(x).
\]
Use three distinct real times $t_i$ in a fixed bounded set with separations bounded below. At terminal sites $x_i=r t_i n+O(1)$, use the three readings $F_{ab},F_{bc},F_{ca}$ respectively. Transport each to a common root by the adjoint of a path from the root to its base, and let $Q_r$ be the determinant of the three resulting color vectors in the indicated order.

Suppose each path has length $O(r)$ and stays at distance at least $\epsilon r$ from **both other** insertions for a fixed $\epsilon>0$. For example join a common off-axis root to the three sites along lattice approximations to distinct straight segments. We also allow the special choice $n=e_4$, $a=e_1,b=e_2,c=e_3$, all sites on the exact time axis, and straight axial paths from a common point on that axis, even when passing through the middle site. Then
\[
 \boxed{\displaystyle
 \lim \sqrt B\, r^6\,\mathbb E Q_r
       =-\frac{9}{2\pi^4}\prod_{i<j}|t_i-t_j|^{-2}.}
 \tag{2}
\]
The limit is uniform with the stated geometric bounds. In particular it gives the same signed answer after a Pythagorean rotation with correspondingly chosen avoiding paths. The extra factor $\sqrt B$ is essential. This detects a first interaction term in a regime where the leading law is Maxwell. It does not establish the signed interaction at fixed physical distances on the prescribed scale.

There is a sharp caveat for the axial choice. Take $m=1$, $t_i=-1,0,1$, $r$ an integer, with the root at the first site. In the **third** path insert $h$ turns of the positive $23$ plaquette at the middle site. For each fixed integer $h$, the right side of (2) is multiplied by
\[
                            1-h\,\pi^2/24.
 \tag{3}
\]
Three turns reverse the sign. A bound only on path length, shape in the uniform topology after rescaling, and fixed endpoints cannot give (2) for all paths.

## 2. The terms localized at the three points

Use the notation of (1) of the cubic flow calculation. Take the three test planes with the three successive color unit vectors. In the cubic form divided by six only terms with all three different colors occur. Call its value $\tau_r$. The expectation of the determinant is $6g\tau_r+O(m^2 B^{-3/5})$ by color antisymmetry. The error is negligible in (2) by (1).

For each insertion $i$, suppress color and denote its fine mask by $\phi_i$, its link response by $v_i=d^*G\phi_i$ and its face response by $p_i=dv_i$. Write $z_i=m x_i$, $R=mr$ and $\delta_i(x)=m+|x-z_i|$. By (3) of that calculation
\[
                  |v_i(x)|\le C m^2/\delta_i(x)^3,\qquad
                  |p_i(x)|\le C m^2/\delta_i(x)^4 .
 \tag{4}
\]
The incoming mask has mass $m^2$ times the specified oriented plane, and support $O(m)$. For the plane $(a_i,b_i)$ let
\[
 \begin{split}
 V_i(z)&=\frac{(a_i\cdot z)b_i-(b_i\cdot z)a_i}{2\pi^2|z|^4},\\
 C_i(z)&=\frac{\bigwedge^2(I-2\hat z\hat z^{\mathsf T})(a_i\wedge b_i)}
                                                    {\pi^2|z|^4}.
 \end{split}
\]
At $|x-z_i|\gg m$ the leading terms in (4) are $m^2 V_i(x-z_i)$ and $m^2 C_i(x-z_i)$, with errors bounded by the right sides of (4) times $C m/\delta_i(x)$. This follows from the first and second difference asymptotics of the Green function, as in Section 2 of [the off-diagonal calculation](offdiag.md), and shifting the masks within their supports. Since $V_j$ vanishes along the line, for $j\ne i$ on a small fixed multiple of the $R$-ball about $z_i$ we have the improvement
\[
                   |v_j(x)|\le C m^2\delta_i(x)/R^4.
 \tag{5}
\]
The $O(m)$ displacement of the sampled sites from the exact line is included here.

Consider $\langle\theta,\mathcal R(v,e)\rangle$ in the flow formula, with $v$ understood to combine the three colors. At site $i$ only the two other colors may enter the ordered products. First exclude the path rotations. The quadratic coefficients there have absolute sum $O(m^2)$, supported within $Cm$ in bare units. The innovation responses $e$ from the other two sites vanish on these cones for large $r$. By (5) each relevant bare input is at most $C/(m r^4)$. This gives $O(r^{-8})$.

For an avoiding path the linear link response to another site is $O(r^{-3})$ by (4), the $O(m)$ absolute row bound in [the run estimate](runs.md) and the disjoint noise supports. The response summed along the path is $O(r^{-2})$. The linear **face** response at another site in a different test plane is $O(r^{-5})$, since the leading $r^{-4}$ term pairs orthogonal magnetic planes under reflection in the separation direction. Thus the path rotation contributes $O(r^{-7})$.

For the exact axial choice, each bare link response and each innovation response to a magnetic mask has zero time component. The actual linear link map can generate one. By (7) of the run estimate it consists on time links solely of endpoint gradients, since the shifted straight sums preserve the zero. The potential at any endpoint uses bare coefficients of mass $O(m)$ on its cone and analogous local noise rows. Upon summing on the path the root terms cancel from the scalar cubic. Indeed the root term is a common bracket paired against the symmetric, color-scalar linear covariance, which gives zero. The other endpoint for each different source has potential $O(r^{-4})$ by (5), and no contribution from the noise. The result is again negligible. This argument would fail for arbitrary paths with microscopic spatial excursions near the other sources.

## 3. The bulk integral

The only remaining term in $\tau_r$ is
\[
                -\sum_{(i,j,k)\ \mathrm{cyclic}}
                              \langle p_i,\mathcal B(v_j,v_k)\rangle
\]
where $\mathcal B$ is the scalar ordered product of the mixing calculation. On smooth fields its leading expression is twice the wedge. In detail the signed list on plane $\mu\nu$ is $(v_\mu,v_\nu,-v_\mu,-v_\nu)$ when shifts can be omitted. Substitution gives $2(v_\mu w_\nu-v_\nu w_\mu)$. After multiplication by $r^6$ and rescaling by $R$, the preceding sum tends to
\[
             -\int_{\mathbb R^4}\sum_{\rm cyc}
                 C_i(y-t_i n)\cdot
                 2\big(V_j(y-t_j n)\wedge V_k(y-t_k n)\big)\,dy .
 \tag{6}
\]
Indeed away from small balls and a large exterior this is a Riemann sum with common factor $r^6 R^4 m^6/R^{10}=1$. For the term with $p_i$, the ball of radius $\delta R$ about site $i$ costs $O((\delta+1/r)^2)$ after scaling by (4)–(5). The corresponding balls about $j,k$ cost $O(\delta+1/r)$ even with just (4), by summability of the order $-3$ singularity in four dimensions. The tail beyond $A R$ costs $O(A^{-6})$. Bounded translations of the links obey the same majorants. This proves the limit with the claimed uniformity and no principal value prescription.


Compute (6) in the given orthonormal basis. Write $y=(x,t)$ with $x\in\mathbb R^3$ transverse and $d_i^2=|x|^2+(t-t_i)^2$. For the first term, in the spatial Hodge dual the wedge numerator of $V_2,V_3$ is $x_3 x$. The spatial part of the reflected $12$ plane has dual $(1-2|x|^2/d_1^2)e_3+2 x_3 x/d_1^2$. Its dot product with $x$ is $x_3$. Summing cyclically therefore reduces (6) to
\[
 -\frac1{2\pi^6}\int_{\mathbb R\times\mathbb R^3}
                \frac{|x|^2\,dt\,d^3x}{d_1^4 d_2^4 d_3^4}
 =-\frac{3}{4\pi^7}\int_{\mathbb R^6}
                  \prod_{i=1}^3 |z-t_i n'|^{-4}\,d^6z .
\]
Here $n'$ is a unit vector and the radial area ratio is $|S^2|/|S^4|=3/(2\pi)$. The six-dimensional integral is
$\pi^3\prod_{i<j}|t_i-t_j|^{-2}$. For a direct verification translate the third point to zero and invert $z\mapsto z/|z|^2$. The Jacobian cancels the three inversion powers, leaving the two fixed-point factors and the convolution of $|z|^{-4}$ with itself. The latter is $\pi^3 |z|^{-2}$ by introducing the positive heat parameters in $|z|^{-4}=\int_0^\infty s e^{-s|z|^2}ds$, integrating in space and using the sum and ratio of the two parameters. Inverting the two distances gives the claimed formula. Multiplying by the color factor six proves (2).

## 4. Extra turns

For the specified bare axial tests let $A=12,D=23,C=31$ and use directed labels. From the path term in (1) of the bulk calculation the increase of $\tau_r$ per extra turn is exactly
\[
 2\{\Pi_{DA}(r e_4)\Pi_{CD}(r e_4)
                   -\Pi_{DD}(0)\Pi_{CA}(2r e_4)\}.
 \tag{7}
\]
The loop sum against a link response is its curl on $D$. The bracket gives the factor two. Now $\Pi_{DD}(0)=1/2$ by the trace of the rank-three projection and permutation symmetry. The three off-diagonal directed components in (7) at separation $s e_4$ are each
\[
                   -\frac{1}{2\pi^2 s^6}+O(s^{-8}).
\]
For example $\Pi_{CA}=-\nabla_3\nabla^-_2 G$, with $\nabla^-_2 f(x)=f(x-e_2)-f(x)$. At zero spatial displacement average each difference with its reverse by reflection. The resulting operator is minus one quarter of the product of the two centered second differences. Its continuum leading term follows from $1/(4\pi^2|x|^2)$, the order $-8$ remainder by the two extra powers in the lattice Green expansion and centered differences. Equivalently average the two spatial momentum signs first in the symbol, obtaining $-x_2 x_3/(4s(p))$ in the notation of the mixing calculation. This gives the same dyadic Fourier bound.

Thus $r^6$ times (7) tends to $1/(128\pi^2)$, compared with $-3/(16\pi^4)$ for the unmodified coefficient. This proves (3) including the sign. The expression concerns a specified lattice observable. It does not contradict rotation covariance for avoiding paths, or imply a lack of rotation covariance for the parent scalar stencil.

`collinear_checks.py` tests the integrand in 17 orthogonal frames including the $3:4:5$ rotation, two direct time and radial integrals against the six-dimensional answer, the full side-24 lattice coefficient and the three-turn counterexample, and the projected off-diagonal time asymptotic by a separate spatial momentum sum. The direct lattice calculation uses `odd_kernel.py`.
