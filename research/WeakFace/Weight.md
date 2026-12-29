# A singular weight at a stationary timelike face

Let the stationary field be $T=\partial_t$, spacelike in the box under consideration. Use stationary Gaussian coordinates
$$
 g=dr^2+h_r,\qquad h_r=h_r(y),\qquad (t,y)\in\mathbb R\times M
$$
with $M$ closed. The inverse form of $h_r$ on covectors annihilating $T$ is denoted by $q_r$. It is a smooth family of Lorentz forms on $T^*M$. The parameter $r$ increases from the face into the side on which we want uniqueness. Fix auxiliary smooth positive metrics and a density on $M$. A prime on $q$ differentiates the form at a fixed covector in this product.

## 1. Linear opening

Suppose at zero
$$
 \begin{aligned}
 q'_0(\xi)&\ge0 &&(q_0(\xi)=0),\\
 q''_0(\xi)&>0 &&(\xi\ne0,\ q_0(\xi)=q'_0(\xi)=0).
 \end{aligned} \tag{1}
$$
Then for small $r>0$ there is a smooth real multiplier $a(r,y)$ such that
$$
        q_r'-a q_r\ge d r I,\qquad
        |\partial^j a|\le C_j r^{-j}\quad(0\le j\le2), \tag{2}
$$
with $d>0$ fixed. The multiplier need not extend continuously to zero.

First $q'_r\ge c r$ on the moving unit null bundle. To see this, use a smooth transport of that bundle along $r$ by moving each unit vector in the direction of the spherical gradient of $q_r$, with velocity $-q_r'$ times that gradient divided by its squared length. The gradient on the null bundle never vanishes by nondegeneracy. At any initial zero of $q'_0$ the velocity is zero, so the derivative of $q_r'$ on this transported bundle there is exactly $q''_0$. Compactness proves the claim by separating a neighborhood of the zero set and its complement.

At each $(r,y)$ apply the strict two-form separation lemma to $B=q_r'-(c/2)r I$ and $q_r$, obtaining $B-a q_r>0$. Here is a proof. The minimum eigenvalue of $B-zq_r$ in the auxiliary metric tends to $-\infty$ at both ends of the real $z$ line since $q_r$ has both signs. At a maximizer its bottom eigenspace contains a nonzero $q_r$-null vector. Otherwise $q_r$ has strict constant sign there and varying $z$ with the appropriate sign increases the minimum, by compactness of the unit sphere, first in a neighborhood of this eigenspace and then on its complement. The eigenvalue at the maximizer is therefore positive by strict positivity of $B$ on the null cone. The multipliers are uniformly bounded by testing on vectors of uniformly positive and negative $q_r$ values. Such constants still work with a smaller margin on boxes of radius $\epsilon r$, for sufficiently small fixed $\epsilon$. Average them using a smooth partition on overlapping dyadic $r$ strips and spatial balls of comparable radii, with uniformly finite overlap and derivatives bounded by $C_j r^{-j}$. This proves (2).

For geometric interpretation write $K=h'_0/2$ and $V=h_0^{-1}\xi$. Then
$$
 q'_0(\xi)=-2K(V,V),\qquad
 q''_0(\xi)=6h_0(K^\sharp V,K^\sharp V)+2R_{r V r V}. \tag{3}
$$
Indeed $h'=2K$, $K'=K h^{-1}K-R_{r\,\cdot\,r\,\cdot}$ and $(h^{-1}\xi)'=-2K^\sharp h^{-1}\xi$, with $R_{r a r b}=-\partial_r K_{ab}+K_{ac}h^{cd}K_{db}$. If $V$ is null and $K(V,V)=0$, then $K^\sharp V\perp V$ has nonnegative squared norm. The curvature term in (3) is a single sectional component. Ricci flatness alone does not supply the required strict sign.

## 2. The estimate

Integrate in $r,y$ and use stationary functions. Write $\|u\|_\tau=\|r^{-\tau}u\|_{L^2}$ on $0<r<R$ and $D=(\partial_r,\nabla_y)$ in the fixed charts or connection. For sufficiently small $R$ and large $\tau$,
$$
 \tau^3\|r^{-2}u\|_\tau^2+
 \tau\|r^{-1}\partial_r u\|_\tau^2+
 \tau\|\nabla_y u\|_\tau^2
       \le C\|\Box_g u\|_\tau^2 . \tag{4}
$$
Use smooth compact support, or smooth flatness at zero and vanishing near $R$. The estimate holds componentwise with fixed smooth lower-order terms.

To prove it replace the wave operator by
$$
             P=\partial_r^2+\operatorname{div}_y(q_r\,d_y)
$$
with the fixed density and the inverse form used as a contravariant tensor. This costs bounded first-order terms, absorbed at the end. Let $v=r^{-\tau}u$ and $\ell=\tau/r$. The conjugate operator has symmetric and skew parts
$$
             L=P+\ell^2,\qquad B=2\ell\partial_r+\ell'.
$$
The integrated commutator is
$$
 \langle[L,B]v,v\rangle =
 \int\left\{-4\ell'|v'|^2+(\ell'''-4\ell^2\ell')|v|^2
                   +2\ell q_r'(d_y v,\overline{d_y v})\right\}. \tag{5}
$$
All complex pairings take real parts. This follows by the product rule, using the $r$-independent measure. The first two coefficients are $4\tau/r^2$ and $(4\tau^3-6\tau)/r^4$.

Add $2\langle Lv,\ell a v\rangle$ to (5). This subtracts $2\ell a q_r$ from the tangential form, leaving at least $2d\tau|d_yv|^2$ by (2). The other terms are
$$
 \int\left\{-2\ell a|v'|^2+
       \big(2\ell^3 a+P(\ell a)\big)|v|^2\right\}.
$$
Their coefficients are bounded by $C\tau/r$ and $C\tau^3/r^3$ respectively, using the two derivative bounds in (2). Take $R$ small. The cost of adding the pairing is at most $\|Lv\|^2/2+C\tau^2\|r^{-1}v\|^2$. Use
$$
 \|r^{-\tau}Pu\|^2=\|Lv\|^2+\|Bv\|^2+\langle[L,B]v,v\rangle
$$
to absorb this cost. Restoring $r^{-\tau}\partial_r u=v'+\ell v$ gives (4). For flat functions, first cut off below $r=\epsilon$ and let $\epsilon\to0$ for each fixed $\tau$. Smooth flatness absorbs every fixed power.

The estimate is global in $M$. Local coordinate arrays can be cut off by a fixed partition on $M$ and summed, since bounded first-order commutators are absorbed by (4). For transport we use
$$
        \tau\|r^{-1}u\|_\tau\le C\|\partial_r u\|_\tau . \tag{6}
$$
This follows by integrating $(r^{1-2\tau})' |u|^2$ by parts.

The proof would also work with just (2). It allows complete families of tangent null vectors with zero first derivative of the inverse form at the face. Along such vectors (1) requires a quantitative opening immediately on the side being entered. [Boost](Boost.md) treats a case where even that opening need not occur.
