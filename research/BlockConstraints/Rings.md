# Verification and continuation on the doubly spinning ring

Use [the conventions and polynomials of Rings §§1,4](../TimelikeTubes/Rings.md), from [Durkee (1)–(4)](https://arxiv.org/abs/0812.0235). Changing the scale $R=1$ multiplies the columns of (4) by nonzero constants. Put $\nu=ab,\lambda=a+b$, $0<b\le a<1$. Write $G_0,h_0$ for the reference orbit and base metrics on the principal base
$$
                 \mathcal B_0=(-1,1)\times(-1/a,-1).
$$
We use $G(w)=(1-w^2)(1+\lambda w+\nu w^2)$ for the univariate polynomial. Use angular vectors $X=(z/\sqrt{\nu},1)$ and the point at infinity, with homogeneous degrees understood.

## 1. Polynomial test through the ergosurface

Write $r=x-y$, $d=1-\nu$, $H=H(x,y)$, $\theta=H(y,x)$, and
$$
\begin{aligned}
 F &= G(x)A(y)+G(y)B_0(x),\qquad F_s=F(y,x),\\
 J &= \lambda r(1-x^2)(1-y^2)
     (1+\lambda^2-\nu^2+2(x+y)\lambda\nu-xy\nu(1-\lambda^2-\nu^2)),\\
 U &=(1-\lambda+\nu)y(1-x^2)z
       +(1+y)(1+\lambda-\nu+x^2y\nu(1-\lambda-\nu)+2x\nu(1-y)),\\
 V &=(F_s z^2-2\nu Jz-\nu F)H,\\
 P &=\frac{(1-\lambda+\nu)V
         -2d^2\nu r^2\lambda^2(1+\lambda+\nu) U^2}{\theta}.
\end{aligned}
$$
The identity $F_s F+\nu J^2=d^2G(x)G(y)\theta H$ gives
$$
               \det G_0=\frac{G(x)G(y)}{d^2 r^4}.
$$
The division defining $P$ is exact in the integer polynomial ring in $(x,y,z,\lambda,\nu)$. The stationary norm is $-\theta/H$, the shift on $X$ in the completed square is
$$
      -\lambda\sqrt{2((1+\nu)^2-\lambda^2)}
                 \frac{U}{(1-\lambda+\nu)\theta},
$$
and the other angular term on $X$ is $V/(\nu d^2r^2\theta H)$. Combining, the row of metric entries in (4) is
$$
  \frac{1}{r^2 H}\big(r^2\theta,\ r^2 U,\ P\big)
$$
up to a nonzero constant for each column, namely $-1$, $\lambda\sqrt{2((1+\nu)^2-\lambda^2)}/(1-\lambda+\nu)$ and $1/(\nu d^2(1-\lambda+\nu))$. This regular formula extends to $\theta=0$ by continuity.

The common scalar contributes only its cube to (4) since the other differentiated terms repeat a row. With $A_i=\theta U_i-\theta_i U$ for $i=x,y$ put
$$
 D=r\left(A_x P_y-A_y P_x+
                  P(\theta_xU_y-\theta_yU_x)\right)+2P(A_x+A_y).
$$
Expansion gives $\Delta=\mathrm{const}\,D/(r^3H^3)$, suppressing the homogeneous direction scaling. Thus (5) can only fail where $D,D_x,D_y$ have a common projective root in $z$. The degree list for $D$ is $(7,7,3,7,12)$ in the variable order above.

## 2. Finiteness of the exceptional base set

For two binary cubics $m,n$ with coefficient order $(1,z,z^2,z^3)$ in the affine chart, put $w_{ij}=m_i n_j-m_j n_i$. Form
$$
 \mathcal B(m,n)=
 \begin{pmatrix}
 w_{01}&w_{02}&w_{03}\\
 w_{02}&w_{03}+w_{12}&w_{13}\\
 w_{03}&w_{13}&w_{23}
 \end{pmatrix}.
$$
At a common projective root $[s:t]$ this matrix annihilates $(s^2,st,t^2)^t$, including the point at infinity. Test the polynomials
$$
 R_x=\det\mathcal B(D,D_x),\qquad R_y=\det\mathcal B(D,D_y).
$$
Their bidegrees are bounded by $(36,42)$ and $(42,36)$ since the top power $x^{13}$ in each minor for $D,D_x$ cancels, and similarly for $y$.

[The exact computation](rings.py) verifies the following polynomial statements by integer operations.

1. Both bounds are attained at $(\nu,\lambda)=(1/9,667/1000)$ and the gcd in $\mathbb Q[x,y]$ is a unit.
2. On substitution $\lambda=2a,\nu=a^2$, both determinants are divisible over $\mathbb Q(a)$ by $(1+ax)^2(1+ay)^2$. The script computes the constant and first coefficients at each edge, keeping $a$ and the other coordinate indeterminate. At $(\nu,\lambda)=(1/9,2/3)$ both bidegree bounds are attained and the gcd is $(x+3)^2(y+3)^2$ up to a constant.
3. At the first parameter pair $\mathcal B(D,D_x)$ is positive definite on the entire closed rectangle
$$
                  [-39/100,-29/100]\times[-231/100,-211/100].
$$
Indeed its 195 tensor Bernstein coefficient matrices at bidegree $(12,14)$ there have all leading principal minors positive, using common positive scaling. The Bernstein weights are nonnegative with sum one. This gives a convex combination of positive definite matrices on the rectangle of [the turning construction](../TurningPocket/Region.md).

For subextremal parameters the two univariate resultants of $R_x,R_y$, eliminating each base variable in turn at the stated degree bounds, are nonzero polynomials in the remaining variable for generic parameters. Indeed at the first specialization neither vanishes identically by coprimality and the full degrees. Thus they remain nonzero polynomials off a proper algebraic exceptional set. Common zeros have both coordinates in finite sets. On the extremal line do the same after removing the two fixed squared factors, using degree bounds reduced by two in both variables. The division is regular at $a=1/3$ by univariate division with $a$ inverted. This time the exceptional parameter set is finite. The removed factors never vanish in $\mathcal B_0$. Thus (5) holds off a finite base set, including for the two exact specializations. This argument does not require the two determinants to detect the same projective root.

On the particular rectangle in item 3, (5) holds everywhere. Thus any solution of the hypotheses of [Transport](Transport.md) on its interior with angular mean $G$ sufficiently close to $G_0$ in $C^2$ on the rectangle, and with angular independence somewhere on an open base set inside, has angular independence throughout its interior by the closure theorem. This does not require the fiber-fiber equations.

## 3. Continuation from a reference region without a size restriction

Take (1) with two angles, angle-independent determinant and the full vacuum equations. Suppose on an open base patch that
$$
             h=F^* h_0,\qquad \Lambda=G_0\circ F                  \tag{13}
$$
for a local diffeomorphism $F$ into $\mathcal B_0$, with parameters as in §2 where finiteness was proved. We show that (13) continues locally throughout the base.

On the region of angular independence $h$ and $\Lambda$ are real analytic in isothermal base coordinates. Write $h=e^{2u}((dx^1)^2+(dx^2)^2)$. The last equation of (2) has $R^\Lambda=0$ and gives the flat componentwise Laplacian of $\Lambda$ as an analytic expression in the blocks and their first derivatives. The base trace then gives the flat Laplacian of $u$ in the same form by substituting the Laplacian of $\Lambda$ into the determinant derivative. Here $\operatorname{Scal}(h)=-2e^{-2u}\Delta_{\rm flat}u$. Analytic elliptic regularity applies. Isothermal charts are analytically compatible, allowing either orientation, and geodesic coordinates and local isometries on this region are analytic by the geodesic equation.

Continue a germ (13) along any piecewise smooth finite-length path in $B$ starting at its point. At any prospective first stopping parameter the image on the already continued portion is confined to a compact subset of $\mathcal B_0$.

* The image has bounded length. Spatial infinity $(-1,-1)$ is at infinite base distance. Near it, $H$ is strictly positive, $G(x)$ and $-G(y)$ are bounded above, and $h_0$ dominates a positive multiple of $dr^2/r^2$.
* The determinant of the actual block on the path stays bounded away from zero. The formula in §1 therefore excludes all other boundary approaches, including the horizon, since $G(x)G(y)$ vanishes on those boundaries.

For centers $c$ on the path close to the proposed stop there is a common small radius of normal balls at $c$ and $F(c)$ by compactness on the two sides. Reduce it if needed so the balls stay in the bases. On this source ball define the smooth diffeomorphism onto the target ball
$$
         \widetilde F=\exp_{F(c)}^{h_0}\circ dF_c\circ(\exp_c^h)^{-1}.
$$
It agrees with the continued germ near $c$. Along a dense set of radial segments the corresponding target radial segment at positive radius avoids the finite exceptional set. In normal coordinates each exceptional point other than the center removes only one direction.

On any such segment suppose (13) with $\widetilde F$ first ceases to hold on neighborhoods. At the first limit point all jets still agree by smoothness. In particular (5) holds for the angular mean at that point by the target test and invariance under base coordinate changes. Thus [Transport](Transport.md) gives angular independence on a neighborhood of the limit point. The compact segment up to that point is now inside the analytic region. The exponential based at $c$ is analytic about the corresponding tangent vectors by analytic dependence along those geodesics, and its inverse is analytic there by the normal chart property. Hence $\widetilde F$ and both sides of (13) are analytic near that point. The identity theorem extends (13), contradicting the proposed failure. Continuity over the dense set of segments proves (13) on the whole normal ball, including the excluded rays.

Taking $c$ sufficiently close to the stopping parameter gives a continuation over it. The local isometry germ is fixed by its first jet, so continuation along the path is consistent on overlaps along the path. Connectedness now proves local equality everywhere, in particular global angular independence in (1). No hypothesis about completeness of $h$ is used.
