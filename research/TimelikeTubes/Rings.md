# Focusing on the full balanced doubly spinning black ring family

**Theorem.** In the exterior of every balanced Pomeransky–Sen'kov black ring with $0<\nu<1$ and $2\sqrt\nu\le\lambda<1+\nu$, every two-sided spatially trapped null geodesic of zero stationary energy has a pair of conjugate points. This includes the extremal parameter line, the axes, and the ergosurface merger. The assertion concerns the open exterior, with trapping in a compact set modulo stationary translations. It does not assert absence of trapping.

In particular the no-conjugate-pair obstruction of [Focusing](Focusing.md) is absent even on any fixed compact spatial region of a sufficiently small stationary $C^2$ perturbation, by [Index §3](Index.md#3-openness-on-a-fixed-spatial-compact-set). The distinct local continuation hypothesis (L) has not been established in general for such perturbations.

## 1. Coordinates and conserved fields

Use the notation of [Durkee, equations (1)–(4)](https://arxiv.org/abs/0812.0235) for the [Pomeransky–Sen'kov solution](https://arxiv.org/abs/hep-th/0612005). Set
$$
 \lambda=a+b,\quad \nu=ab,\quad 0<b\le a<1,\qquad
 d=1-\nu,\quad D(z)=(1+az)(1+bz),\quad G(z)=(1-z^2)D(z).
$$
The coordinates on the orbit space are $-1\le x\le1$, $-1/a<y\le -1$, omitting spatial infinity $(-1,-1)$. On the principal orbits write $\Lambda$ for the metric on $T=\partial_t$, $\partial_\phi$, $\partial_\psi$. The metric is block diagonal with the other block
$$
 \frac{R^2 H(x,y)}{(x-y)^2 d^2}\left(\frac{dx^2}{G(x)}-\frac{dy^2}{G(y)}\right),\qquad
 H(x,y)=1+\lambda^2-\nu^2+2\lambda\nu(1-x^2)y
 +2\lambda x(1-\nu^2 y^2)+x^2y^2\nu(1-\lambda^2-\nu^2).
$$
It is smooth with $H(x,y)>0$ and a positive base block, and the angle collapses are those of $\partial_\phi$ at $x=\pm1$ and $\partial_\psi$ at $y=-1$. We use the exterior regularity and axis descriptions in [Chruściel–Cortier–García-Parrado, §§3 and 5.2](https://arxiv.org/abs/0911.0802) and temporality of $t$ in [Chruściel–Szybka §2](https://arxiv.org/abs/1010.0213). In particular nonvanishing angular combinations are spacelike. The span of the Killing fields is timelike, also on the axes. Indeed off the axes this follows from the block form, and at an axis the normal rotation plane is positive definite, the remaining base direction is spacelike and the surviving orbit block is Lorentzian. The fixed sets of rotations are totally geodesic.

Suppose a trapped geodesic as in the theorem has no conjugate pair. By [Index §§1–2](Index.md), in affine parameter the screen tidal tensor is zero and the Gram matrix on the kernel of the three conserved momenta is constant. Write the momenta as
$$
 p=(0,u,v/\sqrt\nu).
$$
The angular pair is not zero. Write $k$ for the affine velocity. In particular
$$
 X=g(T,T)=-H(y,x)/H(x,y)
$$
is constant along the curve. If it meets a rotation axis, the collapsing field belongs to the momentum kernel and has constant norm squared zero. Since it is spacelike wherever nonzero, the entire curve lies in its fixed set. This argument also excludes accumulation on an axis from the principal region. Indeed on approaching an axis the collapsing momentum tends to zero by the affine velocity bound proved in Index, so the same reasoning applies. The corner $(1,-1)$ has $X<0$ and cannot be reached.

## 2. Both ring coordinates must be constant

On an axis $X$ is nonconstant as a rational function of the remaining coordinate. At $x=\pm1$, $H(x,y)$ is even in $y$ whereas $H(y,x)$ has linear coefficient $2\lambda(1-\nu^2)$. At $y=-1$ the roles of even and non-even reverse, with $H(-1,x)$ not identically zero since $H(-1,-1)>0$. Hence a constant level forces a fixed orbit on the axis.

In the principal region take a nonzero angular combination $Z$ with $p(Z)=0$. The momentum kernel is spanned by $T,Z$. If the base velocity is nonzero anywhere, the orbit part of $k$ is timelike there, so the Gram matrix on this kernel is positive definite. Being constant, it stays positive definite on the compact closure. At any point with zero base velocity the kernel would contain the null orbit velocity, which is impossible. In particular the base speed is uniformly bounded below on the orbit closure. This conclusion uses compactness of normalized positions and affine velocities, and the fixed nonzero momentum to exclude zero velocity. All limit trajectories of translated initial data are in the same compact base region and obey these bounds.

The two constants $X$ and $g(T,Z)$ give two polynomials vanishing on the projected curve and its closure,
$$
 F=H(y,x)+X H(x,y),\qquad
 J=c_1 P+c_2 B-c_3 H(x,y),
$$
where
$$
 P=(1-x^2)y,\qquad
 B=(1+y)\left[1+\lambda-\nu+x^2 y\nu(1-\lambda-\nu)+2\nu x(1-y)\right].
$$
Here $(c_1,c_2)\ne(0,0)$ since the metric components $g(T,\partial_\phi)$ and $g(T,\partial_\psi)$ have numerators proportional to $P$ and $B$ with nonzero constant factors and the same denominator $H(x,y)$. Both polynomials have degree at most two in each variable.

Take a point of the compact orbit closure maximizing $x$, and follow a limit trajectory through it. Its $y$ derivative is nonzero. Its $x$ coordinate cannot be locally constant, since by analyticity of the geodesic equation in the principal chart it would then be constant throughout the trajectory and $y$ would have speed bounded below with fixed sign in a compact interval. Consequently for a whole interval of $x$ values just below the maximum there are two distinct $y$ values on this trajectory, by the two sides of the local analytic maximum. At each such $x$, the two polynomials as polynomials in $y$ are proportional, allowing zero polynomials. Thus all two-row coefficient minors vanish identically and $J/F\in\mathbb R(x)$. Similarly, at a maximum of $y$ the argument gives $J/F\in\mathbb R(y)$. This forces a constant ratio. The denominator polynomial is nonzero, for example at $(-1,-1)$ since $X\ge0$.

But $H(x,y),H(y,x),P,B$ are linearly independent. At $(-1,-1)$ the first two values are both $d(1+\nu-\lambda)^2$, and at $(1,-1)$ they are $d(1+\nu+\lambda)^2$ and $d(1+\nu-\lambda)^2$. The other two polynomials vanish at both points. Then evaluate at $(1,0)$ and $(0,-1)$ to separate $P,B$. Polynomial evaluations here do not require physical coordinates at infinity. This contradiction proves that the geodesic is on a fixed orbit.

## 3. A fixed orbit forces third-order vanishing of a null potential

On a fixed principal orbit $k$ equals a constant Killing combination $K$ with coefficients $w=\Lambda^{-1}p$, since all momenta are constant. The orbit curves commute. For each constant orbit field $Z$ with $p(Z)=0$, parallelism in the screen gives $\nabla_k Z\in\mathbb R k$. At an orbit point let $V$ be a base coordinate vector. By block form $\nabla_V K$ is an orbit vector, and
$$
 g(\nabla_V K,Z)=-g(V,\nabla_Z K)=-g(V,\nabla_k Z)=0.
$$
It follows that $\nabla_V K$ is proportional to $k$. The squared norm $g(K,K)$ vanishes and has zero gradient there by $\nabla_k K=0$. Its Hessian along $V$ is zero as well. In fact half this Hessian equals $g(\nabla_V K,\nabla_V K)-g(R(V,K)K,V)$ by the Jacobi equation for a Killing field along a base geodesic, and both terms vanish.

Therefore
$$
 \mathcal W(x,y)=p^t\Lambda^{-1}p
$$
vanishes with its first and second coordinate derivatives in either base direction at this point, with $p$ held fixed. For instance
$$
 \partial_x\mathcal W=-w^t\Lambda_x w,\qquad
 \partial_x^2\mathcal W=2w^t\Lambda_x\Lambda^{-1}\Lambda_x w-w^t\Lambda_{xx} w .
$$
The first term in the second derivative vanishes because $\Lambda^{-1}\Lambda_x w=2\nabla_{\partial_x}K$ in orbit components. The remaining terms use the norm and its derivatives with the Killing coefficients $w$ **fixed at the orbit**.

On an axis the surviving orbit block is Lorentzian of dimension two. A null orbit velocity orthogonal to $T$ must be proportional to $T$. On that totally geodesic axis the same argument for the norm of $K$, now a nonzero constant multiple of $T$, shows that $X$ and its first and second derivatives along the remaining base coordinate must vanish. This is impossible since its numerator is a nonzero polynomial of degree at most two there. This includes the possible double zero on the merger axis.

## 4. The strict sign in the remaining case

It remains to exclude a principal orbit. The zero-energy inverse metric in [Durkee, §3.2](https://arxiv.org/abs/0812.0235) gives
$$
 \mathcal W=\frac{(x-y)^2}{R^2 H(x,y)}(\mathcal X(x)+\mathcal Y(y)),
$$
where, with $z$ a univariate argument,
$$
 \begin{aligned}
 A(z)&=(1-z^2)\left[(d^2-\lambda^2)(1+\nu)+z\lambda(1+2\nu-3\nu^2-\lambda^2)\right],\\
 B_0(z)&=2\lambda^2+z\lambda(d^2+\lambda^2)+z^2(d^2-\lambda^2)(1+\nu)\\
 &\quad+z^3\lambda(1-3\nu^2+2\nu^3-\lambda^2)-z^4d\nu(\lambda^2+\nu^2-1),\\
 C(z)&=\lambda\left[(\lambda^2+\nu^2-1)z+2\lambda\right],\\
 \mathcal X&=\frac{B_0}G u^2+2\frac CD uv-\frac{A}{\nu G}v^2,\qquad
 \mathcal Y=\frac AG u^2-2\frac CD uv-\frac{B_0}{\nu G}v^2.
 \end{aligned}
$$
The decomposition follows by using $G(x)A(y)+G(y)B_0(x)$ for the angular polynomial in Durkee's equation (1), and $C(y)/D(y)-C(x)/D(x)$ for the off-diagonal polynomial divided by $\sqrt\nu G(x)G(y)$. It is regular on the principal ergosurface. Section 3 requires $\mathcal X'(x)=\mathcal X''(x)=0$.

Here is a short proof excluding the double derivative condition. Put
$$
 P_c(z)=\nu B_0(z)u^2+2\nu C(z)(1-z^2)uv-A(z)v^2-\nu c G(z)
        =\nu G(z)(\mathcal X(z)-c).
$$
This is a polynomial of degree at most four. For $c=\mathcal X(x)$ it would vanish through order two at $x$. Its values at the following three ordered points are
$$
 \begin{aligned}
 P_c(-1/a)&=-\frac{b(1-a^2)(1-b^2)}{a^3}
       \left[a(a+b)u+(1+a^2)v\right]^2,\\
 P_c(-1)&=ab(1-a)^2(1-b)^2(1-ab)^2 u^2,\\
 P_c(1)&=ab(1+a)^2(1+b)^2(1-ab)^2 u^2 .
 \end{aligned}
$$
Dividing by $(z-x)^3$ gives a linear or constant polynomial with signs respectively nonnegative, nonpositive, nonnegative at $-1/a<-1<1$. The middle point is a strict convex combination of the outer ones, so all three values vanish. This forces $u=v=0$, a contradiction. [RingFocusing.lean](RingFocusing.lean) proves the triple-zero exclusion for this polynomial by actual first and second derivatives and homogeneous evaluations. Its theorem RingFocusing.angular_nondegenerate also proves the nonvanishing of the second derivative at every critical point of the angular rational function (expanded numerator and divisor). It uses $0<a,b<1$ and allows $a=b$. The identification with the separated metric potential is by the displayed algebra and is independently checked in the symbolic tests.

For an independent check one can prove a stronger strict sign. For $b<a$ the four residues of $\mathcal X$ at the simple poles $-1,1,-1/a,-1/b$ are respectively
$$
 A_-=\tfrac12 d^2(1-a)(1-b)u^2,\quad
 -A_+=-\tfrac12 d^2(1+a)(1+b)u^2,\quad
 C_a=\frac{(1-b^2)[a(a+b)u+(1+a^2)v]^2}{a^2(a-b)},\quad
 -C_b=-\frac{(1-a^2)[b(a+b)u+(1+b^2)v]^2}{b^2(a-b)} .
$$
These follow by multiplying the displayed expression by each pole factor and evaluating. The remaining polynomial is constant. Differentiate the partial fractions and put $r=x+1/b$. Then
$$
 \begin{aligned}
 \frac12\mathcal X''+\frac{\mathcal X'}{r}
 &=
 \frac{A_-}{(1+x)^3}\frac{1/b-1}{r}
 +\frac{A_+}{(1-x)^3}\frac{1/b+1}{r}\\
 &\quad+\frac{(1-b^2)[a(a+b)u+(1+a^2)v]^2}{a^3 b(x+1/a)^3 r}>0 .
 \end{aligned} \tag{1}
$$
The term from the farthest negative pole cancels exactly. If $u\ne0$ the first two terms are positive, and otherwise the last is positive. Formula (1) extends with the same strict sign to $b=a$ by continuity, since its right hand side no longer has the difference $a-b$ in the denominator. This contradicts the two required derivative equalities and proves the theorem.

For comparison the singly spinning limit $\nu=0$, $0<\lambda<1$, can be treated directly in Durkee's coordinates (his §2.5). The constant $X$ gives a straight line $1+\lambda^2+2\lambda y+X(1+\lambda^2+2\lambda x)=0$ in place of the two polynomials. An orbit of uniformly positive base speed cannot stay on a compact subset of a straight line. The axis cases use the same argument, with $X<0$ at $y=-1$. For a principal fixed orbit put $H(z)=1+\lambda^2+2\lambda z$ and use the unscaled momenta $u,\Psi$. The separated potential is $u^2 H(x)/G(x)-\Psi^2 H(y)/G(y)$. The identity
$$
 H(z)/G(z)=\frac{\lambda^2}{1+\lambda z}+
 \frac{1-\lambda}{2(1+z)}+\frac{1+\lambda}{2(1-z)}
$$
gives a strictly positive second derivative in $x$ if $u\ne0$. If $u=0$, a zero of the potential instead has nonzero $y$ derivative. The exterior block and axis properties used here also follow directly from the singly spinning metric.

## 5. A check where trapping actually occurs

Take the previously identified trapping example
$$
 \nu=1/16,\quad \lambda=10001/20000,\qquad
 (p_\phi,p_\psi)=(-81,170).
$$
Use the rectangle $x\in[-3/4,1/2]$, $y\in[-19/5,-2]$. It lies strictly inside the principal chart. In particular $D(-19/5),D'(-19/5)>0$, so its lower edge is exterior to the outer horizon. For $u=-81,v=170/4$ one has
$$
 \mathcal X>-20000,\qquad \mathcal Y>19000
$$
on the respective intervals. On the two $x$ endpoints $\mathcal X>-19000$ and on the two $y$ endpoints $\mathcal Y>20000$. But $\mathcal X(-1/4)+\mathcal Y(-3)<-500$. For reproducible exact arithmetic see [check.py](check.py). The two interval inequalities are quartic positivity tests after clearing denominators of constant sign. Subdivide the $x$ interval in four equal pieces and keep one $y$ interval. Map each to $[0,1]$. For coefficients $c_i$ in the power basis all five coefficients $\sum_{i\le j}c_i\binom ji/\binom4i$ are strictly positive in the Bernstein basis, proving the bounds.

At the negative interior point choose a base velocity of squared length $-\mathcal W$ and use orbit velocity $\Lambda^{-1}p$. This is a nonzero null velocity of zero stationary energy, with either overall sign available by reversing the momenta. No null trajectory of these momenta can meet the boundary, because the orbit norm squared there is positive and the base metric is positive. The trajectory is spatially trapped and complete by the velocity bound of Index. It therefore has a conjugate pair by the theorem. Near-extreme trapping on this example obstructs a strictly pseudoconvex sweep across the whole trapping set. It cannot give the index obstruction arising from timelike deformations.
