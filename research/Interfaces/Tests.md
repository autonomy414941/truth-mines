# Tests on vacuum metrics and interface geometry

[The exact checks](check.py) verify algebraic parts of these examples, the boost-coordinate change, the two null corner signs, and the coefficients in the curvature estimates. They are not a verification of the continuation theorems.

## 1. A timelike span which degenerates

On five-dimensional space with coordinates $(u,v,x,y,z)$ let
$$
 g=2du\,dv+dx^2+dy^2+dz^2-2a x\,du\,dy+\tfrac12 a^2 x^2\,du^2,\qquad a\ne0.
$$
This Ricci-flat example was also used in [Screen](../StationaryLimit/Screen.md). The two commuting Killing fields $\partial_u,\partial_y$ have Gram determinant $-a^2x^2/2$. Their span is timelike on both sides of the timelike interface $x=0$ and degenerates there. For projection of $\partial_v$ onto that span the coefficients are
$$
 G^{-1}(1,0)^{\mathsf t}=(-2/(a^2x^2),-2/(ax))^{\mathsf t}.
$$
The orthogonal complement is not integrable, by bracketing the orthogonal projection of $\partial_v$ to it with $\partial_x$. Thus a timelike span in an open half box alone does not justify constancy of the projection coefficients in [Realization §4](Realization.md). The example has extra symmetries, so it does not assert a defect in its full Killing algebra.

## 2. A characteristic jump and a failed derivative bound

Consider the plane waves
$$
 g=2du\,dv+dx^2+dy^2+dz^2+f(u)(x^2-y^2)\,du^2 .
$$
They are Ricci-flat for arbitrary smooth $f$. With a consistent curvature sign,
$$
 R=f(u)\mathcal B,\qquad
 \mathcal B=\pm\big((du\wedge dx)^{\otimes 2}-(du\wedge dy)^{\otimes 2}\big),
 \qquad
 \nabla^j R=f^{(j)}(u)\,du^{\otimes j}\otimes\mathcal B .
$$
Indeed $du$ and both displayed two-forms are parallel. The curvature sign has no effect on the following tests.

Take first $f=0$ for $u\le0$, $f=\exp(-1/u^2)$ for $u>0$. There is a genuine loss of symmetries from the flat side across the null hypersurface $u=0$. The full flat algebra cannot persist where curvature is nonzero, since the full infinitesimal Lorentz isotropy would force the curvature to be of constant sectional curvature type, zero in vacuum. More explicitly, on $u>0$ the nullity of curvature is spanned by $\partial_v,\partial_z$, with unique null line $\mathbb R\partial_v$. A local isometry rescales the parallel null field by a constant. Hence $u$ transforms as $u\mapsto A u+B$. The Euclidean screen of $\partial_v$ carries the curvature form $R(N,\cdot,N,\cdot)$ with $du(N)=1$, independent of the choice of $N$ in this example. Its squared norm is $2f^2$. Thus locally $|f(u)|=A^2|f(Au+B)|$. Infinitesimally this requires $(a u+b) f'+2a f=0$. For this $f$ it forces $a=b=0$, so every local Killing field there is tangent to $u=\mathrm{const}$. There is no timelike Killing value there. A one-sided Killing generator $\partial_v$ normal to $u=0$ is present with **zero** surface gravity. Arbitrary formal Killing fields from the flat side cannot be realized on the wave side.

For the second test choose
$$
 f(u)=\sum_{m=1}^{\infty}e^{-m}\cos(m^2 u).
$$
The series and all its termwise derivatives converge uniformly. At $u=0$ the odd derivatives vanish and for even $k$, $f^{(k)}(0)=(-1)^{k/2}M_k$ with
$$
 M_k=\sum_{m\ge1} e^{-m}m^{2k},\qquad e^{-1}(2k)!\le M_k\le e(2k)! .
$$
Compare with the Gamma integral on intervals $[m-1,m]$ for the lower bound and $[m,m+1]$ for the upper bound. This metric cannot be analytic in any coordinates at the origin by these covariant derivatives. At the origin use the coordinate Euclidean background. A unit timelike vector bounded in this background has $|du(Y)|$ bounded below, since $2Y^uY^v+(Y^x)^2+(Y^y)^2+(Y^z)^2=-1$. In [the derivative test](Derivatives.md), for even $k$ the leading contraction divided by $u_k^2$ equals
$$
 -|du(Y)|^2 M_{k+2}/M_k .
$$
Its magnitude is at least a positive constant times $(k+1)^4$, uniformly over bounded choices of $Y$. The normalized error from $u_{k+1}$ is zero and the normalized factorial error tends to zero. Thus (1) fails even with choices varying in $k$.

Neither plane wave is a counterexample to black-hole rigidity. The common Killing field $\partial_z$ is spacelike, and the stationary asymptotically flat black-hole assumptions are absent.

## 3. Why the corner analysis matters

In Minkowski space the union of the two null half planes $x=|t|$ (other coordinates unrestricted) is closed. Each point away from the edge lies in an entire null sheet. A timelike path $t\mapsto(t,x_0,0,\ldots,0)$ through the edge at $x_0=0$ can be moved arbitrarily little to one which misses both faces by taking $x_0<0$. The exceptional edge has spacetime codimension two. Thus one cannot simply apply the causal-path argument with every edge ignored. The [corner proof](Corners.md) uses the field equations and density of timelike Killing values to exclude precisely this kind of termination.
