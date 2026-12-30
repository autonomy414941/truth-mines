# An escaping clock forces point-cone collapse in three directions

**Research proof for audit, 30 December 2026.** Use the family of [escaping clocks](escaping-clocks.md) and its notation. We prove a more rigid timelike conclusion than the nonvanishing of a point determinant. The initial derivative of the velocity field is determined exactly by the limiting index form. In particular, quotient examples with one or two collapsing directions in [calibrated collapse](calibrated-collapse.md) cannot describe these rays on a set of positive product measure.

## 1. Exact index equality

Fix a cut $Y=\Sigma$ or a later smooth spacelike Cauchy slice. At almost every $(s,x)$ with $0<s<L$, $x\in P_s\cap Y$ take the calibrated timelike ray, $\ell=u_s(x)$, $U=\nu T_Y+D^Y u_s$ and point matrix $A$ from [escaping clocks, §2](escaping-clocks.md). Then $\alpha=\lim_{t\uparrow\ell}\det A(t)>0$. Use parallel orthonormal frames in $U^\perp$ and write $\Pi X=X+\mathbf g(X,U)U$. With the sign $k(X,Y)=-\mathbf g(\nabla_X T,Y)$ define
$$
        \langle B_0\Pi X,\Pi Z\rangle
                    =D_Y^2 u_s(X,Z)-\nu k(X,Z) .
$$
Here the Hessian is an approximate second derivative, specified below. Write $J$ for the Jacobi tensor with $J(0)=I$, $J'(0)=B_0$. If $L_0$ denotes the Jacobi tensor with data $(I,0)$, the conclusions are
$$
 \boxed{\displaystyle B_0=\lim_{b\uparrow\ell} -A(b)^{-1}L_0(b),\qquad
           J(t)=A(t)\int_t^\ell (A^tA)^{-1}(w)\,dw.}               \tag{1}
$$
Here $t$ as a superscript denotes transpose. Equivalently the nonnegative gap $C$ of [calibrated collapse, (2)](calibrated-collapse.md) is identically zero at almost every one of these pairs. Moreover
$$
           \frac{\det J(t)}{(\ell-t)^3}\ \uparrow\ \frac1{\alpha},
       \qquad   \frac{J(t)A(t)^t}{\ell-t}\longrightarrow I.         \tag{2}
$$
Each singular value of $J(t)$ has logarithm $-z+o(\sqrt z)$ for $z=\log(\ell/(\ell-t))$. These conclusions apply to almost every receiver parameter, with the exceptional parameters allowed to depend on the cut.

## 2. A weight transported along each individual maximizer

For a spacetime point $q$ write $a_s(q)=\partial_s u_s(q)$ when defined. Use $a_s^{-p}=0$ off the positive set or on the exceptional set of failed differentiation. Fix $p>2$. The following bound holds for almost every $s$ and all $\epsilon>0$:
$$
     \int_{\{q\in P_s^+:\ 0<u_s(q)<\epsilon\}}
                         a_s(q)^{-p}\,d\operatorname{vol}(q)
                            \ \le\ C_p\,\epsilon^4/4 .              \tag{3}
$$
Indeed for the finite receiver $y_i(s)$ use past timelike polar coordinates at radii between zero and $\epsilon$. The point volume factor is at most the cube of the radius by timelike convergence. First variation identifies $a_{i,s}$ with the hyperbolic angle cosine against $\dot y_i(s)$ as in [escaping clocks, §2](escaping-clocks.md). The integral on the unit hyperboloid is $C_p$. Integrate over an arbitrary open parameter interval. Apply the lower semicontinuity (6) there with coefficients the indicator of $0<u_{i,s}<\epsilon$ times the spacetime volume conversion on compact comparison boxes. The indicator has liminf at least the corresponding strict indicator after almost everywhere subselection by finite-shadow convergence. One can apply the same argument on precompact open portions of spacetime by a fixed smooth reference density. Exhaust, differentiate in $s$ and use rational $\epsilon$ and monotonicity. This proves (3).

The exponent four in (3) is important. For instance the unweighted volume of the full small-distance layer of a flat cone above a fixed initial slice has order $\epsilon^2$. The weight retains its strength along a fixed calibrated ray. Indeed, where the derivatives exist at $x$ and at $q=\gamma_{s,x}(t)$, we have
$$
                              a_s(q)=a_s(x).                        \tag{4}
$$
As long as $q\in P_b$, $u_b(x)\ge t+u_b(q)$, with equality at $b=s$. This membership holds on both sides of $s$ close to it at a differentiability point with $u_s(q)>0$, by continuity in the parameter there. Differentiate at the minimum of the difference. This needs no regularity of the acceleration of the approximating receivers.

## 3. Approximate shape and spacetime volume

Fix $s$ in the full-measure set for (3), for almost everywhere differentiation in the parameter on $Y$ and in spacetime, and for the conclusions of finite shadows and escaping clocks on $Y$. Work on a compact patch. We justify the use of the Hessian even though $u_s$ need not be locally Lipschitz on all of $P_s$.

At almost every positive foot $x$ the weak differential is the approximate differential, and a calibrated ray gives smooth lower supports by time separation to each proper prefix plus the remaining time there. For a given $b\in(0,\ell)$ the segment to $\gamma(b)$ has no conjugate point or competitor, by maximality beyond it. The local branch of the geodesic length to this fixed point suffices for the lower support. Approximate differentiability implies equality of first derivatives. The corresponding shape is $B_b=-A(b)^{-1}L_0(b)$ by Jacobi variation at a fixed target.

For details of the second derivatives, split the positive feet under consideration into countably many measurable pieces in convex coordinate patches on each of which they admit common quadratic supports
$$
           f(z)\ge f(x)+Df(x)(z-x)-C|z-x|^2,\qquad f=u_s|_Y,         \tag{5}
$$
for all $z$ in the patch and with $|Df(x)|$ bounded. This follows by bounding the initial velocity, bounding $\ell$ below, and using a uniform short timelike prefix in a regular chart. The conditions on the velocity and lifetime are measurable. Alternatively impose the support using the smooth local flow on compact families of initial conditions. On each piece take the supremum of the right sides in (5) over its feet. The resulting finite semiconvex function lies below $f$ and agrees with it on the piece. At density points where this envelope has an Alexandrov derivative of order two, its Taylor polynomial is an approximate Taylor polynomial for $f$. Its first derivative agrees with the given one on the differentiability set of the piece. The first derivatives restricted to the piece have this second derivative as approximate derivative by the local convex difference-quotient argument in [calibrated collapse, §2](calibrated-collapse.md). Null exceptions can be discarded on each of the countably many pieces. Approximate polynomials are unique by density, and the covariant Hessian uses the ordinary smooth connection correction.

Compare the values on the piece with the smooth lower support from **any** $b$. Testing all cones of positive opening at a density point implies $B_0\ge B_b$. The Wronskian identity for the two Jacobi tensors gives
$$
              A^{-1}J=B_0-B_t=C+\int_t^\ell(A^tA)^{-1}(w)\,dw,
                        \qquad C=C^t\ge0.                          \tag{6}
$$
In fact the derivative of $A^{-1}J$ is $-(A^tA)^{-1}$. Monotonicity and nonnegativity give the finite limit and strict positivity on every proper prefix. In particular $j(t)=\det J(t)>0$.

The map $(x,t)\mapsto\gamma_{s,x}(t)$, $0<t<\ell(x)$, is injective on the selected feet. Indeed (2) of finite shadows rules out a corner by exchanging the future segments at an intersection. Uniqueness of the geodesic and acausality of the cut finish the argument. The volume Jacobian is $\nu(x)j(t)$, since the transverse differential is $J(t)\Pi$, the proper-time column is $U$, and $\Pi$ has volume factor $\nu$. This area formula follows by the countable Lipschitz decomposition of the approximately differentiable initial velocity and smooth flow on its open domain, as in [calibrated collapse, §3](calibrated-collapse.md). In particular a spacetime null set pulls back to a null set of pairs on the selected feet by strict positivity of the volume Jacobian. Thus (4) holds for almost every pair $(x,t)$ on these rays.

Apply (3) to the last part of this congruence. For any compact patch $D$ in the cut this gives
$$
   \int_{D\cap P_s} a_s(x)^{-p}\nu(x)
       \int_0^{\min(\epsilon,\ell(x))} j(\ell(x)-r)\,dr\,d\mu_Y(x)
                          \ \le\ C_p\epsilon^4/4.                   \tag{7}
$$
There is no need to parametrize every event in the layer this way. Raychaudhuri makes $j^{1/3}$ positive concave. It has a finite nonnegative limit at $\ell$, and $j(\ell-r)/r^3$ is nonincreasing as $r$ increases by the chord inequality from that end. The last integral for $\epsilon<\ell(x)$ is at least $\epsilon\,j(\ell-\epsilon)/4$. Fatou in (7) gives
$$
         \int_{D\cap P_s} a_s^{-p}\nu\lim_{r\downarrow0}
                       j(\ell-r)/r^3\,d\mu_Y \ \le\ C_p.            \tag{8}
$$
The limiting ratio is therefore finite at almost every foot.

## 4. Resolving the matrix limit

Fix such a foot with $\alpha>0$. Write $r=\ell-t$. The point volume identity gives
$$
                D(z)=r A'A^{-1}\in L^2(1,\infty;dz)
$$
by [escaping clocks, (13)](escaping-clocks.md), since $r/t$ is square integrable there. In log time write $A_z=A(t(z))$, so that $dA_z/dz=D(z)A_z$. Both $\|A_z\|$ and $\|A_z^{-1}\|$ are bounded by $\exp(o(\sqrt z))$, by Cauchy–Schwarz on arbitrarily small $L^2$ tails. In particular the integral $I_t$ in (6) has smallest eigenvalue at least $r\exp(-o(\sqrt z))$, just by integrating over $[z,z+1]$. If $C$ has positive rank $k$, the determinant of $C+I_t$ is bounded below by a fixed positive constant times $r^{3-k}\exp(-o(\sqrt z))$ by eigenvalue monotonicity. Since $\det A\to\alpha>0$, this contradicts the finite ratio in (8). Thus $C=0$, proving (1).

Finally,
$$
    \frac{J(t)A(t)^t}{r}=\frac{A(t)I_t A(t)^t}{r}
      =\int_0^\infty e^{-v}(A_z A_{z+v}^{-1})
                              (A_z A_{z+v}^{-1})^t\,dv .
$$
For each fixed $v$ the transition tends to $I$ since $\int_z^{z+v}|D|\to0$. Its norm is at most $\exp(\sqrt v\,\|D\|_{L^2(z,\infty)})$, giving an integrable majorant after the exponential weight, uniformly for late $z$. Dominated convergence proves (2) and the singular value assertion. The bound (8) now also yields exactly the angular estimate (4) of escaping clocks. $\square$

The proof rules out any strictly positive terminal index gap in even one direction on a set of positive product measure. The example of an ordinary moving timelike receiver in flat space realizes the full point-cone formula at a regular event. The argument does not prove that a family with this index equality has regular endpoints, or that the observer paths in the maximal development cannot escape. A continuation argument would still have to control the vacuum evolution near such a family.
