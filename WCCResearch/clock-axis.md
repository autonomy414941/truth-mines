# Uniqueness and index estimates for a ray attaining a terminal time gap

**Research argument for audit, 30 December 2026.** A positive time gap has a strong equality case in dimension four. For a minimal starting past, either the comparison by that gap is strict at every event or all contacts lie on a **single** timelike geodesic. Along it the electric tidal tensor has finite negative Sobolev norm in ordinary proper time. The proof combines the sharp small-set estimate in [clock slack](clock-slack.md) with the two timelike point comparisons. We also give a version for an arbitrary starting TIP, which will be used for limits of maximizing segments.

## 1. Contact points

Work in smooth globally hyperbolic four-dimensional vacuum with a marked spacelike Cauchy hypersurface $\Sigma$. Keep the compact initial shadow and finite height caps of [clock distance](clock-distance.md). Suppose $P$ is a TIP, $Q$ is any terminal region under the same caps, and
$$
              P\subset Q,\qquad L=D(P,Q)>0.
$$
Put $u=u_P$, $h=u_Q-L$, $w=h-u$ on $P^+=P\cap J^+(\Sigma)$. Then $w\ge0$. A contact is a point where $w=0$. A calibrated ray from $p$ is a future-inextendible unit timelike geodesic in $P$ with lifetime $\ell=u(p)$ and $u(\gamma(t))=\ell-t$. Write $\mathcal R(X)=\mathbf R(X,\dot\gamma)\dot\gamma$ in a parallel orthonormal frame, with the Jacobi equation $A''+\mathcal R A=0$.

**Theorem 1.**

1. All calibrated rays from contacts are portions of at most one geodesic. They agree wherever their remaining-time intervals overlap. If $P$ is minimal then **every** contact has such a ray. In that case the contact set is empty or a single future ray, including its first point in $P^+$ if there is one.
2. Along each such ray let $A(t)$ be the point matrix at its start, $A(0)=0,A'(0)=I$. Then $A$ has a finite invertible limit $A_*$ and
$$
 -\frac{3}{\ell+L-t}\ \le\
       \operatorname{tr} B(t)\ \le\frac3t,
 \qquad B=A'A^{-1},\qquad B\in L^2(t_0,\ell)
                                                    \tag{1}
$$
for every $0<t_0<\ell$. In particular $\mathcal R\in H^{-1}(t_0,\ell)$ in **proper time**. There is no weight by the distance to the end. The same holds from any later foot. All transverse Jacobi fields have finite limits and square integrable first derivatives on that tail.
3. Suppose $p$ is a contact with a calibrated ray and $S$ a smooth spacelike section through $p$ normal to its initial velocity. Use $S=\Sigma$ if $p\in\Sigma$. Let $F$ be any smooth upper support for $h|_S$ at $p$. For example when $H(Q)=H(P)+L$ one can take the constant $H(P)$ at a maximizer of $u|_\Sigma$. Define in the initial frame
$$
    B_\infty=\lim_{b\uparrow\ell}-A(b)^{-1}A_0(b),
 \qquad A_0(0)=I,\quad A_0'(0)=0
$$
where $A_0$ solves the same Jacobi equation. With $k(X,Y)=-\mathbf g(\nabla_X T,Y)$ for future unit normal $T$ to $S$,
$$
     G=D_S^2F-k-B_\infty>0,\qquad
     \det G\ \ge\
              \left(\frac{L}{\ell(\ell+L)}\right)^3.              \tag{2}
$$
In the height equality example with $P$ minimal, $u$ has a unique maximizing foot. The normal Jacobi matrix from $\Sigma$ along that maximizing ray has a nonsingular limit. Its determinant tends to at least $\det A_*\,(L/(\ell(\ell+L)))^3$.

The scalar estimate used in (2) is attained for ordinary timelike separated receivers in flat space. Neither that example nor the theorem implies existence of a positive terminal gap in the maximal vacuum development.

## 2. Two preliminary observations

For any TIP $P$, use a cofinal timelike sequence $x_i$ in $P$ in §4 of the distance argument. Since the chronological pasts increase to $P$, $u_Q(x_i)$ decreases to $D(P,Q)$. Choose $y_i\in Q$ with $d(x_i,y_i)\to L$. The same limiting clock construction and endpoint comparison apply. Uniform cofinality of **all** escaping sequences is unnecessary for these particular endpoints. Consequently (1), (2), (4) and (6) of [clock slack](clock-slack.md) hold here as well.

In particular, if $X$ in a spacelike cut has volume $v$ and $0<h\le R$ there, then, with $d_v=(3v/(4\pi))^{1/3}$,
$$
  \frac1v\int_X w
       \ \ge\ \frac{3 d_v^2}{5(1+\sqrt{1+(d_v/R)^2})}
                          \frac{L}{R(R+L)}.                         \tag{3}
$$
One may use a finite acausal union of small smooth spacelike patches strictly above $\Sigma$, or such a patch at a regular point of a later cut. Indeed the polar projection on the union is still one-to-one up to the same null exceptions by acausality, and the convergence of distances on the patches holds by the local cut argument in [finite shadows](finite-shadows.md). Alternatively one can include smaller closed patches in a smooth spacelike Cauchy surface by the compact spacelike extension theorem of Bernal and Sánchez. It is enough to use (3) directly on the patches. Their common acausality can be arranged about finitely many mutually causally unrelated points since the spacetime is causally simple, using smaller causally convex charts about the individual points.

Next take any calibrated ray from a contact. For $0<t<\ell$, concatenation for $u_Q$ gives
$$
       h(\gamma(t))\le h(p)-t=\ell-t=u(\gamma(t)).
$$
Thus the entire ray consists of contacts. A point strictly inside this ray has only one calibrated future by the usual corner improvement from an earlier point. If two such rays meet they therefore agree from there on, and by geodesic uniqueness agree on the overlapping interval when parametrized by $r=u$. The same argument excludes a split from an interior point.

## 3. Packing the contact balls

Suppose there are $N$ distinct rays, where $2\le N<\infty$. Fix a common remaining time $r>0$ smaller than all their starting lifetimes $\ell_i$. On ray $i$ take $q_i=\gamma_i(\ell_i-r)$ and $p_i=\gamma_i(0)$. The $q_i$ are distinct and acausal. A timelike relation would contradict equality of $u$. A nonzero null relation followed by a positive timelike prefix of the second ray gives the same contradiction by strict corner improvement. Take the small acausal union of patches normal to the velocities at those points.

Set $t_i=\ell_i-r$, fix $0<b<r$ and let $z_i$ be the point a proper time $b$ after $q_i$ on the ray. Near $q_i$,
$$
   0\le w(x)\le
         \ell_i-d(p_i,x)-d(x,z_i)-(r-b)=:W_i(x).                  \tag{4}
$$
All points considered lie in $P$. The bound follows by concatenation for the two remaining times. The two distances used here are smooth near $q_i$ by the absence of cut points on these proper prefixes, which maximize beyond the endpoints. Smooth local branches giving lower bounds for the distances would suffice. At $q_i$, $W_i$ vanishes and has zero gradient. Its spatial Hessian satisfies
$$
        0\le D^2 W_i,\qquad
        \operatorname{tr} D^2 W_i\le \frac{3}{t_i}+\frac3b .        \tag{5}
$$
For the second assertion use timelike point comparison in the two directions. The trace for $-d(p_i,\cdot)$ on the perpendicular space is at most $3/t_i$, and that for $-d(\cdot,z_i)$ is at most $3/b$. The second forms of the patch cancel since the two gradients in the sum are opposite. This is the only place the upper estimate on the trace enters the packing argument.

Use equal intrinsic balls of radius $\delta$ about the $q_i$ in their respective patches. For fixed $r,b$ and sufficiently small $\delta$ the union $X_\delta$ has volume $(4\pi/3)N\delta^3(1+o(1))$ and satisfies $h\le r+o(1)$, by the smooth upper supports $\ell_i-d(p_i,\cdot)$. The mean of $x_jx_k$ on each such ball, in normal coordinates, is $\delta^2\delta_{jk}/5+o(\delta^2)$. Thus (4) and (5) give the upper bound
$$
         \frac1{|X_\delta|}\int_{X_\delta}w
           \ \le\ \frac{3\delta^2}{10}
            \left(\max_i\frac{1}{t_i}+\frac1b\right)+o(\delta^2).
$$
Compare with (3) and send $\delta\downarrow0$ to get
$$
             N^{2/3}\frac{L}{r(r+L)}
                     \le\max_i\frac1{\ell_i-r}+\frac1b.             \tag{6}
$$
First send $b\uparrow r$, then multiply by $r$ and send $r\downarrow0$. This gives $N^{2/3}\le1$, a contradiction. The balls are sent to zero at each fixed collection of centers. No uniform injectivity radius toward the end is required.

For minimal $P$, [minimal limits, §4](minimal-limits.md) gives calibrated rays at every positive point. On $P^+$ the function $u$ is continuous and $u_Q$ is lower semicontinuous. Thus the set where $w=0$ is relatively closed. All its points lie on the one geodesic, and every such point brings the rest of the ray with it. There is no omitted past endpoint inside $P^+$. In fact following any one ray backwards in its maximal geodesic takes it through $\Sigma$ in finite parameter by the Cauchy property. That earlier portion stays in $P$ by the past property. Hence the set, if nonempty, starts at an actual first contact on or above $\Sigma$.

## 4. Extra proper time in the point comparison

Fix an interior foot $a=\gamma(t_a)$, $0<t_a<\ell$. Take $y_j\in Q$ with $d(a,y_j)\to \ell-t_a+L$. The initial velocities of **every** choice of maximizing unit segments from $a$ to these events tend to $\dot\gamma(t_a)$. For a short proof, let $p=\gamma(0)$ and take a subsequence. If the boosts diverge, normalize the initial vectors to unit temporal component at $a$ and advance a fixed small affine time inside a convex neighborhood. The resulting initial pieces converge to a nonzero null step from $a$ to $a'$, with proper length tending to zero. But $d(p,a')>t_a$ by the corner improvement. Thus concatenation using the rest of the segments gives $u_Q(p)> \ell+L$. This is impossible. With bounded boosts a converging subsequence gives a short timelike step. If its direction differs from $\dot\gamma(t_a)$ the strict improvement gives the same contradiction, now subtracting the positive proper length of that step. This proves the claim.

For a distance $v\in(0,\ell-t_a)$ let $B_a(v)$ denote the point Riccati matrix based at $a$. For large $j$ the corresponding point radii along the maximizing segments are positive and concave all the way up to their lengths $d(a,y_j)$, with positive meaning on the open interval. The logarithmic derivative of a positive concave function vanishing at zero lies between $-1/(d(a,y_j)-v)$ and $1/v$ at $v$. The matrices converge at each fixed $v$ by smooth dependence and absence of a conjugate point. This gives
$$
       -\frac3{\ell-t_a+L-v}\le\operatorname{tr}B_a(v)\le\frac3v .
$$
Fix $t=t_a+v$ and send $t_a\downarrow0$ to give (1) also for the original foot. This argument does not presume that any one of the maximizing segments from an interior foot follows the ray exactly.

By the Riccati equation and vacuum,
$$
     \int_{t_0}^{t}|B|^2\,dt
       =\operatorname{tr}B(t_0)-\operatorname{tr}B(t)
       \le 3/t_0+3/L .                                             \tag{7}
$$
The symmetric matrix norm is Hilbert-Schmidt. Thus $B$ is integrable in ordinary proper time and $A'=BA$ gives convergence of both $A$ and its inverse by Gronwall and the Cauchy criterion. The equation $\mathcal R=-B'-B^2$ represents the tide by the derivative of an $L^2$ matrix and an $L^1$ function. Both terms belong to $H^{-1}$, using zero-trace tests and the one-dimensional Sobolev bound for the second. For any transverse solution $Y$, $A^tY'-(A')^tY$ is constant, say $D$. Consequently $(A^{-1}Y)'=(A^t A)^{-1}D$ and $Y'=BY+A^{-t}D$, proving the claimed limits and $L^2$ regularity. This also gives the existence of $B_\infty$.

## 5. The determinant test

At the point of part 3 of the theorem use $z=\gamma(b)$, $0<b<\ell$. On $S$, $F-d(\cdot,z)-(\ell-b)$ is a smooth upper support for $w$, with value zero and vanishing spatial derivative. Its Hessian is
$$
             G_b=D^2_S F-k+A(b)^{-1}A_0(b)\ge0 .
$$
Indeed the transverse derivative of the future unit direction toward a fixed target is $-A(b)^{-1}A_0(b)$ by Jacobi variation, and it equals the Hessian of the distance on $S$ minus $k$ at its normal foot, with the sign convention above. For $\eta>0$ take the ellipsoid $x^t(G_b+\eta I)x<\delta^2$ in normal coordinates. At fixed $b,\eta$, for small $\delta$ we have $w\le x^t(G_b+\eta I)x/2$ throughout. Its mean is at most $3\delta^2/10+o(\delta^2)$. Meanwhile $d_v=\delta\det(G_b+\eta I)^{-1/6}(1+o(1))$ and $h\le\ell+o(1)$ there. Apply (3), divide by $3\delta^2/10$ and pass to the limit. This yields
$$
           \det(G_b+\eta I)^{1/3}\ge\frac{L}{\ell(\ell+L)} .
$$
Send $\eta\downarrow0$ and $b\uparrow\ell$ to prove (2). The same argument works for a second-order upper expansion in place of a smooth upper support.

For the height equality assertion, a maximizing foot exists when $P$ is minimal by the continuity and compactness in [terminal flux](terminal-flux.md). Every such foot is a contact since $h\le H(Q)-L=H(P)$ on the initial slice. The calibrated rays are normal there by the first variation against short lower supports. Part 1 and acausality prove uniqueness. For the constant $F$, the Jacobi matrix of the normal flow is $J=A_0-Ak$ and
$$
                        J(\ell-)=A_*\,G .
$$
This proves the determinant assertion. $\square$

For regular timelike receivers in Minkowski space separated by proper time $L$, on the initial plane the two distance functions give $G=(1/\ell-1/(\ell+L))I$ at the central contact. This explains the powers in (2). Terminal equality in the actual marked problem would give an incomplete geodesic with a nonsingular transverse comparison. Even (7) need not bound absolute curvature, and this argument gives no uniform estimate on a tube about the geodesic.

## 6. The matrix estimate is weaker than absolute control

Here is a Jacobi equation check on (1). On $0<t<1$ put
$$
 \begin{split}
 z&=t(1-\sqrt{1-t^2}),\qquad \theta=3/t-z,\\
 b^2&=\tfrac12(z'+2z/t-z^2/3),\qquad
 B=(\theta/3)I+\operatorname{diag}(b,-b,0),\qquad
 \mathcal R=-B'-B^2 ,
 \end{split}
$$
using the positive square root for $b$. Since $0<z<t$ and $z'>0$ this is well defined. We have $\operatorname{tr}\mathcal R=0$ and $2<\theta<3/t$, so (1) holds with any positive $L$. Near zero $z=t^3/2+O(t^5)$ and $b=t(\sqrt5/2+O(t^2))$ with analytic remainders. The diagonal point solution of $A'=BA$ normalized by $A/t\to I$ is regular at zero and has no conjugate point. Near one, $b$ is comparable to $(1-t)^{-1/4}$. Hence $B$ has the asserted terminal $L^2$ control but is unbounded. An integrable $\mathcal R$ in absolute value, or just a bounded primitive there, would contradict the integrated Riccati equation. This example tests only the trace-free ordinary differential equations. It is not asserted to realize a vacuum terminal contact. The [checks](check_normal_selection.py) include rational samples of this example.
