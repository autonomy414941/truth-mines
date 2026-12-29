# A scale-invariant bound for proper-time excess from the initial expansion

**Paper proof for audit, 29 December 2026.** This is an estimate for arbitrary events in a smooth globally hyperbolic spacetime in dimension four with timelike convergence. In particular it holds for the marked vacuum problem. It uses the two actual distance functions in that spacetime. It requires no completeness in the time direction, no choice of a terminal past and no genericity assumption.

## 1. The estimate

Let $\Sigma$ be a smooth spacelike Cauchy slice with induced metric $h$, future normal $T_\Sigma$ and $k(X,Z)=-\mathbf g(\nabla_X T_\Sigma,Z)$. Put
$$
  \theta=(-\operatorname{tr}_h k)_+,\qquad
  C_3=\int_0^\infty\frac{dt}{(1+t^{3/2})^2}=\frac{4\pi}{9\sqrt3},
       \qquad c_3=2^{2/3}C_3 .
$$
Take any nonempty relatively compact open $B\subset\Sigma$ with nonempty boundary. No boundary regularity is needed. Let $I>0$ be any lower bound for $\operatorname{Per}_h(E)/|E|^{2/3}$ for positive-volume finite-perimeter subsets compactly contained in $B$, with the **full** perimeter on $\Sigma$. In the marked problem one can take the global isoperimetric constant, which is positive by uniform metric comparison. All spatial volume signs and integrals refer to $h$ unless indicated otherwise. Use time separation $d$, zero outside chronological order.

**Theorem 1.** Suppose
$$
             M=\int_B\theta^3\,d\mu_h < 4 (C_3 I)^3,
       \qquad \varepsilon=1-\frac{M}{4(C_3 I)^3}>0 .                  \tag{1}
$$
Then for every event $y$ one has
$$
 \boxed{\displaystyle
     \max_{\overline B} d(\cdot,y) - \max_{\partial B} d(\cdot,y)
       \ \le\ \frac{C}{I}\,\varepsilon^{-5/2}|B|^{1/3} }              \tag{2}
$$
for a numerical $C$. One can use $C=5000$. There is no restriction on the size or location of $J^-(y)\cap\Sigma$. If $\|\theta\|_{L^3(\Sigma)}<c_3 I_h$ with $I_h$ the global constant, (2) holds with the same coefficient for all such $B$. In particular every terminal past of compact trace then has finite height, with no minimality qualification.

The openness of the global hypothesis in the critical data topology follows from order-zero weighted control of $h,k$ and uniform metric comparison as in [the area budget](horizon-budget.md). At every given datum the local hypothesis holds with a common positive gap on all regions of sufficiently small volume. In the proof it suffices to have the integral bound just on the high superlevels that occur, and a finite-time version can use the actual normal Jacobians. These variants are helpful in the large-data regime. Neither openness nor this theorem gives density.

## 2. Two families of maximizing segments

In $I^+(\Sigma)\cap I^-(y)$ write
$$
      \tau=d(\Sigma,\cdot),\qquad u=d(\cdot,y),\qquad
      U_\tau=-\nabla^{\mathbf g}\tau,\qquad U_y=\nabla^{\mathbf g}u .
$$
At almost every point both vectors are future unit timelike. Their relative boost has **two** expressions as a derivative,
$$
      H=-\mathbf g(U_\tau,U_y)=U_y(\tau)=-U_\tau(u)\ge1 .             \tag{3}
$$
On $\Sigma$ write $\nu=(1+|D^hu|^2)^{1/2}$ where $u>0$. Write $m=\max_{\partial B}u$, $E_s=B\cap\{u>s\}$ and $v(s)=|E_s|$.

**Lemma 2.** If $m<a<a+T<b$ and $w$ is continuous and nonnegative on $[0,T]$, then
$$
\begin{split}
  \left(\frac a{a+T}\right)^3\int_0^T w(t)\,dt\,
       \int_{B\cap\{a+T<u<b\}}\nu\,d\mu_h
   &\ \le\ \int_{\mathcal D} w(\tau)H\,d\operatorname{vol}_{\mathbf g}\\
   &\ \le\ (b-a)\int_{E_a}\sup_{0\le t\le T}
                   w(t)(1+t\theta(x)/3)^3\,d\mu_h(x),               \tag{4}\\
       \mathcal D&=I^+(B)\cap\{0<\tau<T,\ a<u<b\}.
\end{split}
$$

*Proof.* The region lies in the compact diamond from $\overline B$ to $y$. At each of its points $p$, all the initial shadow $J^-(p)\cap\Sigma$ belongs to $E_a$. In fact every point in that shadow satisfies $u>a$ by reverse triangle. The shadow is path connected. Project a causal segment from any of its points to $p$ back onto $\Sigma$ along a fixed smooth timelike threading. Each projected point is still before $p$ and the final projection is independent of the starting point. This proves the claim since the shadow meets $B$ and misses $\partial B$.

We detail the change of variables, to cover possible cuts at the slice. The two distances are locally Lipschitz on their positive domains. One way to see this on compact subsets is to use the compactness of maximizing segments, with proper lengths bounded below, and smooth short timelike supports at their variable ends. For a point end, unbounded unit velocities there would give a null limiting maximizing segment by compactness in a temporal parametrization, contradicting the positive limiting length. For the slice distance the maximizing normals start in a compact set for each compact comparison. First variation at differentiability points gives uniqueness and the two gradient formulas. Critical values of either exponential in spacetime are negligible by Sard. Proper interiors of maximizing segments are before focal or conjugate points and have no second maximizer from the same source, by the index criterion and the corner argument. Thus the ordinary area formula in countably many regular charts gives the stated spacetime changes of variables up to null sets.

For the upper bound parametrize by normals
$$
          F(x,t)=\exp_x(tT_\Sigma),\qquad \tau(F(x,t))=t .
$$
Use only their maximizing intervals. Let $J(x,t)$ be their volume Jacobian relative to $d\mu_h\,dt$. Raychaudhuri and timelike convergence give concavity of $J^{1/3}$ with initial value $1$, derivative $-\operatorname{tr}_h k/3$. Hence $J\le(1+t\theta/3)^3$. Along each such normal, $u$ decreases at speed at least one while positive. On the portion in the indicated strip the integral of $H$ in $dt$ is at most $b-a$, by (3) and absolute continuity there. The identities hold for almost every parameter on almost every ray by the regular change of variables. In particular one may keep the more precise upper bound
$$
       \int_{E_a}\int_{\substack{0<t<T,\ \tau(F(x,t))=t\\a<u(F(x,t))<b}}
           w(t)J(x,t)\,[-\partial_t u(F(x,t))]\,dt\,d\mu_h(x).       \tag{5}
$$
Only defined flow parameters are counted. This proves the second inequality of (4).

For the lower bound start at almost every $x\in B$ with $a+T<u(x)<b$ and follow its maximizing segment to $y$. The initial unit velocity is $\nu T_\Sigma+D^hu$ by first variation on the spacelike slice. To justify the initial parametrization, use past proper-time polar coordinates $(l,\omega)$ from $y$, where $\omega$ ranges over its past unit hyperboloid. Intersection with $\Sigma$ is transverse and is locally a smooth graph $l=l(\omega)$ even at critical pairs, by timelikeness of the radial derivative. At a critical pair the differential of the resulting map to $\Sigma$ has rank at most two. Otherwise the range of the full polar differential would equal the slice tangent and contain the radial timelike vector. Sard on the intersection graphs discards the critical images in slice volume. At a differentiability point of the restricted distance with positive value the initial velocity, hence also the segment, is unique. This covers almost all the required feet by regular pieces. The maximizing-pair conditions are measurable by the continuous distance equality on the smooth flow domain.

Write $J_y(l,\omega)$ for the point polar Jacobian relative to $dl\,d\omega$, using hyperbolic measure. On the initial graph,
$$
                  J_y(u(x),\omega)d\omega=\nu(x)d\mu_h(x)
$$
as densities under the parametrization. Contract the spacetime volume form with the radial unit vector. This kills the radial part of the graph derivative and gives the factor $\nu$ on a spacelike slice. The segments are disjoint up to $y$ by the maximizing corner argument and the Cauchy property. At elapsed proper time $r$ from $x$, $u=u(x)-r$ and $\tau\ge r$. The portion up to $\tau=T$ thus belongs to the required region apart from endpoints. Concavity of $J_y^{1/3}$ from zero at $y$ along this polar segment gives
$$
          \frac{J_y(u(x)-r,\omega)}{J_y(u(x),\omega)}
             \ge(1-r/u(x))^3\ge(a/(a+T))^3 .
$$
Along almost all such segments $\tau$ is locally absolutely continuous and $d\tau/dr=H$ almost everywhere. Integration from $\tau=0$ to $T$ now proves the first inequality of (4). One may first start at positive $\tau$ and decrease that cutoff to zero. No singular part of a cut is assigned a flux in this argument. $\square$

## 3. Uniform finite height by a superlevel iteration

Coarea on the slice and isoperimetry give
$$
 \int_{B\cap\{a+T<u<b\}}\nu\,d\mu_h
   \ge \int_{a+T}^b\operatorname{Per}_h(E_s)\,ds
   \ge (b-a-T) I v(b)^{2/3}.                                       \tag{6}
$$
Truncations here are away from zero on their active levels and their positive sets are compactly contained in $B$ after closure, so no boundary term is lost. For $v=v(a)>0$, take
$$
 \alpha=\xi v^{-1/3},\qquad
 w(t)=(1+(\alpha t)^{3/2})^{-2},\quad
 b=a+L v^{1/3},\quad T=\delta L v^{1/3},\quad 0<\delta<1 .
$$
The scalar inequality
$$
              w(t)(1+t\theta/3)^3\le 1+\frac{\theta^3}{27\alpha^3}  \tag{7}
$$
is Hölder for two entries. With $C(R)=\int_0^R(1+t^{3/2})^{-2}dt$, (4) and (6) give
$$
  (1+T/a)^{-3}(1-\delta) I C(\xi\delta L)
               \left(\frac{v(b)}v\right)^{2/3}
               \le \xi+\frac{M}{27\xi^2}.                           \tag{8}
$$
At $\xi=2 I C_3/3$ the right side is $I C_3(1-\varepsilon/3)$. Set
$$
        \delta=\varepsilon/48,\qquad
        L=\frac{1}{\xi\delta}\sqrt{\frac{6}{C_3\varepsilon}} .
$$
For $a\ge m+L|B|^{1/3}$ one has $T/a\le\delta$. The estimate $C_3-C(R)\le 1/(2R^2)$ and $(1+\delta)^{-3}\ge1-3\delta$ bound the coefficient on the left of (8) below by $I C_3(1-\varepsilon/6)$. In particular
$$
             v(a+L v(a)^{1/3})^{1/3}\le(1-\varepsilon/12)v(a)^{1/3}.
                                                                         \tag{9}
$$
Start at $m+L|B|^{1/3}$ and iterate the increment in (9), stopping if the volume is zero. The supremum of the levels is at most $m+L(1+12/\varepsilon)|B|^{1/3}$ by the geometric series. At or above that supremum the strict superlevel is empty since its volume is zero and it is open. This proves (2), using $13\cdot72\sqrt6\,C_3^{-3/2}<5000$.

For a terminal past $P$ with compact trace take $B$ containing the trace closure. For $y\in P\cap I^+(\Sigma)$ one has $d(\partial B,y)=0$ and $\tau(y)=\max_{\overline B}u$. Thus (2) bounds its height. Under the global hypothesis one may decrease the volume bound to the volume of the trace itself. Indeed for the open set $B=P\cap\Sigma$ the same argument works, since $\partial B$ is disjoint from $P$. This proof also works for any open past set with relatively compact nonempty section. $\square$

## 4. Some consequences for large data

* Set $v_0=\min(|B|,2(C_3 I)^3/\|\theta\|_\infty^3)$, with the second term interpreted as infinity when the norm on $B$ vanishes. For $s>m$, if $v(s)\le v_0$ then
  $$
        \max_{\overline B}u\ \le\ s+\frac{5000\cdot 2^{5/2}}{I}v(s)^{1/3}.
  $$
  Apply (2) on $E_s$ if it is nonempty. In particular the proper-time advantage cannot diverge while all the high superlevels at large deficit from the maximum shrink to zero volume.
* A sharper version at the smallest scales uses $M$ only on the active sets in (8) and their own isoperimetric profile in (6). When $\theta=0$ one may instead use $w=1$ and keep $T$ free. For instance $I (a/(a+T))^3 T (b-a-T) v(b)^{2/3}\le(b-a)v(a)$.
* Reversing time interchanges the signs of the trace and gives the past comparison. A large trace of the other sign does not enter a one-sided estimate. A small critical trace bound may hold even where the full second form is large.
* A uniform bound in (2) allows an estimate for observers in the compact region to be taken from their enclosing boundary at additive cost. For example one can combine it with [the exterior distance comparison](shadow-time.md) at a fixed large radius. The estimate is on time separation, which maximizes over timelike competitors. It is not an affine lower bound on any null generator.

See [limits of proper-time excess](excess-limits.md) for necessary inequalities when the comparison fails. [Model checks](check_expansion_excess.py) include the flat polar change of variables, an expanding Minkowski hyperboloid, the critical constant, and the iteration. The restriction (1) is sufficient. Its converse is not asserted.
