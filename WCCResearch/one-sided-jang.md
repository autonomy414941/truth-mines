# One past outer trapped region and an additive comparison everywhere outside it

**Research proof for audit, 30 December 2026.** The [localized comparison](terminal-jang.md) treated bounded deficits from the maximum along one sequence and supplied arbitrarily close enclosures of the associated limit. Here we get a single region for *all* events and arbitrary timelike competitors. This includes starting points whose proper-time advantage grows much more slowly than the optimum. The argument uses a smooth nondecreasing penalty in Jang's equation to preclude blow-up in the other direction.

## 1. Result

Use $\Sigma,h,k$ and the signs of [the local comparison](terminal-jang.md). Let $G$ be a precompact smooth region in the initial slice with
$$
                 H_{\partial G}>|\operatorname{tr}_{\partial G}k|
$$
for the outward unit normal. Assume the local tidal condition of that note on $\overline G$, in the four-dimensional vacuum spacetime. In particular one can impose the indicated finite tidal jet criterion of [the generic vacuum argument](generic-vacuum.md). Write
$$
   \nu_f=(1+|Df|^2)^{1/2},\qquad P_f=h^{-1}-D^hf\otimes D^hf/\nu_f^2,\qquad
   \mathcal J_k(f)=\operatorname{div}_h(D^hf/\nu_f)+ P_f:k .
$$
The local product index estimate gives constants $l_0,\eta>0$ such that at an interior local maximum of $f+u_y$, with $f$ smooth, $u_y=d(\cdot,y)$ and $u_y\ge l_0$, one must have $\mathcal J_k(f)\le-\eta$.

**Theorem 1.** There is an open $\Omega$ with smooth compact boundary and $\overline\Omega\subset G$, allowed to be empty. If nonempty it is strictly past outer trapped, with a uniform margin
$$
                   H_{\partial\Omega}+\operatorname{tr}_{\partial\Omega} k
                                  =-2c<0.                           \tag{1}
$$
On the whole exterior $U=G\setminus\overline\Omega$ there is a smooth function $f$ bounded above by one, with
$$
      f|_{\partial G}=0,\qquad f\to-\infty\ \text{at }\partial\Omega,\qquad
                           \mathcal J_k(f)\ge-3c>-\eta .
$$
It is continuous up to the outer boundary. Consequently for every event $y$ and every $x\in U$,
$$
               d(x,y)\le d(\partial G,y)+l_0+1-f(x).                \tag{2}
$$
For any given open neighborhood $O\Subset G$ of $\overline\Omega$, the additive constant can be made uniform on $\overline G\setminus O$ and on a neighborhood of the data in the original topology. One can choose a smooth strict past outer trapped enlargement of $\overline\Omega$ inside $O$ if $\Omega$ is nonempty.

In the marked problem take $G$ a sufficiently large coordinate ball with boundary outside the threshold in [the exterior estimate](shadow-time.md). There is then a **single** smooth strict past outer trapped region, or the empty region, with the following properties.

* Outside it the full bound (2) of [the core dichotomy](core-dichotomy.md) holds for all starting points, locally uniformly in the data.
* It contains, with interior margin, the initial trace closures of the chronological pasts of **all timelike curves of infinite proper time and compact trace**. All these pasts are allowed at once. More generally it contains the closure of all starting points where time separation to targets with shadows in some fixed compact set is unbounded, allowing different compact sets for different starting points.
* The same construction applies on every smooth Cauchy slice equal to the initial one off a compact set, under the local tidal condition on that slice. There is no requirement that the maximizing rays of different pasts be distinct or depend continuously on the data.

The sign in (1) is for $\theta_{-T_\Sigma+N}$. No hypothesis or conclusion on $\theta_{T_\Sigma+N}$ is implicit. The statement is thus compatible with a region shielded from infinity in the future, as well as with the absence of any known future trapping.

## 2. A one-sided regularization

Fix $0<3c<\eta$ so small that $\widetilde k=k+c h$ still satisfies the outer boundary hypothesis. Let $b:\mathbb R\to[0,\infty)$ be smooth, nondecreasing, zero on $(-\infty,0]$ and constant larger than $1+3\|\widetilde k\|_\infty$ on $[1,\infty)$. For $0<\epsilon\le1$ solve
$$
         \mathcal J_{\widetilde k}(f_\epsilon)
             =\epsilon f_\epsilon+b(f_\epsilon),\qquad
                    f_\epsilon|_{\partial G}=0 .                    \tag{3}
$$
Here and below the modification of $k$ is confined to the auxiliary elliptic problem.

We give the estimates needed for existence and the limit. The usual capillarity argument of [Andersson–Metzger, §3.3](https://arxiv.org/abs/0708.4252v3) and [Andersson–Eichmair–Metzger, §§3.2–3.5](https://arxiv.org/abs/1006.4601v2) is used with the following modifications. Insert $\sigma\widetilde k$ in (3) for $0\le\sigma\le1$. At extrema,
$$
                        -C/\epsilon\le f_\epsilon\le 1
$$
uniformly in $\sigma$. On a fixed inside collar use $s$ for the inward distance to $\partial G$. A large positive multiple of $s$ is an upper barrier. Indeed $\Delta s$ is minus the outward mean curvature of the parallel leaf, and the normalized gradient coefficient tends to one while the normal contribution from $\sigma\widetilde k$ tends to zero. For a lower barrier take
$$
                    w(s)=A\log(1-s/a),\qquad 0\le s<a
$$
on a sufficiently narrow fixed collar. Its normalized slope is $-A/\sqrt{A^2+(a-s)^2}$, with derivative bounded in absolute value by $a/A^2$. For large fixed $A$ the operator on this barrier is strictly positive by the boundary margin, while $\epsilon w+b(w)\le0$. The divergence to $-\infty$ at the inner edge and comparison give the barrier on the whole collar. In particular the solutions have bounded boundary gradients and uniformly bounded values on a smaller collar, with a uniform modulus tending to zero at the boundary.

For an interior maximum of $|Df_\epsilon|^2$ differentiate (3) in the gradient direction and contract the Hessian of $|Df_\epsilon|^2/2$ with $P_f/\nu_f$. The Hessian of $f=f_\epsilon$ annihilates the gradient there. Consequently the coefficient derivatives in the gradient direction vanish in normal coordinates, the squared Hessian term is nonnegative and the commutation term is bounded by $C|Df|^2/\nu_f$. The derivative of the prescribed tensor costs $C|Df|$. Hence
$$
             (\epsilon+b'(f))|Df|^2
                    \le C|Df|+C|Df|^2/\nu_f .
$$
This gives a uniform first derivative bound for each fixed $\epsilon$. Uniform ellipticity for this fixed parameter and the standard quasilinear boundary estimates as in the cited Dirichlet argument give Hölder gradient and then Schauder bounds. The linearization has zero-order coefficient $-\epsilon-b'\le-\epsilon$, hence the Dirichlet map is invertible by the maximum principle and linear elliptic theory. Continuation in $\sigma$ from the solution zero at $\sigma=0$ gives (3). All constants needed for the **graph** compactness below are independent of $\epsilon$.

## 3. The limiting graph has only negative cylindrical ends

Here are details avoiding an assumption of uniform slope in (3). View the graphs as boundaries of the upper sets $E_\epsilon=\{(x,z):z>f_\epsilon(x)\}$ with downward normal. Their mean curvatures in the product are uniformly bounded by (3). The vertical extension of the unit normal calibrates the boundary up to a fixed volume error. Thus they are locally $C$-almost minimizing boundaries with a common constant in the sense of [Eichmair, Appendix A, Example A.1](https://arxiv.org/abs/0711.4139v3). For clarity, integration of the bounded divergence against a difference of regions controls the perimeter error by $C$ times the volume of that difference. Comparing with removal in small balls gives locally uniform area bounds.

Use compactness for finite-perimeter sets on compact subcylinders, and Lemma A.2, Theorem A.1 and Remark A.3 there. We get on subselection a limiting boundary with no loss of area, smooth after elliptic regularity. Indeed its dimension is three, the limit has multiplicity one, and local Allard regularity gives graphical $C^{1,\alpha}$ convergence over tangent planes. In these local graphs the prescribed mean curvature is the smooth function of position and oriented normal given by
$$
              \epsilon z + b(z)-\operatorname{tr}_{\rm tangent}\widetilde k
$$
where $\widetilde k$ is extended horizontally. The convergence is smooth on compact subsets by elliptic estimates. The supports converge locally, using also the lower density bound for almost minimizing boundaries.

The limiting set is upward closed along vertical lines in the measure sense, since all approximating sets are. It contains $\{z>1\}$. On each connected component of its smooth boundary the vertical component of the downward normal is either strictly negative or identically zero. To see this, differentiate the mean curvature equation under vertical translation. The change of the tangential trace of the fixed horizontal tensor contributes only first and zero-order terms in the normal variation. In the differentiated right side the explicit translation contributes $b'(z)$. Equivalently the nonnegative vertical lapse $w=-\langle n,\partial_z\rangle$ satisfies a linear elliptic equation **with a possible inhomogeneous term**. The sign can be checked using the normal variation $v=\langle n,\partial_z\rangle=-w$. With mean curvature $\operatorname{div}n$ the normal variation of mean curvature is $-\Delta v-(|A|^2+\operatorname{Ric}(n,n))v$. Since the translated hypersurface has the old prescribed $b$ at its translated points, differentiating $H+\operatorname{tr}_{\rm tangent}\widetilde k-b(z)$ gives $-b'(z)$. The tangential variation of this vanishing expression is zero. Thus
$$
             \Delta w+L_1(Dw)+L_0 w=-b'(z)\le0
$$
for smooth local coefficients. The strong minimum principle for a nonnegative supersolution applies (decrease the zero-order coefficient to its nonpositive part). An identically vertical component would contain an entire vertical line, by tangency and relative closedness inside $G\times\mathbb R$. This is impossible above height one.

Consequently the whole limiting boundary is the graph of a smooth function $f$ over an open subset $U\subset G$. Upward closure and strict transversality give at most one crossing on each vertical line. It solves $\mathcal J_{\widetilde k}(f)=b(f)$, and the outer barriers put a full inside collar in $U$, with value zero at the outer rim by continuity. At every approach within $U$ to its internal boundary the height tends to $-\infty$, since otherwise there is a finite limit point of the smooth boundary and hence an open graphical patch there.

For completeness, translate the limiting graph upward by $j\to+\infty$. The upper sets converge locally in volume to $(G\setminus U)\times\mathbb R$, up to null sets. Along a vertical line not meeting the graph the old upper set was full, and over $U$ its threshold now tends to $+\infty$. The same almost minimizing estimate and regularity give a smooth cylindrical limit with prescribed equation $H+\operatorname{tr}_{\rm tangent}\widetilde k=0$ since $b(z-j)$ vanishes on compact height intervals for large $j$. Its support projects to **all** of the internal topological boundary of $U$. Indeed if $x_i\in U$ tends to such a boundary point use the real translations $-f(x_i)\to+\infty$ instead. The limit set in volume is unchanged and convergence of supports forces that point at height zero into the limiting support. Conversely a point in the interior of $U$ or the interior of its complement cannot be in that support. This rules out thin omitted pieces invisible in volume. The limiting smooth hypersurface has two genuine sides locally, one in $U$ and the other in its complement. Thus $\Omega=G\setminus\overline U$ has the asserted smooth boundary and $U=G\setminus\overline\Omega$. At this cylinder the upper set is the $\Omega$ side, so the outward normal is the outward spatial normal of $\Omega$. The cylinder equation gives (1).

## 4. Comparison and stability

Since $P_f:h=2+\nu_f^{-2}\le3$, the equation on $U$ gives $\mathcal J_k(f)\ge-3c$. For fixed $y$ the maximum of $f+u_y$ on this region including the outer rim is attained away from the inner boundary because of the negative divergence of $f$. At an interior maximum $u_y<l_0$ by the local index estimate. Together with $f\le1$ and the outer boundary condition this proves (2).

For stability the original $f$ actually works on all of $U$ in the nearby markings. We give the uniformity details because a bound on $|Df|$ near the inner boundary would be false.

First the graph has uniformly bounded second form in the product. This follows on the cylindrical ends from smooth convergence of translates in §3, and on compact interior pieces by smoothness. Here is a verification up to $\partial G$. On the fixed bounded-height outer collar of the approximating graphs put $Z=\partial_z$, $w=-\langle n,Z\rangle=(1+|Df_\epsilon|^2)^{-1/2}$, and $L=-\log w$. With intrinsic graph derivatives one has
$$
            \Delta L\ge |DL|^2-C(1+|DL|).
$$
Indeed the vertical translation formula is
$$
       \Delta w+(|A|^2+\operatorname{Ric}(n,n))w+
                      D_{Z^\top}H=0 .
$$
In $D_{Z^\top}H$ the prescribed vertical term contributes $(\epsilon+b')|Z^\top|^2\ge0$. Differentiation of the tensor itself costs $Cw$ since $Z^\top=Z+wn$ and the extended tensor is independent of $z$. Differentiation of its tangential contraction costs $C|Dw|$ by symmetry of the shape and $\nabla_{Z^\top}n=-Dw$. This proves the inequality. On the two rims of a smaller collar $L$ is bounded by the boundary barriers and interior convergence. At an interior maximum of $L+A_0 z$ for a large positive constant $A_0$, the inequality and $|\Delta z|\le C$ imply $A_0^2(1-w^2)\le C(1+A_0)$. Taking $A_0$ large gives $w\ge1/2$ at such a maximum. Bounded height now gives a common gradient bound throughout the collar. Uniform ellipticity and ordinary boundary estimates give the claimed regularity up to the rim.

For the same immersed graph the mean curvature and tangent trace of the horizontal tensor depend uniformly continuously on the ambient product metric in $C^1$ and on $k$ in $C^0$, provided its original second form is uniformly bounded. To see this take an orthonormal tangent frame covariantly constant at the point for the induced connection. Its ambient derivatives there are purely normal with the bounded second form coefficients. Under metric comparison the Gram inverse, normal projection, choice of oriented unit normal and connection all change by uniformly small amounts. The product coefficients are independent of vertical translation. In particular $\mathcal J_{k'}(f)$ for nearby data is still strictly above $-\eta$ with a fixed margin (decrease the index gain slightly if necessary). The same maximum argument works in their developments by the short-collar stability of the index estimate. On $\overline G\setminus O$ the function has a fixed lower bound. Any sufficiently small smooth outward parallel displacement of (1) stays strictly past outer trapped and gives the enlargement, stable as well.

Finally take the indicated large ball. The exterior estimate at its boundary and (2) give the full squared estimates by the same calculation as in [the core dichotomy](core-dichotomy.md), now on the complement of the enlargement. For targets with shadows in a fixed compact set the exterior comparison at one fixed sufficiently large radius is a common finite upper bound at $\partial G$ and outside. Thus all starting points of the specified unbounded distances are in $\overline\Omega$. Any chronological predecessor of an infinite-length curve of compact trace is one such point. Compact changes of the slice preserve the asymptotic end and the argument applies anew. $\square$

The [mass estimate](enclosing-area.md) gives an upper bound on the minimum area of an enclosure of the exceptional region. Neither the boundary in (1) nor the resulting small-area surface is asserted to have both future expansions negative.

## 5. Removing the tidal condition for a weak enclosure

There is a version valid without any genericity, still in smooth vacuum. For the fixed $G$ let
$$
  A_G=\{x\in G:\ \sup_y(d(x,y)-d(\partial G,y))=\infty\}.
$$
If $A_G$ is nonempty it is contained, with closure, in the closure of a nonempty smooth bounded region $\Omega_0\Subset G$ satisfying
$$
                       H+\operatorname{tr}_S k=0
                                      \quad(S=\partial\Omega_0).     \tag{4}
$$
Here no strict enlargement or uniform comparison up to its boundary is asserted.

Indeed in the preceding construction take $\widetilde k=k-\delta h$ with $\delta>0$ small. On the limiting graph $\mathcal J_k(f)\ge2\delta$. The non-strict product index test $\mathcal J_k(f)\le3/(\nu_f u_y)$ at a maximum gives a finite comparison on every compact subset of its domain, with constants depending on $\delta$. Thus $A_G$ lies in $\overline{\Omega_\delta}$, and that region has $H+\operatorname{tr}_S k=2\delta$. All its boundaries stay off a common outer collar by the barrier construction.

To take the limit, note that the cylinders in §3 are almost minimizing with a common constant for $0<\delta\le\delta_0$. The same holds for the base by [Eichmair, Lemma A.1](https://arxiv.org/abs/0711.4139v3), or by testing the product comparison with modifications on longer and longer vertical intervals and dividing by their length. Use compactness, convergence of supports and smooth local estimates for these closed surfaces as in §3, now in the three-dimensional base. A subsequence has a smooth limiting region satisfying (4). It has nonempty boundary. The nonempty compactly internal regions have boundary points in a common compact set and support convergence precludes loss of such points. Every point outside the closure of the limiting region has a neighborhood eventually disjoint from the regions, by support and volume convergence. This proves the containment. In particular in the absence of any marginal or strictly past outer trapped region the additive estimate holds on all of $\overline G$ for some $\delta>0$, by the same compactness if necessary.
