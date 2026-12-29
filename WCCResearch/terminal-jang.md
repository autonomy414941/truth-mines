# Proper-time excess, a Jang comparison, and past outer trapped enclosures

**Paper proof for audit, 29 December 2026.** This concerns the compact part of initial data in a four-dimensional vacuum development. It gives a condition on the original slice for interior observers to have unbounded proper-time advantage over an enclosing boundary. In the generic case it produces smooth enclosures with a **strict past outer** expansion inequality in every neighborhood of the relevant initial footprint. Past outer trapping is distinct from the future trapping in the compact-trace conjecture. We do not claim to exclude the resulting branch of the censorship problem.

## 1. Definitions and the local theorem

Use the conventions of [shadow-time.md](shadow-time.md). The normal is $T$ and $k(X,Y)=-\mathbf g(\nabla_X T,Y)$. All time separations $d$ are in the actual smooth globally hyperbolic vacuum spacetime. On a smooth boundary with outward normal $N$, $H=\operatorname{div}_S N$ is positive on Euclidean spheres and
$$
 \theta_{T-N}=-\operatorname{tr}_S k-H,\qquad
 \theta_{-T+N}= \operatorname{tr}_S k+H.
$$
A past outer trapped domain here means a bounded open set with smooth compact boundary satisfying $H+\operatorname{tr}_S k<0$ everywhere, with the outward normal of the domain. No hypothesis is made on its other expansion. There can be several boundary components.

Let $B$ be any relatively compact open region of a smooth Cauchy slice $\Sigma$ with compact nonempty boundary. Write $u_y(x)=d(x,y)$ and
$$
 L_y=\max_{\overline B}u_y,\qquad
 D_y=L_y-\max_{\partial B}u_y .
$$
Suppose $D_{y_j}\to\infty$. Let $F\subset\overline B$ be the closure of all subsequential limits of $x_j\in\overline B$ with $L_{y_j}-u_{y_j}(x_j)$ bounded along that subsequence. The bound may depend on the subsequence. Thus $F$ is nonempty and compact. It may include points of the boundary. Taking a subsequence before defining $F$ is allowed.

We use the following **local tidal condition** on $\overline B$. For every $x\in\overline B$ and every future causal vector $V$ with $-\mathbf g(T,V)=1$, the tidal operator of its geodesic is nonzero somewhere on every sufficiently short positive prefix. This is the operator of $R(\cdot,V)V$ on $V^\perp$ in the timelike case and on the quotient screen in the null case. Parallel frames and affine parametrization are understood. In particular the finite tidal jet condition in [the tidal jet argument](generic-vacuum.md) implies it for all compact regions, even on other Cauchy hypersurfaces. The local property is an explicit hypothesis for the strict conclusions. Using the genericity theorem there is a separate input about the marked constraint manifold.

**Theorem 1.** Under the local tidal condition there is $c>0$ depending only on a compact initial spacetime collar of $\overline B$ such that in every relatively compact open neighborhood $O$ of $F$ there is a smooth bounded domain $\Omega$ with
$$
           F\subset\Omega,\qquad \overline\Omega\subset O,\qquad
           H_{\partial\Omega}+\operatorname{tr}_{\partial\Omega}k\le-2c.       \tag{1}
$$
Here and below a domain in (1) may be disconnected. We assume $\Sigma$ has the asymptotically flat end of the marked problem, or just that $O$ and $\overline B$ fit inside a compact smooth region where the Jang boundary construction in §3 can be performed. No bound on the extent of the initial shadows of the $y_j$ is required.

In particular, if some neighborhood of $\overline B$ contains no smooth strict past outer trapped domain, there is a finite $C_B$ such that
$$
       \max_{\overline B}d(x,y)\le \max_{\partial B}d(x,y)+C_B
                                  \qquad\text{for every }y .         \tag{2}
$$
This is an **additive** estimate, including for $y$ with very large initial shadows. A finite comparison function suffices to make (2) stable under perturbation of the data. Neither absence of trapping as an open condition nor a uniform time of existence of nearby full developments is needed.

## 2. The strict graph inequality

For a smooth function $f$ on the slice put
$$
 \nu=\sqrt{1+|Df|_g^2},\quad P=g^{-1}-D^gf\otimes D^gf/\nu^2,\quad
 \mathcal J_k(f)=\operatorname{div}_g(D^gf/\nu)+P:k .
$$
Lemma 2 of the distance note gives $\mathcal J_k(f)\le3/(\nu l)$ at an interior maximum of $f+u_y$ with $l=u_y>0$.

**Lemma 2.** Under the local tidal condition, there are positive constants $l_0,\eta$ uniform on $\overline B$ such that at such a maximum,
$$
                l\ge l_0\quad\Longrightarrow\quad
                             \mathcal J_k(f)\le-\eta .              \tag{3}
$$
There is no bound on the slope or second derivatives of $f$.

*Proof.* Use the normalized null lift in the distance note. Its initial velocity has form
$$
        K=T+v+w\partial_z,\qquad |v|_g^2+w^2=1,\qquad w=1/\nu .
$$
Include $w=0$ in the compact set of directions over $\overline B$. The screen is three dimensional. For $w>0$, the horizontal subspace orthogonal to $T+v$ maps isometrically onto the screen. Its tidal form is exactly the timelike one for the possibly unnormalized velocity $T+v$. For $w=0$ use the original null screen plus the vertical line. The product is Ricci flat. The lifted curvature matrix $\mathcal R$ therefore has trace zero and is nonzero on some part of a common small interval $(0,t_*)$ for every initial direction. There are local continuous orthonormal screen frames, including at $w=0$, obtained for instance by imposing orthogonality to $T$ at the base and transporting.

For an interval $[0,L]$ strictly shorter than the length $\nu l$ of the lifted generator, the matrix index inequality is
$$
 0\le-\mathcal J_k(f)+
       \int_0^L\big(|Y'|^2-\operatorname{tr}(Y^t\mathcal RY)\big)\,dt,
                   \qquad Y(0)=I,\quad Y(L)=0 .                    \tag{4}
$$
Use the three initial screen basis vectors as the columns of $Y(0)$. For a direct check put $A$ equal to the symmetric shape matrix along the generated null normal, so $A'+A^2+\mathcal R=0$ and $\operatorname{tr} A(0)=-\mathcal J_k(f)$. The right hand side of (4) is $\int|Y'-AY|^2$. The absence of focal points strictly before the end justifies use of $A$.

For $Y=(1-t/L)I$ the integral is $3/L$. Add $\epsilon Z$, where $Z$ is a smooth matrix supported in $(0,t_*)$. Its derivative cross term vanishes by integration, and the linear curvature term is
$$
              -2\epsilon\int_0^{t_*}(1-t/L)
                                   \operatorname{tr}(\mathcal R Z)\,dt .
$$
At each direction start with $Z$ equal to a nonnegative smooth bump times that direction's $\mathcal R$, with positive squared integral on its support. Keeping this test fixed in the local frames gives a strictly positive lower bound on the coefficient integral for all nearby directions and all $L\ge2t_*$. This follows first at the given direction by $1-t/L\ge1/2$, then by uniform continuity. The quadratic term is bounded by $C\epsilon^2$ there. Choose a small fixed $\epsilon>0$ at each of finitely many patches covering the compact directions. The resulting improvement over $3/L$ is bounded below by some $2\eta>0$. Taking $L$ large enough, then $l_0>L$, gives (3).

The finite family of tests has strict margins on compact regular prefixes. Smooth finite-time Cauchy stability therefore supplies the same assertion with decreased $\eta$ on a neighborhood in the initial data, without requiring the tidal condition for unknown late times. $\square$

In particular if any smooth $f$ on a neighborhood of $\overline B$ satisfies $\mathcal J_k(f)>-\eta$ there, (2) holds with $C_B=l_0+\operatorname{osc}_{\overline B} f$. At the maximum of $f+u_y$ one either has a boundary point or $u_y<l_0$. The same test works locally in initial data with slack in the constants. Without the tidal condition, a strict positive lower bound $\mathcal J_k(f)\ge h>0$ suffices by the non-strict inequality with $l_0=3/h+1$.

## 3. Localizing the Jang regularization

We specify the analytic inputs. Use the regularized Dirichlet theorem and the graphical and cylindrical compactness statements of Schoen and Yau as reviewed in [Andersson, Eichmair and Metzger, Theorem 3.1 and §§3.4–3.5](https://arxiv.org/abs/1006.4601v2). The scaled gradient estimate is [Andersson and Metzger, Proposition 3.4](https://arxiv.org/abs/0708.4252v3). Their equation uses the mean curvature for the downward graph normal **minus** the trace of the prescribed tensor. Here the tensor to insert in that equation will be $-\widetilde k$. These results concern arbitrary smooth tensors, including ones not satisfying vacuum constraints. No such modified tensor is evolved.

Take a large smooth bounded region $G$ containing $\overline B$ and $\overline O$ in its interior, with $H_{\partial G}>|\operatorname{tr}_{\partial G} k|$. A sufficiently large coordinate sphere works. Choose the following smooth tensor
$$
                         \widetilde k=k+\lambda(x)g
$$
with $\lambda=c$ near $F$, $\lambda=0$ near $\partial G$, and $0\le\lambda\le M$. Choose $3c<\eta/2$. We are free to make $\lambda=M$ on a compact separating buffer inside $O$ disjoint from $F$, including fixed small metric balls about each point of the buffer. More precisely choose a smooth precompact open $G_1$ with $F\subset G_1\Subset O$ and use such a neighborhood of $\partial G_1$. Arrange also $\lambda\ge c$ on $\overline G_1$.

For $0<\epsilon\le1$ solve
$$
          \mathcal J_{\widetilde k}(f_\epsilon)=\epsilon f_\epsilon
                  \quad\text{in }G,\qquad f_\epsilon=0
                  \quad\text{on }\partial G .                        \tag{5}
$$
For each fixed auxiliary tensor,
$$
        \epsilon \|f_\epsilon\|_\infty+
        \epsilon\|Df_\epsilon\|_\infty\le C .                         \tag{6}
$$
The height estimate is immediate at extrema. For the gradient use the cited estimate and the two linear boundary barriers $\pm A\,s/\epsilon$, where $s$ is small inward distance. On a fixed small collar the strict boundary inequality persists on the parallel hypersurfaces. For large $A$ the upper barrier has negative $\mathcal J_{\widetilde k}$ and the lower one positive, uniformly there. Choose $A$ also to dominate the height estimate on the inner edge of that collar. This proves the required boundary gradient estimate. Pass to a uniformly convergent subsequence $\epsilon f_\epsilon\to v$.

**Negative on the entire set $F$.** For fixed $\epsilon$, maximize $f_\epsilon+u_{y_j}$ on $\overline B$. The maximizing point has deficit at most $\operatorname{osc} f_\epsilon$, thus lies in the interior for all sufficiently large $j$. Every subsequential limit belongs to $F$, so every maximizer eventually lies where $\lambda=c$. Also $u_{y_j}$ there tends to infinity. Equations (3) and (5) give at these points
$$
             \epsilon f_\epsilon
              \le -\eta+c(2+\nu^{-2})\le-\eta/2 .
$$
Comparison with any sequence of points of deficit bounded by $D$ therefore gives $\epsilon f_\epsilon\le-\eta/2+\epsilon D$ at those points for sufficiently large $j$. On first taking the limit along that sequence, then $\epsilon\downarrow0$, and finally taking the closure, we get $v\le-\eta/2$ on $F$. This order of limits needs no uniform bound on all the deficits used to define $F$.

**Positive on the separating buffer.** This step makes the conclusion local even if there are past horizons elsewhere on the slice. Fix a small $a>0$ below the common injectivity radius such that $\lambda=M$ on all balls of radius $a$ centered on $\partial G_1$. In each such ball, with $s$ the distance from its center, take a smooth nondecreasing function $\xi$ vanishing before $a/3$ and equal to one after $2a/3$. Use a radial function $w_\epsilon$ with value $1/\epsilon$ near the center and
$$
     \frac{w_\epsilon'}{\sqrt{1+(w_\epsilon')^2}}
       =-\frac{D}{\sqrt{D^2+\epsilon^2}}\,\xi(s).
$$
Its graph mean curvature is bounded in absolute value by a constant $C_a$ independent of $D,\epsilon$, by the divergence formula and the bound on the mean curvature of the distance spheres on the annulus. The trace contribution of $Mg$ is at least $2M$. Choose $M$ so large that $\mathcal J_{\widetilde k}(w_\epsilon)\ge1\ge\epsilon w_\epsilon$. After that choose $D$ large enough that $w_\epsilon(a)\le-C/\epsilon$, using (6) and $w_\epsilon'=-D/\epsilon$ on the outer third. The maximum principle gives $f_\epsilon\ge w_\epsilon$. Indeed at a positive interior maximum of the difference in the other direction the gradients agree and the Hessian order is contradictory. Hence $v\ge1$ on the whole separating boundary.

**The smooth enclosures.** Pass further to a subsequence as in the compactness theorem cited above. The open regions of divergence to $-\infty$ and $+\infty$ for the regularized graphs include $\{v<0\}$ and $\{v>0\}$ respectively. Their boundaries in the interior of $G$ are smooth embedded apparent horizons. On the boundary of the negative region, take the normal pointing out of that region. Then
$$
                    H+\operatorname{tr}_{S}\widetilde k=0.
$$
For the sign, the downward graph normal is $(D^g f_\epsilon,-1)/\nu$. In the limiting vertical cylinder this points from the side of decreasing graph height toward the increasing side. The same orientation applies to a graphical end diverging to $-\infty$ from its finite side. The normal thus points out of the negative region, also at an interface of negative and positive divergence.

Intersect the negative region with $G_1$. Its closure stays off $\partial G_1$ by the positive buffer. It contains $F$, and the whole boundary is smooth and compact with $H+\operatorname{tr}_{S}k=-2\lambda\le-2c$. This proves Theorem 1. The auxiliary change of tensor is only an elliptic construction of a surface. The inequality is evaluated in the **original** data.

For the stable estimate in (2) take $\lambda=c$ on a neighborhood of the whole $\overline B$ and use the buffer within the specified neighborhood with no strict past outer trapped domain. Choose $3c<\eta/8$. If $v$ were negative anywhere in $\overline B$, the same construction would yield such a domain. Hence $v\ge0$ there. Choose a single $\epsilon$ in the subsequence small enough that $\epsilon f_\epsilon\ge-\eta/8$ there. Then $\mathcal J_k(f_\epsilon)\ge-\eta/4$ on $\overline B$. Both this finite comparison function with a smaller margin and the strict index improvement survive nearby perturbations of the initial data. This proves the stability assertion.

## 4. Consequences for complete initial data

**Corollary 2 (an estimate through the interior).** Take $B$ to be a fixed large coordinate ball with boundary in the exterior of Theorem 1 of [shadow-time.md](shadow-time.md). Suppose the tidal condition holds on its closure and a neighborhood contains no smooth strict past outer trapped domain. Theorem 1 here and the exterior bound imply for every $y$ with $K_y\subset\overline B_R(c_0)$ and every $x\in K_y$, now **including the entire compact interior**,
$$
 d(x,y)^2\le R^2-|x-c_0|^2+C R(1+\log^2 R),\qquad |c_0|\le 2R .        \tag{7}
$$
If $|c_0|\le(1-\delta)R$, the error is at most $C_\delta R(1+\log R)$. The constants work on a neighborhood of the data. Indeed for $x\in\overline B$ compare to the largest separation from $\partial B$. If it is zero, use (2) directly. Otherwise a maximizing boundary point $z$ belongs to $K_y$, so the end bound applies there. The change from $|z-c_0|^2$ to $|x-c_0|^2$ is $O_B(R)$. Squaring after (2) also costs $O_B(R)$. For $|c_0|>2R$ and large $R$ the shadow lies entirely on the end. The limiting shape bound (11) in that note therefore applies with arbitrary starting points. No geodesic is required to remain outside the compact ball.

**All infinite-height minimal terminal pasts.** For a terminal indecomposable past $Q$, abbreviated TIP, put
$$
       F_Q=\overline{Q\cap\Sigma},\qquad
       H_\Sigma(Q)=\sup_{y\in Q\cap J^+(\Sigma)}d(\Sigma,y).
$$
Assume $Q$ contains no proper sub-TIP, $F_Q$ is compact and $H_\Sigma(Q)=\infty$. The following assertions also apply to a TIP minimal among compact-trace TIPs, since its sub-TIPs have compact trace.

1. $F_Q$ lies in the same fixed compact core for **every** such $Q$, without a tidal condition.
2. Under the local tidal condition, in every neighborhood of $F_Q$ there is a strict past outer trapped domain enclosing $F_Q$, with a positive margin common to all these neighborhoods. The same conclusion holds on any smooth spacelike Cauchy surface equal to the original outside a compact set, provided the tidal condition holds there.
3. Under the local tidal condition on a sufficiently large ball, even for a general sequence of events with shadows in a common compact set and $d(\Sigma,y_j)\to\infty$, at least one TIP extracted from its maximizing normals has its initial footprint inside the corresponding enclosures in (1). This last TIP need not be minimal or itself have infinite height.

Here is the proof. First take $y_j\in Q$ with $d(\Sigma,y_j)\to\infty$ and choose future maximizing unit timelike geodesics from $\Sigma$. Their initial points are in $F_Q$ and their initial velocities are normal. Pass to a converging subsequence of initial points and let $\beta$ be the full future geodesic from that limit. On every compact prefix of its interval the segments converge, and $d(\Sigma,\beta(s))=s$. The limiting geodesic is future endless, since a geodesic with an interior endpoint has a smooth continuation, by bounding its speed in a local time coordinate using the geodesic equation. The past $I^-(\beta)$ is a TIP contained in $Q$ by approximation of timelike arrivals. Hence $I^-(\beta)=Q$.

In fact $\beta$ must be complete. Otherwise for each $y\in Q$ there is $s$ on its finite interval with $y\ll\beta(s)$, which gives $d(\Sigma,y)\le s$ and contradicts the infinite height. This is the infinite-height version of the calibrated normal argument in [the minimal-past note](main-calibrated-minimal-tip-returning-light-cross-shear-directional.md). For any $x\in Q\cap\Sigma$ choose $s$ with $x\ll\beta(s)$. On the approximating segments one gets
$$
                 d(x,y_j)\ge d(\Sigma,y_j)-s                         \tag{8}
$$
eventually on the chosen subsequence. Every shadow lies in $F_Q$, so the end comparison at one fixed large radius rules out every such $x$ in the exterior. Thus $F_Q\subset\overline B_{r_*}$ with $r_*$ fixed solely by the end estimate, proving 1.

Choose $B$ a little larger. In the definition of Theorem 1, $D_{y_j}=d(\Sigma,y_j)$ and $F=F_Q$ for the selected subsequence. One inclusion follows from (8), the other because every point with bounded deficit has positive distance for sufficiently large indices. This proves 2. In changing to another Cauchy surface as stated, compactness of the new trace follows from equality at infinity. The unbounded height persists since the complete $\beta$ crosses the new Cauchy surface on its inextendible continuation and all sufficiently late points on it belong to $Q$. The construction then applies on that surface. In particular a single spacetime satisfying the all-points tidal condition needs no new genericity intersection for the different Cauchy surfaces.

For 3 choose $B$ containing the common compact set in its interior and pass to a converging sequence of maximizing normals. For every $x\in I^-(\beta)\cap\Sigma$, (8) still holds on the chosen subsequence even if $\beta$ itself is incomplete. The closure of this trace is contained in $F$. Apply Theorem 1 with the tidal condition on $\overline B$. In fact all bounded-deficit limits lie in the fixed end core by the same exterior estimate, so the strict index improvement can also be imposed only near that core by the argument of §3.

**An orientation test.** In the Schwarzschild interior, write $F=2m/r-1>0$ and use the metric $F\,dz^2-F^{-1}\,dr^2+r^2 d\omega^2$. Take a sphere of fixed $(z,r)$ on a constant-$r$ slice. Its spatial mean curvature there vanishes. In the expanding white-hole part $T=+\sqrt F\,\partial_r$, so $-\operatorname{tr}_S k=2\sqrt F/r$ and both past expansions are negative. Reversing the initial time orientation reverses the second form and produces negative *future* expansions. This local vacuum test checks the distinction. It is not an example of infinite terminal height.

**Implication for the two time directions.** A smooth strict past outer trapped enclosing surface on the one-ended slice implies past null incompleteness by the one-sided Penrose argument. In more detail the past outward normal generates the outer frontier from the compact enclosed side until cut. If all these normals existed forever, negative expansion and compactness would bound the parameters of all generators on that frontier uniformly. The past boundary of the chronological past of the compact closure would be compact, including its initial cap. Its projection along timelike Cauchy threads to the connected noncompact initial surface would be both open and compact, a contradiction. The time reverse of [Minguzzi, Ohanyan and Takahashi, Proposition 4.7 and Corollary 4.12](https://arxiv.org/abs/2612.21104v2) also gives past timelike ray incompleteness. Thus in a past-null-complete development with the local tidal condition the interior bound (7) holds automatically, and the infinite-height compact branch is excluded.

## 5. An integral criterion using only the initial metric and second form

There is a separate sufficient estimate that does not need tidal genericity or the Jang existence theory. Define the signed function
$$
              \kappa=-\operatorname{tr}_g k+\max(0,\lambda_{\max}(k)),
$$
where eigenvalues are taken with respect to $g$. Then $P:k\ge-\kappa$ for every test slope. Suppose there is $C>0$ such that all nonnegative compactly supported Lipschitz functions $w$ in $B$ satisfy
$$
        \|w\|_{L^{3/2}}\le C\left(\int |Dw|_g-\int\kappa w\right).      \tag{9}
$$
All integrals in this section use the induced geometry. One simple hypothesis is $\|\kappa_+\|_{L^3(B)}<S_B$ where $\int|Dw|_g\ge S_B\|w\|_{L^{3/2}}$. Then take $C=(S_B-\|\kappa_+\|_3)^{-1}$. Equivalently one can check (9) on smooth compactly contained sets with the perimeter in place of $\int|Dw|$ and $|A|^{2/3}$ on the left, by approximation, coarea and the integral triangle inequality.

**Theorem 3.** Under (9), for every event $y$ one has
$$
           \max_{\overline B}u_y-\max_{\partial B}u_y
                            \le 14 C\, |B|^{1/3}.                   \tag{10}
$$
Moreover for a compact-trace TIP $Q$ of infinite height, without minimality, put
$$
           E=\{x\in\Sigma:d(x,Q)=\infty\}.
$$
This set contains a nonempty open set, is contained in the fixed end core, has finite perimeter and satisfies
$$
             \operatorname{Per}_g(E)+\eta |E|
                           \le \int_E \kappa .                      \tag{11}
$$
Here one can always use $\eta=0$. Under the tidal condition on a compact neighborhood of the core one can use a strictly positive $\eta$ depending only on an initial collar. In the minimal case $E=Q\cap\Sigma$. In particular in that case the test controls the entire open initial trace.

*Proof of the differential inequality.* Fix $y$ and put $u=u_y$. On $\{u>0\}$ this is locally semiconvex. For clarity, on a compact patch with a positive lower bound on $u$, all maximizing unit velocities at the initial end of these segments are bounded. Otherwise an affinely reparametrized sequence would converge to a null maximizer, contrary to the positive bound. One can also see this by bounding the speed ratios in a temporal coordinate on a compact diamond containing all the curves and using the lower bound on their proper times. Short fixed proper-time pieces toward $y$ then give smooth lower supports of $u$ with a common lower Hessian bound. For the support at $x$ take the sum of the smooth distance to the short-piece endpoint in a normal neighborhood and the remaining length on the chosen maximizer. The neighborhoods and bounds can be made uniform by compactness. This proves semiconvexity.

Let $\nu_u=\sqrt{1+|Du|_g^2}$ and $V=D^g u/\nu_u$. At a point of second-order Taylor expansion of $u$, take the negative of an upper supporting quadratic, with arbitrarily small positive error in its Hessian before negation. Applying the graph test at that point gives, almost everywhere and then distributionally on the positive set,
$$
        \operatorname{div} V\ge -\kappa-\frac{3}{\nu_u u}.           \tag{12}
$$
On regions where $u>l_0$ the strict test gives $\operatorname{div}V\ge-\kappa+\eta$ under the local tidal condition. To justify the distributional passage, mollify in a relatively compact coordinate patch. The distributional second derivative of a semiconvex function is a matrix measure bounded below by a constant times minus the identity density. Its density is the Alexandrov second derivative almost everywhere. The mollified Hessians converge to that density almost everywhere by differentiation of measures and have a common lower bound. The coefficient of the Hessian in $\operatorname{div}V$ is the positive tensor $P/\nu_u$. The first derivatives remain locally bounded, so all the mollified divergences have a common local lower bound and converge almost everywhere to the classical expression using the Alexandrov derivative. Fatou's lemma against nonnegative test functions gives the stated inequality, since the vector fields converge in local $L^1$. Compactly supported Lipschitz tests are then allowed by approximation.

For $s>\max_{\partial B}u$, apply (12) with $w=(u-s)_+$ on $B$, extended by zero. One has
$$
 \int_{\{u>s\}\cap B}\frac{|Du|_g^2}{\nu_u}
             \le\int_B\kappa w+3\int_{\{u>s\}\cap B}
                                      \frac{w}{\nu_u u}.
$$
Writing $\mu(s)=|\{u>s\}\cap B|$ and using
$t\sqrt{1+t^2}-t^2\le 1/2$, $t\ge0$, yields
$$
      \int|Dw|_g-\int\kappa w\le \tfrac72\mu(s).
$$
For $F(s)=\int_B w$ we get $F(s)\le(7C/2)\mu(s)^{4/3}$ and $-F'=\mu$ almost everywhere. On intervals where $F>0$, this gives
$-(F^{1/4})'\ge (7C/2)^{-3/4}/4$. Integrate up to the maximum, use the preceding upper bound at the lower level, and let that level decrease to $\max_{\partial B}u$. This proves (10).

*Proof of (11).* Choose a chronological chain $y_j$ in $Q$ generating it, so that $u_j=d(\cdot,y_j)$ increases to $d(\cdot,Q)$ on $\Sigma$. The heights tend to infinity by cofinality. The limit of a subsequence of normal maximizers gives (8) on the nonempty open trace of $I^-(\beta)$ as in §4, even without minimality. Thus $E$ contains this open subset. The exterior estimate places $E$ in a fixed ball. In fact $u_j$ is uniformly bounded outside that ball since all the shadows are in the one compact $F_Q$.

Take large $s$ and $w_j=\min(1,(u_j-s)_+)$. The support is in the fixed compact core, allowing a slightly larger ball. Equation (12) or its strict version, with the nonnegative $3/(\nu_u u)$ term included if necessary, gives
$$
 \int |Dw_j|_g+\eta\int w_j
    \le \int\kappa w_j+\frac{3}{s}|F_Q|
                  +\tfrac12|\{s<u_j<s+1\}|.
$$
Use the lower semicontinuity of total variation, first letting $j$ grow, then $s$ grow. The limiting functions in this order tend in $L^1$ to the indicator of $E$. The limsup of the last volume is bounded by the volume of $\{s\le d(\cdot,Q)\le s+1\}$, which tends to zero. This proves (11). For minimal $Q$, (8) and openness of the chronological past give $E=Q\cap\Sigma$. $\square$

The strict term in (11) has a uniform local origin. For example even equality in the critical $L^3$ threshold for $\kappa_+$ on a neighborhood of the core is incompatible with an infinite-height compact-trace past under that condition. Indeed use the isoperimetric inequality for $E$, by approximation in that neighborhood, and Hölder's inequality in (11). The strict term cannot be paid. If $\kappa$ has positive upper bound $K_*$ on the core, (11) also gives $|E|^{1/3}\ge S_B/(K_*-\eta)$ whenever the right side is defined with $K_*>\eta$. For $K_*\le\eta$ no such past is possible.

## 6. What this does and does not resolve

The finite local comparison behind (2) and the quantitative sufficient condition (9) are inequalities on actual data. In a failure analysis producing a minimal terminal past of compact trace, the branch of infinite height would force a strict **past** obstruction on every allowed modified slice under the tidal hypothesis. Among other things this excludes that branch if a single such slice admits a comparison as in §2 on a sufficiently large ball. The sign in (1) is the contraction of the past-directed outward normal $-T+N$. It gives no future trapped surface in $D(O)$.

The marked problem permits large data with past singularities. Even with the residual tidal input there is no proof here that past outer trapped regions can be removed by a small vacuum perturbation. The finite-height branch also remains. A bound on proper time to a shadow does not ensure affine existence of all the incoming generators after crossing. The remaining alternatives need additional geometric or dynamical control.

[The checks](check_terminal_jang.py) test the orientation, strict product index gain, radial separating barriers and integral constants. The elliptic compactness theorem and the nonlinear evolution are not verified by these tests.
