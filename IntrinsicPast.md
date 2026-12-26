# An invariant mixed integral and supremum test for terminal past sets in four-dimensional vacuum

**Paper theorem for independent audit.** The target is the question of Christodoulou, [*On the global initial value problem and the issue of singularities*, A27](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), about a dimensionless invariant integral on an indecomposable past set with relatively compact trace on the initial surface. The test below uses freely falling probes from that surface, with no stress-energy. It applies to the maximal globally hyperbolic development itself. Neither a coordinate neighborhood of the putative end nor a regular congruence at the end is assumed.

## 1. Statement

Let $(M,\mathbf g)$ be any Hausdorff second-countable smooth connected oriented and time-oriented four-dimensional maximal globally hyperbolic vacuum development with smooth spacelike Cauchy surface $\Sigma$ and future unit normal $T$ there. Use signature $(-+++)$. Let $P=I^-(P)$ be a past set, $P^+=P\cap I^+(\Sigma)$, and assume $\overline{P\cap\Sigma}$ is compact in $\Sigma$. No uniformity over the choice of $P$ is intended. Fix a length $l>0$ and an initial energy cutoff $E>1$, however close to one.

At $p\in P^+$ use the future unit hyperboloid with its ordinary invariant measure $d\nu_p$. Every velocity $v$ on it determines a timelike geodesic back to $\Sigma$ by the Cauchy property. Write $\gamma_v:[0,L_v]\to M$ with final data $(p,v)$, parametrized by proper time from $\Sigma$, and put
$$
 e(p,v)=-\mathbf g(T,\dot\gamma_v(0)),\qquad B_p=\{v:e(p,v)<E\}.
$$
All these past segments stay in $P$. In a parallel orthonormal rest frame on the segment, let $\mathcal R_v$ be the symmetric electric tidal matrix in the Jacobi equation $J''=\mathcal R_v J$. Put
$$
 A_v(s)=\int_0^s\mathcal R_v(u)\,du.
$$
The integration is **signed**, before taking a Euclidean matrix norm. Constant orthogonal changes of parallel rest frame do not affect that norm (take Hilbert–Schmidt). Define the nonnegative dimensionless quantity
$$
 \begin{split}
 \mathcal I_{l,E}(P)=\sup_{p\in P^+}\Bigg[&
 \sup_{v\in B_p}\int_0^{L_v}\big(l^{-1}+l|A_v(s)|^2\big)\,ds\\
 &+ l\int_{B_p}|A_v(L_v)|\,d\nu_p(v)\\
 &+\int_{B_p}\int_{B_p} -\mathbf g(v,w)\,d\nu_p(v)d\nu_p(w)\Bigg]. \tag{1}
 \end{split}
$$
This is a mixed supremum and integral criterion, with a reference scale. It does not assert the existence of a single spacetime density whose integral over $P$ alone detects the obstruction. Under $\mathbf g\mapsto a^2\mathbf g$ and $l\mapsto al$ for $a>0$, velocities rescale by $a^{-1}$, proper times by $a$, the parallel tidal primitive by $a^{-1}$, and (1) is unchanged. At fixed $l$ the value need not be unchanged. Its finiteness is intrinsic given the initial surface and independent of both parameters as proved below.

Use zero for an empty test. Only $T$ on the given initial surface enters. The last integral is the negative squared Lorentz norm of the vector moment of the arrival set. In particular it detects relative blueshift without an observer chosen at $p$.

**Theorem.** The following are equivalent.

1. $\mathcal I_{l,E}(P)<\infty$ for some $l>0,E>1$.
2. $P\cap J^+(\Sigma)$ has compact closure **in $M$**.
3. $\mathcal I_{l,E}(P)<\infty$ for every $l>0,E>1$.

Consequently, for an indecomposable past set meeting $I^+(\Sigma)$ with the stated trace, finiteness is equivalent to $P=I^-(p_*)$ for an actual $p_*\in M$. Every terminal indecomposable past set with that trace has infinite (1), for every energy cutoff $E>1$. This is independent of asymptotic assumptions, thus includes complete one-ended asymptotically flat vacuum data on $\mathbb R^3$.

A simpler sufficient test is bounded proper durations and bounded signed tidal primitives on those segments and bounded pairwise rapidity of arrivals at the same events. The pairwise bound puts $B_p$ in a hyperbolic ball of fixed radius, and all shorter prefixes qualify too. In particular one can instead bound the absolute line integral of the electric curvature. Neither its magnetic part, a curvature derivative nor the injectivity of a position projection of the geodesic flow is prescribed. The duration term separates infinite-time ends from local singularities. Finiteness of (1) is a criterion, not a conclusion about generic data.

The easy implication $2\Rightarrow3$ follows by compactness. The causal slab from $\Sigma$ to a compact set above it is compact by global hyperbolicity and the Cauchy property. Relative to any smooth temporal splitting on this compact slab, coordinate speeds, proper durations and boosts of the selected geodesics are bounded. For the latter integrate the logarithm of their energy in coordinate time with bounded deformation of the smooth normal and bounded lapse. Curvature is smooth on the slab. These observations also give locally compact velocity support for $e\le E$ on the whole future of $\Sigma$. The implication $3\Rightarrow1$ is immediate. For the assertion on indecomposable past sets use the usual characterization by chronological pasts of points or of future-inextendible timelike curves. In the latter case the generating curve is itself in $P$ and cannot be future imprisoned in a compact set by strong causality. The past of a point has compact future slab above the initial surface.

Hereafter assume 1 and use $l$ as unit of length.

## 2. Reconstructing a smooth observer through caustics

For the backwards hit map of a selected velocity use horizontal and vertical derivatives on the mass shell, horizontal with respect to the spacetime Levi-Civita connection. Work in the rest frame of $v$ at the final point, using positive metric $G_v=\mathbf g+2v^\flat\otimes v^\flat$. We claim
$$
 |d_{\rm vert} e|\le C,\qquad |d_{\rm hor}e|_{G_v}\le C(1+|A_v(L_v)|),\qquad v\in B_p . \tag{2}
$$
Append the free time component to the Jacobi equation by a zero row and column in $\mathcal R$ and $A$. With $Z=J'-AJ$ the first-order equations are
$$
 J'=AJ+Z,\qquad Z'=-AZ-A^2J .
$$
The duration and first integral of (1) give a uniform $L^1$ bound on all the coefficients by Cauchy-Schwarz. Forward transfer from initial $(J,J')$ therefore has uniformly bounded position row blocks $D,F$, and derivative blocks $D',F'$ bounded by $C(1+|A(L_v)|)$. The transfer is symplectic for the ordinary Euclidean Wronskian in these parallel components, since the tidal matrix is symmetric and the time line decouples. Its inverse at fixed duration is
$$
 \begin{pmatrix}(F')^t&-F^t\\-(D')^t&D^t\end{pmatrix}.
$$
In particular a pure final velocity variation costs only the uniformly bounded position blocks. Moving the initial hit to $\Sigma$ adds a multiple of the initial velocity to the position variation and leaves the covariant velocity variation unchanged. The projection along this velocity onto $T\Sigma$ is uniformly bounded since $1\le e<E$. Differentiating the energy at the initial end now gives (2) by the smoothness of $T$ on the compact trace. No inversion of a position block was used.

Choose $1<E_1<E$. Every point in $P^+$ has a maximizing timelike segment from $\Sigma$, normal initially, by global hyperbolicity, compactness of the past shadow and first variation. In particular there is a velocity with $e=1$. By (2) a fixed hyperbolic ball around **any** velocity with $e\le E_1$ lies in $B_p$. For example take $r=(E-E_1)/(2+2C)$ with $C$ from the vertical bound. Integrate along a hyperbolic radius up to the first possible contact with $e=E$. Thus the last term in (1) puts all velocities with $e\le E_1$ in a ball of uniformly bounded diameter. Indeed two balls of fixed small radius around such velocities contribute at least the product of their volumes times $\cosh(d-2r)$ for center distance $d>2r$ and ball radius $r$. Thus the diameter is bounded by $2r+\operatorname{arcosh}(\max(1,\mathcal I_{1,E}/V_r^2))$, where $V_r$ is hyperbolic ball volume. All estimates also hold for arbitrarily many returning streams.

Take a smooth nonnegative cutoff $\phi$ equal to one near 1 and supported on energies below $E_1$. Define on the entire future, up to and including $\Sigma$,
$$
 Y(p)=\int v\,\phi(e(p,v))\,d\nu_p(v),\qquad
 X=Y/\sqrt{-\mathbf g(Y,Y)},\qquad G=\mathbf g+2X^\flat\otimes X^\flat .
$$
The hit map is smooth by geodesic flow and transversality and the integrals are smooth by local compact support. At the initial surface use the same construction on a two-sided collar, taking the signed hit time. For events to the past the geodesic is followed forward to the hit. Transversality and the compact slab bound with time reversed give smoothness and locally compact velocity support there as well. Maximizers give $Y$ future timelike everywhere on the future, and $X=T$ on $\Sigma$. On $P^+$ its denominator is bounded below by the mass of a fixed ball near a normal arrival, using (2) again. More precisely if $\phi=1$ on $[1,1+\sigma]$, use radius $\min(r,\sigma/(2+2C))$ and $-\mathbf g(v,w)\ge1$ for future unit velocities. All supported velocities have uniformly bounded boost relative to $X$, by the diameter bound and convexity of the future cone. Horizontal differentiation of $Y$ differentiates only the weight, since parallel transport preserves the measure. The second integral in (1) and (2) give
$$
 \sup_{P^+}|\nabla X|_G<\infty . \tag{3}
$$
This is why no uniform bound on the final primitive in individual directions is needed.

## 3. Clocks and labels obtained from the test

Use $X$-flow coordinates $(s,y)$ from $\Sigma$, $s$ proper time, $y$ the initial label. They are global on the future with a possibly different upper limit on each line. Indeed a maximal backwards line must reach $\Sigma$ by the Cauchy property and smoothness up to $\Sigma$, and uniqueness and transversality give the diffeomorphism on its open flow domain (relative to $s\ge0$). Write $K=P\cap\Sigma$. On $P\cap J^+(\Sigma)$ the domain is
$$
 \Omega=\{y\in K,\ 0\le s<S(y)\}
$$
by past saturation. The function $t(p)=d(\Sigma,p)$, the Lorentzian time separation, is bounded by (1), since a maximizing normal qualifies. Thus $s\le t\le C$. In product norms using a fixed smooth background metric on the labels we have on $\Omega$
$$
 c(ds^2+|dy|^2)\le G\le C(ds^2+|dy|^2). \tag{4}
$$
Indeed label variations commute with $X$, so their covariant derivatives along it equal $\nabla_JX$. The same linear equation holds for $X$ itself. Differentiating the $G$-norm of an arbitrary constant combination costs at most $C|\nabla X|_G$ times its norm, giving both bounds from the initial slice. Hence any tangent with $ds>C_0|dy|$ is future timelike for a uniform $C_0$.

The zero extension of $S$ off $K$ is Lipschitz locally with uniform constants in a finite atlas near $\overline K$. From any $(s,y)$ in the domain move backward with $-ds>C_0 |dy|$ to a neighboring label, provided the height stays positive. Such a path cannot fail en route. Until a proposed exit it lies in the compact causal past slab of its start, and has a limit there by the causal curve limit property or bounded speeds in a smooth temporal splitting of that compact slab. This limit belongs to $P$ by past saturation, and the smooth inverse flow coordinates there give continuation if the path has not finished. Letting $s$ tend to $S(y)$ gives $S(y')\ge S(y)-C_0 d(y,y')$ when the right side is positive, with the distance taken locally and the constant enlarged for coordinates. This also deals with $y'\notin K$.

We use $t$ for estimates, without differentiating it twice. The separation function is locally Lipschitz on $I^+(\Sigma)$ and smooth in a collar of each compact initial patch. To recall the local argument, near a fixed future point all maximizing normals have final velocities in a compact set by the compact slab argument in §1. Truncate each just before arrival within a convex neighborhood. Its length up to truncation plus the smooth timelike distance of the last short segment gives a lower support, with differential $-\dot\gamma^\flat$ at contact. The last proper duration can be fixed locally small, and the supports have locally uniformly bounded gradients on a common smaller neighborhood by compactness. Comparing from both endpoints proves local Lipschitz regularity. The usual local normal collar is valid at the base since for points tending to a point of $\Sigma$ the entire maximizing segments shrink there by causal compactness and acausality.

At differentiability points the differential of $t$ is the normal-arrival covector. All such arrivals have bounded boost relative to $X$ by §2. Hence $|dt|_G\le C$ almost everywhere on $\Omega$ and
$$
 t(q)-t(p)\ \ge\ c\,\operatorname{length}_G(\alpha) \tag{5}
$$
for every future causal arc $\alpha$ from $p$ to $q$ in the slab. The latter holds even on arcs of nondifferentiability, by the lower support above at almost every parameter where the arc and its composed time are differentiable. The same lower bound holds on $\overline{P\cap J^+(\Sigma)}$ **inside $M$**. At each such future point a maximizing normal of bounded final boost is obtained by a limit from $P^+$, by compactness in a local past slab and continuity of the separation. At the initial surface use the collar.

Thus $(t,y)$ are locally bi-Lipschitz coordinates on $\Omega$, with uniform differential bounds in both directions. Indeed along each $X$-line $t$ grows at least as fast as $s$ by the length definition and at most $C$ times as fast by the local gradient bound, which gives ordinary Lipschitz bounds on small coordinate boxes. In particular $\partial_t s\ge c$ along fixed labels and the spatial Lipschitz bound on $s(t,y)$ is uniform locally. For $|dy/dt|\le c_1$ sufficiently small the lifted future paths are timelike, by the same two separate difference inequalities, even on the exceptional set of the coordinate change. Every small straight cone
$$
 (t-v,y+vz),\quad 0\le v\le r,\quad |z|\le c_1,\quad r\le t
 \tag{6}
$$
from a point of $P^+$ is therefore defined back to the indicated depth, for $r$ within a fixed chart margin. Use the same backwards compactness argument as for $S$. In particular it remains within any past slab containing the point. A finite atlas with smaller subcharts covering $\overline K$ suffices. In these coordinates spacetime volume is comparable to $dt\,dy$, and the constant-time flux densities below are comparable to the corresponding squared tensor norms times $dy$. For the latter use the future unit arrival normal at almost every differentiability point and bounded boosts. All slice assertions at this stage can be taken for almost every time.

## 4. Vacuum regularity on arbitrary past slabs

Fix $q\in P^+$ and use the compact slab $D=J^-(q)\cap J^+(\Sigma)$. Every constant below is independent of $q$. Put $W=\mathrm{Rm}(\mathbf g)$, $F_j=|\nabla^jW|_G$ for spacetime covariant derivatives and $w_j(t)$ the square root of their Maxwell energy flux on $D_t$. Specifically use a curvature pair as a two-form, contract the remaining slots by $G^{-1}$ and use the multiplier $X$. Then
$$
 w_j(t)^2\asymp\int_{D_t}F_j^2\,dy,\qquad
 w_j(t)^2\le C_j+C_j\int_{D\cap\{t'\le t\}}\!
 \left(F_j^2+F_j\sum_{i+k=j-1}F_iF_k\right)d\mu_{\mathbf g}. \tag{7}
$$
The $dy$ integral denotes background label measure. To verify (7), polarize the Maxwell tensor $S_{ab}=H_{ac}H_b{}^c-\mathbf g_{ab}H_{cd}H^{cd}/4$ in the spectator contraction. Its current $-S^a{}_b X^b$ is future causal by the electric and magnetic formula. Its density is coercive for the bounded boosts. Derivatives on $G$ and $X$ are bounded by (3). The divergence and exterior derivative of the curvature pair vanish at rank zero by vacuum Bianchi. Commutation gives products of the displayed ranks by the Ricci identity. Thus the divergence has the indicated absolute bound. To see the boundary terms jointly, write $J$ for this future causal current. Use a smooth nondecreasing $\chi$ equal to zero below 1 and one above 2. For $h>0$ let $\chi_h(p)=\chi(d(p,q)/h)$ with Lorentzian distance zero outside $I^-(q)$. This is locally Lipschitz, since it is constant near the zero set and distance is locally Lipschitz at timelike separation, by the same short-segment argument as in §3. Its support in the future of $\Sigma$ is compact. We have $d\chi_h(J)\le0$ almost everywhere by the reverse triangle inequality. Apply the divergence formula above the initial surface to the product of $\chi_h J$ with a decreasing Lipschitz approximation to $\mathbf1_{\{t'<t\}}$, denoted by $a(t')$. The initial flux is uniformly bounded on the compact trace. The sign of the lateral term gives
$$
 \int -a'(t')\chi_h\,dt'(J)\,d\mu_{\mathbf g}
       \le C_j+\int a(t')\chi_h\,|\operatorname{div}J|\,d\mu_{\mathbf g}.
$$
These compactly supported Lipschitz products permit the ordinary weak divergence formula by local smoothing. If $d\mu_{\mathbf g}=m(s,y)\,ds\,dy$, changing along each label by $s\mapsto t'$ gives the slice integrand
$$
  \chi_h\,dt'(J)\,m(s,y)/\partial_s t'
$$
against $dy$, for almost every $t'$. This uses only the bi-Lipschitz change of variables, Rademacher and Fubini. Here $1\le\partial_s t'\le C$, $c\le m\le C$ by (4), and $dt'(J)\asymp F_j^2$ at differentiability points by the bounded boost. First pass to sharp time by one-dimensional differentiation for a countable sequence $h\downarrow0$, then let $h\downarrow0$. The achronal boundary of $I^-(q)$ has zero spacetime volume and hence zero slice measure almost everywhere. This proves (7) with the indicated comparable flux.

The key point is a **one-sided spacetime interpolation bound**
$$
 \int_{D\cap\{t'\le t\}} F_0^4
 \ \le C\left(1+\int_{D\cap\{t'\le t\}} F_1^2\right). \tag{8}
$$
It makes no assumption on the size, interior radius or smoothness of the future sections of $D$. We supply the proof.
For (8) only, use the **smooth** flow coordinates $x=(s,y)$ with $t(x)\le t$ in $D$. Take a finite label atlas with smaller subcharts covering the compact initial trace closure and a uniform coordinate margin between each smaller and larger chart. For a fixed $s_0>0$ small, points with $s<2s_0$ lie in a compact smooth initial flow collar. Else use, for $0<r\le r_0<s_0$, the paths
$$
           (s-v,y+vz),\qquad 0\le v\le r,\quad |z|\le c_2 .
$$
Fix $c_2>0$ small from (4) and $r_0c_2$ smaller than the chart margin. The paths are past timelike for positive depth and exist by §3. They stay in $D$ below the time cutoff by (5), independently of $q$ and $t$. For use with a final cutoff $t$ extend $F_1$ by zero from the given coordinate patch of $D\cap\{t'\le t\}$ and let $M_1(x)$ be its Euclidean four-dimensional centered maximal function. Write $\langle\cdot\rangle_r$ for averaging with nonnegative weight of mass one in spacetime volume on a box of size proportional to $r$ strictly inside this flow cone, where $r/2<v<3r/4$. Scale and translate a fixed nonzero nonnegative smooth bump in $(s,y)$. Its normalizing volume integral lies between $cr^4$ and $Cr^4$ by (4). Thus the weight is bounded by $Cr^{-4}$ with derivative in $G$ bounded by $Cr^{-5}$.

Along these flow lines with varying labels, $|dF_0/dv|\le C(F_1+F_0)$ by (3)–(4) and metric compatibility, with the norm inequality at zeros. Gronwall in either direction and averaging give
$$
 F_0(x)\le C\langle F_0\rangle_r+C r M_1(x),\qquad
 \langle F_0\rangle_r\le C F_0(x)+C r M_1(x). \tag{9}
$$
Indeed after averaging the line integrals the Jacobian for an intermediate depth $u$ costs $u^{-3}$. The contribution from $2^{-j-1}r<u<2^{-j}r$ is at most $C2^{-j}r M_1(x)$ since the enlarged integration box is in a comparable centered ball.

Set $B_{abc}=W_{abcd}X^d$. Its norm in $G$ is equivalent to $F_0$. Indeed in an $X$ frame the time components determine the purely spatial algebraic curvature tensor by vacuum Ricci flatness and the three-dimensional algebraic Ricci formula. Up to sign, $B$ is the curl of $\nabla X^\flat$ in the first pair. Test the identity with the weight above times $B$ raised by $G^{-1}$. Integration by parts and (3) give
$$
 \langle F_0^2\rangle_r
 \le C\big[(r^{-1}+1)(F_0(x)+rM_1(x))+M_1(x)\big]. \tag{10}
$$
For the derivative of the weight use also the second bound in (9) for the normalized **unweighted** box. The derivative of the raised tensor costs $C(F_1+F_0)$. There is no boundary contribution since the box is strictly timelike below $x$. Applying (9), Jensen and Young to (10), for $r_0\le1$ we obtain
$$
 F_0(x)^2\le C\big(r^{-2}+M_1(x)+r^2 M_1(x)^2\big).
$$
Take $r=\min(r_0,(1+M_1(x))^{-1/2})$. The strong $L^2$ maximal inequality gives (8) on summing the finite atlas, since total volume is uniformly bounded by (4), the compact trace and the duration bound. This use of vacuum and of a past **spacetime** box avoids a second fundamental form bound on the cut itself.

By (7) at rank zero, $w_0$ is uniformly bounded. At rank one absorb $F_1 F_0^2$ by a sum of squares, apply (8) and use Gronwall in $t$, which has bounded range. This bounds $w_1$ uniformly. Return now to $(t,y)$ and the lines (6). To continue use the estimate on $D$
$$
 F_i(t,y)\le C_i\operatorname*{ess\,sup}_{t-r<u<t}
 \sum_{j=0}^2 r^{j-3/2} w_{i+j}(u) \tag{11}
$$
above the initial collar, with any fixed sufficiently small $r$. To prove it, integrate the scalar inequality along (6) from a depth $v\in[r/2,r]$ and apply the same estimate to $F_{i+1}$ at intermediate points using the same line back to depth $v$. The two terminal terms are $F_i(v)$ and $r F_{i+1}(v)$ in line notation, and the last term is bounded by $C\int_0^v u F_{i+2}(u)\,du$. Average over directions and terminal depths. Slice Cauchy-Schwarz costs $C u^{-3/2}$, integrable with the factor $u$ in the last term. This proves (11), also at the slab tip by the same paths.

For $j\ge2$ every product in (7) has a smaller index $i\le (j-1)/2$ with $i+2\le j$. If all earlier fluxes are bounded, (11) bounds that factor by $C_j(1+\operatorname*{ess\,sup}_{u\le t'} w_j(u))$ on each slice. The other factor has bounded $L^2$. Consequently the running essential supremum of $w_j^2$ satisfies an ordinary Gronwall estimate by (7). It is finite before the estimate for each fixed compact slab. Induction and a final use of (11) give
$$
 \sup_{P^+}|\nabla^j W|_G<\infty\qquad\text{for each }j\ge0. \tag{12}
$$
Indeed $q$ was arbitrary. Neither a regular optical function nor a uniform coordinate footprint of a future section was used.

## 5. Smooth bounds in fixed labels

All spacetime covariant derivatives of $X$ are now bounded in $G$ on $P^+$. Here are details since (3) alone does not give higher derivatives. At a terminal event use Riemann normal coordinates with time axis $X(p)$ and the frame radially parallel from that event only to define jets there. No common coordinate radius is needed. The frame and metric jets at the center have bounds from (12). For example the differential of the exponential at $v$ on a vector $w$ is the value at 1 of the Jacobi field with initial values $0,w$ along $\exp_p(\tau v)$. In a parallel frame the degree $k+2$ Taylor term of the Jacobi coefficient in $v$ is obtained by inserting two $v$'s in $\tau^k\nabla_v^k W(p)/k!$ with the appropriate sign. Integrating the Jacobi system successively in each degree gives uniform bounds for the jets of the coordinate basis in this frame, hence of its inverse frame and of the metric. This uses only Taylor jets at zero. In this frame integrate over fixed numerical velocity components. At the center all components in the support of the weight or its derivatives are in a uniformly bounded ball. Parallel frames comoving with any such backward ray stay bounded relative to $G$ throughout it, since each prefix is selected and has energy at the initial surface below $E_1$. The relative boost is bounded by §2, including the initial end.

Differentiate the geodesic equations with respect to the terminal event at fixed duration and terminal velocity components. The first variation and its derivative solve the Jacobi system. At each higher order commute parameter derivatives past the derivative in proper time using $[\nabla_s,\nabla_a]=W(\partial_s\gamma,\partial_a\gamma)$ and $\nabla_a\partial_s\gamma=\nabla_s\partial_a\gamma$. The highest variation and its first derivative occur linearly in the Jacobi system. Remaining terms are sums of contractions of covariant curvature derivatives with lower variations and their first time derivatives. Initial jets at the terminal event are bounded in the chosen frames, so (12), bounded duration and induction give uniform bounds of every fixed order. Additional proper-time derivatives follow by the same equations. Correct the duration using a fixed smooth defining time for $\Sigma$ near the compact trace with unit normal differential there. The time derivative at the hit has magnitude at least one. In each positive order $k$ the derivative of the composite defining-time equation has a single term with the $k$-th derivative of the hit duration, multiplied by this nonzero slope. The remaining terms use bounded mixed variations, derivatives of the defining time on the compact trace and lower duration derivatives only. Thus all hit jets are uniformly bounded by induction. This proves bounds on all derivatives of the integrand in §2 at the center. Differentiation under the integral is local by local compact support, and the nonzero jets there have the uniform velocity support already noted. Normalization preserves the estimates.

In $(s,y)$ differentiate the system $\nabla_X J=\nabla_J X$ for commuting coordinate fields. Each new order of covariant variations along the flow solves a linear equation with bounded coefficients and lower-order sources by the commutator formula and the estimates just proved. Initial values on the compact trace are bounded. Thus all ordinary coordinate derivatives of the metric in $\Omega$ are uniformly bounded. Near a positive-height top point the Lipschitz subgraph is locally quasiconvex, by descending a distance controlled by separation before joining horizontally. Each jet extends continuously to the closed subgraph and has the Whitney remainders there, by iterated integration along these paths. For instance subtract the Taylor polynomial at one endpoint and integrate from the highest derivative downward, using the modulus of continuity of that highest derivative on a ball of radius a fixed multiple of separation. The smooth Whitney extension theorem gives a smooth metric across any such point, in local coordinates. Nondegeneracy and time orientation follow from (4) and the unit timelike coordinate vector. This auxiliary metric is only a device for forming a normal cone. No field equation outside the subgraph is being assumed.

## 6. The earliest missing point

Let $\mathcal O$ be the full open domain of the $X$ flow from $\Sigma$, relative to $s\ge0$. It contains a uniform collar over the compact trace. Write $\Phi$ for the flow map. In particular $\Phi(\mathcal O)=J^+(\Sigma)$, including points outside the selected past. The compact-slab construction in §2 defines the smooth field on this entire future, and each maximal backwards timelike flow line must reach $\Sigma$ by the Cauchy property. No bound on derivatives outside the chosen past is needed for this equality. The set $\overline\Omega$ in product coordinates is compact by the bounds in §3. Every point of $\overline\Omega\cap\mathcal O$ corresponds to an actual point of $\overline{P\cap J^+(\Sigma)}$ in $M$, and conversely, by the ambient flow diffeomorphism. The order of these operations matters. For example in Minkowski space with $\Sigma=\{t=0\}$ take $P$ to be the union of the chronological pasts of $(0,10e_1)$ and $(1,0)$. The first vertex is in $\overline P\cap\Sigma$ but cannot be approached from $P$ at nonnegative times. The set
$$
 Z=\overline\Omega\setminus\mathcal O
$$
is compact and lies on the positive-height upper graph. The clock $t$ extends continuously to $\overline\Omega$ by the uniformly bounded differential in §3 and local quasiconvexity at positive heights, and by smoothness at the initial collar. Suppose $Z$ is nonempty and take $z_*\in Z$ of minimum extended $t$.

Use the auxiliary smooth metric of §5 near $z_*$. Its local chronological past of that point in a small convex normal neighborhood is contained in $\Omega$. Indeed a timelike path to $z_*$ can have its final point moved slightly down the vertical line into $\Omega$ while keeping the same initial point, by openness. Follow it backwards from there. Until a possible first exit the image stays in the compact causal slab of the moved point, so as in §3 has a limit in $P$ with flow coordinates given by the path. The height stays positive throughout the small neighborhood. The limit therefore belongs to $\Omega$, precluding exit. This proves the assertion, hence the local closed past cone is contained in $\overline\Omega$.

All points of that cone except $z_*$ have strictly smaller extended $t$. For timelike radial segments use (5) up to the final limit and the uniform comparison (4), giving a lower time difference proportional to coordinate separation. Approximate null radial segments by timelike ones and use continuity. Minimality therefore puts **the entire punctured closed cone** in $\mathcal O$. This step allows a priori for other missing points of the upper graph, even for a whole characteristic portion.

Use exponential coordinates $(z^0,z')$ of the auxiliary metric at $z_*$ with future unit time axis, choosing the spatial frame so the chart is oriented. On
$$
 -\delta\le z^0<0,\qquad |z'|\le-z^0
$$
there is a single chart. Use the intersection of the auxiliary normal neighborhood with $\mathcal O$ at positive heights, mapping into $M$ by the actual flow diffeomorphism. Orient the frame to agree with this chart's induced orientation from $M$. The metric agrees with the auxiliary metric on the cone itself, including its jets on the mantle by continuity from the interior. For small $\delta$ it is close in these coordinates to the Minkowski metric, with the same future direction by the timelike flow vector. Thus the spatial metric is positive with uniform two-sided comparison, the positive lapse and its reciprocal and the shift are bounded and the ADM normal is future. The derivative of that normal is bounded by the smooth auxiliary jets. On the mantle the past null radial vector $Z=z^a\partial_a$ satisfies by the Gauss lemma
$$
     0\le\mathbf g(Z,V)
       =|z'|\left(V^0+\frac{z'}{|z'|}\cdot V'\right)
$$
for every future causal $V$. This is precisely the required lateral outflow. The base and some spacelike margin lie in $I^+(\Sigma)$ by positive flow height and compactness of the disk in the open chart. On the added margin use the smooth actual metric $\Phi^*\mathbf g$ on $\mathcal O$ and openness of spacelikeness and the temporal condition at the compact disk. No equality with the auxiliary metric outside $\overline\Omega$ is used. The ADM and deformation estimates and the lateral outflow calculation are required only on the cone itself.

We check **ambient acausality**, since chart acausality by itself would be insufficient. Any ambient causal path between points of the closed base disk stays in $\overline{P^+}$ by backwards saturation of $\overline P$ within $I^+(\Sigma)$. To see this saturation, strictly earlier points are in $P$ by approximation, and causal predecessors are limits of strictly earlier points. The path also stays above the initial surface. Its $G$ length is bounded by $C$ times the difference of the two $t$ values by (5). The formula for (4) persists on regular closure points. As $\delta\downarrow0$ this length tends uniformly to zero, so its flow coordinates remain in the fixed normal neighborhood, where $z^0$ is temporal on the regular closure. Thus there is no such nonconstant path. A small open margin in the same slice is acausal too. Otherwise causal pairs on shrinking margins limit to a pair of the compact disk by closedness of the causal relation. Distinct limits contradict acausality, and equal limits are excluded by a causally convex neighborhood where the slice is spacelike with temporal coordinate. Here one first fixes a sufficiently small positive $\delta$. Take a closed Euclidean disk of radius $\delta+\delta_{\rm base}$, $\delta_{\rm base}>0$, inside this open acausal margin in the same chart and above $\Sigma$.

Apply [the local shrinking vacuum end continuation theorem, Truth Mines #993](https://github.com/tomato414941/truth-mines/pull/993), declaration **shrinking_vacuum_end_continuation**, to this last cone in the actual development. For clarity the result used says that an embedded punctured closed cone of this coordinate form with bounded lapse and reciprocal, bounded shift, spatial metric uniformly equivalent to Euclidean, causal outflow on the mantle and acausal base margin above $\Sigma$ has a common interior endpoint in the smooth maximal vacuum development if the upper logarithmic mean square of remaining time times the maximum covariant derivative of the slice normal is sufficiently small (depending on the comparison constants). Here that mean is zero by the smooth auxiliary bounds. This invocation is only at a regular punctured cone obtained *after* the invariant estimates. It does not presume such a chart at a terminal past set.

The vertical flow line below $z_*$ is future timelike through the auxiliary tip, so its final portion is strictly inside the cone. Its image consequently has a limit in $M$. Smoothness of the globally defined $X$ at that point extends the flow there. This contradicts $z_*\notin\mathcal O$. Hence $Z$ is empty and compactness of the image of $\overline\Omega$ proves 2.

## 7. Failure tests, use and comparison

* **The velocity moment cannot simply be dropped.** Take the flat vacuum metric
$$
 -d\tau^2+\tau^2d\theta^2+dy^2+dz^2
$$
on $(0,\infty)\times\mathbb T^3$ with $\theta$ of period $b>0$, future towards decreasing $\tau$, initial surface $\tau=1$. Take the past of an observer of constant spatial labels ending at $\tau=0$. This is a terminal past set with compact trace. Every segment in (1) has duration at most one and $A=0$. For conserved momenta $(p_\theta,p_\perp)$ in a small fixed ball about zero the initial inequality $e<E$ holds. At any event the arrival spatial momenta in the orthonormal frame are $(p_\theta/\tau,p_\perp)$, with arbitrary initial positions allowed. The two regions $a<\pm p_\theta<2a$, $|p_\perp|<a$ for small fixed $a>0$ both have hyperbolic measure bounded below, by $d^3v_{\rm sp}/v^0$. Their mutual energy is at least $c_a/\tau^2$. Thus (1) diverges as required.
* **Maximality in this example.** The displayed product is globally hyperbolic by bounded speeds on proper strips. In any larger Cauchy development a new point off the initial surface would be reached by a maximizing timelike normal from that compact surface, with either time orientation. Past normals exist for all durations. A new future point would require at least one normal extending to $\tau=0$ in the larger smooth manifold. This is impossible. Along that normal the frame $\partial_\tau,\tau^{-1}\partial_\theta,\partial_y,\partial_z$ is parallel. Take a fixed smooth coordinate chart at its proposed endpoint. A full $\theta$ circle at fixed small $\tau$ starting on that normal stays in this chart with coordinate length $O(\tau)$. Indeed the first two frame vectors interchange under covariant differentiation in $\theta$, and the tangent is $\tau$ times the second. Thus their coordinate norms, initially bounded, satisfy the upper inequality $B'\le C B+C\tau B^2$, so on $[0,b]$ they are bounded and the displacement is small by a first-exit argument. Holonomy around this shrinking loop must tend to identity by the smooth connection. Yet it is a boost of rapidity $b$ in the parallel initial frame, a contradiction. The initial frame and its inverse are uniformly bounded there. This verifies maximality, not just incompleteness of the displayed chart.
* **Infinite duration.** In the complete flat product of time with a static flat three-torus, $P=M$ is a terminal past set with compact trace. The velocity support is a fixed ball and all tidal terms vanish. Dropping the duration term would include this end. Timelike completeness implies Cauchy maximality by the same normal argument. These two compact examples test the general theorem. They are not proposed as one-ended asymptotically flat data.
* **Tidal term.** Along a comoving normal of the contracting vacuum Kasner solution with exponents $(-1/3,2/3,2/3)$ the entries are $p_i(p_i-1)\tau^{-2}$ up to an overall sign. The integrated matrix grows as $1/\tau$ and its squared integral diverges. This is a direct test of one obstruction, with no independence assertion concerning the other terms. At regular events of arbitrary nonflat asymptotically flat developments, past sets of points give finite tests by §1.
* **Why the initial energy cut matters.** At a fixed point, allowing every unit timelike velocity already gives infinite hyperbolic volume, even in Minkowski space. Taking only normal initial velocities would instead give no open velocity patch for the construction in §2. The assertion holds for every fixed $E>1$ and the constants may deteriorate as $E\downarrow1$.

For comparison, [Rácz, arXiv:0803.0648, Theorem 4.2](https://arxiv.org/abs/0803.0648) uses a synchronized neighborhood, curvature derivative bounds and exclusions including topological singularities for a local metric extension. [Rácz, arXiv:2301.00572, Theorem 3](https://arxiv.org/abs/2301.00572) assumes locally algebraically non-special geometry and bounds involving frame drag and transverse derivatives for an extension with lower regularity. [Parlongue, arXiv:1107.0473, Theorem 3.5.1](https://arxiv.org/abs/1107.0473) uses time-harmonic slicing, integral normal deformation and survival of a nonempty open set. The assumptions here concern all geodesics of a fixed finite initial speed range over the past set, so there is no assertion of weakening every hypothesis of a single-geodesic theorem. The comparison is the different conclusion and the absence of preassigned end charts, smooth surviving congruence and pointwise curvature or derivative assumptions. The previously proved shrinking-window theorem is used only in §6, with a bounded normal derivative there. The new steps get to that regime from (1) on an arbitrary past set.

The obstruction concerns actual terminal pasts, not just divergence of a chosen slicing. In the problem of trapped surfaces in every neighborhood of the initial footprint of a terminal past [Luk, ICM survey, §4.4, Conjecture 4.8](https://web.stanford.edu/~jluk/ICMcorrected.pdf), it remains to relate divergence of (1) to focusing or instability. In particular divergence by relative blueshift can occur with identically zero local curvature in the compact example. The theorem does not supply a direction of perturbation in the asymptotically flat constraint manifold and is not a genericity theorem.
