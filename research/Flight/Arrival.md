# Arrival times on the lifted space

Use [the space of visits](Visits.md). Write $\mathcal A$ for the lifts of the maximal marked cylinders, and define two real functions on $E$ by
$$
 u(q)=\inf t(z),\quad z\in\mathcal A,\ q\ll z,\qquad
 v(q)=\inf(-t(z)),\quad z\in\mathcal A,\ z\ll q .
$$
The paths in these definitions are in $E$. The two nonnegative travel times are $u-t$ and $v+t$. The sum
$$
 W=u+v
$$
is stationary since $u$ increases and $v$ decreases by the stationary translation parameter. On $\mathcal A$ we have $W=0$. Off $\mathcal A$ it is strictly positive by the local separation and finite speed. In every bounded time range the set $W\le R$ lies in a compact subset of $E$ for each finite $R$, by joining paths of combined duration less than $R+1$ and applying [Visits §3](Visits.md#3-compactness-lemma).

## 1. Attainment and timelike comparison

The infima are attained with causal paths, counting a constant path at a mark. This follows by the compactness lemma with [its one-sided consequence](Visits.md#4-consequence-for-paths-to-the-marks). Conversely any nonconstant causal competitor in $E$ to a mark can be approximated in duration by timelike ones with the starting point fixed and the other endpoint still on that mark. Use the deformation by a timelike field tangent to the mark at the end as in the compactness lemma, now with $a(0)=0$ and $a'\ge C(1+|a|)$, followed by short chord approximation. This is local along the compact lifted path, with the time orientation reversed for $v$. Thus minimization can be done over causal curves. The same compactness argument gives lower semicontinuity, using local boundedness of travel times. Upper semicontinuity follows by openness of timelike reachability. This proves continuity and the actual compactness of the closed sets just considered.

For $u$, a minimizing path from a point off the marks is a future null geodesic without corners. Otherwise the push-up property would make its endpoint timelike related and permit an earlier endpoint on the timelike cylinder. At its terminal point it meets the spacelike cut of the cylinder at time $u(q)$ orthogonally. Indeed any nonorthogonal motion of the terminal point along the cut can be signed to make the last short chord timelike by first variation. This is again impossible. Denote the future affine tangent by $k$. It satisfies
$$
 -g(T,k)=1 \tag{1}
$$
after a positive rescaling. At the endpoint subtract the cut-tangent part of $T$ to obtain the future timelike vector in the cylinder orthogonal to the cut and of time component one. Its pairing with $k$ gives exactly $g(T,k)$. Conservation follows since $T$ is Killing. The terminal tangent in (1) is one of the two smooth normal choices in local cut charts. These tangents and the corresponding second fundamental forms of the cuts are uniformly bounded by stationary translation and compactness. The past analog uses $-T$ and time $-t$.

## 2. Local regularity and signs

The functions $u,v$ are locally semiconcave off the marks. For $u$ fix a minimizing arc from $q$ and an interior point $z$ on an initial short chord. Vary the starting point to $q'$ and solve for a small shift $s(q')$ so that the chord from $q'$ to $\Phi^T_{s(q')}z$ is null, using the stationary flow. This is a smooth implicit equation near $q$, since the terminal variation of half the squared chord interval is a nonzero multiple of $g(k,T)=-1$. Follow that chord with the shifted remainder. Consequently $u(q')\le u(q)+s(q')$, with equality at $q$ and
$$
 ds|_q=-g(k,\cdot).
$$
This gives smooth upper supports. They have locally uniform sizes and derivative bounds. In detail, near a point off the marks the minimizing durations have a strictly positive lower and a finite upper bound. The lifted arcs stay in a compact part of $E$ by §1 and [Visits §3](Visits.md), using approximating timelike paths and bounded opposite connections. The terminal normalized affine tangents lie in a compact family by (1). In splitting time the geodesic equation for the velocity normalized to have time component one has bounded coefficients along these arcs. The logarithmic derivative of the affine time component in splitting time is bounded there by the Christoffel formula and the normalized speed bound. Hence the normalized affine tangents stay in a compact subset of the nonzero null bundle over these arcs. One may choose a common short positive affine length for the first chord in convex normal boxes, giving the uniform implicit bounds. A uniform upper Hessian bound for these supports implies local semiconcavity, by subtracting a quadratic to get local affine upper supports.

In particular both functions are locally Lipschitz there. At differentiability points the gradients of the supports coincide with the gradients of the functions. Thus almost everywhere,
$$
 \nabla u\ \text{is past null},\qquad
 \nabla v\ \text{is future null},\qquad |dW|_g^2\ge0 . \tag{2}
$$
These statements use the Lorentzian metric. The **sum** of the oppositely oriented causal covectors in (2) is spacelike or zero because both are null. The functions are locally Lipschitz up to and across a marked cylinder as well. Here it suffices to work in the single inverse neighborhood. The travel times are bounded by a constant times spatial distance to the cylinder, using short transverse timelike paths. Minimizers of such small duration stay in that neighborhood and the same terminal normalization bounds their affine tangents uniformly. The gradient bounds off the mark, together with continuity and the prescribed values on the mark, give the Lipschitz bounds by using local coordinates straightening the cylinder on its two sides.

## 3. The wave inequality

There is a common constant $C$ such that off the marks, weakly,
$$
                  \Box_g u\le C,\qquad \Box_g v\le C . \tag{3}
$$
We give details including the singular part, since a Lorentzian trace of a negative semidefinite Hessian need not have the expected sign.

Work first with $u$ in a small Gaussian time box in $E$,
$$
 g=-dr^2+h_{ij}(r,y)dy^i dy^j,\qquad d=\sqrt{\det h},\quad A^{ij}=d h^{ij}.
$$
Here $r$ is a local time coordinate, and $\partial_r$ is future timelike. It is unrelated to the integer dimension used in [Visits](Visits.md). Use a box away from the marks. The function $u$ is strictly increasing in $r$ with a local positive lower slope and bounded upper slope. Indeed at differentiability points $du(\partial_r)=-g(k,\partial_r)$ has these bounds by §2. Integrate on almost all coordinate lines then use continuity. Therefore nearby levels $u=s$ are locally uniformly Lipschitz graphs $r=b(y)$ and $\{u<s\}$ is the lower side. Each minimizing arc from that level stays on the level until its terminal cut, by optimality of every suffix. Locally each level is achronal, since a timelike relation between two points on the level would give a strictly earlier arrival from the first.

It follows that $b$ is locally semiconvex. The past cone of a point a short distance forward on a minimizing null segment gives a smooth lower support of the graph. Use the same positive short affine length and compact directions as in §2. The cones near the initial points are uniformly transverse to the timelike coordinate direction and have uniformly bounded Hessians, away from their vertices. This gives semiconvexity by adding a fixed quadratic. At a differentiability point the tangent hyperplane contains the outgoing null tangent and has no timelike vectors. Thus $f=b(y)-r$ satisfies $|df|_g^2=0$ on the graph almost everywhere and $n=\nabla f$ there is future null. At such a point
$$
                      n=e k,\qquad e=-g(T,n)>0
$$
where $k$ is the minimizing initial tangent from (1). Hence $e$ is determined by the graph and the stationary field. We do not require differentiability of $u$ at that particular level.

At almost every point $b$ has an Alexandrov expansion to second order. Use the standard semiconvex facts that the weak Hessian is a matrix of locally finite measures, its singular part is positive semidefinite, and its density and the approximate derivative of the gradient agree with the Alexandrov Hessian almost everywhere. They follow from the convex theory by a smooth quadratic correction. See [Minguzzi §§2.2–2.4](https://arxiv.org/abs/1406.5919). At these points let $\theta_n$ be the trace of $\nabla^2 f$ over an orthonormal screen of the tangent null plane. We claim
$$
                       \theta_n\ge -C e . \tag{4}
$$
This is a **finite** comparison to the terminal cylinder, proved in [Index](Index.md). It needs no lower bound for the affine length in terms of the splitting duration.

For clarity the divergence identity on the graph is
$$
      \operatorname{div}_y(A(b,y)\nabla_y b)\ \ge\ -C d(b,y)e \tag{5}
$$
as a measure. In fact its absolutely continuous density is $d\theta_n$. To check this put $Q=-1+h^{ij}b_i b_j=|df|^2_g$. The null identity on the graph gives $d_{\rm ext} Q=-Q_r\, d_{\rm ext} f$ there almost everywhere, where $d_{\rm ext}$ denotes the differential and subscripts denote partials. This uses the approximate derivative of the null identity. Thus $\nabla_n n=-Q_r n/2$ and the null-frame trace gives $\Box_g f=\theta_n-Q_r$. Since $d\Box_g f=\partial_r d+\partial_i(A^{ij}b_j)$ at fixed $r$, differentiating along the graph gives the density
$$
 d\Box_g f-\partial_r d+(\partial_r A^{ij})b_i b_j
                 =d(\Box_g f+Q_r)=d\theta_n .
$$
The singular part of the divergence is the contraction of the positive singular Hessian with $A(b,y)>0$, by the weak product rule with Lipschitz coefficients. This proves (5).

For a nonnegative smooth compactly supported test $\varphi$ in the box one has
$$
 \int_{\{r<b(y)\}}\Box_g\varphi\,d\mathrm{vol}_g
   =\int\varphi(b(y),y)\,\operatorname{div}_y(A(b,y)\nabla b).
$$
Indeed integrating in $r$ first gives the endpoint contribution
$-d\partial_r\varphi-A^{ij} b_i\partial_j\varphi$ at $r=b$, which is $-A^{ij} b_i\partial_j[\varphi(b(y),y)]$ by nullity. Integrate in $y$. One may use graph patches or clip to box walls, as the test vanishes there.

Integrate this identity over $s$ in a finite interval containing the range of $u$ on the box. On the left this gives the pairing with a constant minus $u$. On the right (5) bounds it below by $-C\int\varphi\,d\mathrm{vol}_g$. Indeed for almost every $(s,y)$ on these graphs, differentiability of $u$ and $Tu=1$ give $du=-(\partial_r u)df$ and $e\,\partial_r u=1$. Therefore $e\,ds=dr$ in the change of variables. The local bi-Lipschitz graph description justifies the almost-everywhere assertion by change of variables. This proves the first inequality in (3). Time reversal proves the other. Together they imply $\Box_g W\le 2C$ away from the marks.

In particular the energy factor at fixed arrival time is included before integrating the levels. Stationarity gives a uniform right hand side in (3) even for arcs with very large boosts relative to the local time coordinate.
