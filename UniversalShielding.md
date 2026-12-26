# Preserving arbitrary compact vacuum data inside stable one-ended black hole exteriors

**Paper argument for audit.** The two topologies in the conclusion are different. The claim is an exact realization theorem for compact restrictions of a set **open in the specified weighted topology**. It does not prove density in that weighted topology. It uses no symmetry of the protected data.

## Statement

On $\mathbb R^3$ let $\mathcal D$ denote smooth complete vacuum initial data $(g,k)$ with all the seminorms
$$
 p_m(g-I,k)=\sum_{j=0}^m\left(\sup \rho^{1+j}|\partial^j(g-I)|+\sup \rho^{2+j}|\partial^j k|\right)
 <\infty \tag{1}
$$
for $\rho\ge1$ smooth equal to $|x|$ near infinity. Use the relative topology defined by these seminorms on differences. There is only **one** end. Let $\mathcal C$ be the subset for which the maximal globally hyperbolic vacuum development has both a smooth closed future trapped surface in the future of the initial slice and complete future null infinity in [Christodoulou's sense, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). In particular the condition on affine length is on the actual incoming dependence boundary, normalized by $T-N$ on the initial rim.

**Theorem.** Fix $M>0$ and $0<|a|<M$, and a compact set $K\subset\mathbb R^3$. For every $d\in\mathcal D$ there is $d'\in\operatorname{int}_{(1)}\mathcal C$ agreeing with $d$ on a neighborhood of $K$ and agreeing exactly with the chosen Kerr bridge data on the observed end, across the bifurcation sphere and as far down the other end as any prescribed finite distance. The oriented spin axis can be prescribed. The initial exterior parameters are independent of $d$ and $K$. The trapped surface persists under small perturbations on a fixed bounded part of the bridge. The test surfaces for infinity can be chosen in a development whose past avoids the protected compact data, also under the indicated perturbations.

More precisely there is a fixed finite bridge region on the far side and a full half-bridge on the observed side such that sufficient closeness **there alone** in a finite number of the norms in (1), expressed in the bridge coordinates, puts the data in $\mathcal C$. No estimate is required on the other side of that region. The smallness can depend on the Kerr center and fixed region. Any finite number of arbitrary compact pieces of one-ended data may be prescribed simultaneously in disjoint embedded balls on the compact side. The compact-side volume can be made arbitrarily large for fixed exterior parameters and prescriptions.

Consequently, for every compact $K$,
$$
 \{d'|_K:d'\in\operatorname{int}_{(1)}\mathcal C\}
       =\{d|_K:d\in\mathcal D\}. \tag{2}
$$
In particular the interior is dense for **smooth convergence on compact sets**. This says nothing about smallness on the intervening annuli in (1). Even the mass in the construction can be sent to zero while keeping an arbitrary sequence of increasingly large compact restrictions. This last assertion concerns agreement at the constructed centers, not the mass of every element of their neighborhoods.

### Dependencies and comparisons

* The constraint construction uses [Mao–Oh–Tao, arXiv:2308.13031, Theorem 1.7 and Remark 1.9](https://arxiv.org/abs/2308.13031), twice or more with different **inner** data. For comparison, [Hintz, arXiv:2210.13960, Theorem 1.2](https://arxiv.org/abs/2210.13960) gives local convergence to a scaled, polyhomogeneous inserted datum in a gluing with a generic host. The construction here preserves the arbitrary compact data **exactly**, has no KID condition on them, and fixes independently the mass and angular momentum seen at infinity. The seed uses the small-first-eigenvalue idea of Beig–Ó Murchadha (1991). Compare also [Anderson–Corvino–Pasqualotto, arXiv:2301.08238](https://arxiv.org/abs/2301.08238) for scalar-flat constructions with Schwarzschild regions.
* The proof of the affine conclusion uses [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2), and a far-region argument given below. **At the constructed centers**, exact Kerr suffices without nonlinear Kerr stability, also for $a=0$. For the **open-set** assertion we use the estimates and existence results of the September 23, 2026 preprint *Quantitative Near-Kerr Evolution and Generic C² Future Inextendibility*, here denoted [QK], from the near-Kerr series 264, in the text at revision 0a7d702ba75db81ba09de7600adeefcd637588c1. The precise inputs are Propositions 6.4, 8.2, D.1, Lemmas 3.1, 6.1, 8.1, and (6.1), (6.11)–(6.12). These are external paper inputs. No independent verification of its full stability proof is claimed. We do **not** infer a weak censorship result from a strong censorship result. The distinction matters since [Hintz, arXiv:2606.28253](https://arxiv.org/abs/2606.28253) and [Szeftel, arXiv:2609.40068, (1.4)](https://arxiv.org/abs/2609.40068) have extra asymptotic restrictions. Merely keeping the initial exterior exactly Kerr would not give an open set for (1).
* This prescribes an existing bridge, not formation from an initially horizon-free slice. No inference concerning the subextremal characteristic gluing problem of Kehle–Unger is intended.

## 1. Several gluing regions with the same sign of energy jump

Let $Y_0$ be a complete two-ended Kerr bridge with its future orientation, with its left end marked for truncation and its right end the one to be observed. Let $Y_i$, $1\le i\le N$, be any finite list of smooth one-ended initial data as in (1), each with a prescribed compact subset. In the construction the left AF end of $Y_0$ plays exactly the same role as the AF end of each $Y_i$. Fix AF Cartesian coordinates there, taking the usual Kerr Cartesian coordinates on the marked end. The spatial metric on either Kerr end has order $-1$ error and the second form has order at most $-2$, with all symbol derivatives. This follows, for example, by expansion of the Boyer–Lindquist data at either infinity. The bridge is smooth through the middle in its regular extension.

Take $N+1$ distinct fixed poles $o_0,\ldots,o_N$ on $S^3$. Use Berger metrics $h_j$, normalized from the unit round metric by multiplying Hopf fiber lengths by $\lambda_j\uparrow2$ from below. The sectional curvatures in the horizontal and two mixed coordinate planes are $4-3\lambda_j^2,\lambda_j^2,\lambda_j^2$ by the submersion formula. Thus $q_j=8-2\lambda_j^2\downarrow0$ are their constant positive scalar curvatures. The metrics converge smoothly to a nonsingular metric. Put
$$
 (-8\Delta_{h_j}+q_j)G_j=32\pi\sum_{i=0}^N\delta_{o_i},\qquad
 A_j=\frac{32\pi(N+1)}{q_j\operatorname{Vol}(h_j)} .
$$
The Green potential is positive and $G_j^4 h_j$ has zero scalar curvature off the poles. Near each pole in disjoint uniform normal balls,
$$
 G_j=A_j+1/|x|+O(1).
$$
Indeed subtract the constant and all cutoff fundamental solutions. The remaining right side is bounded in $L^2$ since the error off each pole is $O(1/|x|)$ and the delta cancels. The remainder has bounded mean by integration of the original equation. Uniform elliptic estimates and the positive uniform spectral gap off the constants give bounded $H^2$, hence bounded supremum. Also $G_j/A_j\to1$ smoothly off the poles on fixed compact sets.

For a fixed large $c$ use $x=c y/A_j$ separately at each pole. The pullbacks of
$$
 \bar h_j=(c A_j)^{-2}G_j^4 h_j
$$
converge on each fixed annulus in $0<|y|<\infty$ in every finite $C^m$ to
$$
 h^S=(1+1/(c|y|))^4 I .
$$
The expansion gives uniform convergence of the rescaled conformal factor. Its homogeneous elliptic equation away from zero gives smooth convergence on smaller annuli. The metric on the compact part away from these poles divided by $(A_j/c)^2$ tends smoothly to the limiting Berger metric.

Use the invariant scaling of Mao–Oh–Tao (1.3). For $L$ large the **inner** data for each application on $A_1=\{1<|y|<2\}$ are
$$
 g_i(Ly),\qquad L k_i(Ly)
$$
in components, tending smoothly to $(I,0)$. For $Y_0$ use the left end. The **outer** data on $A_{32}$ are $(\bar h_j,0)$ in the $y$ coordinates. The limit of the latter is the time-symmetric Schwarzschild metric of mass $2/c$. In the conventions (1.4)–(1.8) of that paper its energy on a coordinate sphere of radius $r$ is
$$
 -4\pi r^2\partial_r(1+1/(cr))^4=(16\pi/c)(1+1/(cr))^3.
$$
The other nine charges vanish by parity and time symmetry. Thus for the annular averages the limiting energy difference is $16\pi/c+O(c^{-2})>0$, the other differences are zero, and the sum of the squared Sobolev errors is $O(c^{-2})$. Fix for instance regularity $s=4$ and $\Gamma=2$ in Theorem 1.7 there. Choose $c$ large enough for all its inequalities (1.15)–(1.19) to be strict at these limits. Now take $L$ sufficiently large and $j$ sufficiently large, in that order. The inequalities hold by convergence and continuity of all ten annular charges, simultaneously at every pole. We impose no convergence of the unscaled centers of mass of the inserted data. Smoothness uses the persistence assertion of Remark 1.9, applying regularity to the same solution with smooth inputs at the fixed base threshold.

Glue on $B_{64}\setminus B_1$ at each pole, keeping the pole-side inner piece up to the overlap and the scaled Berger side beyond the outer overlap. Undo the common scaling by multiplying the assembled metric by $L^2$ and second form by $L$. This exactly restores every retained original data set, since the inner change of variables was $x_i=L y$. In particular there is no scaling loss on the prescribed compact sets or on the observed end. The interfaces are smooth by the overlaps, the constraints hold throughout, and the retained compact-side volume tends to infinity as $j\to\infty$ with $L$ fixed.

Topologically one starts with $S^3$ minus $N+1$ open balls. Fill $N$ by ordinary balls from the $Y_i$, $i>0$, and the last by the retained cylinder and observed end of $Y_0$. The result is diffeomorphic to $\mathbb R^3$, complete because it has a compact core and one complete AF end. For one marked compact subset in the input coordinates take an ordinary ball containing it, retained exactly. The complement out to the end is a product collar of spheres. Extend the initial coordinate identification of this ball through that collar to the standard AF identification at infinity, choosing the pole identifications with consistent orientations. Explicitly, the two annular end identifications extend on collars and the remaining sphere diffeomorphisms of the same orientation are smoothly isotopic. Thus equality on the prescribed neighborhood in the **original** coordinates is possible. The analogous construction with several embedded balls needs only disjoint choices of pole charts. For the one-marked-ball case the collar description also follows directly by identifying the complement of two disjoint round coordinate balls on the reference three-sphere with a cylinder, and using isotopy of the small normal balls to round balls. The far right orientation can be fixed first.

The same assembly works with a two-ended perturbation of the original bridge, fixing that entire retained perturbation. In the rest of the proof all that matters is the given datum on a right half-bridge and a fixed finite extension into the left end.


## 2. A far-region test with angular spreading

We isolate the spacetime argument needed to test the original one-ended development. Coordinates $(t,z)$ in this section are only exterior coordinates. Write $s=|z|$ and $\eta$ for Minkowski metric. Assume the end at $t=0$ is the original initial end, with coordinates as in (1). Suppose there is a smooth embedding of a region containing
$$
 t\ge0,\qquad s\ge s_b+t/5 \tag{3}
$$
including a margin at the inner face. Its positive-time points are in the future of the original slice. Suppose there is a curve $c(q)$ with $c(0)=0$, $|c'|\le 1/10$ (a smaller fixed bound will also suffice), and put $q=t-|z-c(q)|$. We use the bounds
$$
 |\mathbf g-\eta|\le C s^{-0.99},\quad
 |\partial\mathbf g|\le C s^{-0.99}\langle q\rangle^{-0.48},\quad
 |\partial^2\mathbf g|\le C s^{-0.99}, \tag{4}
$$
for $\langle q\rangle=(1+q^2)^{1/2}$ and ordinary Cartesian components. The equation for $q$ has a unique solution by contraction assuming, as we do, that $c$ is defined on the full real line. We may take $s_b$ larger, so all speeds used below lie strictly within the stated margins. The time orientation is the usual one. Below we only differentiate $q$ where $|z-c(q)|$ is comparable to $s$ along an incoming family.

**Far-region lemma.** Conditions (1), (3)–(4) imply the affine test in the statement. For one fixed initial coordinate ball $B_0$ and every sufficiently large $R$ take $B=\{s<R\}$ on the initial surface, using the bounded sides. All inward generators continue on the actual boundary at least $R^{1/12}$ beyond the reference crossing. Only portions with $s$ and $t$ comparable to $R$ are used for this extra duration.

### 2.1. Null reference geometry

We specify the exterior stability input also for the exactly stationary application. Use initial coordinate spheres of area radius $w=s(1+O(1/s))$, $N(w)=1+O(1/s)$, and Shen's outgoing $u$ and incoming $v$, initially $-w,w$. Take the initial inner area radius $w_0$ large. The smallness (3.3) of that paper holds by (1). Namely on each annulus of initial radius $d$, rescaling to unit size gives data and initial radial function differing from flat ones by $O(d^{-1})$ in every fixed norm. Gaussian time and the vacuum evolution equations determine the finite time jets on the initial slice. The two eikonal equations determine time derivatives by the positive spatial norm with a uniform lower bound in this rescaling, then determine the higher jets by differentiation. The area of the transverse sections differentiates by the same jets. The scaled connection errors and their three scaled derivatives and the scaled curvature and its two scaled derivatives in §3.1.4 are therefore $O(d^{-1})$ on the initial spheres, where $v-u=2w$. This checks Theorem 3.3 with Definition 1.2 indices $(1,3)$.

Write
$$
 L=-\nabla u,\quad \underline L=-\nabla v,\quad
 \mathbf g(L,\underline L)=-1/(2\Omega^2),\quad
 e_3=2\underline L,\quad e_4=2\Omega^2 L,\quad T_0=e_4+e_3/4 .
$$
The two gradient fields are affinely geodesic, initially $N(w)(T+N)$ and $N(w)(T-N)$. We have $e_3(u)=\Omega^{-2}$, $e_4(v)=1$, $\mathbf g(e_3,e_4)=-2$ and $T_0$ unit future timelike. Write $G_0=\mathbf g+2T_0^\flat\otimes T_0^\flat$. We use only
$$
 (2\Omega)^{\pm2}\le C(v/|u|)^\xi,\qquad
 |\nabla e_3|_{G_0}+|\nabla e_4|_{G_0}\le C v^{-1}(v/|u|)^\xi,
 \quad 0<\xi<1/20. \tag{5}
$$
In Shen (2.13)–(2.14), §3.1.3, (4.2)–(4.3), Lemma 4.2 and Proposition 4.11, the area radius is comparable to $v$, the null lapse logarithm has the stated small loss and the connection errors have normalized fourth-power bounds with one scaled angular derivative, giving (5). We take the small losses there sufficiently small first. In particular along an incoming ray the $G_0$ integral of $|\nabla_{e_3}T_0|$ in its parameter is at most
$$
 C\int_{-v}^{-w_0} v^{-1}(v/|u|)^{2\xi}\,du\le C, \tag{6}
$$
since the parameter element is $\Omega^2 du$.

For clarity we justify the domain identification used twice in this proof. For an open initial subset $U$ its open Cauchy development $D(U)$ inside the original maximal globally hyperbolic development has its own initial surface $U$. It is the full maximal development of that open data set. Indeed embed it in the latter by Choquet-Bruhat–Geroch and glue along the image. The common region is past saturated above its base, and future saturated below, in both developments, by the Cauchy property of the embedded region. For example a causal path leaving a future point towards the past cannot first run out of that region above its Cauchy surface, as the segment to that first exit would already be past inextendible there. A non-Hausdorff pair of future limits would be approached by a common sequence whose initial footprints are inside one compact subset of $U$, by taking the shadow of a point slightly later than the limit in the development of $U$. All initial points strictly timelike before the limit in the full original development are then in that compact set. Their closure includes every initial null endpoint by a small spacelike variation, putting the limit in $D(U)$, a contradiction. The two signs agree by persistence of strict timelike relations to the base. Paired initial limits agree by the embedding and one reverses time for past limits. In the Hausdorff gluing the whole original initial surface is Cauchy by the same saturation. Maximality and uniqueness of the embedding fixing the initial data prove the assertion. In particular any other Cauchy development restricted to the common open data has its domain there embedded with the same past containment.

Apply this to the initial exterior with a margin. The closed side $\mathcal S=\{v\ge |u|,\ u\le-w_b\}$ for $w_b>w_0$ is past saturated down to the initial surface, by optical monotonicity. Finite optical triangles are compact with their initial edges. There can be no convergent sequence with $v\to\infty$ in this region in the full development, since the initial feet $w=v$ of its incoming rays would escape from a compact initial shadow. This proves closedness. The complete generators on $C_0=\{u=-w_b\}$ reach every positive Cauchy level and give embedded separating spheres there. Extend their velocity with unit speed in an auxiliary Cauchy temporal function to a causal field, using extension of their unit spatial direction in a collar and convex interpolation with the normal. Its trajectories preserve sides and reach the base backwards. Hence the bounded sides are reached from the initial ball $B_0$ bounded by $w=w_b$, whereas points strictly on the exterior side have all their past in the exterior by optical monotonicity. Thus $C_0$ really is the stated future boundary. Choose $w_b$ so large that its initial radial coordinate is well outside the inner radius of (3).

The incoming normals from $s=R$ meet $C_0$ at the entire sphere $S_R=S(-w_b,w(R))$. Before this cut they are the incoming dependence boundary, by past containment and strict increase of $v$ on timelike paths from the initial exterior. There are no focal points or crossings by the foliation. At the cut use $e_3$ as velocity, converting back to the given velocity $T-N$ by the factor $1/(2N(w)_{\rm initial})$, bounded above and below.

### 2.2. Location and speed of the cut

On the portion of (3) with $s$ large the causal speed in $t$ is at most $1+C s^{-0.99}$ and radial speeds up to $1-C s^{-0.99}$ are timelike, increasing $C$ if necessary. Thus at points of $C_0$ in this region
$$
 |s-t|\le C(1+t)^{0.01}+C. \tag{7}
$$
For the upper bound consider a causal curve from the initial ball or its rim. On a terminal portion in (3) it either starts on the initial surface there or comes from $s=s_b+t/5$. Integrate the speed bound using $s\ge s_b+t/5$. A last entry suffices, with no global time coordinate assumed. There is no missing chart edge on such a segment since a bounded interval of $t$ gives bounded coordinate displacements, and compact coordinate regions with the inner face are embedded with a margin. For the lower bound, from a fixed radius just inside the rim of $B_0$ follow the outward timelike radial speed $1-C s^{-0.99}$ in the desired direction. The reachable radius is at least $t-C(1+t)^{0.01}-C$. Every smaller radius in (3) at that time is also reached for late times, by taking intermediate outward speeds or moving slightly inward and then waiting. In detail, one may join by a straight radial motion from a fixed inner starting radius to any prescribed final radius up to $s_b+t/3$ for large $t$, staying above the line in (3). Larger radii up to the first reachable radius follow by continuously interpolating the radial paths, or stopping the fast path at the desired radius. These points cannot be on $C_0$.

Follow a null normal from $R\omega$ at $t=0$ up to $0.65R$ in (3). It stays there since the speed bound implies $s\ge0.34R$ eventually. Its initial spatial velocity is $-\omega+O(R^{-1})$. Throughout this interval
$$
 |\dot z+\omega|\le C R^{-0.46},\qquad
 s=R-t+O(R^{0.08}). \tag{8}
$$
Indeed while the velocity is within a small fixed constant of $-\omega$, the position remains in a small angular cone about $\omega$ and $dq/dt=(1-\widehat{z-c(q)}\cdot\dot z)/(1-\widehat{z-c(q)}\cdot c'(q))$ is bounded above and below by positive constants. Here a hat means unit normalization. The displacement $|c(q)|\le |q|/10$ is harmless since $s\ge0.34R$, $t\le0.65R$ and $|q|\le |t-s|/(1-1/10)$. The integral of $|\partial\mathbf g|$ is at most $C R^{-0.99} R^{0.52}=C R^{-0.47}$. The $t$-parametrized geodesic equation now improves the bootstrap and bounds the affine time speed and its inverse by fixed constants. For the radius use also $|\dot z|=1+O(R^{-0.99})$ by nullity and $z/s=\omega+O(R^{-0.46})$. The angle enters quadratically in the radial speed. This gives (8).

By time $0.65R$ the ray is strictly timelike reachable from $B_0$, so the known intersection with $C_0$ has already occurred. Equations (7)–(8) give
$$
 t|_{S_R}=R/2+O(R^{0.08}),\qquad s|_{S_R}=R/2+O(R^{0.08}). \tag{9}
$$
The frame $T_0$ is uniformly comparable to a lab observer at the cut. In fact along the incoming ray from the initial sphere the lab connection costs the preceding integral of $|\partial\mathbf g|$. For the derivative of $T_0$ use (6). More explicitly, for the unit normalization $U$ of $\partial_t$ differentiate $\log(-\mathbf g(U,T_0))$ along this ray. The two contributions are bounded by $C|\partial\mathbf g|dt$ and $C|\nabla_{e_3}T_0|_{G_0}d\ell_3$, respectively, by observer comparison. The initial comparison is uniform. This avoids inferring a bound for a full frame from the energy of just one null vector.


### 2.3. Global competition and small angular separations

All cut rays continue for affinely measured increments at least $R^{1/6}$ inside (3). Their velocities in coordinates and their time speeds and reciprocals are bounded, by (4), (9), and the geodesic equation with a connection of size $O(R^{-0.99})$ there. The displacement is $O(R^{1/6})$.

Consider an endpoint $q_1$ of one of the rays by an increment $R^{1/10}$. A competitor from a different label cannot arrive from its pre-cut portion, since that would put the short, transversely continued ray back in the past-saturated known side. Every causal path from a cut label $p$ to $q_1$ stays inside (3). To see this without assuming global temporality of $t$, suppose there is a first exit and a last reentry. The first exit at lab time $t_e$ must have $t_e\ge 0.7 R$ for large $R$, by (9), the speed bound and the radius of the moving inner face. A terminal segment from the last entry at time $t_i$ would give
$$
 s(q_1)\le s_b+t_i/5+(t(q_1)-t_i)+C(1+t(q_1))^{0.01}.
$$
Thus $0\le t_i\le C R^{1/10}$, since $s(q_1)=t(q_1)+O(R^{1/10})$. These statements about the faces also apply to a path just meeting the face. The terminal segment cannot start at $t=0$ since this is the original Cauchy surface. There are two possible exit issues to check, contact with the face and escape at unbounded lab time.

For a finite exit on the face, join the last entry to the first exit by a timelike path on the face itself. It can first travel the shorter circular arc through the required angle at angular physical speed $\le 1/2$ in addition to radial speed $1/5$. The available angle is $\int_{t_i}^{t_e} (2(s_b+t/5))^{-1}\,dt$, exceeding $\pi$ for large $R$. Continue radially on the face. This contradicts causality. For an unbounded-time first segment we use the following general fact about (3). Every point there with lab time $b\to\infty$ has past feet on the initial end escaping to infinity. Indeed a radial past path increasing the radius at speed $1/2$ down to time zero is timelike and stays in (3). Consequently no sequence of these points can converge in the development, by compact initial shadows. This also excludes a path with a finite endpoint running off that edge. No finite-time edge at spatial infinity is possible either. The argument proves the claimed containment.

It follows that the other cut ray has incremental affine length at most $C R^{1/10}$, by (9) and the geodesic equation along its bounded time interval. The two starting labels have spacetime coordinate distance at most $C R^{1/10}$. Their intrinsic distance on $S_R$ obeys the same estimate. Indeed join them to a common earlier point in the lab region by two straight timelike paths of length $O(R^{1/10})$. Both paths are in $\mathcal S$ by past containment. Along them $v\asymp R$ and $T_0$ is uniformly comparable to the lab observer. Starting at the two labels, this follows by continuation from (5), (4) and $dv=-\mathbf g(e_3,\cdot)/2$. For example until the boost doubles from its uniform initial bound its derivative in magnitude is $\le C(R^{-1+\xi}+R^{-0.99})$ per lab time. The variation of $v$ is $O(R^{1/10})$ and that of $u$ is $O(R^{1/10+\xi})$.

Project both paths first along $e_4$ to $v=w(R)$, then along $\Omega^2 e_3$ to $u=-w_b$. The projection derivative in the first step subtracts $dv(Y)e_4$ from a tangent $Y$ before applying the flow differential. Its $G_0$ norm cost is bounded by (5) and the $G_0$ variation, since the flow length is $O(R^{1/10})$. In the second step subtract $du(Y)\Omega^2 e_3$ to give an angular tangent. This costs a bounded factor since $du=-\mathbf g(e_4,\cdot)/(2\Omega^2)$. The tangent stays angular and its logarithmic length variation costs at most $C\Omega^2|\underline\chi|$ per unit $u$. Differentiating the coefficient contributes zero by angular orthogonality, with $\underline\chi$ the null second form for $e_3$. By (5) the total exponent is $O(R^{-1+2\xi}R^{1/10+\xi})=o(1)$. Both projected paths have the same starting point and end at the original labels. This proves the intrinsic bound.

For a unit change $e$ of label the Jacobi field $J$ has $J(0)=e$, $|\nabla_{e}e_3|\le C R^{-1+\xi}$. Since curvature is $O(R^{-0.99})$, integration twice in a parallel frame gives, through $R^{1/6}$,
$$
 J(l)=\operatorname{PT} e+O(R^{1/6-1+\xi}+R^{1/3-0.99}) .
$$
Parallel transport differs from the identity on coordinate components by $o(1)$ there by (4). Thus immersion holds. Join competing labels by a shortest intrinsic arc, of length $a_1\le C R^{1/10}$, and interpolate their two increments $l_1,l_2$ linearly over the arc parametrized on $[0,1]$. The spacetime covariant derivatives per unit length of the unit arc tangent and $e_3$ are bounded by $C R^{-1+\xi}$ by (5) and the two null second forms. Their coordinate changes along the arc are $o(1)$ by (4). Hence in lab coordinates the derivative of the resulting curve of endpoints is uniformly
$$
 a_1 e(0)+(l_2-l_1)e_3(0)+o(a_1+|l_2-l_1|).
$$
The first two terms have combined norm at least $c(a_1+|l_2-l_1|)$ by $G_0$ orthogonality and bounded boost. The integral cannot be zero. This excludes a repeated endpoint, even at arbitrarily small positive separation. The same label cannot repeat by causality.

### 2.4. Last points

For $F=\Sigma_0\setminus B$ with the open domain convention, the desired boundary at positive times equals $\partial I^+(F)$, by closedness of $J^+(F)$ using compact initial shadows. The equivalent closed-domain convention gives the same boundary. Each of its points is reached by a causal curve from $F$. Push-up makes the curve a null geodesic, starting at the rim by a spacelike variation, normal by first variation and inward since the outward branch immediately enters $I^+(F)$. Every earlier positive point on such a segment is on the boundary. At a putative last boundary point on a required segment, immersion and absence of a second label force the boundary to continue locally. In a small timelike flow box the achronal boundary is a continuous graph. The smooth null branch is also a graph by transversality. All nearby boundary generators must be on this branch. Otherwise, take a subsequence of the compact initial labels, and take the causal past of a slightly later point down to the initial slice, a compact set in a globally hyperbolic development. Using a smooth Cauchy temporal function there, the geodesic energy inequality for its normal gives uniform velocity and inverse time-speed bounds on affinely normalized generators, as lapse and normal derivative are bounded there. Smooth dependence therefore gives a limiting generator to the point with the unique label and parameter, a contradiction to departure from the local inverse. This proves continuation. A variable affine scale or offset at the cut does not affect immersion by the triangular parameter change. Since $1/10>1/12$ the fixed normalizing factors are covered. This proves the far-region lemma.


## 3. Supplying the lab end from compact-side-independent data

### 3.1. The centers and the trapped surface

The marked exterior at a constructed center contains the entire right half of the stationary Kerr bridge and a margin in the left half. Every point of the future right domain of outer communications in the Kerr solution has all its past down to the bridge in the matching part. One can use the strict one-way sign of the future horizon and the usual Kerr Cauchy development up to its inner horizons. The initial-subset argument in §2.1 therefore gives that right exterior in the actual one-ended development. In the far Boyer–Lindquist Cartesian coordinates (3)–(4) follow with $c=0$ from the order $-1$ stationary expansion with an extra inverse power per derivative. This already proves the affine conclusion at the centers without any quantitative perturbation theorem.

Near the bifurcation sphere the bridge data also give a full neighborhood in the evolution. Slightly inside the black hole block take Boyer–Lindquist $r$ just below $r_+$ and stationary coordinate $T_K=0$. These spheres converge smoothly to the bifurcation sphere in regular corotating Kruskal coordinates. In the block $\Delta=r^2-2Mr+a^2<0$ both future null normals have $dr<0$. The area density is
$$
 \sin\theta\,\sqrt{(r^2+a^2)^2-\Delta a^2\sin^2\theta}.
$$
Its logarithmic $r$ derivative is positive near $r_+$. The $T_K$ and azimuthal components of the normals give no trace contribution, since the coefficients are axisymmetric, the angular metric is diagonal, and the normals have no polar component. More explicitly in the Lie derivative formula for the induced diagonal entries the polar derivative of these coefficients multiplies vanishing mixed polar terms, and the azimuthal derivative vanishes. Thus both future expansions are negative. Fix one such surface inside the bounded comparison neighborhood. This strict inequality persists by smooth finite-time Cauchy stability on a compact piece with a margin, for all sufficiently small perturbations in a fixed finite number of derivatives on that piece. The construction applies as well to Schwarzschild at the centers.

### 3.2. Extending the exterior perturbation for comparison only

For $0<|a|<M$ we now allow all smooth vacuum perturbations which are sufficiently close on a fixed retained part of the bridge. Scaling and rotation of axes reduce the external results to the convention $M=1$, $0<a<1$. Fixed such transformations preserve smallness neighborhoods up to fixed norm factors. We need a two-ended comparison datum for [QK]. This step does not impose a charge or parity constraint on the one-ended input.

First choose a large fixed radius $L_*$ on the left end. It must cover the finite comparison footprints described below with margin, and be sufficiently large for the following small-data solve. Retain the bridge up to $2L_*$ down that end. Use the exact Kerr datum $d_K$ on the complete bridge as reference, and assume the given one-ended datum $d_1$ is close on the retained portion in the restriction of $p_{16}$ of [QK] (1.1). Here covariant derivatives and spatial norms are taken with the reference metric and each radial weight agrees with the end radius outside a compact set. For the right end these seminorms are equivalent to (1) on differences by the symbol bounds on the chart and connection. On the rest of this fixed region the equivalence of finite-order norms follows by compactness.

In the coordinates on the left end rescale by $L_*$ as in §1. Interpolate $d_1$ to $d_K$ in $1.2<|y|<1.8$ by a fixed smooth cutoff, with the given data on the smaller radii. Extend artificially to flat data inside $|y|<1/2$ using a fixed annular cutoff below $|y|=1$. On $|y|\ge1$ the constraint error $\phi$ is supported only in the interpolation annulus and can be extended by zero to the ball. In the scaled annulus norm of [QK] (D.1), explicitly
$$
 \|u\|_{H^m_j}=\|u\|_{H^m(B_2)}+\sup_{P\ge1}P^j\|u(P\cdot)\|_{H^m(A_1)},
$$
the background size in $H^{14}_1\times H^{13}_2$ relative to $(I,0)$ is $O(L_*^{-1})$ plus a term tending to zero with the perturbation for fixed $L_*$. The $H^{12}_4$ norm of the error tends to zero with the perturbation since the two unperturbed pieces coincide and the constraints use at most two derivatives. All higher symbol bounds are finite. Apply [QK] Proposition D.1 with $s=12$. Its correction is smooth, supported in $|y|\ge1$, of $H^{14}_1\times H^{13}_2$ norm at most a fixed constant times the error, and with all symbol seminorms finite. It solves the constraints on the exterior. On rescaling back we discard the artificial ball, using the unmodified $d_1$ down to the common sphere. The result is smooth across it, exact vacuum and complete on the two-ended bridge. Scaled three-dimensional Sobolev embedding through order ten and the fixed scaling factors show that the full $p_{10}$ distance to $d_K$ tends to zero with the given $p_{16}$ distance. No smallness of all higher seminorms is being required. The new left tail may change all its charges, which is immaterial to the retained right data.

### 3.3. The part of the comparison development needed on the right

We detail why a **fixed** left length suffices. Fix the center, the inner depths, delayed spacelike slices and fixed matching bands of [QK] Lemmas 3.1 and 8.1 and Proposition 8.2. These choices precede data smallness. On each end the initial exterior computing time $t_e=0$ is regular across the future outer horizon, agrees with the original bridge near the respective infinity, and is joined to the bridge by a finite Cauchy evolution. Proposition 6.4 gives the exterior computing solution and Proposition 8.2 the actual comparison development with the bridge Cauchy. In the far right part the entire range $t_e\ge0$ is present. The bounded initial portion is included via the identification on the finite matching slab in Proposition 8.2.

For the right late exterior, the past cannot leave into the attached future wedge by the spacelike sign of its entry surface. In the exterior it moves toward lower $t_e$, reaching the fixed matching time, or the bridge in the finite region, by the strict inner outflow and the finite-time coordinate speed and continuation bounds in that construction. The past of the **whole right matching section** has bounded reach on the left side, uniformly in the small data. Indeed in the finite construction of Lemma 8.1 the bounded-radius reach is contained in a fixed enlarged spacetime compact region, using the temporal function with uniform margin there. On each end the finite time range and uniform coordinate speed bound imply that travel from or to this bounded region can cover only a fixed additional radial distance. Points on the right matching section farther out than this enlargement plus the finite speed distance have their entire remaining past in the right asymptotic end. A past curve from the rest, even if it visits the left end, therefore reaches the bridge within a fixed left radius. The same argument applies throughout the finite right slab. This uses the **fixed** joining time and the finite-block bounds of Lemma 8.1, with no bound on the time of a late exterior point. In particular the radius can be chosen before the extension construction of §3.2 by fixing the smallness threshold in [QK] first.

Take $L_*$ beyond this bound and include a left margin in §3.2. Let $U$ consist of the observed right half and the shared open part on the left up to $L_*$. The comparison right far region thus has every past footprint in $U$. By the domain argument of §2.1 it is present in the original one-ended development. The same is true for the fixed trapped surface with its finite, smaller comparison neighborhood. The past of these exterior points down to the initial surface is unchanged by any filling of the other side that yields smooth complete data. In particular no assumption on that filling is needed for the estimates.

### 3.4. Extracting (4) from the stated estimates

Here $t=t_e$ is the right lab time. We give the extraction since a qualitative assertion that the metric settles at compact radii, or that timelike geodesics have infinite length, would not suffice. In [QK] §4.5 and §6.1 one has $z=y-\lambda(t)$ in co-moving Cartesian coordinates $y$, $c(q)=-\lambda(q)$, $t=q+r$ and $z=c(q)+r n$, where $n$ is a unit spatial direction. Histories vanish at negative time. The modulation speed is uniformly small and can be taken $\le1/100$ by the small-data threshold. Thus the whole region (3) with $s_b$ sufficiently large lies in the far end, $r\asymp |y|\asymp s$, $|q|\le C s$. For instance $|c(q)|\le |q|/100$, $|q|\le t+r$, and $t\le5s$ there. At $t=0$ the lab identification is the original far bridge chart.

The target $B_{\rm lab}$ differs from Minkowski by $O(r^{-1})$ with differentiated symbol estimates by [QK] (6.6). For the residual $h$ use (6.11)–(6.12) and reserve two rotations to take the angular supremum. With the notation of §6.1 there, $T_l$ is lab time, $Z$ is the collection of emitter rotations and $r\partial_r$ at fixed $q,n$, and $\chi=Z^I(r T_l^j h)$. In the few orders needed one has
$$
 |Z^I(rT_l^j h)|\lesssim r^{2\eta_*},\qquad
 |\partial (Z^I(rT_l^j h))|\lesssim
 r^{e/2}\langle q/r^{\delta_f}\rangle^{-A_H/2}
$$
for low orders, using the first estimate also for terms from differentiating $r$. Equivalently, apply the angular embedding first to $T_l\chi$ and use (6.1) for the other derivatives. In that formula $\partial_i=\ell_i T_l+r^{-1}b_i Z$ with bounded smooth direction coefficients, and their first lab derivatives are bounded since $n=(z-c(q))/r$ and $dq$ is bounded. One can take lab-time derivatives innermost. In particular for the second derivatives, convert $\partial_i h$ as above, differentiate the $T_l h$ term by the same formula on $T_l h$, and differentiate the $Zh$ terms with the first-jet bound on $Z(rh)$ or the commutator of $T_l$ with $Z$. The latter has bounded coefficients on ordinary first jets since $Z$ is an emitter rotation or scaling based on $z-c(q)$ with bounded first derivatives. Thus low jets obey
$$
 |\partial h|\lesssim r^{-2+2\eta_*}
           +r^{-1+e/2}\langle q/r^{\delta_f}\rangle^{-A_H/2},
 \qquad |\partial^2 h|\lesssim r^{-1+2\eta_*+e}.
$$
These bounds use fewer than the available orders seven and eight. The first one also appears in the argument for [QK] (9.11). Since $A_H=1-\eta_*$, $0<\eta_*\le10^{-8}$, $\delta_f=\eta_*/100$ and $e=0.1\delta_f$, they imply (4) on (3). This verifies the analytical inputs of the far-region lemma, which gives the full affine conclusion in the one-ended development.

## 4. Topologies and scope

For each construction, the fixed restriction map to the retained bridge portion is continuous from the weighted data space in (1) to its $p_{16}$ seminorm. It is the identity in the fixed AF coordinates near infinity up to a fixed rotation if needed, and the remainder is on a compact set with a fixed smooth diffeomorphism. Hence the sufficient smallness condition defines a relatively open neighborhood in the prescribed constraint space. This proves the assertion about the interior and (2). One can vary the filling without any simultaneous smallness in that compact part. The construction at a center works for any prescribed finite extra left reach simply by increasing the gluing radius $L$ in §1.

This is a direct large-data result with perturbations on the observed end. It does not give a density argument for the same neighborhoods in (1). For example, actual ADM energy is continuous here. Indeed the flux difference on a sphere of radius $r$ is bounded by $C p_1$ on differences, and the scalar constraint and the decay ensure existence of the limit by the integrable scalar curvature error. Thus the version with prescribed observed mass tending to zero cannot converge in (1) to an input of positive ADM mass. The outer throat and the large interpolating region give additional geometric differences. Agreement on every prescribed compact set in separate constructions does not justify an exchange of those quantifiers. There is no assertion of instability, or even existence, of a smooth asymptotically flat naked-singularity example.
