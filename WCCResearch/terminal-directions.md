# Initial directions forced by a compact terminal past

**Paper argument for audit, 29 December 2026.** This is a constraint-data consequence of the local obstruction in [finite-locality.md](finite-locality.md). The argument uses ordinary compact Cauchy comparisons, arbitrary enclosing **initial** surfaces and their first jets. There is no assumption of a regular cone reaching a terminal point. No choice of a far optical gauge is needed.

## 1. From an endless observer to an endless boundary generator for each enclosure

Let $(M,\mathbf g)$ be a smooth globally hyperbolic spacetime with smooth spacelike Cauchy surface $\Sigma=\mathbb R^3$, given with a spatial marking. For $V\subset\Sigma$ let $D^+(V)$ consist of future points, including points on the slice, all of whose initial causal predecessors are in $V$. Write $K\Subset O$ for a compact subset of a relatively compact open set of $\Sigma$. Suppose
$$
                        D^+(K)\ \text{is not compact}.               \tag{1}
$$
This is equivalent to a terminal indecomposable past (TIP) with trace closure in $K$ by the finite exit test in the locality note. All results below until the use of the vacuum equations hold for general smooth globally hyperbolic metrics.

Take a smooth bounded domain $\Omega$ with $K\subset\Omega$, $\overline\Omega\subset O$, with no connectedness needed in the argument. Denote by $T$ the future unit normal to $\Sigma$ and by $N$ the outward unit normal of its rim. At $x\in\partial\Omega$ let $\eta_x$ be the future affinely parametrized null geodesic starting with $T-N$, on its entire maximal interval $[0,\ell_x)$. Write
$$
   L(\Omega)=\{x\in\partial\Omega:
       \eta_x(s)\in D^+(\overline\Omega)\text{ for every }0<s<\ell_x\}.
$$

**Lemma 1.** Under (1), $L(\Omega)$ is a nonempty compact set. Every one of the indicated rays is future endless in $M$ and generates the true lateral dependence boundary for its whole interval. Its chronological past $P_x=I^-(\eta_x)$ is a TIP. The compact trace $F_x=\overline{P_x\cap\Sigma}$ satisfies
$$
                  x\in F_x\subset \overline\Omega,\qquad
                 \partial\Omega\text{ supports }F_x\text{ at }x.      \tag{2}
$$
Here future endless means no future endpoint in the spacetime, and does not require infinite affine length.

Choose a Cauchy temporal splitting $F(t,y)$ with timelike threads as in the locality note. At every $t>0$ the labels of $D^+(\overline\Omega)$ form a closed subset of $\overline\Omega$ nonempty by (1) and the enduring thread from $K$. The complement in $\mathbb R^3$ is nonempty. A relative boundary point on that level lies on the true null frontier from the rim. Indeed it avoids $I^+(\Sigma\setminus\overline\Omega)$ and is a limit of points in that future. Compactness of initial shadows on compact target neighborhoods gives a connector from the closed exterior. A timelike connector would persist from the open exterior. Push-up and first variation at the rim therefore give a null normal of the inward sign. The outward sign would immediately allow a timelike arrival from outside. Every earlier positive point of the ray is on the same frontier by push-up and the initial rim contact.

Let $t\to\infty$ through integers, extract a convergent subsequence of the initial feet and take its limiting normal. For each parameter strictly inside the existence interval of this limiting geodesic, the neighboring geodesics through that parameter converge, and their temporal values there are bounded. Hence this parameter is on their generating portions for all sufficiently late members. The closed condition of avoiding the exterior future passes to the limit. This gives membership in $L(\Omega)$ and proves nonemptiness. The same finite-parameter argument gives closedness in the compact rim. Each point of such a ray has its initial foot on the edge of the forbidden side, hence is on the actual boundary. If a maximal geodesic had an interior future endpoint, the temporal speed estimates on a final compact coordinate neighborhood would bound its affine energy above and below by positive constants, giving a finite affine endpoint and extension by the ordinary geodesic equation. This also rules out convergence at infinite parameter. Thus the geodesic is future endless. Its past is indecomposable since it is a nested union of chronological pasts. For clarity, two points in the union have a common chronological successor in it by slightly displacing a later ray point to its past. If the union were $I^-(p)$, the whole ray would be in $J^-(p)$ by closedness and approximation from its timelike past. This contradicts its unbounded Cauchy time. Its trace is inside $\overline\Omega$ by the generating property, and each starting foot lies in its closure by spacelike variation. This proves (2).

In vacuum, no focal point or second arrival can occur at a parameter **strictly inside** the interval of a member of $L(\Omega)$, since generation continues beyond that parameter. With our normalization put $\theta_0=-\operatorname{tr}_{\partial\Omega}k-H_{\partial\Omega}$. If $\theta_0<0$ at that foot, then
$$
                        \ell_x\le 2/|\theta_0|                       \tag{3}
$$
by the null expansion equation on the whole pre-end interval. In particular compact-trace terminality forces incomplete null generators from every sufficiently large coordinate sphere of AF data. For arbitrary small enclosures the sign is an extra condition. Even in that case every $P_x$ above has divergent variation in every chart of [#1826](https://github.com/tomato414941/truth-mines/pull/1826) if the spacetime is the full vacuum maximal development, by the theorem applied to that past itself.

Conversely one member of $L(\Omega)$ gives a TIP with compact trace in the closed ball or domain used, and noncompact $D^+(\overline\Omega)$. Thus the compactness test detects these endless true generators without assuming that the terminal region itself has a smooth boundary.

## 2. A lower bound in the space of initial directions

Use the **Euclidean unit conormal pointing out of the domain** to label a direction in the marked phase space $\mathbb R^3\times\mathbb S^2$. For data with spatial metric $g$ and such a covector $n$, the actual tangent is
$$
                  T-\frac{g^{-1}n}{(n\cdot g^{-1}n)^{1/2}} .
$$
We use the Euclidean product distance on labels. Physical and marked direction norms are locally comparable for each smooth positive metric on a compact collar.

Choose a smooth compact enclosing boundary $S\subset O\setminus K$ as in §1. Use its Euclidean normal coordinates $(z,s)\mapsto z+s\nu(z)$ on a small fixed collar. For parameters $p=(b,a)\in\mathbb R\times\mathbb R^3$, replace it by
$$
             s=f_p(z)=b+a\cdot z .
$$
Take a closed four-ball $\mathcal B$ around zero of positive radius $\delta$ so small that all the graphs are a fixed distance inside the collar and are enclosures as above. Denote these domains by $\Omega_p$. Define
$$
 \mathcal E=\{(x,n)\colon\exists p\in\mathcal B,\
          x\in L(\Omega_p),\ n=n_{\Omega_p}(x)\}.
$$
Write $\mathcal H^k_\infty$ for Hausdorff content (infimum of sums of $k$th powers of diameters over countable covers).

**Theorem 2.** The set $\mathcal E$ is compact and
$$
                     \mathcal H^3_\infty(\mathcal E)\ge c>0 .         \tag{4}
$$
The constant depends only on the marked surface, collar and parameter ball. It is independent of the spacetime, its affine lifetimes and all derivative sizes of the evolved metric. In particular, for every vacuum failure patch of finite-locality.md Theorem 4, the same estimate holds in the same collar for **all** its freely varying local data, using any complete extension in the patch.

Compactness follows from §1 with $p$ varying. In detail, failure of membership in the closed generating condition is witnessed at a finite parameter by an arrival from the open exterior with timelike slack. The arrival persists when both the exterior and the initial foot vary. The graph of membership over the parameter ball is closed inside a compact space.

To prove the estimate, $(x,n)$ determine $(z,s)$ and the differential $\zeta=d f_p(z)$, since the conormal in the product coordinates is a positive multiple of $ds-\zeta$. The radial pairing stays bounded away from zero by the fixed choice of graphs. Raising this differential in the Euclidean induced metric on $S$ gives $a_\top$. Then for a matching parameter,
$$
             a=a_\top+\lambda\nu(z),\qquad b=s-a\cdot z,\qquad
                            |\lambda|\le\delta .                      \tag{5}
$$
These formulas define a Lipschitz map of $\mathcal E\times[-\delta,\delta]$ into parameter space, with constant fixed by the geometry of the collar. By Lemma 1 its image contains **all** of $\mathcal B$. For a set of diameter $r\le1$ in a cover of $\mathcal E$, split this interval into at most $1+2\delta/r$ pieces of length at most $r$, using the evident limiting argument for zero diameters. Their images in (5) have total four-dimensional outer volume at most $C(1+\delta) r^3$. Thus $|\mathcal B|\le C(1+\delta)\sum r^3$. A cover with a larger diameter already costs at least one. This proves (4).

For round boundaries a simpler projection gives the same conclusion. If $K$ lies strictly inside $B_R(c)$ for every center $c$ in a fixed three-ball, use $\pi_R(x,n)=x-Rn$ on the corresponding terminal directions. This Lipschitz map covers the three-ball. If the spheres are large and in the AF end, (3) gives a uniform upper affine bound of order $R$ for this family. The content estimate is in **initial phase space**. It does not assert a positive angular area of endless generators on any particular rim.

## 3. One compact footprint cannot account for the estimate

A single closed subset $F$ of the collar and its inside could have a very irregular edge. Nevertheless, the subset of $\mathcal E$ with $F_x=F$ has zero $\mathcal H^3$ measure and uniformly bounded $\mathcal H^2$ measure, the latter bound depending only on the prescribed collar. In particular countably many terminal pasts cannot account for (4).

In fact the compact family of smooth enclosing graphs has a common exterior tangent ball radius $\rho>0$ in the marked Euclidean metric. For every label in question,
$$
       x\in F,\qquad B_\rho(x+\rho n)\cap F=\varnothing .
$$
Use the **closed** set $D_F$ of all such pairs with $x$ in the compact collar and $n$ a unit vector, dropping the terminal condition. The map
$$
      (x,n,s)\longmapsto x+s n,\qquad \rho/4\le s\le\rho/2            \tag{6}
$$
is bi-Lipschitz on $D_F$ times the indicated interval with constants uniform in $F$. To verify it, for $y\in F$ the tangent ball gives $2\rho n\cdot(y-x)\le |y-x|^2$. Thus $x$ is the unique nearest point of $F$ at $x+s n$, and $s$ is the distance to $F$. For two image points $p=x+s n$, $q=y+t m$ the two inequalities imply
$$
      (p-q)\cdot(x-y)\ge (1-(s+t)/(2\rho))|x-y|^2\ge |x-y|^2/2.
$$
Thus $|x-y|\le2|p-q|$, $|s-t|\le|p-q|$, and $|n-m|\le16|p-q|/\rho$. This proves the assertion. A maximal collection of labels at mutual separation at least $r$ times a grid on the $s$ interval at spacing $r$ gives separated points in a fixed bounded subset of three-space at spacing $\ge c_\rho r$. Packing bounds the number of labels by $C_\rho r^{-2}$ for $r$ small. The corresponding cover gives the asserted measure bounds.

There is even a one-parameter interval of different footprints. Use only $p=(b,0)$ and a continuous height $h$ agreeing with $s$ on the relevant collar and having lower values on the whole fixed inner side. For a terminal ray from this graph,
$$
                            \max_{F_x} h=b .
$$
Thus the compact sets $F_x$ can be chosen pairwise distinct at all these levels. With a Lipschitz extension of the height, different levels have Hausdorff distance at least $|b-b'|/\operatorname{Lip}(h)$. This observation uses the actual compact footprints. Merely counting infinite rays without their dependence-boundary condition would not prove it.

## 4. Persistence of individual labels, lengths and traces at generic data

Use now the open weighted patch $O_0$ of complete vacuum data on which (1) holds, with the same $K,O$ and collar. Such a patch need not be trapped-surface free for this argument. One may also take a relative open patch of a Baire fixed-tail class as in the locality note. Write $\mathcal L(d)$ for the compact relation of pairs $(p,z)\in\mathcal B\times S$ where $x=z+f_p(z)\nu(z)$ lies in $L_d(\Omega_p)$. Denote the associated affine length by $\ell(d,p,z)$ and compact footprint by $F(d,p,z)$. The function $q(\ell)=\ell/(1+\ell)$, $q(\infty)=1$, compactifies the length. Let $C$ be a compact marked region containing the closures of all the $\Omega_p$ and $\mathcal K(C)$ its compact metric space of nonempty closed subsets with the Hausdorff distance.

**Theorem 3.** On a residual subset of $O_0$, for every member $(p,z)$ of the relation at $d$, and every sequence $d_i\to d$ in the patch, one can choose $(p_i,z_i)\in\mathcal L(d_i)$ with
$$
  (p_i,z_i)\to(p,z),\qquad
  q(\ell(d_i,p_i,z_i))\to q(\ell(d,p,z)),\qquad
  F(d_i,p_i,z_i)\longrightarrow F(d,p,z)                              \tag{7}
$$
in the specified topologies. The choices work for the same sequence of companion rays. For each preassigned countable family of parameters one can also require $p_i=p$ for every member of that family, on one residual set. No lower curvature bound or uniform lifespan for the unknown late evolution is assumed.

The graph of $\mathcal L$ is closed by the finite-parameter test of §2 and compact Cauchy stability. In more detail, a violation at a fixed finite parameter has a compact comparison of the geodesic and a timelike connector from the open exterior, with room at both the initial foot and arrival. A nearby solution carries the same violation. Geodesic existence through a compact parameter interval is open, so $\ell$ is lower semicontinuous. The footprints are lower semicontinuous in the following sense. If an open set meets a footprint then it meets the chronological past of a ray point at a finite parameter. This persists on nearby members of the relation by strict timelike arrival. Consequently the following enlarged graph has closed graph and nonempty compact values:
$$
  \mathcal A(d)=\{(p,z,l,H)\in\mathcal B\times S\times[0,1]\times\mathcal K(C):
     (p,z)\in\mathcal L(d),\ q(\ell(d,p,z))\le l,\ F(d,p,z)\subset H\}.
                                                                        \tag{8}
$$
Indeed if a limiting footprint had a point outside the proposed limiting $H$, a relatively open neighborhood at positive distance from $H$ would contradict the preceding persistence. The graph with **equalities** in the last two conditions is not asserted closed.

A compact-valued closed-graph map into a compact metric space is continuous in the Hausdorff distance on a residual set of its Baire domain. For a direct proof, for each closed ball of a countable family with arbitrarily small interiors covering the target, the set of parameters whose value meets the ball is closed by compactness. Remove the frontiers of all these sets. At each remaining parameter, every open set meeting the value continues to meet it nearby, by choosing a small closed ball in that open set whose interior meets the value. A finite cover gives the lower Hausdorff bound. The upper one follows from closed graph and compactness. This proof uses no separability of the **domain**.

Apply this to (8). At a continuity point approximate the tuple having $l=q(\ell)$ and $H=F$ by tuples for $d_i$. Lower semicontinuity gives the lower bound for the actual lengths, and the converging upper entries give the upper bound. The footprints lie inside the converging upper sets, and the open-hit property gives the reverse Hausdorff inclusion with arbitrary small error, using compactness of $F$. This proves (7). Restrict the construction to each of the countably many singleton parameter sets for the last claim. Length continuity is only along suitably selected companions, not along arbitrary perturbations of a single geodesic.

One may include countably many nonnegative lower semicontinuous observations on regular prefixes in (7). For each use one more compactified upper coordinate and work in the metrizable compact product. For example for $j\ge0$ fix the initial timelike unit normal and parallel transport it along the geodesic to obtain $T_\parallel$. Let $G_\parallel=\mathbf g+2T_\parallel^\flat\otimes T_\parallel^\flat$. Both
$$
   \sup_{0\le s<\ell}|\nabla^j\mathrm{Rm}|_{G_\parallel},
          \qquad \int_0^\ell |\nabla^j\mathrm{Rm}|_{G_\parallel}\,ds
$$
are lower semicontinuous by taking suprema over finite prefixes. These observations need not be finite. Convergence to infinity in their compactifications is only a lower bound on arbitrarily long or singular prefixes. No implication from a curvature integral along a single ray to a supremum over its full past is used.

## 5. Consequence for perturbations and limits of the argument

Use Theorem 4 of the locality note. If the compact-trace trapped-surface conjecture fails generically, there is an open patch of full data with (1) and no strict trapped surface in $D(O)$, in the convention being tested. Thus on its residual subset the whole family (4) persists as in (7) under **arbitrary** nearby constraint perturbations. Under the additional expansion-prescription input of §7 there cannot even be a closed acausal weakly trapped surface in the specified open spacetime region of the patch. The compact footprints witness divergent #1826 variation both before and after perturbation.

In this statement one can use unrestricted local data at any of the large radii supplied by the locality note. Indeed the tests and entire rays in (8) stay in $D^+(C)$ by their generating property, and their finite observations use compact comparisons inside a larger initial open ball. The intrinsic relation in the restricted development is the same. For the last assertion, a ray that remained inside the smaller closed-footprint domain for its whole intrinsic interval could not exit the local development at an interior point of a full extension. An exit limit would have all its initial timelike predecessors in $\overline\Omega_p$ by passage to the limit, hence its full initial footprint there by approximation. The limit would still be in the shared open development, and local continuation would contradict maximal geodesic existence there. This verifies the same closed-graph proof directly on the freely perturbable local patches, which are Baire spaces.

These statements give a family on which one could test a proposed perturbative exclusion of singular asymptotics. They do not prove that generic data have no compact terminal pasts. The same initial-direction bounds apply to compact terminal pasts caused by ordinary black holes. It is the additional absence of trapping in an enlarged region that needs to enter any such exclusion. In particular (4) is not an optical estimate on uniformly late cuts and (7) is not structural stability of a terminal singularity with a fixed profile.

## 6. Point Jacobi fields along the forced rays

There is a uniform consequence of having **surface** support for a geodesic. It concerns the angular derivative of the **point** exponential. Keep the choices of §§1–4 and restrict to vacuum in four dimensions. In a parallel orthonormal screen write the Jacobi equation as $\ddot A+\mathcal R A=0$, so that the tidal matrix $\mathcal R$ is symmetric with trace zero. The dots here denote the original affine derivative in $t$. Let
$$
       A(0)=0,\qquad \dot A(0)=I,\qquad
       J(0)=I,\qquad\dot J(0)=B_0
$$
where $J$ is the Jacobi tensor of the normal exponential from the initial rim and $B_0$ its symmetric null second form. Screen identifications are by parallel translation modulo the null direction. All lengths and singular values use the induced positive inner products.

**Proposition 4.** For all members of the compact relation of §4 at fixed data, and uniformly for the corresponding relations at sufficiently nearby data, there are common $t_0>0$ and $C<\infty$ with $2t_0<\ell$ and
$$
       \int_{t_0}^{\ell}(A^TA)^{-1}\,dt\ \le C I .                   \tag{9}
$$
For each member,
$$
 \begin{split}
     \ell<\infty:\quad &\lim_{t\uparrow\ell}
            \frac{\sigma_{\min}(A(t))}{\sqrt{\ell-t}}=\infty,\\
     \ell=\infty:\quad &\lim_{t\to\infty}
            \frac{\sigma_{\min}(A(t))}{\sqrt t}=\infty .             \tag{10}
 \end{split}
$$
In (7) one may also demand convergence of the integral of the trace in (9). For a finite limiting length this gives uniform smallness of the tail integrals on the selected companions as $t$ approaches that length from below, discarding any fixed finite prefix of the sequence as necessary.

*Proof.* At every $0<t<\ell$, generation beyond $t$ excludes focal points to the rim. In particular $J$ is invertible. The Wronskian of $J$ with itself vanishes, hence $\dot J J^{-1}$ is symmetric. Reduction of order gives
$$
             A=JD,\qquad D(t)=\int_0^t(J^TJ)^{-1}\,d\tau .
$$
Indeed the derivative of $J^TJ\dot D=I$ and the symmetry of $J^T\dot J$ give $2\dot J\dot D+J\ddot D=0$, with the required initial data. Consequently $A$ is invertible and
$$
             (A^TA)^{-1}=D^{-1}\dot D D^{-1}=-(D^{-1})^{\displaystyle\cdot}.
$$
The positive decreasing matrix $D^{-1}$ has a finite limit at the far end. On a common short regular prefix, $J$ has bounded norm and all geodesics exist by compactness of the initial family and finite Cauchy stability. In particular $D(t_0)\ge c t_0 I$. This proves (9). It uses no curvature assumption beyond the symmetry in the Jacobi equation. The trace integral is a nonnegative lower semicontinuous observation as in §4, since truncated integrals along the relation depend continuously on the regular prefix. Subtracting convergent prefix integrals from the convergent totals proves the tail assertion.

For $\ell<\infty$ take $r=\ell-t$ and $s=\log(\ell/r)$. For $\ell=\infty$ take $r=t$ and $s=\log(t/t_0)$. Both have $dt=r\,ds$. Write $A=\sqrt r\,Y(s)$, $Q=r^2\mathcal R$ and use primes for $s$ derivatives. Then
$$
    Y''=(I/4-Q)Y,\qquad
    S=Y'Y^{-1}=S^T,\qquad
    S'=I/4-Q-S^2,\qquad
    \int_{s(t_0)}^\infty\|Y^{-1}\|_{\rm F}^2\,ds<\infty .             \tag{11}
$$
Symmetry follows from the vanishing Wronskian of $A$ with itself. Put $m=\operatorname{tr}(S)/2$. The vacuum equation gives $m'=1/4-\|S\|_{\rm F}^2/2\le 1/4-m^2$. Since $S$ is regular on the whole open half-line,
$$
                -1/2\le m(s)\le\tfrac12\coth(s/2)\qquad(s>0).
$$
Below the lower bound scalar comparison would force blow-down in finite forward time. Above the upper bound reverse comparison would force blow-up at positive $s$. Equivalently integrate the differential inequality for $\log|(2m-1)/(2m+1)|$ on the offending component. Thus $\int_b^{b+1}\|S\|_{\rm F}^2\,ds\le C_1$ for $b\ge1$. By $(Y^{-1})'=-Y^{-1}S$, the norm of $Y^{-1}$ varies by at most the factor $\exp(\sqrt{C_1})$ across such an interval. Its square integrability now forces its norm to tend to zero. This proves (10). The same argument bounds its supremum on any late tail by a constant times the $L^2$ norm there. It therefore also applies uniformly to the selected companion tails in the finite-length case. Here the finite endpoint and rescaling are taken separately on each companion.

In particular a bounded point Jacobi field of the form $A(t)v/\sqrt{\ell-t}$ for one fixed nonzero $v$ is impossible even on a sequence approaching a finite endpoint. There is no such conclusion for $J$ in place of $A$. The distinction matters for a null congruence which focuses precisely at a missing endpoint. A second use of (11), giving restrictions on the curvature including rotating profiles, is in [terminal-tides.md](terminal-tides.md).
