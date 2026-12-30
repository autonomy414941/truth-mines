# The null index equality and a solid-angle bound through the entire horizon

**Paper argument for audit, 30 December 2026.** We continue the [escaping-clock test](escaping-clocks.md). Its family of limiting pasts $P_s$, $0<s<L$, has a property substantially stronger than small perimeters of late sections. Almost every such horizon has the **point-cone index equality in both screen directions**, and the natural area density divided by a point Jacobian is transported exactly along it. No common differentiable parametrization of the sky of the escaping receivers is assumed. The result allows new generators to start at later sections.

## 1. Geometric normalization

Fix a smooth Cauchy foliation through $\Sigma$. Write $Y_n$ for the integer cuts, $n=0,1,\dots$, and allow any countable collection of additional future cuts of this foliation. Put
$$
  S(p)=\int_0^L{\bf1}_{\{p\notin P_s\}}\,ds,\qquad
                E_s(Y)=P_s\cap Y,\qquad N_s=\partial P_s .
$$
The function $S$ is nondecreasing on future causal curves by the past property. On each cut $Y$ let $dA_Y$ denote intrinsic area and $\partial^* E_s(Y)$ the reduced boundary. Let $T_Y$ be its future unit normal as a spacelike Cauchy slice. Norms of weak spatial derivatives below are taken in its induced metric. Write $D_Y$ for the spatial differential.

**Theorem 1.** For almost every $s$ the following assertions hold on every indicated cut. At area almost every point of $\partial^*E_s(Y)$ the reception function restricted to $Y$ has an approximate differential with $0<|D_Y S|<\infty$ and value $S=s$. There is a unique future generator through the point, with finite remaining affine length. Give it affine velocity
$$
                K=|D_Y S|T_Y-D^Y S .                               \tag{1}
$$
This normalization agrees by parallel transport at all later indicated cuts, almost everywhere on the starting cut. Write $R$ for the remaining affine duration in this normalization. Thus $R=\ell_Y/|D_Y S|$ if $\ell_Y$ is the duration in unit energy against $T_Y$. Use the point screen Jacobi tensor $A$ in a parallel frame, with $A(0)=0,A'(0)=I$ in parameter (1), and set
$$
                    \alpha=\lim_{t\uparrow R}\det A(t).
$$
Then $0<\alpha\le R^2$ and
$$
           \Omega_s(Y)=\int_{\partial^* E_s(Y)}
                                  \frac{dA_Y}{\alpha}\le4\pi.       \tag{2}
$$
For a transported bundle of generators let $J$ be the transverse Jacobi tensor normalized by $J(0)=I$ and with derivative the null shape of the horizon. At almost every reduced starting point we have
$$
 \begin{split}
   J(t)&=A(t)\int_t^R (A^t A)^{-1}(w)\,dw,\\
   \frac{\det J(t)}{(R-t)^2}&\ \uparrow\ \frac{1}{\alpha},
               \qquad \frac{J(t)A(t)^t}{R-t}\longrightarrow I.       \tag{3}
 \end{split}
$$
The derivative and normalization of $J$ at a possible initial endpoint of a generator may be read by continuing the Jacobi solution back from an interior cut. No assertion of classical smoothness of a whole starting cut is made. A superscript $t$ on a matrix denotes transpose, and the one-sided arrow allows constancy. In particular $\Omega_s(Y_n)$ is nondecreasing in $n$, and $dA/\alpha$ is preserved exactly on the old generators. The total (2) is strictly positive on the initial slice in the marked problem, and hence on every later indicated cut.

## 2. The bound on a cut and the value of the differential

On each indicated cut the reception calculation of [escaping clocks, §3](escaping-clocks.md) applies with that cut for start. In the varying case use a compact comparison containing the part of $Y$ in the future of $K$, with margins. All curves from $K$ to the arcs cross this patch, and the part reached there is in a fixed compact subset of its interior by the finite time comparison. Causal competitors from the patch to the arcs are confined backward through the patch down to $\Sigma$ as far as needed for this assertion. More explicitly, a point in the patch before a receiver has a past to the initial slice, which must meet $K$. Up to the patch the backwards comparison from a compact enlargement gives confinement. Acausality of the patch follows from the same comparison with a temporal coordinate adapted to $Y$. The transition layer of the clipped $S_i$ therefore has compact support in its interior. The first inequality and the last-fraction bound of [cone volume](cone-volume.md) use at most the volume swept above $\Sigma$, and the second uses only that each reception angle yields at most one arrival on the starting patch. The argument for the limiting derivative, direction, finite lengths and weighted bound is unchanged, with the same tightness. In particular $S-L\in W^{1,1}(Y)$ with compact support.

The sky estimate localizes in the **value of reception**. For each open interval $I\subset(0,L)$, restrict (10) of escaping clocks to tests supported in
$$
                     \{S\in I,\ |D_Y S|>0\}.
$$
In the finite calculation restrict to $S_i\in I$, gaining $4\pi |I|$ in the cube of the bound in place of $4\pi L$. On the support of the limiting test the extra indicator tends to one almost everywhere after subselection. The error in the linear functional goes to zero by uniform integrability of the differentials. All right-hand bounds still apply by positivity. Duality gives
$$
               \int_{\{S\in I,\ |D_Y S|>0\}}
                \frac{|D_Y S|^3}{b_Y\ell_Y^2}\,d\mu_Y\le4\pi |I|.     \tag{4}
$$
Here $b_Y$ is the point area divided by $\ell_Y^2$ in the unit energy normalization. Rescaling the initial tangent by $c$ divides the point matrix at the same geometric event by $c$, so that $\alpha=b_Y\ell_Y^2/|D_Y S|^2$.

Use Sobolev coarea in its measure form for the sublevels of $S$. For almost every $s$ the sublevel $\{S<s\}$ equals $E_s(Y)$ up to a null set, by the monotone definition and Fubini, and their reduced boundaries agree up to area zero. The coarea measure $ds\,dA_{\partial^* E_s(Y)}$ has marginal $|D_Y S|\,d\mu_Y$ on the cut and is concentrated on $s=S(x)$ with the precise value. To see the last point, apply coarea to the truncations to rational subintervals and local spatial tests. Thus all almost everywhere assertions on the active points with nonzero weak differential apply to area almost every reduced point for almost every $s$. One can use the given pointwise representative $S$ there, since changing it on a volume-null set costs zero coarea measure. In particular (1), its generator and the positivity of $\alpha$ follow, with uniqueness because at a point of approximate differentiability any future generator has the same inward direction. For that last assertion the past of a short later point lies in $P_s$, hence has $S\le s$. Its solid half-cone on the cut suffices to determine the direction as in escaping clocks. The inequality $S\le s$ holds pointwise there. Applying coarea in (4) and using the countable rational intervals proves (2).

For the horizon argument we also need that an interior generator point on a cut is a reduced point, up to area-null exceptions. In fact a short past and future portion of the generator give two smooth supporting cones with the same first-order tangent. The local horizon graph over spacelike coordinates is semiconvex or semiconcave according to orientation. It is differentiable at the interior point with nonzero spatial slope, and the nearby supporting slopes tend to that value. Thus its section is locally a Lipschitz graph separating the two sides, with a well-defined tangent and limiting normal there. The reduced-boundary assertion follows, or follows almost everywhere on the graph by ordinary Lipschitz regularity. The area changes used next are those justified in [terminal flux, §4](terminal-flux.md) and [affine limits, §1](affine-limits.md), using [Chruściel–Delay–Galloway–Howard, Theorems 5.1, 5.6 and Remark 5.7](https://arxiv.org/abs/gr-qc/0001003v2).

## 3. A two-cut first variation

Fix a good parameter $s$ for the countably many cuts. Let $x$ be a reduced point of one cut with the properties above, and $q$ the intersection of its generator with a later cut. Almost every such $x$ has $q$ satisfying the same properties. Indeed the backward projection from the later interior points to the first cut is countably Lipschitz on pieces with a common short generator history and future, by the two cone supports and smooth finite flow. Exceptional area-null sets therefore have area-null images. Use the countably many cuts simultaneously.

Let $K_x$ be (1) at $x$ and $K_q$ its parallel transport. For tangent vectors $v,w$ of the respective cuts satisfying
$$
                       \mathbf g(K_q,w)-\mathbf g(K_x,v)<0,
$$
the displaced initial point precedes the displaced final point for all sufficiently small positive displacements in these directions. This follows by the null first variation with a linearly decreasing tangential pairing, as in [cone volume, §2](cone-volume.md), and remains true in smaller open cones of such displacement pairs. Approximate differentiability at both points and $S(x)=S(q)=s$ therefore give
$$
                             D_Y S(v)\le D_{Y'}S(w).
$$
For rigor take pairs of good displacements with the indicated limits after division by the small scale, first using fixed positive cone openings and then shrinking them. The product of the approximate differentiability sets has full density. The comparison is by monotonicity of $S$ along causal curves. The two linear functionals on the pair of tangent spaces must be proportional since the inequality holds throughout the strict half-space. On the initial slice $D_Y S(v)=-\mathbf g(K_x,v)$ fixes the factor. Hence
$$
                             D_{Y'} S(w)=-\mathbf g(K_q,w),
$$
and the null condition fixes the future normal part of $K_q$ as in (1). This proves the asserted affine normalization across sections. No estimate on the transverse derivative of the direction field in the $s$ variable has been used.

## 4. The terminal index gap

Start first at an interior section on the generators of interest. In the transported affine normalization let $A,J$ start there. Countable Lipschitz decomposition of the flow on that section and the optical equation along the Alexandrov generators give the area ratio $j(t)=\det J(t)>0$ on each proper prefix. Normalization (1) need only be measurable. For the area calculation first flow in a smooth unit energy normalization at the starting cut, then change the affine parameter separately on each generator. The variable time needed to land on a later section changes a tangent variation by a multiple of the generator, without changing screen areas. This avoids differentiating $|D_Y S|$. Let $t_n$ denote arrival at $Y_n$ for sufficiently large $n$. The images are interior generator points and have no multiplicity since a null corner in the horizon is impossible. Using (2), the normalization just proved and $\alpha_{Y_n}\le(R-t_n)^2$ gives
$$
            \int_{\text{starting piece}}\frac{j(t_n)}{(R-t_n)^2}
                                     \,dA_Y\le4\pi.                 \tag{5}
$$
Use the area argument on disjoint pieces, or exhaust the entire portion of interest. Here $t_n\uparrow R$ by inextendibility. Concavity of $j^{1/2}$ by vacuum Raychaudhuri gives a finite nonnegative one-sided limit at $R$ and monotonicity of $j(t)/(R-t)^2$. Thus that ratio has a finite limit almost everywhere by (5).

There is no conjugate point to the initial point on any proper prefix. The matrix $A^{-1}J$ is symmetric by the fixed-target index identity, or by writing $J=L_0+A J'(0)$ with $L_0$ of data $(I,0)$ and using the Jacobi Wronskians for $A,L_0$. It is positive near zero, and remains so by invertibility. Its derivative is $-(A^t A)^{-1}$. Therefore
$$
            A^{-1}J=C+\int_t^R(A^t A)^{-1}(w)\,dw,\qquad C\ge0 .
$$
The proof of [clock cones, §4](clock-cones.md) applies with dimension two. In detail, positivity of $\alpha$ gives $(R-t)A'A^{-1}\in L^2(dz)$ on $z=\log(R/(R-t))\ge1$ by the log identity. The smallest eigenvalue of the integral is at least $(R-t)\exp(-o(\sqrt z))$. A positive eigenvalue of $C$ would therefore force $j(t)/(R-t)^2$ unbounded, contrary to (5) and monotonicity almost everywhere. Thus $C=0$. The transition matrices over bounded $z$ intervals tend to the identity, with norm bound $\exp(C_0\sqrt v)$ over intervals of length $v$ on the tail. Integrating with density $e^{-v}$ gives the second line of (3).

For a starting cut $Y$ possibly through generator endpoints, take a fixed later cut $Y'$ as intermediate. On its interior points corresponding to these generators, solve the Jacobi system backwards to $Y$. The transverse area factor $j_0$ of that projection is nonnegative, by the nonsingular flow through every interior point and the finite segment limit. The exceptional images, including the projection of $j_0=0$, have zero starting area by the Lipschitz area formula. This can be done on the set of interior points whose generators reach $Y$ on the side, as in [affine limits, §1](affine-limits.md). On this set the generator field is countably Lipschitz and the derivative giving the backward screen map holds almost everywhere on the set by density in the local cut parameters. Its image covers the starting reduced points under consideration. Thus at almost every such point there is a Jacobi field system invertible back to that point. Normalize to $J(0)=I$ there. The same area estimates, or multiplication of the area ratio already proved from $Y'$ by $1/j_0$, give finiteness of the limiting ratio. The Wronskian and point determinant argument just used gives (3) also from these starting points. Symmetry of the shape is preserved in the backwards nonsingular propagation.

## 5. Exact transport and a tail bound

For a start $x$ and later intersection $q$ at parameter $b$, the area ratio to a common later section from $x$ is $j_x(b)$ times that from $q$. The remaining affine duration to the end at that common section is identical under the two normalizations. By (3) this gives
$$
                         \alpha_q=j_x(b)\alpha_x .                 \tag{6}
$$
Applying the area formula as above proves the exact transport of $dA/\alpha$. For a starting point at an endpoint one may equally use the backwards formula $dA_x=j_0\,dA_q$ on the selected generators, with $j_x(b)=1/j_0$. The selected images are measurable up to completion, by decomposing the generating relation on compact flow domains and using measurable representatives for the good points. At most $4\pi$ total angle is available to all the generators, including those newly entering at later cuts. At $Y_0$ the perimeter is positive by the bounded positive-volume shadow and the marked isoperimetric inequality. This proves Theorem 1. $\square$

For example, write $D_n(\rho)$ for the good part of the cut of $N_s$ on $Y_n$ with $R\le\rho$. Then
$$
                         |D_n(\rho)|_2\le4\pi\rho^2.               \tag{7}
$$
A related bound holds on a section cutting across the good generators at any fixed small remaining affine duration $\rho$ measured using (1). In the generator parameter measure the area there is at most $4\pi\rho^2$ by the pointwise monotonicity in (3) and (2). This latter statement is about screen area along the flow. It does not assert the existence of a smooth section at that duration.

In flat spacetime a smooth timelike receiver has $\alpha=R^2$ and (2) is equality on a full uncut sky. The inequalities allow loss of angles. The theorem supplies the exact terminal optical boundary condition on the selected generators of the limiting past. It does not give uniform regularity, a completed vertex, visibility from infinity or a contradiction to the vacuum field equation.

## 6. The exact cubic spacetime density

There is a volume interpretation of the limiting angle
$$
                       \Omega_s^\infty=\lim_n\Omega_s(Y_n).
$$
In a temporal splitting use the same formula (1) on the slice through $p$ at points with $0<S(p)<L$ and nonzero approximate spatial differential. Use this velocity to define $R(p)$ by geodesic lifetime. Ignore the remaining points. For any open subinterval $I\subset(0,L)$ put
$$
        W_I(\rho)=\operatorname{vol}\{p\in I^+(\Sigma):
                     S(p)\in I,\ |D_Y S|(p)>0,\ R(p)<\rho\}.
$$
Then
$$
     \boxed{\quad \frac{3 W_I(\rho)}{\rho^3}\ \uparrow\
              \int_I\Omega_s^\infty\,ds\quad(\rho\downarrow0),\qquad
                       0<\int_I\Omega_s^\infty\,ds\le4\pi|I| .\quad} \tag{8}
$$
The signs and scale can be checked in the rest frame of a regular flat observer with full sky. A shell of remaining radius $\rho$ contributes $4\pi\rho^3/3$ per unit proper time, provided the shell clears the initial slice.

Here are details of the limiting change of variables. On a compact interval of the foliation parameter $v$ the reception estimates apply on each slice. The weak spatial differentials can be taken jointly measurable, using spatial difference quotients at approximate differentiability points or limits of mollified derivatives. Lifetime is measurable by smooth flow on proper prefixes. For the exceptional cut sets one may take the conditions on $S$ and its approximate differential, existence of the prefixes, and the cut integral bounds first. The coarea measures on the sections may be integrated in the two parameters by the usual measurability of the perimeter measures. In a coordinate box this follows, for example, by testing against continuous compactly supported functions, using the supremum over countably many smooth compactly supported vector fields in the dual formula for weighted perimeter. The generator regularity input on the fixed integer cuts holds for almost every $s$. Away from them we need only the interior graph area calculation and its transverse intersection with a smooth temporal level.

Write $N$ for the positive lapse, so $d\operatorname{vol}=N\,dv\,d\mu_{Y_v}$. Apply Sobolev coarea on $Y_v$, using the positive derivative set and then Fubini. This gives
$$
 W_I(\rho)=\int_I\int_0^\infty\int_{\partial^*E_s(Y_v)}
              {\bf1}_{R<\rho}\frac{N}{|D_Y S|}\,dA_{Y_v}\,dv\,ds .
                                                                    \tag{9}
$$
For almost every $s$ and almost every $v$ the cut assertions hold. On the horizon for fixed such $s$, points where generators begin cost zero area on almost every cut by the horizon regularity input in [terminal flux, §4](terminal-flux.md). Thus in (9) we may restrict to interior generators. For these points $dv/dt=|D_Y S|/N$ in our affine normalization, by the two-cut comparison with an integer section. One can make this comparison using a **later** integer cut and project back. Where the generator is interior the backwards area factor is strictly positive, so null sets transfer in both directions. Countably many compact regular pieces suffice. This proves compatibility in (9), independently of normalization on a null set of parameters.

To see the measure on the full family explicitly, start with all good reduced points on $Y_0$, then on each $Y_n$ take the good interior points not on any preceding selected generator. If a generator begins exactly at an integer exceptional point it can be counted on a later integer cut. We may equivalently select at the first integer cut at which it is interior, since propagation is exact from good reduced starting points. Use the measures $dA/\alpha$ on these disjoint pieces. By (6) their sum has mass $\Omega_s^\infty$. All active interior generator pieces in (9) are covered up to null sets by following such cuts backwards as well as forwards, since every future generator reaches all sufficiently late integers. Lipschitz projection from an interior cut with the requisite prehistory discards only null sets in this covering. Each selected generator has a positive range $0<r<R_{\rm start}$ of remaining durations above the original slice, up to its initial endpoint there or later. This range and the transverse area factors are measurable on pieces by the finite-flow construction and membership in the closed horizon at earlier rational temporal levels.

On one such generator the density in (9) is therefore $\alpha(r)\,dr$ times its transported measure, integrating for $0<r<\min(\rho,R_{\rm start})$. Here $\alpha(r)$ denotes the remaining point determinant from the event with that remaining duration. For this calculation it can be defined between the good cuts by (6), or equivalently by the remaining area ratio limit in (3). The same ratio is available back to every interior point of that generator by nonsingularity of the optical equation. In particular
$$
              0<\alpha(r)\le r^2,\qquad
                       \alpha(r)/r^2\uparrow1\quad(r\downarrow0).
$$
Indeed $\alpha(r)$ equals the area determinant transported from a fixed interior point times its $\alpha$, and (3) and chord concavity give both assertions. Extending the ratio by zero past $R_{\rm start}$, the normalized inner integral in (9) is an average of this ratio at $r=\rho b$, $0<b<1$, with probability density $3b^2 db$. It increases to one. Monotone convergence first over the selected generators and then in $s$ gives (8). This result describes the part of spacetime where the reception parameter has nonzero spatial derivative. There is no assertion that this part exhausts every escaping region.
