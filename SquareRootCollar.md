# Future null infinity from a one-sided observer bound above the square-root scale

**Paper theorem for audit.** This strengthens ExteriorDelay.md, with a new local estimate in NullAction.md. We obtain the full initial-ball generator test under a hypothesis only on a future flow from one fixed outgoing null hypersurface. No curvature-growth assumption, Cauchy time gauge, condition on the observer on the opposite side, or estimate near the center of collapse is required. In the Cauchy formulation of the test the lapse can be controlled separately from the deformation. Neither assertion constructs a suitable observer for generic data.

## 1. Statements

Use the smooth maximal globally hyperbolic vacuum development of complete data on $\mathbb R^3$, with
$$
       g-I=O_8(|x|^{-\lambda}),\qquad k=O_7(|x|^{-1-\lambda}),
                       \qquad \lambda>1/2 ,
$$
in Cartesian end coordinates, with an additional power of decay per spatial derivative. Let $w$ be area radius on initial coordinate spheres. Use the known exterior and the optical normalization of ExteriorDelay.md (1) with the outgoing boundary $C_0$ from $w=w_b$, for $w_b$ sufficiently large. In particular
$$
 u|_\Sigma=-w,\qquad v|_\Sigma=w,\qquad e_4(v)=1,\quad
 e_3=-2\nabla v,\quad T_o=e_4+e_3/4,\qquad C_0=\{u=-w_b\}.
$$
Denote the spacetime metric by $\mathbf g$. It is convenient to let $G_Y=\mathbf g+2Y^\flat\otimes Y^\flat$ for any unit timelike field $Y$.

**Theorem 1.** Fix $1/2<\beta\le1$ and fixed $c>0,K<\infty$. Suppose there is a common smooth future unit timelike field $T$ near the following flow region in the development. At every point of $C_0$ of sufficiently large $v$ the boost satisfies $-\mathbf g(T,T_o)\le K$, and the forward flow from that point exists for proper time
$$
        0\le h\le c v^\beta,\qquad
                    |\nabla T|_{G_T}\le K v^{-\beta}               \tag{1}
$$
throughout that interval. Here $v$ in (1) is the crossing label kept constant on the flow line. Then future null infinity is complete in the sense of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). Specifically, the fixed outgoing boundary is complete, and for each $A>0$ and **all sufficiently large** $R$ every inward generator of the positive-time dependence boundary of the coordinate ball with rim $w=R$ crosses $C_0$ and continues on that boundary for at least affine length $A$ beyond the crossing. The initial velocity is the future slice normal minus the outward spatial unit normal at the rim.

The field need only be smooth up to the crossing with some local smooth extension. The exponent restriction in this result is strict. In particular a bounded deformation with no decay does not meet (1).

**Theorem 2.** Alternatively take any smooth Cauchy time $0\le t<\infty$ from the initial surface, with the initial labels $x$ transported by its future unit normal $T$ and lapse $n$. Suppose $n,n^{-1}$ are bounded on $|x|\ge a+jt$ for $a>0,\ 0\le j<1$, and there $|n-1|\le C(1+t)^{-\eta}$ with $\eta>0$. Fix
$$
  1/2<\beta\le1,\qquad 0<2\nu<\min(1,\eta,\lambda),\qquad 1-2\nu\le\beta .
$$
It suffices to assume for all sufficiently large $t$, for any fixed $\varepsilon>0$ and $K<\infty$,
$$
       |\nabla T|_{G_T}\le K t^{-\beta}
            \qquad \text{on } \big||x|-t\big|\le\varepsilon t^{1-\nu}.
                                                                    \tag{2}
$$
Here the bound is required only for one choice of the constants. When $\eta,\lambda\ge1$ one can take **any** $\beta>1/2$ up to one and any band exponent $1-\nu>1/2$ with $1-\nu\le(1+\beta)/2$, taking $\nu>0$. The version for merely bounded exterior lapse with bounded reciprocal and inverse-time deformation in the speed band is unchanged from ExteriorDelay.md Theorem 2(1).

## 2. Extending the observer to the known side

We use [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) as in IntegrableExterior.md §1.1 and ExteriorDelay.md §2. Use the conclusions of the latter section including
$$
 \begin{gathered}
      \mathfrak r\asymp v,\qquad  (2\Omega)^{\pm1}\le C,\qquad
      e_3(u)=\Omega^{-2},\\
 |\nabla e_3|_{G_o}+|\nabla e_4|_{G_o}
        \le C v^{-1}(v/|u|)^\xi,\qquad G_o=G_{T_o},
 \end{gathered}                                                       \tag{3}
$$
where $\mathfrak r$ is section area radius. Losses $\xi>0$ can be taken arbitrarily small by choosing the exterior sufficiently far out. We will need a further consequence of the incoming curvature flux. With $W$ the spacetime Riemann tensor,
$$
   \int_{-v}^{-w_b}\sup_{S(u,v)} |W(e_3,\cdot,\cdot,\cdot)|_{G_o}
                             \,\Omega_{\max}^2\,du
                         \le C v^{-1+\xi}.                         \tag{4}
$$
Here $\Omega_{\max}$ is the maximum on the section. This estimate uses no outgoing extreme component $\alpha_{\rm curv}=W(e_4,\cdot,e_4,\cdot)$.

To check (4), use §3.1.2 and (3.4) of Shen with auxiliary loss $\delta_0\ll\delta\ll\xi$. Put $y=|u|$ and decompose $w_b\le y\le v$ into intervals $Y\le y\le2Y$ truncated at $v$. For the incoming extreme component $\underline\alpha$ and the group $\Psi=(\beta_{\rm curv},\check\rho,\check\sigma,\underline\beta)$, the incoming flux bounds through two scaled angular derivatives give
$$
 \begin{aligned}
 \left(\int_{Y\le y\le 2Y}\|\underline\alpha\|_\infty^2\,dy\right)^{1/2}
   &\le C v^{-1+2\delta}Y^{-1/2-2\delta},\\
 \left(\int_{Y\le y\le 2Y}\|\Psi\|_\infty^2\,dy\right)^{1/2}
   &\le C v^{-3/2+\delta}Y^{-\delta}.
 \end{aligned}                                                       \tag{5}
$$
Indeed in those bounds use the ending value $u=-Y$, the uniform lapse comparison and $\mathfrak r\asymp v$. The angular $H^2$ inequality in scaled units costs $C/v$ on passing from ordinary area $L^2$ to the supremum after summing through two $\mathfrak r\mathcal D$ derivatives. It follows for example by the uniform chart comparisons on this section from incoming transport as in ExteriorDelay.md §2, first using scalar $W^{1,2}$ into $L^4$ for the tensor norm and the norm of its scaled derivative, then $W^{1,4}$ into the supremum. Use the scalar derivative inequalities for these norms. This argument needs no bounds on second derivatives of the charts. Undoing the renormalizations in $\Psi$ adds products of null forms bounded by $C v^{-2}(v/y)^{2\xi}$ by (3). In dimension four the other entries with an $e_3$ slot are linear combinations of the indicated null components, by the algebraic vacuum identities. Now use Cauchy–Schwarz at cost $C\sqrt Y$ on each interval and sum the geometric bounds, with $2\delta<\xi$ and $2\xi<1$. This gives (4).

Fix
$$
             1/2<\alpha<\alpha'<\beta,\qquad
                   0<\xi<1-\alpha'.
$$
On the known side extend the crossing values by parallel transport **backwards along $e_3$**, obtaining $T_-$ for large $v$. By (3) the integral of $|\nabla T_o|_{G_o}+|\nabla e_3|_{G_o}$ on each such ray is uniformly bounded. Thus parallel transport and its inverse are bounded in $G_o$ by Gronwall, in particular $|T_-|_{G_o}\le C$. For the derivative of $T_-$ at the crossing we know the derivatives tangent to $C_0$ from (1) and $\nabla_{e_3}T_-=0$. These directions span with a uniform condition number by the normalization of $e_4,e_3$. For any vector $X$, commute through $\nabla_{e_3}$ to get
$$
   (\nabla_{e_3}\nabla T_-)(X)
       =\mathbf R(e_3,X)T_--\nabla_{\nabla_X e_3}T_- .
$$
Use the parallel transport bounds and (4) to conclude
$$
              |\nabla T_-|_{G_o}
                      \le C(v^{-\beta}+v^{-1+\xi})\le C v^{-\alpha'} .
                                                                    \tag{6}
$$

For clarity the fields can be joined smoothly while keeping $T$ unchanged on the inner side. On a strip $0\le y-w_b\le2\sigma(v)$ use the original smooth extension a little to the known side of $C_0$. Choose $\sigma(v)>0$, at most one, so small there that this extension still has bounded boost and derivative at most $C v^{-\alpha'}$ in $G_o$. This is possible by compactness on bounded intervals of $v$. A smooth choice with $|\sigma'|\le C$ is obtained by covering the large half-line by fixed overlapping unit intervals, taking admissible positive widths on slightly enlarged closed intervals and averaging with a fixed translated partition of unity. At a given $v$ every width in the average is admissible. The two fields differ by $O(\sigma(v)v^{-\alpha'})$ on the strip by transport along $e_3$ from their identical trace and (3), (6). Interpolate with a smooth cutoff of $(y-w_b)/\sigma(v)$ changing from the original to $T_-$ between 1 and 2, normalizing the future timelike combination to unit length. The cutoff costs $C/\sigma(v)$ by (3). This gives a smooth extension of bounded boost and derivative $O(v^{-\alpha'})$ on the known side.

The extended observer flows backwards for proper time at least $c_1 v^{\alpha'}$ from every sufficiently late crossing. Indeed the optical $u,v$ speeds are bounded by (3) and the boost. The path stays on the known side with $v$ comparable to its starting value and $u+v$ positive and comparable to that same value. Compactness of finite optical triangles gives continuation for this interval. Therefore the hypotheses of ExteriorDelay.md Theorem 1, **with exponent $\alpha'$ in the flow bounds**, now hold on both sides. We give the needed changes to its proof for the larger exponent range.


## 3. Past containment and energy

Take $\alpha$ as above and $0<\delta_1<1$ so close to one that $\alpha(1+\delta_1)>1$. Use $\kappa,e$ of NullAction.md Theorem 2 with gain $\delta_1$. All constants can depend on them. The geometric comparisons, time $f$, smoothly interpolated observer $\widehat T$ and strip of ExteriorDelay.md §3 use only $\alpha<\alpha'$ and $\alpha<1-\xi$. They give on that domain
$$
  |\nabla\widehat T|_{G_{\widehat T}}\le C (1+f)^{-\alpha},\qquad
    c|X|_{G_{\widehat T}}\le df(X)\le C |X|_{G_{\widehat T}}
                   \quad\text{for future causal }X .               \tag{7}
$$
Here $f=u+v$ on the known side and $f=\bar v-w_b+C_* h$ inside, with $\bar v$ the crossing label. At their common interface use the respective one-sided differentials. In the observer flow charts of radius $L=c_2\bar v^\alpha$ the positive metric is uniformly comparable to Euclidean, and $f\asymp\bar v$. On the inner side take
$$
           H=h\,[-\mathbf g(T,V)]_{\rm crossing},
                       \qquad V=-\nabla u\text{ on }C_0.
$$
The harmonic coordinates and graph assumptions for NullAction.md in units $L$ follow as in ExteriorDelay.md §4. To specify the regularity, OpticalShear.md §2.1 applies to the positive metric using only coordinate comparison and the bound on $\nabla T$ in those units, for the fixed finite $p=4/e$. The spacetime metric and $T$ have the same $W^{1,p}$ bounds. The known-side field $e_4$ has these bounds up to the null graph by (3). Its trace and the tangential lapse estimate of ExteriorDelay.md (6) give the $C^{0,1-e}$ bound of the affine field and hence $C^{1,1-e}$ of the graph. Smoothness is used separately at each finite crossing.

Fix $B>0$. For a future causal arc with $B\le H\le 2B$, partition as in ExteriorDelay.md §4, now with full physical step comparable to $L(H/L)^\kappa$. By (7) of NullAction.md its delay decrease is bounded by
$$
                C_B L^{-1-\delta_1}\Delta f .
$$
Indeed in unit coordinates the loss is bounded by the step parameter times $C(H/L)^{1+\delta_1}$, and on a full step the change of $f$ is comparable to the physical step. One last partial step costs at most $C_B L^{-\delta_1}$. Since the physical step is $o(1+f)$, the total possible loss on any such arc in $f\ge f_0$ tends to zero as $f_0\to\infty$, by integrability of $(1+f)^{-\alpha(1+\delta_1)}$. This proves the past containment assertion in that section. A backwards causal path from $0<H\le B$ stays at $H\le 2B$ until entering the known side or reaching $f_0$. The inner lateral edge is inaccessible before this, and the past at bounded $f$ is precompact up to the bottom for compact starting sets.

Use the causal supremum cutoff of ExteriorDelay.md §5. Its Lipschitz bound follows from (7) and time separation along observer lines, exactly as there. The cost is at most $\exp(C_D(1+R^{1-\alpha}))$ for each fixed physical width $D$ about the crossing $\bar v=R$. The initial bound on $f=f_0$ and volume bound in §§5–6 there are polynomial in $R$ and use only the fixed-width past containment and initial decay. ObserverEnergy.md (3), (9) with $r=(1+f)^\alpha$ therefore gives for every fixed $D$
$$
              \sup_{\max\{|\bar v-R|,\ |h|\}\le D}|W|_{G_T}
                   \le M=\exp(C_D(1+R^{1-\alpha})).                 \tag{8}
$$
One uses a slightly larger fixed cutoff support. These applications need $\alpha<1$ and the integrability in the preceding paragraph. The stronger lower bound on $\alpha$ in ExteriorDelay.md is used in its original delay estimate and in its later shape estimate, which we replace.

## 4. The optical estimate with a single logarithm

For $1/2<\alpha<1$ the second logarithm of the two-dimensional method in ExteriorDelay.md §7 could prevent a bootstrap improvement. Use instead the three-dimensional tangential estimates of TangentialShear.md §§2,4–6. We detail their localization to check the use of (8) and exponents.

Take any fixed interval $|\tau|\le D_1$, $D_1\ge 8$, in the parameter of ExteriorDelay.md §7. The incoming affine velocity is $P=e_3$ at the crossing, $a_1=-\mathbf g(T,P)$, $p=P/a_1=\partial_\tau=T+\nu$. The geodesic continuation, boost bounds and negative-time strip there use only (1), (3), the extension and the observer boxes. They give $a_1^{\pm1}\le C$ and the existence of all these individual rays, with $\tau<0$ on the known side. They remain in (8), including physical unit neighborhoods, by choosing $D$ sufficiently large depending on $D_1$. At the initial sphere the unit angular derivatives of the two null normals are $O(R^{-1+\xi})$, as is the $1/2$-Hölder seminorm of the affine trace on unit label disks. The latter uses the fourth-power estimate of ExteriorDelay.md (5). On the negative strip the null shape has size at most $C_{D_1} R^{-1+\xi}$ by (3).

Put
$$
         s=R^\alpha,\qquad h_1=C/s,\qquad
         q=(1-\alpha)/\alpha<1,\qquad
         0<k_0<\min(1/2,1-q),\qquad B_*=s^{-k_0}.
$$
We have $|\nabla T|_{G_T}\le h_1$ on the larger observer boxes, $R^{-1+\xi}\le s^{-1}$, and $\log M=O_{D_1}(s^q)$. The ambient orthonormal frame starting with $T$ on a packet of fixed physical size has
$$
       |\nabla\text{frame}|_{G_T}
            \le C(s^{-1/2}+s^{-1}\log(2+s M))=o(B_*).              \tag{9}
$$
Use exactly the localized Newton potential argument of ExteriorDelay.md §7 with $L_1=\sqrt s$. The bounded-coordinate and observer arguments on the large box need no curvature assumption. In the divergence and curl estimate for the frame the direct $M$ bound is used only within a ball of scaled radius $c'/(2+s M)$ about each evaluation point. In particular (8) on a fixed physical neighborhood is sufficient for one frame over the packet.

For precision we describe the remaining use of the tangential estimates. Bootstrap immersion and shape bound $|C|\le B_*$, where $C$ is the screen second form of $p$. Use the whole negative interval and a variable positive endpoint. Initial variations with unit length have bounded $G_T$ norm and cut metrics change relatively by $O_{D_1}(B_*)$ by commuting with $p$, using $|\nabla_Yp|_{G_T}\le C(B_*+h_1)|Y|_{G_T}$ for tangential $Y$. Thus each fixed angular packet stays in one frame region and (9) and the initial estimates give exactly the coframe bounds of TangentialShear.md (8) with a fixed constant depending on $D_1$ in place of $\Lambda D$. Those estimates use only derivatives of the observer, never the vanishing of its vorticity. In particular $d(-\mathbf g(T,d\mathcal F))$ on the packet map $\mathcal F$ is $O(h_1)$ on the bounded variations. The screen coordinates at zero are obtained by the radial primitives in §4 there. The existence time and bounds allow any required fixed packet radius by increasing $R$.

Write $b=\operatorname{tr}C$ and $c$ for its two trace-free components in that packet frame. The oscillation estimates in TangentialShear.md (11)–(12) therefore give
$$
 \begin{aligned}
 L_b(r)&\le C_{D_1}\big(B_* E(r)+B_*^2 r+
                         \min\{s^{-1}, M^4 r^{1/2}\}\big),\\
 E(\rho_0 r)&\le \tfrac12 E(r)+C_{D_1}
                   \big(B_*^2 r+\min\{s^{-1},M^6 r^{1/2}\}\big).
 \end{aligned}                                                       \tag{10}
$$
Here $E,L_b$ are the suprema of root mean square oscillations of $c,b$ respectively on centered cylinders of radius at most $r$ in the two labels and $\tau$, truncated to the parameter interval. A fixed small $\rho_0$ suffices. To check the hypotheses, the oscillation bound for $a_1$ uses the pointwise derivative of $T$ and the curvature commutator on the sheet to give $C_{D_1}\min(s^{-1},(1+M)r)$ on angular disks. This proves the first line by the affine trace equation as there. In the second line the two vacuum identities (4) there put the sources of the time and angular equations for $c$ in divergence form with flux bounded by $C h_1$, or in undifferentiated form with bound $C M$. The remaining errors after the coframe comparison cost $C_{D_1} B_*^2$ in the undifferentiated part and $C_{D_1}(B_* E(r)+L_b(r))$ in root mean square in the flux. Thus the reflection and Laplace estimate of §5 there apply, including at both time endpoints, with $C_{D_1} B_*$ absorbable. The lower time length for the truncated cylinders is guaranteed by the negative strip.

Finally the sum of the minimum terms along $r=\rho_0^j$ is at most $C_{D_1}s^{-1}(1+\log M)+C M^{-1}=o(B_*)$. At any fixed small radius $r_0=\rho_0^N$ the angular bump average of $c$ at every time has size at most $C_{D_1,r_0}(s^{-1}+B_*^2)=o(B_*)$ by the time equation, as in TangentialShear.md (14). Telescoping (10) from that radius gives
$$
        \sup|c|\le C_{D_1,\rho_0}2^{-N}B_*+o(B_*),\qquad
        \sup|b|\le C_{D_1}(s^{-1}+B_*^2).
$$
Choose $N$ large first. This improves the shape bound, and the cut metric comparison prevents first loss of immersion. Continuity gives $|C|=o(1)$ on the full fixed interval.

## 5. The actual boundary and the Cauchy formulation

For each prescribed extra affine length use the comparison of ExteriorDelay.md §8. Its ingredients now hold. The conversion factor from the crossing affine velocity to the initial unit normalization is uniform since $N_\Sigma(w)\to1$ at the rim, and $a_1^{\pm1}\le C$ on the fixed interval. Other arriving generators from the same rim must also pass through $S_R$. The past bound and compact initial shadow of the bounded-delay bottom confine their post-crossing segments up to any proposed meeting to the same observer box for large $R$. The temporal margin bounds both their parameter length and the initial label separation by constants depending on the fixed test length. The immersion and cut comparison on a sufficiently larger fixed interval including negative times allow the inverse projection argument of that section along $T$ to exclude even arbitrarily close distinct arrivals. The projection needs only that $T$ be timelike, with the uniformly comparable coordinates fixed on its flow lines. The compact-slab limit argument there then precludes a last boundary point throughout the required interval. This proves Theorem 1.

For Theorem 2 use NarrowBands.md §§2–4, version II. The strict inequality $2\nu<\min(1,\eta,\lambda)$ permits the auxiliary exponent $d$ there. Its time and label comparisons put the crossings in $t\asymp R$, $||x|-t|=o(t^{1-\nu})$. The boost bound (13) there follows from (2) on the windows of length $L=s^{\min(\beta,1-\nu)}$ using $1-2\nu\le\beta$. All large crossing radii are covered by $R=2s+\delta_2 L$ with a fixed sufficiently small $\delta_2>0$. Since the labels are transported, each forward normal line stays in the band for at least $c_3 R^{1-\nu}$ in coordinate time. The lapse bounds give the same order in proper time and the Cauchy property gives existence. Use Theorem 1 with exponent $\min(\beta,1-\nu)>1/2$ to obtain the result.

**Scope.** There are two uses of the strict scale inequality. The almost quadratic action error must be summable in the delay argument, and the single logarithm in (10) must cost $o(s)$ after multiplying by the fixed-width constants. In particular the proof gives no assertion at $\beta=1/2$. Existence of the forward region in (1), including existence through unbounded proper time as $v\to\infty$, is a genuine hypothesis. It is distinct from regularity of the already known outgoing boundary.
