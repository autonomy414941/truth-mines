# An exterior deformation criterion for complete future null infinity

Paper proof for scrutiny. The conclusion concerns the generators of the **actual** dependence boundary in the maximal development. Neither future completeness of arbitrary geodesics nor control of an interior singular region is imposed. This is a sufficient-condition result, not a genericity theorem.

## Result

Let smooth complete vacuum data on $\mathbb R^3$ agree outside a compact set with the standard time-symmetric Schwarzschild end of mass $m\ge0$. Let the future of the initial slice in the four-dimensional vacuum maximal globally hyperbolic development have a smooth Cauchy temporal foliation $0\le t<\infty$ starting at that slice. In normal transport of initial coordinates $x$ (isotropic on the end), write
$$
 \mathbf g=-n^2dt^2+g,\qquad T=n^{-1}\partial_t,\quad
 k=-\partial_t g/(2n),\quad G=\mathbf g+2T^\flat\otimes T^\flat .
$$
The flow identification on finite strips follows from the Cauchy property. On each compact time strip assume $g-I=O_5(r^{-1})$, $k=O_4(r^{-2})$, $n-1=O_5(r^{-1})$ in these coordinates, with an extra inverse power per spatial derivative. Constants here need not persist to infinite time. Only spatial derivatives are required in these bounds. All infinite-domain identities below can first be integrated in time on finite cylinders. By Gauss, Codazzi and Bianchi, $|\nabla^j W|_G=O(r^{-3-j})$ for $j=0,1,2$ there. For time-direction slots commute to the innermost derivative with curvature errors, use vacuum Bianchi to express the time derivative in terms of spatial ones, and differentiate the projections at cost $|k|$ on each spatial slice. Hence the spatial side integrals vanish and all volume and end integrals converge by dominated convergence. For the time derivative of a scalar norm use $\partial_t=n T$ and covariantly differentiate its tensor and observer slots. In particular one never needs the time derivative of the lapse at infinity.

Consider only
$$
 X_t=\{ |x|\ge a(1+t)^{3/4}\},\quad a>0,\qquad
 H(t)=\sup_{X_t}|\nabla T|_G,\qquad
 B(t)=1+\|\mathbf{Rm}\|_{L^2(X_t,G)}+\|\nabla^2\mathbf{Rm}\|_{L^2(X_t,G)}.
$$
These are spacetime covariant derivatives and slice integrals with induced measure. In particular $|\nabla T|_G^2=|k|^2+|\mathcal D\log n|^2$ for the spatial connection $\mathcal D$. On this exterior assume eventually
$$
 0<b_0\le n\le b_0^{-1},\qquad H(t)\le K/t,\qquad K<\infty. \tag{1}
$$

**Theorem.** The development has complete future null infinity in [Christodoulou's sense, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), under either of the following conditions.

* $\int_1^\infty H(t)\,dt<\infty$. No late bound on $B$ is needed.
* For a fixed $M\ge0$ there are arbitrarily large $s$ with $B(s)\le C s^M$, and
$$
 \limsup_{t\to\infty}\frac{\int_1^t H(u)\,du}{\log t}
 <\epsilon(b_0,K,M)
$$
for some sufficiently small positive threshold. The total integral may diverge.

One fixed initial round ball $B_0$ in the matching end works. For arbitrarily large $s$ as above, a larger round initial ball can be chosen so every inward generator crosses the outgoing boundary of $B_0$ and remains on the dependence boundary for **at least $s^{1/16}$ more affine time**, normalized by $T-N$ at the initial sphere. The same holds in the first alternative for every sufficiently large $s$, with the larger radius possibly depending on $B(s)$. In the second alternative the crossing radius may be taken to be a fixed power of $s$. The exponents are convenient, not optimized.

No smallness, stationarity or maximal gauge assumption is made in the interior. There is no bound on incoming curvature flux on the timelike tube bounding $X_t$. In particular a critical inverse-time upper bound alone is **not** being substituted for the energy condition in the divergent-integral case. The first alternative concerns the full exterior supremum and may exclude typical radiation. The exact initial end also restricts the data class.

## 1. Scales and the known exterior

Constants may depend on the solution, but all choices of small exponents use only $b_0,K,M$. Fix $\kappa=10^{-4}/(1+M)$, using $M=0$ in the first alternative. Let $s\to\infty$ through the allowed times and choose $R$ so
$$
 R\ge s^{1/\kappa},\quad B(s)\le R^{1/1000},\qquad
 \int_1^{R^2}H(t)\,dt\le \eta\log s . \tag{2}
$$
Here $\eta>0$ can be prescribed sufficiently small in terms of $b_0,K$. In the first case take $R$ as large as needed, and in the second take $R=s^{1/\kappa}$ and $\epsilon<\kappa\eta/3$. Below $s^{O(\eta)}$ in an upper bound means a data constant times $s^{C\eta}$ for $C=C(b_0,K)$, and lower bounds have the reciprocal convention. Only finitely many exponent comparisons occur.

Throughout $X_t$ up to $R^2$ both the spatial metric and its inverse in transported coordinates are bounded by $s^{O(\eta)}$, by integrating $\partial_t g=-2nk$ at fixed $x$. The earlier part of that line stays in $X$, since its inner radius is increasing. Positive lapse and smooth decay on fixed compact time strips supply constants for the early history. The bound on the corresponding $\partial_t$-normalized coordinate speed of causal curves in $X$ is also $s^{O(\eta)}$.

Choose $r_b>2m$ with a matching margin towards smaller radii, and let $B_0$ be the initial ball with areal radius $r_b$. In static Schwarzschild coordinates $w,r,\omega$ with $r_*=r+2m\log(r-2m)$ up to a constant (use $r_*=r$ if $m=0$), the region
$$
 \mathcal S=\{0\le w\le r_*(r)-r_*(r_b)\}
$$
is present in the maximal development. Its outgoing sheet $C_0$ is the future boundary from $B_0$ above the initial slice, and its generators are complete. The past of any point of $\mathcal S$ down to the initial slice stays in $\mathcal S$.

Here are details of the domain-of-dependence input, to avoid any assumption of timelike completeness. For an open initial subset $U$, its open Cauchy development $D(U)$ inside the full maximal development embeds in the maximal development $N$ of $U$ by the classical Choquet-Bruhat–Geroch theorem. It fills $N$. Indeed glue the two developments along this open image. A failure of Hausdorff separation would give points of the common region tending to a point $p$ of the full development outside $D(U)$ and to a point $q$ of $N$. For $p$ above the initial slice the past footprints of the sequence in $U$ are contained in a single compact subset of $U$, by taking the causal past of a point slightly to the future of $q$ in $N$. We use here the standard compactness of the causal shadow of a point on a Cauchy hypersurface. The common region is past saturated down to the base in both spacetimes. In fact follow a past causal arc from a future point until a proposed first exit above the base. Its lift would be past inextendible in the common development without meeting its Cauchy surface. The same lifting argument gives equality of initial shadows and works with the signs reversed. Every point of the initial slice strictly timelike before $p$ therefore lies in this compact set. Its closure includes the whole causal footprint of $p$, since any null initial endpoint can be moved slightly on the spacelike slice to make the relation timelike. Thus the entire initial shadow of $p$ is in $U$. This inclusion persists near $p$. Otherwise points tending to $p$ have shadow points outside $U$, and these have a convergent subsequence in the compact shadow of a slightly later point. The limit is still outside $U$ and causally before $p$ by closedness, a contradiction. This places $p$ in the open $D(U)$, as required. Reverse time for a past limit, and at a simultaneous initial limit use the common initial embedding. The latter is simultaneous because a noninitial future or past limit in one spacetime forces that same sign in the other, by persistence of a strict timelike relation to an initial point. The Hausdorff gluing has the original full Cauchy surface. From a future point any backward causal path stays in its original spacetime to that surface, since once in the common region it cannot leave it towards the past above the base, and likewise in reverse time. This gives a development, so maximality and uniqueness of the initial-data-preserving embedding force the gluing to add no points.

Use this observation for the slightly larger matching exterior, where the standard Schwarzschild domain embeds into $N$. The radial speed inequality $|dr_*/dw|\le1$ gives past containment. The sheet is reached from the rim and approached from strictly outside. Each outgoing generator reaches every positive $t$ by the Cauchy property, so its time sections are embedded spheres. Their bounded sides are reached from the ball, for instance by extending the future generator velocity of unit $t$-speed to a smooth causal field (extend its unit spatial direction in a collar, interpolate with the normal elsewhere). Backward trajectories preserve sides by uniqueness and reach the initial slice. This proves the boundary description.

### Locating the sheet without an extra hypothesis

We first use the rough all-time bound $\int_1^t H\le C_{\rm data}+\eta\log(2+t)$, available by our choices. On the part of $\mathcal S$ belonging to $X_t$ follow the normal line **backward**. It stays in both regions until the initial slice. With $T_{\rm st}$ the static observer, $b=-\mathbf g(T,T_{\rm st})$ obeys
$$
 |d\log b/dt|\le C n H+C_m r^{-2}\,dw/dt.
$$
Indeed the static observer has zero second form and acceleration $O_m(r^{-2})$. The static derivative term uses $dw/dt=n b/\sqrt{1-2m/r}$. Its integral is bounded since $r_*\ge r_*(r_b)+w$. Thus $b\le C_{\rm data}(1+t)^{C\eta}$, and, on the selected time range, $b\le s^{O(\eta)}$. Along this same line
$$
 d(w-r_*)/dt\ge c n/b .
$$
This follows by comparing the static spatial speed with $\sqrt{b^2-1}$ in proper time and using $b-\sqrt{b^2-1}\ge1/(2b)$. As $w-r_*\le-r_*(r_b)$, the initial isotropic radius $|x|$ must be at least $c_{\rm data}t^{1-C\eta}$ for large $t$. In particular there is no intersection of $\mathcal S$ with the boundary of $X_t$ at late times.

At each positive $t$, the section of $\mathcal S$ is connected and unbounded. In fact it is a static graph over $r\ge f_t(\omega)$ where $f_t$ is the cut of the outgoing sheet. Each static line starts at $t=0$ and reaches $t$ before its rim exactly for these radii. If its points with $r\to\infty$ had bounded $x$, a subsequence would converge on the transported slice. The compact initial shadow of a point strictly to the future of that limit would have to contain the escaping initial feet of their static lines, which is impossible. Hence the **entire** static section is in $X_t$ for large $t$. At such times up to $R^2$ one has $|x|\ge c t s^{-O(\eta)}$ there. This last notation includes a data factor.

The static line time comparison integrated from zero now gives on the round cut $S_R$ of $C_0$ at radius $R$
$$
 c R\le t\le R s^{O(\eta)}. \tag{3}
$$
For the upper bound stop at $R^2$ if necessary, use $dt/dw=\sqrt{1-2m/r}\, b/n$, and exclude reaching that stopping time. For early bounded times the boost on the far static end is bounded by the same normal-line estimate using full-slice bounds on compact strips.


## 2. A decreasing weight with no influx

For $s\le t\le R^2$ use a physical width $L$ with
$$
 L(s)=s^{1/2},\qquad
 -L'(t)=C_0\int_{t-C_1L(t)}^t H(u)\,du \tag{4}
$$
where $C_1>3/b_0$ and then $C_0$ is sufficiently large in terms of $b_0,K$. The suprema are continuous by compact-strip decay. This equation has a positive solution and
$$
 s^{49/100}\le L(t)\le s^{1/2}.
$$
In fact $|L'|\le C L/t$ from (1), so there is no finite extinction. To bound $\int_s^{R^2}(-L'/L)$ interchange the integrals. For fixed $u$, contributing $t$ satisfy $u\le t\le u+C_1 L(t)$. With $v=\max(s,u)$ this implies $t\le v+C_1 L(v)$ and $L(t)\ge L(v)/2$ by the derivative bound, for large $s$. Thus the integral is at most $C\int_1^{R^2} H$, giving the claim for small $\eta$.

On normal lines just inside $C_0$ let $c(x)$ be the time at which the line meets $C_0$, and set
$$
 v(t,x)=\int_{c(x)}^t n(u,x)\,du,\qquad z=v/L(t).
$$
The crossing is unique and transverse. Use this expression inside only for $c(x)>t/2$. Such points and the intervening segments belong to $X$ by §1, since $|x|\ge c_{\rm data}t^{1-C\eta}$. Thus $v\ge b_0(t-c)$ there. At the seam $c=t/2$ all the cutoffs below already vanish. At $C_0$ one has $|\mathcal D v|_g=1$ by nullity and $\partial_t v=n$. At fixed $x$, $\partial_t(\partial_x v)=\partial_x n$. On $0\le v\le2L(t)$ it follows by metric evolution and (1) that
$$
 \left||\mathcal D v|_g-1\right|\le C\int_{t-C_1L(t)}^t H(u)\,du .
$$
In particular $|\partial_t z|+|\mathcal D z|\le C/L$. On $1/2\le z\le 2$, (4) implies
$$
 \partial_t z=\frac nL-\frac{zL'}L\ \ge\ n|\mathcal D z|. \tag{5}
$$
Thus $z$ is nondecreasing on future causal curves while in this band.

Let $\phi$ be a smooth nonincreasing cutoff equal to 1 through $z=1/2$ and 0 from $z=1$ onwards, and put $\rho=\phi^4$. Extend by 1 throughout $\mathcal S$, and by 0 farther inside. This defines a $C^1$ weight, smooth in space. Indeed the crossings persist locally, and limits of crossings on a compact time strip belong to its compact piece of $C_0$. We also use the same construction with transition from 1 to 2 for a larger cutoff $\widetilde\rho$, equal to 1 on the support of $\rho$. Both are supported in $X$. Their derivatives on future causal vectors are nonpositive. In particular the divergence identity for a future causal energy current has a favorable cutoff term. Moreover
$$
 |\nabla\rho|_G\le (C/L)\rho^{3/4}. \tag{6}
$$
For the polynomial assumption on $B(s)$ it suffices throughout to use the $L^2$ norm of $\mathbf{Rm}$ on $\operatorname{supp}\widetilde\rho(s)$ and that of $\nabla^2\mathbf{Rm}$ on $\operatorname{supp}\rho(s)$. Those supports are constructed from $s$ and the reference sheet independently of $R$. The exponent here is important. Costing a full negative power of the distance to the lateral boundary in the estimates below would not be justified.

## 3. Curvature on the inner part of the controlled region

Put $W=\mathbf{Rm}$, $F_j=|\nabla^j W|_G$. Let $w_j$ be the square root of the $\rho$-weighted Maxwell flux of $\nabla^j W$ in a curvature pair, measured using $T$ and $G$ in all observer and spectator slots. It is uniformly equivalent to $(\int\rho F_j^2)^{1/2}$. Use the larger weight for $\widetilde w_0$. All spatial integrals use $d\mu_g$. Set
$$
 U=(\int\rho F_0^6)^{1/6},\qquad V=(\int\rho F_1^3)^{1/3},\qquad
 E=1+\sup_{[s,R^2]}\widetilde w_0.
$$
The bounds
$$
 \widetilde w_0'\le C H\widetilde w_0,\qquad
 w_2'\le C H w_2+C U V,\qquad E\le C B(s)s^{O(\eta)} \tag{7}
$$
follow directly from the vacuum Bianchi equations. To detail the current, for a two-form $A$ use $S_{ab}=A_{ac}A_b{}^c-\mathbf g_{ab}A_{cd}A^{cd}/4$ and $-S^a{}_b T^b$, polarized in all spectator indices with $G^{-1}$. The current is future causal by $2|E_A\times B_A|\le |E_A|^2+|B_A|^2$ in an adapted frame. The divergence differentiates observer slots at cost $C H F_j^2$ and pairs the two-form with its divergence and exterior derivative. These vanish for $W$ and are bounded by $C F_0 F_1$ after commuting twice. Use (5), weighted Hölder and $dV_{\mathbf g}=n\,dt\,d\mu_g$, regularizing the square root at zero. All exhaustion limits at spatial infinity are justified on compact strips by the decay and Bianchi, which expresses time derivatives of curvature in terms of spatial derivatives and lower orders.

### The weighted curl and both endpoints

Work on an interval $I=[a_1,a_2]\subset[d,2d]$ of length $l\ge 1$, $d\ge s$. Put $M_I=E+\sup_I w_2$. We claim, with constants depending only on $b_0,K$,
$$
 V\le C U^{1/2} M_I^{1/2},\qquad
 \int_I UV\,dt\le C l\left[ H(a_1)+H(a_2)+
       \left(l^{-1}\int_I H^4\right)^{1/4}\right] M_I . \tag{8}
$$

For the first estimate $F_1$ is controlled by the spatially differentiated spacetime tensor $W$ by Bianchi in an adapted frame. Integrate this squared spatial derivative by parts with weight $\rho F_1$. Derivatives of observer projections and the spatial volume contraction cost $C H$. Use $|\mathcal D F_1|\le C(F_2+H F_1)$, by regularization if needed. Then
$$
 V^3\le C U V w_2+C(H+L^{-1}) E^{1/2} U^{1/2} V^2 .
$$
For the cutoff error use
$$
 \int \rho^{3/4} F_0 F_1^2
 \le V^2\left(\int_{\operatorname{supp}\rho}\rho^{1/4}F_0^3\right)^{1/3}
 \le C V^2 E^{1/2} U^{1/2}.
$$
Here the unweighted $F_0^2$ mass on the support is bounded using $\widetilde\rho$. Division gives the first estimate of (8).

In vacuum $A_{abc}=W_{abcd}T^d$ controls $F_0$ in $G$ because the purely spatial curvature tensor in dimension three is determined by its Ricci trace, itself determined by the time components. Also $A$ is the covariant curl of $\nabla T^\flat$ up to sign. Test this identity over the **whole** slab against $\rho F_0^4 A^{\sharp_G}$. For
$$
 Y=\int \rho F_0^5
$$
we have $Y\le C E^{1/2} U^{9/2}$ and
$$
 |Y'|\le C\left[U^4 V+(H+L^{-1})E^{1/2}U^{9/2}\right]\le C M_I^{1/2} U^{9/2}.
$$
Indeed $\int \rho^{3/4}F_0^5\le C E^{1/2} U^{9/2}$ by interpolation. The volume derivative costs $C H$. Thus each endpoint value of $Y$ is bounded by $C M_I^{1/2}\int_I U^{9/2}$ since $l\ge1$. Integration by parts of the curl, using (6) and differentiating all tensor contractions, now gives
$$
 \int_I U^6\le C\,[H(a_1)Y(a_1)+H(a_2)Y(a_2)]
     + C M_I^{1/2}\int_I H U^{9/2}.
$$
No derivative of $H$ or of the lapse is needed beyond the given deformation bound. With $X=(l^{-1}\int_I U^6)^{1/6}$, Hölder gives
$$
 X^{3/2}\le C M_I^{1/2}
     \left[H(a_1)+H(a_2)+(l^{-1}\int_I H^4)^{1/4}\right] . \tag{9}
$$
This also holds when $X=0$. Apply the first estimate of (8) and Hölder once more to get the second. This argument keeps track of boundary terms from **both** time ends even on shortened intervals.


### Growth on consecutive blocks

For any prescribed $\delta>0$, (7)–(8) imply
$$
 1+\sup_{[s,R^{3/2}]} w_2\le C B(s)R^\delta \tag{10}
$$
if $\eta$ is sufficiently small depending on $b_0,K,\delta$. Here and below include whole dyadic blocks from $s$ until first covering $R^{3/2}$, all within $R^2$.

Indeed on a full block $[d,2d]$ always subdivide, if needed, into a fixed number $N=N(b_0,K)$ of equal pieces. On each piece the coefficient multiplying $M_I$ in the integrated energy bound is at most $C K/N$. By absorption the growth of $E+w_2$ through a block, including the supremum, is bounded by a fixed factor $A_0$. There is a better bound $1+\gamma$ for any prescribed $\gamma>0$ on blocks with $\int_d^{2d} H\le\theta(\gamma,b_0,K)$ sufficiently small. In fact choose $0<q<1/8$ small, then choose endpoints of a central interval within $[d+qd,d+2qd]$ and $[2d-2qd,2d-qd]$ where $H\le\theta/(qd)$. On each short leftover use (8) directly with $H\le K/d$, for cost $C K q$. On the central interval the coefficient from (7)–(8) is at most
$$
 C(\theta+\theta/q+K^{3/4}\theta^{1/4}).
$$
First make $q$ small, then $\theta$ small. The sum of the three costs can be made arbitrarily small and absorbed against $E+\sup_{[d,2d]} w_2$, yielding the claimed factor on this quantity relative to $E+w_2(d)$. All three lengths exceed 1 eventually. At most $\eta(\log s)/\theta$ blocks are exceptional by (2). The resulting product of growth factors is at most $(1+\gamma)^{C\log R} A_0^{\eta(\log s)/\theta}$, and the factor $s^{O(\eta)}$ in $E$ is harmless. This proves (10) by choosing $\gamma$, then $\eta$.

### A uniform late curvature bound

Take $\delta=1/1000$. By (2), (7), (10) and decreasing $\eta$ if needed, $E+\sup w_2\le R^{1/200}$ in the range of (10). The unweighted-in-$F_1$ version of the spatial integration by parts yields
$$
 \int\rho F_1^2\le C E w_2+C(H+L^{-1})E\left(\int\rho F_1^2\right)^{1/2}.
$$
For the last term use $\rho^{3/4}\le \rho^{1/2}$. Take smooth cutoffs supported where $\rho=1$, equal to 1 on successively smaller strips, including $\mathcal S$, with transition in $1/4<z<1/2$. They have bounded $G$-derivatives by §2, and are zero at the seam. Apply the full Euclidean $\dot H^1\to L^6$ inequality to the cutoffs times $F_0,F_1$, using metric comparison and $|\mathcal D F_j|\le C(F_{j+1}+H F_j)$. It follows that
$$
 \|F_0\|_6+\|F_1\|_6\le R^{1/100}
$$
on the part through $z=3/8$ (including $\mathcal S$), for large $s$.

Let $\psi$ be such a cutoff supported through $3/8$, equal to 1 through $1/4$, and $U_*(t)=\|\psi F_0\|_6$. Normal transport and the volume derivative give $|U_*'|\le C R^{1/100}$ in the Lipschitz sense. For $cR\le t\le R s^{O(\eta)}$ with fixed data factors and the finite losses of §1 and the comparisons below, (9) on the neighboring dyadic blocks gives
$$
 \int_{t-R^{-3/7}}^t U_*^6\,du\le C R^{-3+1/100}.
$$
Indeed the full-block bound is $C d^{-3} M_I^2$ from (1), (9). A sufficiently small $\eta$ keeps the required time range strictly inside $[s,R^{3/2}]$. Averaging on this short interval gives $U_*\le R^{-3/7+1/50}$. The spatial derivative of $\psi F_0$ has $L^6$ norm at most $C R^{1/100}$ intrinsically. Apply the Euclidean inequality $\|f\|_\infty\le C\|f\|_6^{1/2}\|\partial_x f\|_6^{1/2}$, paying $s^{O(\eta)}$ in comparisons. We obtain
$$
 F_0\le R^{-1/8}\quad\text{on }\mathcal S\text{ and the inner strip }0\le z\le1/4 \tag{11}
$$
in this time range. Every norm comparison used here takes place in $X$. Bounds on the geometry of the complement play no role.


## 4. Excluding competitors of uncontrolled length

Choose the initial ball $B$ with radius $R_B$ given by
$$
 r_*(R_B)=2r_*(R)-r_*(r_b).
$$
Its inward future normal null rays with initial velocity $T-N$ meet $C_0$ exactly in $S_R$ by radial propagation in $\mathcal S$. Before that cut they are on the actual dependence boundary by the static speed inequality and past containment. At the cut their velocity $K$ has static energy bounded above and below by positive data constants, by conservation of Killing energy. In a unit angular direction $\nabla_e K=O(1/R)$ in the static frame. The initial-to-cut affine length is independent of angle.

Write $\alpha=1/16$, $\beta=1/8$. We work first through an increment $D=s^\beta$ from $S_R$. For any future causal geodesic in $X$ with velocity $K$, its energy $e=-\mathbf g(K,T)$ satisfies
$$
 |d\log e/dt|\le C n H,\qquad dt/d\lambda=e/n ,
$$
by differentiation. At the cut $e$ and its reciprocal are at most $s^{O(\eta)}$. Thus through $D$ the time and coordinate displacement are at most $s^{\beta+O(\eta)}$. These estimates are valid by continuation. Indeed the starting radius in $x$ is at least $R s^{-O(\eta)}$ by §1, and the entire indicated neighborhood stays in $X$ with a large margin. On each finite strip coordinate bounds and velocity bounds give ordinary ODE continuation. Furthermore **every coordinate box** about a starting point of spacetime side $\le s^{1/5}$ lies where (11) holds, for large $s$. To see this, inside the transition region from $z=0$ to $1/4$ the coordinate derivatives of $z$ are bounded by $s^{O(\eta)}/L$, and a path from the sheet to the complement must cross that region. By (4) the required coordinate distance is much larger than $s^{1/5}$. Take the time range of (11) enlarged by fixed factors to cover these boxes.

We now prove that any **other** inward normal arriving at an endpoint $q$ of one of the rays by increment $s^\alpha$ arrives by increment strictly less than $s^\beta$. Absence of intersections up to the same affine duration alone would not suffice. Let $p'$ be the short ray's starting point on $S_R$ and $p$ the other starting point on it. An arrival from strictly before this cut cannot occur on a continued portion by the exterior barrier and transversality. More generally let $\gamma(t)$ be any future causal path from $p$ to $q$, parametrized by $t$, say on $[t_p,t_q]$. Both endpoint times obey (3) up to fixed factors.

In fact $\rho(q)=1$ and $\rho$ is nonincreasing on future causal curves, so the whole competing path is in the plateau in $X$. Only competing smooth inward null geodesics are needed for the boundary argument. We give the time and chord comparison for arbitrary causal paths.

Use the local proper-time flow $\Phi$ of $T$ to move the path a little to the past. On the entire path put
$$
 \sigma(t)=s^{3/40}(t_q/t)^{C_*},\qquad
 \widehat\gamma(t)=\Phi_{-\sigma(t)}(\gamma(t)).
$$
Here $C_*=C_*(b_0,K)$ is sufficiently large. The shift is at most $s^{3/40+O(\eta)}$, much smaller than $t$. The short backward flow segments at fixed spatial position all stay in $X$ by monotonicity of the tube, including when the starting point is on its edge. The shifted curve is future causal. Indeed the pushforward of a causal vector $V$ with $dt(V)=1$ under the fixed proper-time flow differs from its parallel translate by at most $C K\sigma/t$ in $G$-norm. This follows from the variational equation $\nabla_T V=\nabla_V T$ for pushed vectors, metric compatibility and (1), since the time on that segment stays above $t/2$. The original $|V|_G$ is at most $\sqrt2/b_0$ and its energy is at least $b_0$. The additional derivative $-\sigma' T=C_*\sigma T/t$ therefore places the sum in the future cone by the elementary observer-frame cone inequality. This works almost everywhere on a causal path.

At $q$ the shifted point is timelike before $p'$. Indeed the time and spatial displacement from $p'$ to $q$ are bounded by $s^{\alpha+O(\eta)}$, and the time shift back is at least $b_0 s^{3/40}$. A straight segment is timelike by coordinate comparison, since $3/40>\alpha$ and $\eta$ is chosen sufficiently small. It lies in $X$. Consequently the shifted terminal path lies entirely in $\mathcal S$ by past containment.

The static time of the shifted start is at least $w(S_R)-s^{3/40+O(\eta)}$ by the normal-line boost bound, while that of the shifted end is below $w(S_R)$. Along any causal path in this part of $\mathcal S$, $dt/dw\le C b/n\le s^{O(\eta)}$. Adding the two endpoint displacements proves
$$
 t_q-t_p\le s^{3/40+O(\eta)} .
$$
The energy inequality for the competing normal, now in $X$, proves the asserted upper bound for its affine increment. The same proof shows that the Euclidean chord between $p,p'$ in areal coordinates $X=r\omega$ has length at most $s^{3/40+O(\eta)}$. Indeed the shifted path and the timelike segment to $p'$ are static-region causal curves with that static time budget, and the backward normal segment at $p$ has the same bound. Static coordinate speeds there are bounded.


## 5. Differential and global cuts

Along the rays from $S_R$ choose parallel frames starting in static orthonormal frames. Their comparison with $G$ costs $s^{O(\eta)}$ by the initial boost bound and the integrated deformation. The Jacobi field of a change in starting position by a unit tangent $e$ to $S_R$ has $J(0)=e$, $|J'(0)|\le C/R$ in these frames. For $0\le l\le s^\beta$, its affine increment,
$$
 |J(l)-\operatorname{PT} e|\le C s^\beta/R+s^{2\beta+O(\eta)}R^{-1/8}=o(1). \tag{12}
$$
This follows by integrating the Jacobi equation twice using (11) and absorbing a factor $s^{2\beta+O(\eta)} R^{-1/8}$. Here $\operatorname{PT}$ denotes parallel transport. In particular no focal point occurs and the null normal map from the sphere times affine parameter is an immersion. The incoming static sheet before the cut also has no focal point. The constancy of the affine duration to $S_R$ ensures (12) applies to the original variation at fixed affine time.

Suppose two distinct labels arrive at a common point with one increment $\le s^\alpha$. The same label cannot do so at different parameters by temporality. By §4 the increments $l_1,l_2$ are both $\le s^\beta$ and the short great-circle arc joining the labels on $S_R$ has length $0<a\le s^{3/40+O(\eta)}$, since arc and chord are comparable. Parametrize this arc over $0\le u\le1$ at speed $a$ with unit tangent $e(u)$. Interpolate the increments by $l(u)=(1-u)l_1+u l_2$. Evaluating the rays at these increments would give a closed curve $\Gamma$. Its coordinate length is at most $s^{O(\eta)}d_0$, where $d_0=a+|l_2-l_1|$, by (12) and the velocity bounds. All the swept ray portions are in a convex coordinate box of side at most $s^{\beta+O(\eta)}$ about the first starting point, by the starting arc length and the displacement estimates. In particular (11) applies throughout that box.

At the first starting point choose a static unit covector pairing with $a e(0)+(l_2-l_1)K(0)$ to at least $c d_0$. This uses angular orthogonality to the radial time plane and the positive lower static energy. Extend it to a covector $\xi$ by parallel transport on straight coordinate segments from there to all points of the box. Then
$$
 |\xi|_G\le s^{O(\eta)},\qquad
 |\nabla\xi|_G\le s^{\beta+O(\eta)} R^{-1/8}. \tag{13}
$$
For the first bound, transport on every subsegment costs at most $\exp(C\int H|\dot y|_G)$ with the full spacetime velocity, bounded here by (1) and the box size. For the second, vary the endpoints of the radial coordinate segments. Commuting covariant derivatives in the transport equation gives the curvature integral with one segment velocity of size at most $s^{\beta+O(\eta)}$ and a variation of size at most $s^{O(\eta)}$ per unit coordinate endpoint displacement. The initial variation vanishes. This proves (13) without estimates on coordinate connection coefficients.

The covariant derivatives per unit arc length of $e$ and $K$ have static size $O(1/R)$ by the static round-sphere geometry. Thus along the arc, pairing $\xi$ with $a e(u)+(l_2-l_1)K(u)$ changes by $o(d_0)$ by (13). The change up to the corresponding point of $\Gamma$ is again $o(d_0)$ by (12)–(13) and parallelism of $K$. It follows that $\int_\Gamma\xi\ge c d_0/2$. But Stokes on the straight coordinate cone filling this loop, whose parametrized area is at most $C s^{O(\eta)} d_0^2$, gives
$$
 \left|\int_\Gamma\xi\right|\le s^{\beta+O(\eta)} R^{-1/8}d_0^2=o(d_0).
$$
This contradiction is uniform even for vanishingly small angular separation.

### Passing to the actual boundary

For clarity, put $F=\Sigma_0\setminus B$ with $B$ open. In positive time the boundary of $D^+(B)$ is the boundary of $I^+(F)$, since $J^+(F)$ is closed there by compact initial shadows and is the closure of $I^+(F)$. Every point of this boundary is reached by a null geodesic from $\partial B$, normal to it on the inward branch. Indeed a causal path from $F$ exists by closedness, is null geodesic by the push-up property, and cannot start in the interior of $F$ by varying its initial point on the spacelike slice. The first variation in tangential directions forces orthogonality, and the outward branch immediately enters $I^+(F)$ by using nearby exterior initial points. Every earlier positive point along the boundary segment is also on the boundary, by the future-set property. These facts also give the same boundary for the closed-ball convention.

Suppose a ray first ceases to generate the boundary before the required increment. At its last boundary point take a small timelike flow box. The achronal boundary in this box is a continuous graph over a spatial disk (each nearby timelike line crosses it, by the strict past and future at the center). The incoming normal map is an immersion there by (12), and its local image is null by the Gauss lemma, so projection along the timelike lines is locally invertible. If the boundary point has no other generating label, all nearby boundary points come from this same local branch. In fact generating initial labels have convergent subsequences by compactness. On a fixed compact strip the normalized velocities and their reciprocal time speeds are bounded by the energy inequality with the finite full-slice deformation and lapse bounds there. Geodesics therefore converge along subsequences with their affine parameters, by smooth dependence in the compact causal past of a slightly later point. A limit gives a generator to the point, hence the same label and parameter by uniqueness and temporality. Thus the boundary graph coincides with the local branch on a neighborhood, contradicting the alleged last point. A different generating label is excluded by §§4–5. This establishes the full length claim and excludes generators missing $C_0$, with the original initial normalization.

## Scope checks

* On the flat end with the ordinary time the collar width is constant, and all cuts reduce to those of concentric spheres. A nontrivial choice of foliation can have infinite deformation integral even there, as illustrated below.
* No implication from future null completeness of geodesics to absence of cuts is used. The energy argument only controls a strip. In particular a competing ray is not presumed to stay in it or have any a priori affine bound past $C_0$.
* For a global normalized AF maximal foliation with the stated compact-strip decay, $n\le1$. The exterior lower bound in (1) can be derived from $\sup_{X_t} n|\nabla T|_G\le K/t$ and sufficiently small logarithmic mean of that latter quantity. Indeed metric comparison in $X_t$ costs $t^{C\epsilon}$, and $\|\mathcal D n\|_2^2\le16\pi m$ by the scalar-flat conformal positive mass argument of CriticalAffine.md §1. On a Euclidean exterior the homogeneous scalar Sobolev constant is uniform in the radius. Extend a decaying function inside the sphere by inversion, for which the interior Dirichlet integral is at most the exterior one by change of variables. The origin is removable here by decay. Apply this to $1-n$ to get $\|1-n\|_{L^6(dx,X_t)}\le C t^{C\epsilon}$. The coordinate gradient of $n$ there is at most $C t^{-1+C\epsilon}$. Average on an outward Euclidean half-ball of radius $t^{2/3}$ to get $1-n\le C t^{-1/3+C\epsilon}$. Thus eventually $n\ge1/2$ there. This corollary uses no interior bound on $k$ beyond the slice identities and regularity needed for the mass argument.
* The result does not supply (1) or (2) for generic smooth complete asymptotically flat vacuum data. It also does not show instability of a specific naked singularity. The main distinctions from a global continuation criterion are the localized energy argument and the global exclusion of shortcuts for the affinely normalized incoming family. The exact end is used for a controlled reference cone and incoming fronts, not as a proxy for controlling the region just beyond their intersection.


## 6. Nonflat witnesses on exactly $\mathbb R^3$, including a trapped region

These checks of the hypotheses use classical constructions, not a separate priority claim. We give the details because a two-ended stationary example would not meet the specified topology, and a global condition implying completeness of all null geodesics could not pass this test.

### A smooth cap behind the throat

For any fixed positive observed mass one can take smooth complete scalar-flat data on $\mathbb R^3$ exactly Schwarzschild from the observed end through the minimal sphere and an open collar on its far side. The volume of the compact side can be arbitrarily large for that same mass. Here is one way to combine the small-first-eigenvalue idea of Beig–Ó Murchadha (1991, *Trapped surfaces due to concentration of gravitational radiation*) with [Anderson–Corvino–Pasqualotto, arXiv:2301.08238, Theorem 1.1, Proposition 2.1 and Appendix A](https://arxiv.org/abs/2301.08238).

Use Berger metrics $h_j$ on $S^3$ with the Hopf direction multiplied in length by $\lambda_j\uparrow2$ from below, starting with the unit round normalization. These converge smoothly to a nonsingular metric. The sectional curvatures in a horizontal plane and the two mixed coordinate planes are $4-3\lambda_j^2,\lambda_j^2,\lambda_j^2$ by the submersion formula, so the constant scalar curvatures $q_j=8-2\lambda_j^2$ decrease to zero through positive values. At a fixed pole $o$ let
$$
 (-8\Delta_{h_j}+q_j)G_j=32\pi\delta_o,\qquad
 A_j=\frac{32\pi}{q_j\,\mathrm{Vol}(h_j)}.
$$
By positivity $G_j>0$, and $G_j^4 h_j$ is scalar flat away from $o$. We have in a normal ball, uniformly,
$$
 G_j=A_j+1/d_j(o,\cdot)+O(1).
$$
Indeed subtract $A_j$ and the cutoff fundamental solution $1/d_j$. The remaining right hand side has uniformly bounded $L^2$ norm by the $O(1/d_j)$ pointwise error off the pole, with the delta canceled. The remainder has bounded average since the integral of $G_j$ is $A_j\,\mathrm{Vol}(h_j)$. Uniform spectral gap off the constants and elliptic estimates give a uniform $H^2$ bound and hence a uniform sup bound. On fixed compact sets off the pole $G_j/A_j\to1$ smoothly by the equation.

Choose a fixed $c>8$ and write $x=c y/A_j$ in normal coordinates at the pole. On $1\le |y|\le2$ the pullbacks of $(c A_j)^{-2}G_j^4 h_j$ converge smoothly to
$$
 \left(1+\frac1{c|y|}\right)^4 I=g^{S}_{2/c}.
$$
Use the **centered** metric in Anderson–Corvino–Pasqualotto (1.1). Their Theorem 1.1, conclusion (2), adjusts only the mass of the inner Schwarzschild metric for a fixed positive reference mass. There is no center parameter in that statement. The displayed expansion gives uniform convergence of $G_j/A_j$ on larger annuli off zero, and the rescaled homogeneous equation gives smooth convergence there by interior estimates. Apply the cited Theorem 1.1 on this **fixed** annulus with the cap on the $|y|>2$ side. It gives an exact Schwarzschild metric of mass $\widehat m_j$ close to $2/c$ on the small-radius side. Although finite norms are stated in that theorem, the actual correction for smooth inputs in Proposition 2.1 is smooth and extends smoothly by zero, as proved in Appendix A. Choose closeness to keep $\widehat m_j$ bounded above and below and $\widehat m_j/2<1$. Continue that metric all the way down to $|y|=0$ excluded. Inversion identifies that puncture with the observed asymptotically flat end. The minimal sphere $|y|=\widehat m_j/2$ has an exact Schwarzschild neighborhood on **both** sides. The resulting metric on $S^3\setminus\{o\}$ is smooth and complete. On a fixed positive-volume part of the cap away from $o$ it is asymptotic after division by $(A_j/c)^2$ to the limiting Berger metric. Its compact-side volume therefore tends to infinity. A final constant length rescaling prescribes the observed mass exactly, with uniformly bounded rescaling and inverse.

Set the second form to zero. The vacuum constraints hold. The partial-domain argument of §1 embeds the future Schwarzschild exterior down to the right horizon and a neighborhood of the bifurcation sphere of the Kruskal model. Indeed the initial matching includes a margin to the left of the bifurcation sphere, so every point of the open right exterior has its entire initial footprint in the matching part. Just to the timelike future of the bifurcation sphere there are round future trapped spheres since both future null derivatives of areal radius are strictly negative there. In particular the full future cannot be null complete by the Penrose singularity theorem for a noncompact Cauchy surface.

### A compatible global Cauchy time

Take any smooth Cauchy temporal function $\tau$ with the initial slice at zero, by [Bernal–Sánchez, Theorem 1.2](https://arxiv.org/abs/gr-qc/0512095). On its future compose it with a smooth increasing diffeomorphism fixing zero so that $\tau\ge 3w$ on a fixed closed static annulus $r_1\le r\le r_2$, $2m<r_1<r_2$. This is possible since $w$ on that annulus is bounded on each bounded $\tau$-strip. Otherwise static lines with a subsequence of initial feet converging in the compact annulus would not reach a prescribed finite value of $\tau$ uniformly, contradicting strict increase, continuity and the Cauchy property. Near zero the ratio is controlled by transversality and compactness. A positive smooth increasing majorant with sufficiently large initial derivative gives the reparametrization.

Use $w$ outside this annulus, and towards the horizon use a smooth homogeneous minimum of $\tau$ and $w$, equaling the smaller one when the ratio is outside $[1/2,2]$, with nonnegative partial derivatives not simultaneously zero. For example take the average of $\min(\tau,u w)$ against a smooth probability density supported inside $(1/2,2)$ with mean 1. Use $\tau$ elsewhere. The transition is smooth at the initial slice away from the bifurcation sphere since $\tau/w$ extends there smoothly and positively. Near the bifurcation sphere in the right wedge, $\tau=O(\mathcal T)$ and $w=4m\operatorname{arctanh}(\mathcal T/\mathcal X)\ge4m\mathcal T/\mathcal X$ in Kruskal coordinates. Thus the minimum selects $\tau$ there. At all other finite boundary points of the future right exterior $w$ tends to infinity. Indeed an escaping $r$ is impossible at a convergent sequence by compact initial shadows. At bounded $w$, convergence to $r=2m$ gives the bifurcation sphere in the embedded collar, and bounded $w$ away from $2m$ has a limit in the static chart. This verifies the smooth patch.

The result is temporal by convexity of the future time cone for covectors. It is Cauchy. A future inextendible causal curve that leaves the right exterior cannot reenter it by past containment. If it stays in that exterior then $w$ tends to infinity, by the radial speed bound and compactness on bounded static time ranges away from $r=2m$. The bound on $dr_*/dw$ prevents reaching $2m$ at bounded $w$. Both $\tau$ and $w$ therefore tend to infinity in this case. In all cases the new time tends to infinity and starts at the initial slice. On the observed end for large radii the normal flow has fixed isotropic positions and lapse $\sqrt{1-2m/r}$. Thus (1) holds with $H=O(t^{-3/2})$, and the first alternative holds in spite of the trapped spheres.

### Divergent integral on the same spacetime

One can retain this example and arrange the second alternative with infinite integral. In the far static region modify the time level $t$ to the graph
$$
 w=t+\delta\,\chi(t)t\,f(r/t)
$$
where $f$ is a fixed nonzero smooth function supported in $(1,2)$, $\chi$ vanishes until a sufficiently large time and is 1 thereafter, and $\delta>0$ is small. Patch to the preceding levels off the indicated annulus. The radial slope is $O(\delta)$ and $\partial_t w=1+O(\delta)$, so the foliation stays spacelike, ordered and Cauchy. Its lapse is bounded above and below uniformly, and $|\nabla T|_G\le C(\delta/t+m/r^2)$ in the moving annulus by differentiation in static orthonormal frames. On a fixed subannulus where $|f'|$ is bounded below the angular principal curvatures have magnitude at least $c\delta/t$, by the radial component of the normal divided by $r$. Normal transport changes $r$ only in this annulus, there at speed $O(\delta)$ in $t$. In particular $r$ is uniformly comparable to its initial value. Indeed $d\log r/d\log t=O(\delta)$ in the annulus and zero outside on the end, so $r/t$ passes through $[1,2]$ at most once and for a bounded logarithmic duration. The annulus lies in $X_t$ eventually. The end outside the annulus has static acceleration $O(m/r^2)$, and $B(t)$ stays bounded by static decay $O_m(r^{-3-j})$ of curvature derivatives of order $j=0,2$, bounded boosts and the static graph volume bound. All compact strips agree with the preceding static end outside a sufficiently large radius. Hence $c\delta/t\le H(t)\le C\delta/t+C_m t^{-3/2}$ eventually. Choose $\delta$ arbitrarily small while keeping $K,b_0$ fixed. This checks both separation from finite integral and compatibility with trapped-surface singularity on the required smooth one-ended topology. It is a slicing example, not a demonstration of large late-time gravitational radiation.


## Comparison of affine tests

[Li–Zhu, arXiv:1406.0048, Theorems 1 and 2](https://arxiv.org/abs/1406.0048) give a uniform neighborhood of a complete outgoing cone with suitable characteristic decay, thus a local segment in retarded time. A fixed segment does not provide the growing affine intervals here. We must also ensure that every incoming geodesic remains a generator for the asserted interval, including in the presence of arbitrary competitors.

[Shlapentokh-Rothman, *Weak cosmic censorship, trapped surfaces, and naked singularities for the Einstein vacuum equations*, Definition 1.2 and Conjecture 5](https://doi.org/10.5802/crmeca.284) tests the maximal affine length of a parallel transverse direction along an outgoing cone. For the exact end here, that length tends to infinity **without any $B$ hypothesis** under (1) and small upper logarithmic mean. Indeed §1 with $s$ replaced by $R$ in the comparison factors gives $|x|\ge c R^{1-C\eta}$ at $S_R$ and $t$ between $cR$ and $C R^{1+C\eta}$ for all large $R$. A parallel transverse field with smooth initial directions on the reference sphere has bounded static energy, since along the outgoing generator the static observer derivative costs $O_m(r^{-2})$ per unit radius in the static observer metric. The initial $T$ energy there is at most $C R^{C\eta}$. The geodesic energy and displacement argument at the start of §4 then gives existence for an additional affine length $R^{1/2}$, with coordinates remaining in $X$. This does not decide whether it generates a dependence boundary for that length. The curvature and cutoff estimates and the competing-label argument above address precisely the additional content of Christodoulou A26. No equivalence of the definitions is assumed.
