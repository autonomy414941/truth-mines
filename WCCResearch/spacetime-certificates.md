# Testing the marked affine claim with values at single points

Research note, 29 December 2026. The generic vacuum censorship conjecture is open. This is an exact reduction and a description of the inputs to it. The geometric coding below is a paper argument. The accompanying Lean results use the [unaltered draft](https://github.com/autonomy414941/truth-mines/blob/3dd0deae0e0b35eb6d4beb056ba453212b2854a8/TruthMines/Results/WeakCosmicCensorship/Statement.lean). They are in the [research folder](https://github.com/autonomy414941/truth-mines/tree/wcc-constraint-exterior-59e1/WCCResearch).

## 1. Statement

Let $X$ be the marked smooth vacuum data in the question, with the full critical weighted topology, and $P$ the set satisfying Christodoulou's two affine tests in the maximal globally hyperbolic development. Use all the draft's smooth reference domains. In particular, there is no requirement that a sequence of enclosing domains exhaust the end. Fix any dense sequence $x_i$ on the marked space $\mathbb R^3$ and set
$$
     e(a)_i=(h_a(x_i),k_a(x_i)).
$$
This is a continuous injection into the **ordinary product** of countably many finite-dimensional spaces.

**Theorem 1.** There are a Polish space $Y$, a continuous map $p:Y\to(\mathrm{Form}^2)^{\mathbb N}$ and open sets $O_n\subset Y$ with
$$
 a\in P
 \quad\Longleftrightarrow\quad
 \exists y\in\bigcap_n O_n,\qquad e(a)=p(y).                              \tag{1}
$$
The construction uses a single smooth reference and witnesses for finite spacetime intervals. It requires neither stability of cut points nor continuous dependence of the Einstein evolution on the datum. All $O_n$ and $p$ are independent of the test datum.

In particular $P$ is the inverse image of an analytic set under $e$. It has the Baire property in the weighted topology, including relatively on **any metrizable subspace**, even a nonseparable one. This last assertion uses the projection theorem for a metrizable base and Polish witnesses, proved in the research files. Merely knowing that the target analytic set has the Baire property would not suffice for this pullback.

**Theorem 2.** Use the open dense timelike part, the leading-tail quotient, the exterior lifting input and the marked bases $d_w,m_w$ in each fiber as in [nested-classes](nested-classes.md). Choose once and for all a dense sequence $q_r$ of pairs of forms. In the game described in §5, the only inspection of the datum in the reply test is
$$
        \left\| e(m_w)_i-q_r\right\|<1/(k+1),                           \tag{2}
$$
where the challenge specifies $(i,k)$, the reply specifies $w,r$ and the witness neighborhood, and the norm is the maximum of the two bilinear operator norms. The **original generic assertion is equivalent to absence of the obstruction on residual leading classes**. There is no finite persistence hypothesis. The lifting hypothesis is the separate constraint result discussed in [critical-ends](critical-ends.md). Theorem 1 needs no lifting result.

The topology is still the weighted one. Its data-patch inclusions, the requirement on all subpatches, the chosen marks and the quantifier on tails matter. Neither theorem determines the outcome of the game.

## 2. Native developments and one fixed reference

Here is the first simplification, now proved in Lean. For each $a$,
$$
 a\in P \quad\Longleftrightarrow\quad
 \exists R\ \forall n\in\mathbb N\ \exists D_n\ \operatorname{trial}(D_n,R,n).       \tag{3}
$$
The right side uses *any* marked globally hyperbolic vacuum development of $a$ at that index. Each trial uses the outward generators from $R$ through the open affine interval $(0,n+1)$ and all inward generators from one enclosing domain through crossing plus the open length $n+1$. The choices of $D_n$ and the enclosing domain may change with $n$.

Indeed maximal developments exist and every such $D_n$ has a Cauchy-fixing embedding into each maximal one. Under this embedding the causal futures of arbitrary initial subsets pull back exactly. This uses causal convexity, also for the initial complement. Their frontiers pull back exactly because the embedding is open. The future normal and spatial differential give the specified initial phases under the differential, and the embedded geodesics are actual restrictions of the maximal affine flows. Thus both fronts and all the demanded affine parameters transfer. Apply this to every $n$ to obtain (3). In the forward direction one can always take a single maximal development.

The files `FrontTransfer.lean` and `NativeWitness.lean` prove this comparison and use the upstream native maximal development theorems. In particular the claim quantifying over representatives creates no descriptive complexity here. The files `DefiningJets.lean` through `ShapeCuts.lean` and `AllReferences.lean` prove that there is one Polish reference space independent of the marked data, representing **every** allowed cut up to equality of region and boundary normals. The latter are uniquely determined by the normalized metric dual of the defining covector. The theorems `claim_iff_native` and `claim_iff_observed` have no geometric lifting or persistence assumptions.

## 3. The spacetime part of the certificate

Use the product of the following smooth function spaces with the compact-open topology on all jets, continuous function spaces with the compact-open topology, and real coordinates. All products here are countable. These spaces are Polish, as can also be seen by using all continuous jet coordinates and closed derivative compatibility. Allow arbitrary raw fields in the ambient space.

* A pair of smooth symmetric spatial forms $h_*,k_*$ on $\mathbb R^3$. Use their point evaluations as $p$ in (1).
* A common reference shape. A shape specifies a smooth function $f$ on $\mathbb R^3$ and a real radius bound $b$. One may include a marked zero as in the Lean parameterization.
* At each index $m\ge0$, a smooth lapse and symmetric spatial metric on $\mathbb R^4$ giving
  $$
     g=-N(t,x)^2dt^2+h(t,x)_{ij}dx^idx^j,
  $$
  an enclosing shape $B$, and a continuous real crossing function on the whole initial space. We suppress the index $m$. Extra continuous geodesic variables described below can be included.

Require the following for every metric.
$$
 N>0,\qquad h>0,\qquad \operatorname{Ric}(g)=0,\qquad
 h(0,\cdot)=h_*,\qquad \partial_t h(0,\cdot)=-2N(0,\cdot)k_* .             \tag{4}
$$
The sign follows from $k(X,Y)=g(T,\nabla_XY)$, $T=N^{-1}\partial_t$. All requirements in (4) are countable intersections of open tests. Positivity is tested on compact boxes. On that locus the other equations are closed by local convergence of jets. A relatively closed subset of a $G_\delta$ is again a $G_\delta$.

Also require every $t$-level to be Cauchy. For each integer $M\ge1$ require some integer $L>M$ for which **neither time direction** has a causal segment inside the closed cylinder
$$
 [-M,M]\times\{|x|\le L\}
$$
from $|x|\le M$ to $|x|=L$. For fixed $M,L$ absence is open relative to positivity. Parametrize curves monotonically by coordinate time, rescaled affinely to the unit interval. Their speeds in that interval have a common bound on a fixed cylinder under small changes of the metric. The endpoint times have a convergent subsequence, and a uniformly convergent subsequence of the spatial curves is causal for the limiting metric. For example on short intervals average the spatial velocities in the frozen closed convex ellipsoid, enlarged by the common modulus of continuity of the cones. Differentiate the resulting displacement inequalities at almost every point of the limit. The two different radii prevent a constant limit. A more quantitative version is in §6.

The absence conditions imply that an inextendible causal curve cannot end at finite coordinate time. A tail in any finite time band beginning at a fixed point stays in a compact cylinder, has bounded coordinate speed and hence has an endpoint. Conversely, if all time levels are Cauchy, arbitrarily long spatial excursions from the compact starting cylinder in a fixed time band would give by the limit curve argument an inextendible half-curve in that band. One can take first exits from each successive ball and diagonalize in the coordinate time parametrization. The limiting half-curve meets arbitrarily large radii before or at the end of the band and has no endpoint there. This proves necessity in both directions. Time is temporal, so these conditions give a globally hyperbolic development with the identity marking at zero.

There is no gauge restriction on the developments used for existence. A prescribed smooth spacelike Cauchy hypersurface is the zero level of a smooth Cauchy temporal function by [Bernal–Sánchez, Theorem 1.2](https://arxiv.org/abs/gr-qc/0512095). The orthogonal threading intersects every level, giving precisely the above global coordinates via the marking. A smooth spacelike achronal hypersurface meeting all inextendible smooth timelike curves is a Cauchy hypersurface in this theorem's convention. It is also acausal, since a nonconstant null connection between its points can be shortened at a spacelike end to give a timelike connection from a nearby point of the same surface. One may equally start with the classical smooth maximal development and apply (3).

## 4. Shapes, phases and actual lateral boundaries

A shape is valid if its negative region is nonempty and connected, every zero is regular, and $f>0$ on $|x|\ge b$, with $b>0$. The zero set is exactly the frontier, by regularity. Every allowed draft cut has such a representation since it has a regular defining function, no extra zeros and bounded closure. Validity is $G_\delta$. For connectivity require any two rational negative points to be joined by a rational polygon in the negative set. Every component is open. Each implication is the union of a closed antecedent failure and an open polygon condition. Regularity is strict positivity of $|f|+|df|$ on compact balls. The radius condition is the open compact test $|x|<b$ or $f(x)>0$ at every point of each ball. Inclusion $\overline R\subset B$ means $f_R>0$ or $f_B<0$ everywhere. The variable rims in a convergent family are uniformly bounded, and every limiting rim point is approximated by rim points, by opposite signs on a short segment. Hence the compact rims vary continuously in Hausdorff distance.

Fix an index $m$ and put $A=m+1$. Write $\gamma^+_z$ and $\gamma^-_x$ for the affinely normalized normal geodesics from $z\in\partial R$ and $x\in\partial B$ with initial velocities $T+N_R$ and $T-N_B$, respectively. Here $N_R,N_B$ are the spatial unit normals. Require $s(x)>0$ on $\partial B$ and existence of the rays **through the closed endpoints** $A$ and $s(x)+A$. This is stronger than the open interval at one index, and costs nothing in (1) by choosing the trial at the next index. Impose
$$
\begin{array}{ll}
 \gamma^+_z(A)\notin I^+(R) & (z\in\partial R),\\
 \gamma^-_x(s(x)+A)\notin I^+(\{f_B>0\}) & (x\in\partial B),\\
 \gamma^-_x(s(x))\notin I^+(R) & (x\in\partial B),\\
 \gamma^-_x(s(x)+1/j)\in I^+(R) & (x\in\partial B,\ j=1,2,\ldots).
\end{array}                                                              \tag{5}
$$
All sets in the initial hypersurface are identified by the marking. In the second line the strict exterior and the closed complement have the same chronological future.

**Why these are exactly the needed tests at the limit.** For any initial set $E$, $I^+(E)$ is the interior of $J^+(E)$ and has the same closure. For the interior assertion, move a little to the timelike past within the interior, then use push-up. Each positive parameter of the outward ray is in the closure of $J^+(R)$ by approximation from the inside, moving the endpoint slightly to the future. Each inward parameter lies in $J^+(B^c)$. The first two exclusions propagate to every earlier positive parameter by push-up. Thus each ray stays on the corresponding frontier. The last two lines give membership in the outgoing frontier at the crossing, directly by taking the closure. All these points are strictly above the initial surface.

Conversely, in an actual trial at a longer length, a crossing point belongs to $J^+(\overline R)$ by compactness of $\overline R$ and causal closedness. No timelike signal from $\overline R$ reaches the point. Every slightly later point on the same incoming ray is in $I^+(R)$. Otherwise concatenating a causal signal from $\overline R$ with the incoming ray gives an unbroken null geodesic. By uniqueness that geodesic meets the spacelike Cauchy surface both at $x$ and in $\overline R$, impossible since $x\in\partial B$ and $\overline R\subset B$. In exactly the same way every earlier point on that ray is outside $J^+(\overline R)$. These arguments do not require a smooth outgoing wavefront at the crossing. They also show that the crossing is unique and that its affine parameter is continuous on the rim. Bracket the crossing by two nearby parameters as above. The two strict tests persist when the starting point moves in the same spacetime. The continuous function on the compact rim extends to the full spatial domain by Tietze extension.

The phase evaluations above are continuous on the domain of existence through the closed endpoints, by smooth ODE dependence on compact intervals. Existence simultaneously for all rim points is open by compactness and continuous variation of the rims. Chronological reach from a strict open initial side is open jointly in the shape, endpoint and positive metric, as seen by using a timelike polygon. Failure of any universal exclusion in (5) is open because every rim point persists nearby. The last inclusion for each $j$ is open by compactness of the rim. Thus (5) gives a $G_\delta$ relation. Alternatively the integral equations in §6 give the same coding without invoking openness of ODE existence.

Equations (4)–(5) and the validity tests give the $O_n$ of (1). Matching the initial fields at the dense sequence gives equality everywhere. In one direction all the certificates therefore give actual marked developments with the trials required by (3). In the other, one complete development, split as above, supplies all the certificates, with the extra unit of affine margin. This proves Theorem 1.

## 5. One point in a reply

Write $n=\langle i,k\rangle$ using a bijection $\mathbb N^2\to\mathbb N$. Define
$$
 V_{nr}=\{w:\|w_i-q_r\|<1/(k+1)\},\qquad
 W_{nr}=O_n\cap p^{-1}V_{nr},\qquad
 L_n=\bigcup_r V_{nr}\times W_{nr}.
$$
For a given $w,y$,
$$
  (\forall n,\ (w,y)\in L_n)
   \quad\Longleftrightarrow\quad
   y\in\bigcap_n O_n,\quad w=p(y).
$$
For the forward implication the error at any fixed index $i$ is bounded by $2/(k+1)$ for every $k$. The reverse implication uses density of the $q_r$.

Take any complete compatible metric and countable basis $b_l$ on $Y$. Duplicate each witness patch with a label $j=(r,l)$, writing $B_j=b_l$. The bit for a proposed reply $(w,j)$ to a challenge at $n$ is
$$
        \left[\overline{B_j}\subset W_{nr}\right]\ \wedge\
        \left[e(m_w)\in V_{nr}\right].                                   \tag{6}
$$
The first part is independent of the datum. The second is (2). Initially a position consists of a data patch $d_u$ and a witness patch $B_v$. Every challenge selects a nonempty basic data subpatch and a natural number $n$. Respond by a nonempty basic data patch $d_w$ inside the challenge, a nonempty $B_j\subset B_v$ of diameter at most $1/(n+1)$ and a positive bit (6). The next challenge starts from $(w,j)$. A position loses inductively when some challenge has only losing replies, including the case of no replies. A fiber is blocked if some nonempty basic data patch has all starting positions on all nonempty basic subpatches lost.

Here are details of the equivalence, since a positive bit at a **single mark** need not hold on its entire patch. On one fiber abbreviate the pullback of $L_n$ by $U_n$, write $A=\bigcap_n U_n$, and let $T_{nj}$ be the open set of data where the bit at label $j$ would pass. Two properties suffice.
1. $T_{nj}\times\overline{B_j}\subset U_n$.
2. If $y\in B_v$ and $(a,y)\in U_n$, there is a reply label $j$ refining $B_v$ at scale $1/(n+1)$ with $y\in B_j$ and $a\in T_{nj}$.

For (6) the second property follows by picking the indicated rectangle and shrinking a basic neighborhood of $y$ inside its witness side and $B_v$.

If unblocked, let $H_v$ be the union of all data patches surviving with $B_v$. Their total union is dense open. In every $H_v$ and for every $n$, the union of $T_{nj}\cap H_j$ over permissible refinements is relatively dense and open there. Indeed challenge inside any open subpatch, take a surviving reply, and use its mark. Outside a meagre exceptional set every datum in a given $H_v$ therefore has a reply **at that very datum** for each $n$. Iterate in order at the same datum. The shrinking nested patches have a common point in their closures by completeness. Property 1 verifies all tests there.

Conversely, for each $v$ take the projection of $A\cap(X_t\times B_v)$ onto the fiber. Let $H_v$ now be the interior of its closed set of points where the projection is nonmeagre in every neighborhood. Off a meagre set, membership in the projection implies membership in $H_v$. For each $n,v$, property 2 now gives that the union of the open $T_{nj}\cap H_j$ over refinements is dense in $H_v$. If the total projection is residual, the total union of the $H_v$ is dense. No nonempty basic patch contained in $H_v$ can lose with $B_v$. Indeed after any challenge one may shrink the reply patch inside the indicated open intersection, thereby including its mark and staying inside the new $H_j$. This contradicts a first loss in a well-founded proof of loss. No blocking patch exists.

Finally the Baire property from Theorem 1, openness of the class map from exterior lifting, and the open map category theorem with separable Baire fibers give Theorem 2. See the Lean results `Labels.play_iff_residual`, `claim_iff_rectangles` and `claim_iff_single_sample`. The last result explicitly assumes (1) and the lifting input. The proof of (1) above is on paper.

A useful feature of the proof is freedom to **restrict** the first part of (6) to a family of certified inclusions, provided properties 1 and 2 still hold. It is unnecessary to decide arbitrary closed-ball containment in an infinite-dimensional space.

## 6. Finite verification on the witness side

Here is a stronger version of the paper construction. Use rational marked points and rational tensor centers. The $O_n$ may be given by uniform enumerations of rational polynomial neighborhoods in the raw witness space. In particular there is a version of the game in which the purely witness part of a reply, including its refinement rule, can be checked by a finite proof with rational inputs. This assertion concerns the witness side. It promises no algorithm for the original weighted patches, their inclusions and nonemptiness, the marks, or the global game.

### Topology and strict inequalities

Use all raw fields from §3, adding the continuous phases below. For each component use rectangular compact boxes exhausting its coordinate domain and all finite jet orders in smooth factors. A countable basis is obtained by centering such finite bounds at rational polynomials. For example, one may use a single box size and jet order on the first $l$ factors, testing finitely many derivatives in maximum norm against their polynomial centers, each with rational tolerance. Polynomials approximate any prescribed smooth function on a box through any finite order, by smoothing a compactly supported extension with a Gaussian and truncating its power series on a larger box, then taking rational coefficients. For continuous factors use ordinary uniform polynomial approximation. The same applies with a compact time parameter in $[0,1]$. No analyticity of the unknown metric is required.

Use the sum of the successive jet seminorm distances capped at one with weights $2^{-l}$, $l\ge1$, testing at level $l$ all factors up to $l$ on boxes of size $l$ and derivatives through $l$ in smooth factors. This metric is complete. The tail of the sum has an explicit bound. Given any true finite family of strict compact inequalities in finitely many fields and their jets, at any satisfying witness one can certify those inequalities on the closure of a sufficiently small such polynomial neighborhood. For evaluation at variable arguments require a box containing the arguments with slack. Use the sup errors and a bound for the variation of the polynomial there. Denominators and positive roots can be treated by strict lower bounds and interval enclosure. Integrals of continuous functions over bounded intervals use uniform upper and lower sums. These verification procedures are applied only to expressions with finite composition and with the indicated positive margins. They can also be implemented by finite subdivisions of the compact free-variable sets. Open disjunctions over compact sets admit finite covers by boxes of strict inequalities. Enumerate all finite proofs, including the rational bounds used. Every genuine strict inequality of this kind on a compact set admits such a proof by uniform continuity, polynomial approximation and the finite subcover property.

Equivalently, to certify a universal compact implication at a variable rim with strict conclusion, test the open disjunction $|f|>0$ or the conclusion at each point of a compact ball containing the rim. The choice of ball is verified using the radius bound. For equality on the rim use strict errors $<1/j$ for all $j\ge1$. The validity and inclusion tests in §4 have this form. The connectivity test for two rational points is enforced for every $j$ by the disjunction that at least one value exceeds $-1/j$ or there is a rational negative polygon between the points. Equations (4) use the same error tests.

### A finite test excluding escape

Fix $M,L$ and a closed cylinder as in §3. Use rational bounds $C,H$ with strict slack, such that spatial velocities parametrized by coordinate time have Euclidean norm at most $C$, and for $F=h,N^2$,
$$
 \|F(t,x)-F(u,y)\|\le H(|t-u|+|x-y|).
$$
For example bound $h$ from below, $N$ from above and the first derivatives of $h,N^2$ there. Define
$$
 S=2MC,\qquad E=H(2M+S)(S^2+4M^2).
$$
At mesh $\delta=2^{-d}$ use unknowns $u,D,\sigma,z_0,\ldots,z_{2^d}$ with $0\le D\le2M$, $\sigma=\pm1$, $t_i=u+\sigma D i\delta\in[-M,M]$, $|z_i|\le L$, $|z_0|\le M$, $|z_{2^d}|=L$. Put $v_i=(z_{i+1}-z_i)/\delta$. A true crossing must satisfy
$$
 |v_i|\le S,\qquad h(t_i,z_i)[v_i,v_i]\le D^2N(t_i,z_i)^2+E\delta.           \tag{7}
$$
Indeed on the interval the motion is within $(2M+S)\delta$ in the sum metric. Freeze the two coefficients, use the instantaneous causal inequality and Jensen's inequality in the frozen positive form. This gives exactly the indicated error for either direction.

If there are solutions at arbitrarily fine mesh, even with $E$ increased by any fixed constant, the bound $S$ gives a uniformly convergent subsequence of the linear interpolants. Pass also to a limit of the times and a fixed sign. On any time subinterval of the normalized unit interval, freeze the coefficients at its left endpoint. The inequality for the mean velocity follows by convexity from the mesh inequalities with an extra error bounded by a constant times the subinterval length plus a term tending to zero. This also holds on the two partial mesh cells since the interpolant has constant velocity on each cell. Pass to the limit first at fixed subinterval and then differentiate almost everywhere. The limiting curve satisfies $h[x',x']\le D^2 N^2$. If $D=0$, the spatial curve is constant by positive definiteness, contradicting the radii. Otherwise this is a prohibited causal crossing in the cylinder.

For a rational implementation approximate $h,N^2$ uniformly there by rational polynomials $P,Q$ to errors less than $\delta$ in the indicated norms. Test **infeasibility** of (7) with $P,Q$ and $E$ replaced by $E+S^2+4M^2$. This is a finite question over the real closed field, with rational coefficients. It excludes a true crossing for all fields satisfying the recorded approximation and cone bounds. Conversely, if no crossing exists, some such test succeeds. Otherwise solutions for approximants on finer and finer meshes give solutions for the exact coefficients with $E+2(S^2+4M^2)$, which was just ruled out. Thus the open no-escape conditions are effectively enumerated. A speed bound on a single cylinder does not suffice on its own.

### Actual affine rays and strict timelike arrivals

For each rim at each index add raw continuous functions $(Z,V)$ of the initial foot and $u\in[0,1]$ on $\mathbb R^3\times[0,1]$ with values in coordinate position and velocity. Set $a=A$ for outgoing rays and $a=s(x)+A$ for incoming rays. On the corresponding rim require the given marked initial phases and
$$
 Z(u)= Z(0)+a\int_0^u V(v)\,dv,\qquad
 V^\mu(u)=V^\mu(0)-a\int_0^u \Gamma^\mu_{\alpha\beta}(Z(v))V^\alpha(v)V^\beta(v)\,dv.
$$
These are closed equations in the sense of the strict error tests above. Evaluate all affine positions at $u=\lambda/a$. The usual ODE theorem gives the actual normalized flow including the endpoints. Conversely the required phases on a compact rim vary continuously and extend coordinatewise from the closed rim product by Tietze. No equation is demanded off the rim.

A timelike arrival can be certified by a polygon whose first point is rational at $t=0$ and lies in the specified strict side, whose interior vertices are rational, and whose last endpoint is the evaluated event. Strict time increase and the strict timelike inequalities on its segments suffice. Conversely a timelike path admits such a certificate by compact subdivision in open timelike cones and small perturbations. These certificates are open jointly. For the last line of (5), cover the rim by finitely many neighborhoods carrying such certificates at the given $j$, using the compact open disjunction above.

For each universal exclusion, enumerate failures by a rational closed spatial box with two rational points of opposite defining sign and a timelike certificate valid for the relevant endpoint at **every** foot in that box. Require all evaluations there to be defined with strict margins where needed. A detected failure contains an actual root. Conversely, at a failure at a regular zero, a timelike certificate persists on a small box and the defining function takes both signs there. Thus exactly the failures on the valid locus have been enumerated. The complement of an enumerated union of open polynomial neighborhoods is an effective countable intersection of opens. For one excluded neighborhood given by finitely many strict sup inequalities, require at each accuracy that at least one seminorm exceed its threshold minus that accuracy. A strict lower bound for a supremum has a finite witness at a rational argument. For uniform indexing over the enumeration, one can impose the relaxed complements of everything printed by step $j$ at accuracy $1/j$ for every $j\ge1$. This proves the claimed form of all $O_n$ without a test requiring a positive distance from a caustic.

### Certified refinement

The sets $W_{nr}$ can now be enumerated as unions of open polynomial neighborhoods. Use the variant after (6). Require a printed neighborhood together with a finite verification that the new basic patch has closure in it and in the parent patch. It suffices to take the larger box size and jet order, and bound the sup differences of the polynomial centers plus the new radii strictly below the old radii. The strict inequalities between rational polynomials on compact boxes can be checked by subdivision with rational bounds or real quantifier elimination. Require also a verified diameter bound from the finitely many tolerances and the metric tail. Arbitrarily small such patches exist about every point of the indicated open intersection. All these basic patches are nonempty, since the polynomial centers themselves extend to the whole raw domain. Restricting refinements to these verified ones therefore preserves both directions of §5. If desired include the certificates of these checks as part of the reply. The test against an actual datum still uses (2).

## 7. Limits of this reduction

Openness in raw polynomial coordinates includes approximate field equations. A datum accepted at a finite stage need not itself have the corresponding long development. The limiting construction is essential. Even a countable list of dense finite tests may have empty total success if one loses the reference or the consistent spacetime certificates. In the elementary example with witnesses $y\in\mathbb R$ and $O_n=(n,\infty)$, every finite collection is attainable at every datum with a matching constant readout. The total intersection is empty, and every bounded witness patch eventually loses. Allowing a different reference at each stage without retaining the nesting would miss this obstruction.

In particular Theorem 2 does not give a winning strategy, a dense class with the asserted affine behavior, or a uniform numerical bound on the depth of loss proofs. The separate [checks](check_spacetime_certificates.py) test normalizations, strict crossing brackets, failures of escape control, the mesh error and the difference between stagewise and coherent success. They do not establish the analytic or geometric theorems.
