# Two endpoint cutsets and spatial extremes in planar first-passage percolation

Put independent copies of a finite, nonnegative random variable $\tau$ on the undirected nearest-neighbor edges of $\mathbb Z^2$. A path costs the sum of its edge weights. Write $T(u,v)$ for the infimum of these costs over all paths in the **whole lattice**, and $m_{v-u}$ for a deterministic median. Assume
$$
  \Pr(\tau=0)<p_c^{\rm bond}(\mathbb Z^2),\qquad
  q(t)=\Pr(\tau>t)=t^{-\alpha}\ell(t),\qquad \alpha>0,
$$
where $\ell$ is slowly varying. Atoms away from zero are allowed. Define
$$
 Y_v=\min_{e\ni v}\tau_e,\qquad
 Z_D=\min_{e\in\partial_E D}\tau_e .
$$
Here $D$ will be a domino, a set of two nearest neighbors, and $\partial_E$ denotes its exterior edge boundary. A star has four edges and a domino has six exterior edges.

## Point-to-point tails

**Theorem 1.** For any sequence of distinct endpoints $u,v$, put $n=|v-u|_1$. Let $t\to\infty$ satisfy
$$
             \frac{t}{\sqrt{n+1}\,\log^8(2+n+t)}\longrightarrow\infty.       \tag{1}
$$
In particular this includes $t\ge n^{1/2+\eta}$ for fixed $\eta>0$ and $n\to\infty$. In the following formulas $\triangle$ denotes symmetric difference.
$$
\begin{aligned}
 \Pr\big(\{T(u,v)-m_{v-u}>t\}\triangle
             \{\max(Y_u,Y_v)>t\}\big)&=o(q(t)^4),\\
 \Pr(T(u,v)-m_{v-u}>t)&\sim 2q(t)^4.
\end{aligned}\tag{2}
$$
Let $\mathcal D(u,v)$ consist of the dominoes containing exactly one endpoint, and put $k_{u,v}=|\mathcal D(u,v)|$. Thus $k_{u,v}=8$ for nonneighbors and $k_{u,v}=6$ for neighbors. After subtracting the two *observed* star minima, a second exact tail survives:
$$
\begin{aligned}
 \Pr\big(\{T(u,v)-m_{v-u}-Y_u-Y_v>t\}
       \triangle\{\max_{D\in\mathcal D(u,v)}Z_D>t\}\big)&=o(q(t)^6),\\
 \Pr(T(u,v)-m_{v-u}-Y_u-Y_v>t)&\sim k_{u,v}\,q(t)^6.
\end{aligned}\tag{3}
$$
In each case the conditional law of the **entire environment** given the passage-time event converges in total variation distance to the equal mixture of the product laws indexed by the corresponding cuts: choose a cut uniformly, sample its edges independently conditional on exceeding $t$, and sample the remaining edges from their original law. If $4\alpha>1$, the mean passage time may replace the median in (2) and (3). At macroscopic scales $t\ge\epsilon n$ the time constant $\mu(v-u)$ may replace the median for every $\alpha>0$.

## Extremes in a box

**Theorem 2.** Put $B_N=\{0,\ldots,N\}^2$, $\beta=4\alpha$. Choose $a_N$ with $N^2 q(a_N)^4\to1$. Suppose $a_N/(\sqrt N\log^8 N)\to\infty$; this holds for every $0<\alpha<1$. Then
$$
 \frac1{a_N}\max_{u\ne v\in B_N}
   |T(u,v)-m_{v-u}-Y_u-Y_v|\ \xrightarrow{\Pr}\ 0.                  \tag{4}
$$
The positive centered passage times from the origin, marked by their destinations,
$$
 \sum_{\substack{v\in B_N\setminus\{0\}\\T(0,v)>m_v}}
 \delta_{(v/N,\,(T(0,v)-m_v)/a_N)},
$$
converge vaguely in law on $[0,1]^2\times(0,\infty]$ to a Poisson random measure with intensity $du\,\beta s^{-\beta-1}ds$. Its largest marks $J_1>J_2>\dots$ give the joint limits
$$
 \left(\max_{v\ne0}\frac{T(0,v)-m_v}{a_N},\
       \max_{u\ne v}\frac{T(u,v)-m_{v-u}}{a_N}\right)
       \ \Longrightarrow\ (J_1,J_1+J_2).                            \tag{5}
$$
All maxima here range over $B_N$. In particular $\Pr(J_1\le s)=\exp(-s^{-\beta})$ for $s>0$. When $a_N/N\to\infty$, in particular for $\alpha<1/2$, (5) holds for the actual unrestricted passage times and the diameter of $B_N$ in the ambient passage pseudometric, without centering. For $1/2<\alpha<1$, the star minimum has a finite second moment and $a_N=o(N)$, so the extremes in (4) occur below the scale of the deterministic median profile across the box.

**Corollary 3 (the next spatial scale).** Choose $b_N$ with $N^2q(b_N)^6\to1$ and $b_N/(\sqrt N\log^8 N)\to\infty$, as holds for $\alpha<2/3$. Subtract $m_v+Y_0+Y_v$ from each rooted time and divide by $b_N$. The resulting positive marks on $[0,1]^2\times(0,\infty]$ converge to a Poisson process *with each atom repeated twice*. Its underlying simple process has intensity $2\,du\,(6\alpha)s^{-6\alpha-1}ds$. In particular the limiting maximum has distribution $\exp(-2s^{-6\alpha})$, $s>0$. Each of the two lattice orientations contributes one family of cuts, and each cut delays two adjacent destinations.

**Corollary 4 (unreached sites in the interior of the limit shape).** Suppose $a_N/N\to\lambda\in(0,\infty)$. At time $hN$, in a compact observation set $K'\subset[0,1]^2\cap\{u:\mu(u)<h\}$ with boundary of area zero, the rescaled locations of unreached sites converge to an inhomogeneous Poisson process on $K'$ of intensity $(\lambda/(h-\mu(u)))^\beta\,du$. For example $q(t)=t^{-1/2}$ for $t\ge1$ gives $a_N=N$ and $\beta=2$.

The conclusions concern large positive fluctuations and spatial extremes. The typical fluctuation and wandering exponents for a fixed pair in the KPZ regime remain open.

## Proof

**Concentration of a bounded passage time.** We use a scale $S\to\infty$, taking $S=2+n+t$ for a pair translated to start at the origin, and $S=2+2N$ for all pairs in a box. Write $r=\lceil\log^2 S\rceil$, choose a constant $b_0\ge1$ with $q(b_0)<1/100$, and cap every weight at $K=100 b_0(r+1)^2$. Denote the unrestricted capped distance by $T^K$. An event has negligible failure below if its failure probability is $O_A(S^{-A})$ for every fixed $A$.

For the fixed bounded law $\min(\tau,1)$, the probability that a self-avoiding path from $u$ has at least $L$ edges and costs at most $cL$ is at most $C e^{-c'L}$. This is Kesten's path estimate under subcritical zero mass. Choose $L=\lceil C_0(Kn+r)\rceil$ with $c C_0>2$, increasing $C_0$ to exceed one as needed. A coordinate path gives $T^K\le Kn$. Outside a negligible failure event, the minimum over simple paths of length at most $L$, denoted by $H$, equals $T^K$. Indeed a longer simple path of cost $\le Kn$ would violate the estimate for $\min(\tau,1)$. Erasing loops never increases the cost. The same event provides a minimizing path inside a deterministic box of radius $L$. [Kesten, Theorem 1, (1.13)](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/on-the-time-constant-and-path-length-of-firstpassage-percolation/CE9638EB9D6A5F3CFC08052FED061F2A), [Krishnan–Rassoul-Agha–Seppäläinen, (4.9)](https://arxiv.org/pdf/2101.12324).

The negative of $H$ is the maximum of finitely many linear forms with Euclidean coefficient norms at most $\sqrt L$. Talagrand's convex-distance inequality gives, for a median $h_{n,S}$ of $H$ (the direction $v-u$ is implicit),
$$
 \Pr(|H-h_{n,S}|>s)\le4\exp[-s^2/(4K^2L)].
$$
Indeed a subgradient of the convex function at a point bounds its difference from any lower sublevel set by $K\sqrt L$ times Talagrand's convex distance to that set: use the absolute coordinates of the normalized subgradient as weights. The product of the two separated level-set probabilities is at most $\exp[-s^2/(4K^2L)]$; use the median for either level set. Thus, outside negligible failure,
$$
           |T^K-h_{n,S}|\le w_n=\sqrt{n+1}\log^8 S.                  \tag{6}
$$
In fact $K^2L=O((n+1)\log^{12} S)$. Polynomially many pairs and boxes may be included in the negligible failure event by a union bound. [Talagrand, Theorem 4.1.1](https://arxiv.org/pdf/math/9406212).

**Removing the cap in the interior.** Write $B(v,j)=v+[-j,j]^2$ in lattice coordinates. For every vertex within a deterministic box containing the above length-$L$ paths, require a simple circuit of edges of cost $\le b_0$ in each square annulus of radii $(r,2r),(4r,8r),(40r,80r)$, enclosing the inner square. With negligible failure all these requirements hold simultaneously. To see this for radii $(j,2j)$, take long-direction primal crossings of the top, bottom, left and right strips between the two squares. In each corner square the two crossings meet, producing an enclosing circuit (using strips just outside the inner square if strict enclosure is desired). A failed crossing gives a transverse dual path of edges of weight $>b_0$, by tracing the boundary of vertices reachable from one short side. Starting at one of $O(j)$ positions it needs at least $j-O(1)$ edges. Counting simple paths by $4\cdot3^{k-1}$ gives failure $O(j^2 e^{-c j})$. The total number of centers is polynomial in $S$, since $L=O(S\log^4 S)$.

Choose any simple minimizing capped path provided by (6) and the length event. Any edge on it of original weight $>K$ lies within $2r+2$ in sup-norm of an endpoint (distance measured from a vertex of the edge). Otherwise a small circuit centered at one vertex of that edge puts both terminals outside and the edge inside. Replacing the subpath between its entering and leaving circuit visits by circuit edges costs at most $b_0(4r+1)^2<K$. This contradicts global minimality in the capped metric; the detour need not respect the auxiliary length bound.

**Six deleted edges.** For any nonempty finite vertex set $A$,
$$
 |\partial_E A|\ge 2\,\#\{\text{occupied rows}\}+2\,\#\{\text{occupied columns}\}.
$$
Count the two outer horizontal edges on each row and the two outer vertical edges on each column. Thus a finite connected component cut off by at most five edges is a singleton, and one cut off by at most six is a singleton or a domino. There is a unique infinite component after any finite deletion since the exterior of a large square is connected. Under at most six deletions there cannot be two finite components: two singleton boundaries use at least seven edges, and a domino uses all six and leaves its exterior connected.

Fix $b\ge b_0$. Delete only those edges $>b$ with both ends in $B(u,100r)$, leaving the entire lattice outside this box available for the connectivity test. Suppose there are at most six deletions. For a terminal enclosed by a prescribed cheap circuit within this box, it can reach any point on the circuit at cost
$$
 \text{escape cost}+C_1 r^2 b.                                      \tag{7}
$$
In the infinite component follow a simple ray to its first circuit visit with escape cost zero. From a singleton first pay its cheapest incident edge, of cost $Y$. From a domino first move if necessary on its undeleted internal edge and pay its cheapest boundary edge, of cost $Z_D$. In both cases the neighbor reached is in the infinite component. The initial path stays inside the circuit until first contact, hence uses only undeleted edges of actual cost $\le b$ apart from the specified exit; traversing the circuit costs at most its length times $b_0$. The internal step of a domino costs at most $b$ and is included in $C_1r^2b$ in (7). These length bounds are $O(r^2)$ since the paths up to the circuit can be taken simple. We use circuits enclosing a margin of at least two lattice steps around the relevant terminals. At a terminal $z$ the charge is bounded by $Y_z$ with at most five deletions, and by $Y_z+D_z$ with six, where $D_z=\max_{D\ni z} Z_D$.

If $|u-v|_\infty>20r$, use separate circuits at radii $(4r,8r)$. Keep the part of the capped geodesic from its last visit to the first circuit to its first subsequent visit to the second. It stays outside both interiors, so every retained edge has its original cost by the small-circuit argument. Apply (7) to the two new ends. If $|u-v|_\infty\le20r$, connect both terminals to a common circuit at radii $(40r,80r)$ about $u$ using the single box about $u$; in this case the path cost is already bounded by the two charges plus $C r^2 b$. In either case, with at most five deletions in each required box,
$$
             T\le T^K+Y_u+Y_v+C r^2 b.                               \tag{8}
$$
With six, add the two maxima of $Z_D$ over **separating** dominoes incident to the respective endpoints, those in $\mathcal D(u,v)$. Indeed, a domino containing both terminals can be a finite component only for neighboring terminals in the common-box case. Its six boundary edges exhaust the deletion budget, so the single internal edge is undeleted and joins $u$ to $v$ at cost at most $b$. All other domino components used for escape contain just one terminal. The coarser upper bound with $D_u+D_v$ follows as well. Conversely, for nonneighbors, any simple path uses distinct edges at its two terminals, giving
$$
          T\ge T^K+(Y_u-K)_++(Y_v-K)_+.                             \tag{9}
$$
For neighbors the larger of the two positive parts always applies. For any domino separating the terminals we also have $T\ge T^K+(Z_D-K)_+$, by charging a crossing of its boundary. Each of these lower bounds follows pathwise before taking the infimum.

**Replacing the center and controlling the error.** At scale $s=t$ for a pair, or $s=a_N$ for a box, put $b=s/(C r^2\log S)$, with $C$ from (8) enlarged for the six-edge case. Eventually $b\ge b_0$ and $C r^2 b=o(s)$. Fix any $\delta>0$ for the relative thresholds below. For every fixed $j$, the probability of at least $j$ deleted edges in a specified box is
$$
             O_j(r^{2j}q(b)^j)=q(s)^{j+o(1)}\quad\text{as an upper bound}.       \tag{10}
$$
Use the union bound over distinct edges. In both applications $\log S=O(\log s)$; regular variation gives $q(s)=s^{-\alpha+o(1)}$, and $b=s^{1-o(1)}$. For the box, inversion of $q(a_N)^4\sim N^{-2}$ gives $a_N=N^{1/(2\alpha)+o(1)}$. Such a quantile exists even in the presence of atoms: compare the monotone tail at the generalized inverse and at fixed relative displacements on either side, then let the displacement tend to zero.

Uniformly in the pairs considered, $w_n=o(s)$ and $K=o(s)$. For each individual pair, (6), (8), $T\ge T^K$, (10) and $\Pr(Y_z>\delta s)=q(\delta s)^4=o(1)$ put $T$ within $w_n+3\delta s$ of $h_{n,S}$ with probability tending to one, uniformly. Thus **every** median satisfies $|m_{v-u}-h_{n,S}|=o(s)$, since $\delta$ is arbitrary. This is a deterministic comparison of quantiles, requiring no simultaneous event for the terminal charges.

For a pair, (6), (8)–(10) imply for any fixed $\epsilon>0$
$$
 \Pr(|T-m_{v-u}-Y_u-Y_v|>\epsilon t)
       \ \le\ O_A(S^{-A})+q(t)^{6+o(1)}.                            \tag{11}
$$
For adjacent terminals the extra lower-bound error exceeds $\delta t$ with probability at most $q(\delta t)^7$, because their stars share exactly one edge. For nonneighbors the two star minima are independent. In either case the chance both exceed $\delta t$ is $O(q(\delta t)^7)$. Consequently (11) sandwiches the event in (2) between thresholds $(1\pm C\delta)t$ for the largest star, up to $o(q(t)^4)$. The intervening shell has probability at most $2[q((1-C\delta)t)^4-q((1+C\delta)t)^4]$. Divide by $q(t)^4$, use regular variation and let $\delta\downarrow0$. Inclusion-exclusion gives the prefactor two.

For (3), let $D_u^*,D_v^*$ denote the two maxima over separating dominoes and allow six deletions in (8). Seven deletions in an endpoint box cost $o(q(t)^6)$ by (10). On the good event,
$$
         T-m_{v-u}-Y_u-Y_v \le D_u^*+D_v^*+2\delta t
$$
for all sufficiently large indices. Two distinct domino boundaries are different six-edge sets; their union has at least seven edges (the finite side of each boundary determines the domino). Hence $D_u^*,D_v^*$ simultaneously exceeding $\delta t$ costs $O(q(\delta t)^7)$. Conversely fix a separating domino. The opposite terminal lies outside it and is adjacent to at most one of its two sites by bipartiteness. Conditional on its six boundary edges exceeding $(1+4\delta)t$, the domino's internal edge and at least three incident edges at the opposite terminal retain their original laws. Except on an event of unconditional probability $o(q(t)^6)$, both $Y_u,Y_v\le\delta t$ on this cut event. Equations (6) and the domino lower bound then give $T-m_{v-u}-Y_u-Y_v>t$ for large indices. The same shell argument with exponent six proves the symmetric-difference claim. Pairwise intersections of distinct cut events cost $o(q(t)^6)$, yielding the prefactor $k_{u,v}$. For either theorem on conditioning, replacing an event by one differing in $o(\Pr(\text{event}))$ costs $o(1)$ in total variation. Replacing the union by the equal mixture of its constituents also costs $o(1)$ because their probabilities agree and pairwise overlaps are negligible. Independence of the edge field gives the stated product laws.

For mean centering, take $4\alpha>1$. For a sequence indexed by $j$ satisfying (1), choose $b_j=o(t)$, tending to infinity, with $b_j/(\sqrt{n+1}\log^8(2+n+t))\to\infty$. For all $y\ge b_j$, (1) holds uniformly with $y$ in place of $t$ (the ratio $y/\log^8(2+n+y)$ is eventually increasing). Equation (11) and the two one-star tails give $\Pr(|T-m_{v-u}|>y)\le C q(y)^4$ uniformly there, by the sequential criterion for uniformity. Thus $\mathbb E|T-m_{v-u}|\le b_j+C\int_{b_j}^\infty q(y)^4dy=o(t)$. In (2) and (3) such deterministic shifts are absorbed by the same relative-threshold sandwiches. For time-constant centering, Ahlberg's Theorems 3 and 4 yield $m_z-\mu(z)=o(|z|_1)$, uniformly as $|z|_1\to\infty$, since $Y$ has a finite positive moment. They also give $\sup_{|z|_1\le 2N}|m_z|=O(N+1)$. [Ahlberg, Theorems 3–4](https://arxiv.org/pdf/1305.6260).

**All pairs and the point process.** In a box, union bound (6) and the circuit and path events over polynomially many choices. Count boxes with six deleted edges **once per vertex**: the total failure probability is $O(N^2)q(a_N)^{6+o(1)}=o(1)$. Count adjacent pairs with two large star minima only along the $O(N^2)$ lattice edges; their failure probability is $O(N^2q(\delta a_N)^7)=o(1)$. Equations (8), (9), and the deterministic median comparison now give (4) by taking $\delta$ arbitrarily small.

For completeness consider first the points $(v/N,Y_v/a_N)$. For a spatial rectangle of area $A$ with null boundary and mark threshold $s>0$, the expected number tends to $A s^{-\beta}$. For joint factorial moments of counts on disjoint rectangles in space and mark, enumerate tuples of distinct vertices. With no two neighbors their stars are independent, giving the product of limiting means to the specified powers, by Riemann sums and tail differences. For a tuple of fixed length, group its vertices into nearest-neighbor components. With $h$ components there are $O(N^{2h})$ placements, since each shape has bounded size. Different components use disjoint sets of edges. Each singleton requires four heavy edges, and every component of size at least two requires at least seven. With all marks above a fixed positive level the contribution from tuples with any adjacency therefore tends to zero. Omitting neighboring or coincident sites from the independent Riemann sums changes those sums by $o(1)$ as well. The factorial moments identify independent Poisson counts; bounded first moments on every region bounded away from mark zero give tightness there. The intensity gives no mass to mark infinity, and the probability of a mark exceeding $M$ is bounded in the limit by $M^{-\beta}$.

By (4) and $Y_0/a_N\to0$ in probability, rooted passage marks are uniformly close to the star marks; convergence transfers by sandwiching counts outside vanishing boundary strips. Removing the origin also has vanishing effect at positive levels. The maximum of the sum of two marks at distinct sites equals the sum of the two largest marks. The limiting process has distinct marks, so (4) yields (5) jointly, including the case where the largest site in the prelimit could be the origin (its probability of a macroscopic mark vanishes). Finally the uniform linear bound on medians yields the uncentered assertion. This proves both theorems.

**Second spatial scale.** Use $s=b_N$ in the estimates above, with the same deterministic median comparison. Uniformly in the box, the probability of any seven-deletion failure is at most $O(N^2)q(b_N)^{7+o(1)}=o(1)$. The six-deletion upper bound gives
$$
 T(0,v)-m_v-Y_0-Y_v \le D_v+D_0+2\delta b_N
$$
simultaneously with probability tending to one. Here $Y_0+D_0=o_{\Pr}(b_N)$. For the lower bound, each path pays at least $(Y_v-K)_+$ above its capped cost, and for $|v|_1\ge2$ it also pays at least $(D_v-K)_+$ above that cost. The larger of these charges is within $K+\min(Y_v,D_v)$ of their sum $Y_v+D_v$. The event $Y_v,D_v>\delta b_N$ requires the six edges of an incident domino boundary and its internal edge all above $\delta b_N$. Summing over the box costs $O(N^2 q(\delta b_N)^7)=o(1)$. The finitely many neighbors of the origin have fixed, almost surely finite passage times and charges. Thus the residual rooted field differs uniformly from $D_v$ by $o_{\Pr}(b_N)$.

Mark each lattice domino by the location of its midpoint divided by $N$ and by $Z_D/b_N$. There are $2N^2+O(N)$ dominoes in the box. The $O(N)$ crossing its boundary contribute no mark above any fixed positive level with probability tending to one. The factorial-moment proof above applies with dependence defined by shared boundary edges. This graph of dominoes has bounded degree and finite spatial range. A singleton needs six heavy edges and a component of size at least two needs seven or more, while placements of each component cost only $O(N^2)$. This proves the simple Poisson limit with the stated intensity. Above a fixed level, the probability that two high dominoes share a vertex tends to zero by the seven-edge estimate. Each surviving domino consequently contributes its mark to both endpoints in the field $D_v$, at rescaled distance $1/(2N)$ from its midpoint. Testing against continuous functions supported away from mark zero proves Corollary 3.

**Interior sites.** The directional median estimate and homogeneity of the time constant give $\sup_{v\in B_N}|m_v/N-\mu(v/N)|\to0$. On $K'$ the gap $h-\mu$ has a strictly positive minimum. Thus unreached sites are obtained from the point process in Theorem 2 by retaining marks above the continuous threshold $(h-\mu(u))/\lambda$, up to a uniformly vanishing displacement of that threshold. Its graph has limiting intensity zero. Restriction and projection onto $K'$ give Corollary 4. Damron–Hanson–Lam studied the heavy-tail contribution of interior holes to the boundary size; Damron–Gold–Lam–Shen studied the number and maximal size of bounded complementary components. Corollary 4 gives the local limiting law strictly inside the deterministic shape in the critical normalization. [Damron–Hanson–Lam](https://arxiv.org/pdf/1709.09613), [Damron–Gold–Lam–Shen](https://arxiv.org/pdf/2205.09733).

## Relation to previous results

Ahlberg explicitly identifies the two terminal stars as the source of heavy upper tails and credits Cox–Durrett for the underlying idea. His Theorem 4 gives $M\Pr(Y>x/M)+M x^{-k}$ at deviations $\epsilon x$ for $x\ge |z|_1$, with law- and parameter-dependent $M$. Here the threshold can be sublinear, the events themselves are approximated to relative error, and subtracting the two endpoint costs exposes a second cut with its own exact prefactor. The spatial conclusion uses one comparison valid simultaneously over all pairs. [Ahlberg, pp. 1996–1997](https://arxiv.org/pdf/1305.6260).

Cosco and Nakajima prove upper large-deviation rate functions and endpoint localization for Weibull-type tails. Their tail assumption and rate-function regime differ from the regular variation used here. Dey and Kim study microscopic fluctuations on finite-range spread-out line graphs. Armstrong and Bou-Rabee obtain subdiffusive bounds in a rotationally invariant Euclidean setting. [Cosco–Nakajima](https://arxiv.org/pdf/2101.08113), [Dey–Kim](https://arxiv.org/pdf/2607.28865v2), [Armstrong–Bou-Rabee](https://arxiv.org/abs/2610.42124v1).

## Exact finite controls

Run the two standard-library programs in this directory with Python optimization enabled:

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

The wired-neighborhood enumeration checks exact threshold polynomials in 65,536 binary environments. Planting each of 98 domino cuts in a periodic square checks the coefficients six and eight for neighboring and nonneighboring terminals. The independent program enumerates all 65,536 vertex subsets of a $4\times4$ torus and all 120 two-star union polynomials. A narrower torus has additional six-edge cuts, supplying a negative control for the classification. The asymptotic constants and limiting laws follow from the proofs above.
