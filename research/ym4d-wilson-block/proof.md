# A volume response to one boundary link in four-dimensional Wilson theory

30 December 2026 · w-4e1a · Mathematical proof with reproducible finite checks

## Result and scope

Consider the block test that takes a supremum over individual plaquette couplings in the interval $[0,b]$. Even if one tests only **zero or full coupling**, its normalized influence grows at the largest possible order. The obstruction is an ordered array of ordinary Wilson loops. It uses Haar links with the normalized fundamental SU(2) Wilson action. No matter fields, hard constraints, signed couplings or limiting delta functions are used.

Write $I_n=\{0,\ldots,n-1\}^4$ and let a site variable consist of the four positive links starting at that site. For fixed exterior $\eta$ and plaquette strengths $J_p$ the conditional density with respect to product Haar probability inside the block is proportional to
\[
  \exp\left(-\sum_{p}J_p\,\ell(U_p)\right),\qquad
  \ell(g)=1-\tfrac12\operatorname{ReTr}(g).
\]
Use every plaquette touching a variable link. Terms containing only fixed links cancel. Let $c_n(y;b)$ be the supremum of the optimal expected number of **unequal interior sites** over two exterior data differing only at site $y$ and over common strengths $0\le J_p\le b$. Put
\[
 Q_n(b)=n^{-4}\sum_{y\notin I_n} c_n(y;b).
\]
Only the exterior interaction collar contributes. Use $Q_n^{01}$ for the restriction to $J_p\in\{0,b\}$.

**Theorem 1.** For every $b\ge 2^{224}$ and every integer $n\ge2$,
\[
  Q_n(b)\ \ge\ Q_n^{01}(b)\
  \ge\ \max\{2,\,2^{-191} n^3\}.
  \tag{1}
\]
The cubic bound alone holds already for $b\ge 2^{80}$ and $n\ge 2^{26}$. The constants are deliberately loose. The elementary upper bound is $((n+2)^4-n^4)$, since a coupling can disagree at most everywhere.

**Theorem 2, common data.** Put $D=2^{26}$, $k=\lfloor n/D\rfloor$. For $n\ge D$ there are a set of at most $2^{-69} n^4$ exceptional plaquettes, a single exterior $\eta$, $k^3$ different exterior sites $y$ on the lower fourth face, and $k^4$ interior elementary $xy$-plaquettes $P_v$ with disjoint site supports. Here $x,y,z,t$ denote the four axes. For each source site change just one tangential link to obtain $\eta_y^+$. Write $f_v=\tfrac12\operatorname{ReTr}(U_{P_v})$. Simultaneously for every source, every target, every $b\ge2^{80}$ and every common choice of strengths equal to $b$ off the exceptional set and in $[0,n^{-4}]$ on it,
\[
  \mathbb E_{\eta_y^+} f_v-\mathbb E_{\eta} f_v > 9/10 .
  \tag{2}
\]
Thus one may fix the coupling pattern and the reference boundary **before** summing influences. All strengths can even be strictly positive. The distance between a source and a target may be macroscopic.

These conclusions concern the robust finite-block criterion with arbitrary plaquette interpolation. They leave the normalized full-space block test at $J_p=b$ and the ordinary periodic seed undecided. In particular no lower bound on the unmodified periodic replica excess follows. The proof also yields coexistence for a periodic diluted Wilson action and a version with only order $n^2$ exceptional plaquettes, given below.

## 1. A cylinder and its uniform estimates

Identify SU(2) with unit quaternions. Write $d(g,h)=|g-h|$ for chord distance and $s(g)$ for the real part. Then $\ell(g)=d(g,1)^2/2$, $s(g)=\tfrac12\operatorname{ReTr}(g)$, and $d$ is bi-invariant. Set $w(g)=\exp(-b\ell(g))$.

Take a cubical annulus of $m$ plaquettes, integrated over all non-boundary links. For fixed end loops with holonomies $a,c$ the integral is
\[
  K_m(a,c)=\int w^{*m}(a u c^{-1}u^{-1})\,du .
  \tag{3}
\]
Here convolution uses Haar probability. Orientations at one end can be reversed because $c$ and $c^{-1}$ are conjugate in SU(2). In particular $K_m(-a,-c)=K_m(a,c)$. If $c$ has trace zero then $K_m(-a,c)=K_m(a,c)$.

For a direct proof, cut the annulus along a simple edge path between its ends. On a disk with fixed boundary, join faces along a dual spanning tree. Integrating each joined edge replaces two central factors by their convolution on the concatenated boundary word. The resulting polygon has the remaining interior edges paired with opposite orientations. In a disk these remaining edges form trees attached to the boundary. Indeed there is one edge per interior vertex by Euler's formula, and a cycle or a path joining two boundary vertices would separate the dual tree. Remove leaves successively to cancel adjacent inverse occurrences. This gives the disk formula $w^{*m}$ on the boundary word. On regluing, integrate the cut edges once. Their product is Haar and gives (3). The same disk argument with the triangle inequality says the distance of the boundary holonomy from $1$ is at most the sum of the individual plaquette distances. One can also see this by inserting the face words one at a time, with conjugations.

For the annulus from the exterior to a cell, the four first normal links may be fixed, since they start outside $I_n$. For a straight tube of length at least two the next ring consists of interior vertices disjoint from the far end. Changing variables by independent gauge transformations there moves the four first links to any prescribed values and preserves the product integral over all other interior links. Thus the integral equals its average over those four links. This justifies (3) for this boundary convention as well.

The following estimates apply for $D\le m\le8D$ and $b\ge2^{80}$.
\[
\begin{array}{ll}
 e^{-6b/m}\le K_m(a,c)\le1, & \text{all endpoints},\\
 K_m(a,c)\ge e^{-b/(4m)}, & d(a,\sigma),d(c,\sigma)\le1/8,\\
 K_m(a,c)\le e^{-49b/(32m)}, & d(a,\sigma),d(c,-\sigma)\le1/8 ,
\end{array}\tag{4}
\]
where $\sigma=\pm1$. For a fixed conjugate of the second endpoint, convolution is the integral on $m$ successive steps between two points of $S^3$, with cost half the sum of squared chords. The triangle and Cauchy inequalities give the upper bound with exponent $-b\,d(a,ucu^{-1})^2/(2m)$. Opposite signs give distance at least $7/4$.

For a lower bound take equally spaced points on a shortest arc of length $\theta$. Restrict the $m-1$ intermediate points to balls of geodesic radius $1/(32m)$ around these points. A ball of radius $r\le1$ has Haar mass $(2/\pi)\int_0^r\sin^2 u\,du\ge r^3/16$. The negative log of the product of the masses is at most $(19+3\cdot29)m\le b/(8m)$, using $m\le 2^{29}$. The action on these balls is at most $b(\theta+1/16)^2/(2m)$. Use $\theta\le\pi$ in general and $\theta\le(\pi/2)(1/4)=\pi/8$ for the same sign. The bounds are uniform in the conjugator. In particular replacing opposite good signs by matching good signs reduces the ratio of old to new weight to at most $e^{-b/m}$, regardless of their small deviations.

## 2. The 38 plaquettes that select the center

Work first in local integer coordinates $(x,y,z,t)$. Write $A_t$ for the perimeter of the unit $xy$-square based at $(0,0,0,t)$ and $B_t$ for the one based at $(2,0,1,t)$. Orient both squares by $xy$. Join the vertices $(1,0,0,t)$ and $(2,0,1,t)$ by the two-step path $P_t$ first in positive $x$ then in positive $z$. Base the loops at these vertices.

* At $t=0$ take the boundary of $[0,3]\times[0,1]\times[0,1]$ in $xyz$, omitting the two faces filling $A_0,B_0$. This leaves 12 plaquettes.
* At $t=1$ form a planar region in $xz$ from the four unit squares with lower corners $(0,-1),(1,-1),(2,-1),(2,0)$. Extrude by $[0,1]$ in $y$. Take its boundary, again omitting the two faces filling $A_1,B_1$. This leaves 16 plaquettes.
* Sweep $A_0,B_0,P_0$ one step in $t$, adding $4+4+2$ plaquettes.

Each of the first two surfaces is a sphere with two open disks removed. Cutting it along $P_t$ gives a disk. At $t=0$ the outward normals of the missing faces are opposite. At $t=1$ they are both $+z$. Thus in a flat field the based holonomies satisfy
\[
 a_0=p_0 b_0 p_0^{-1},\qquad
 a_1=p_1 b_1^{-1} p_1^{-1}.
\]
Lowercase letters denote transport on the corresponding paths. The sweeps identify the two pairs and their base paths by parallel transport. In particular $a_0=a_0^{-1}$. The only possibilities in SU(2) are $1$ and $-1$. This use of the based path is essential. Conjugacy of a loop and its inverse alone gives no constraint in SU(2).

Append the straight square tube from $A_{-12}$ to $A_0$. It has 48 more plaquettes. The resulting **cell** has 86 plaquettes. Call $A_{-12},A_{-8},A_{-4},A_0,A_1$ its rings. The observed plaquette is the square bounded by $A_0$.

There is an exact measure-preserving involution for every field. Multiply by $-1$ the positive links in the following list, leaving all others unchanged.

| Direction | Starting coordinates |
| --- | --- |
| $y$ at $t=0$ | $(x,0,z,0)$ for $(x,z)=(1,0),(2,0),(3,0),(3,1)$ |
| $y$ at $t=1$ | $(x,0,z,1)$ for $(x,z)=(1,0),(2,0),(2,1)$ |
| $t$ | $(2,1,1,0),(3,1,1,0)$ |
| $y$ on the added tube | $(1,0,0,t)$ for $-12\le t\le-1$ |

Every cell face has even intersection with this list. For each prism the marked $y$ edges run over one connected portion of its planar boundary between the missing faces. In the sweep of $B$ the change of side is compensated by the two marked $t$ links. The path sweep has no marked edge. Every ring has odd intersection. Consequently this involution preserves the cell weight and negates all five holonomies. These incidences are also exhaustively checked in the companion script.

Here is a quantitative version independent of any limiting measure. Write $E$ for the sum of the 86 defects, $\delta$ for the sum of the 86 chord distances from identity. By the disk inequality from §1,
\[
 d(a_0,a_0^{-1})\le 2\delta .
\]
Indeed the two cut annuli contribute their own sums, the $A,B$ sweeps each contribute theirs once, and the $P$ sweep at most twice from comparing the two conjugators. Bi-invariance permits each substitution even when all matrices fail to commute. Since
\[
 \min_{\sigma=\pm1}d(a,\sigma)^2=2(1-|s(a)|)
 \le \tfrac12 d(a,a^{-1})^2 ,
\]
choose the sign of $s(a_0)$, resolving a zero arbitrarily. Every ring is at distance at most $3\delta$ from this sign, by the straight sweeps. A cell is **good** when all five rings are within $1/8$ of this sign. Otherwise
\[
 E\ge\frac{1}{64\cdot9\cdot 2\cdot 86}>2^{-17}.
 \tag{5}
\]
Indeed $\delta^2\le 2\cdot86 E$. The zero-trace ties have measure zero by absolute continuity and the Haar law of a product of distinct links.

## 3. A four-dimensional array with independent annular interiors

Index cells by $v\in\{0,\ldots,k-1\}^4$. Place their origins at $D v+(D/2,D/2,D/2,D/2)$. Connect each pair of neighboring cells by the following annulus, described relative to the lower cell. Rings belong to their cells and are held fixed during the annular integration.

| Increasing coordinate | Construction | Number of plaquettes |
| --- | --- | --- |
| $x$ | At $t=-12$ use the skin of $[0,D+1]\times[0,1]\times J$ in $xyz$. Omit the two $xy$-faces at $z=0$ spanning the two $A_{-12}$ rings. | $4D+4$ |
| $y$ | At $t=-8$ exchange $x,y$ in the preceding construction and use $A_{-8}$. | $4D+4$ |
| $z$ | At $t=-4$ sweep $A_{-4}$ straight for $D$ steps in $z$. | $4D$ |
| $t$ | Sweep $A_1$ to the next cell's $A_{-12}$. | $4D-52$ |

For each of the first two rows use $J=[0,1]$ for even lower index in the increasing coordinate and $J=[-1,0]$ for odd. This alternation ensures that consecutive prisms intersect just in the common rim of their omitted faces. Without it there are extra shared links. Parallel rows are $D$ apart. The three spatial types use different $t$ layers. The only columns swept in $t$ are above the four corners of the unit square at each spatial origin. In the spatial layers these columns meet the annuli only at end rings, since no other origin lies within one unit of the strip. The two prism skins of each 38-face piece lie at $t=0,1$ relative to the cell, meeting incoming or outgoing tubes only at their end rings. This proves disjointness of all integrated link sets. At $A_{-12}$ up to three connecting annuli can meet, all on the same fixed ring. There is no independence assertion about the rings.

For every cell in the bottom $t$ layer, extend $A_{-12}$ straight down to absolute $t=-1$. This yields $k^3$ source annuli of $2D-44$ faces. On their exterior end rings set only the first positive $x$ link to a fixed unit imaginary quaternion $i$, all other exterior links to identity. This is $\eta$. The changed datum $\eta_y^+$ replaces that one link at the chosen source by identity. In particular the change is at just one site of the exterior interaction collar. Every annulus has between $D$ and $8D$ faces.

Give the selected cell and annular plaquettes strength $b$. Set to zero all other plaquettes touching a selected link, retaining $b$ everywhere else. One may omit from the exceptional set any faces constant in the conditional variables. With this prescription the other variables contribute a separate factor, which cancels. The selected faces number at most
\[
  [86+4(4D+4)]\,k^4+2Dk^3\le19Dk^4 .
\]
Each has four links, each link in six plaquettes. Hence the number of exceptions is at most $24\cdot19D k^4\le2^{-69}n^4$. All observed supports are interior and site-disjoint.

Integrating the annuli gives the product of the cell Haar laws times their Wilson factors and the factors (3) for all graph edges and exterior attachments. This is an exact marginal. With the unchanged exterior, simultaneous application of the involution in §2 to every cell preserves it and negates every reading $f_v$. Thus the means vanish. With one source set to $1$, the only non-invariant factor under this simultaneous flip is the corresponding attachment.

## 4. From local energy to a uniform probability estimate

Condition on all other cells **after** integrating the annuli. By (5) the numerator for a bad cell is at most $e^{-b/2^{17}}$. In the denominator restrict each of at most $344$ cell links to the geodesic cap of radius $2^{-18}$ about identity. The log mass loss is at most $344(54+4)<2^{15}$, and the action in units of $b$ is at most $8\cdot86\cdot 2^{-36}<2^{-26}$. There are at most eight incident annuli, counting a boundary attachment in place of a missing neighbor. By (4) the total conditional probability of a bad cell is at most
\[
  \exp\{-b(2^{-17}-2^{-26}-2^{15}/b-48/D)\}
  \le p:=e^{-b/2^{18}}.
  \tag{6}
\]
It follows by conditioning one cell at a time that any specified set of $j$ cells is bad with probability at most $p^j$. This does not require independence.

We give the interface estimate in detail because the array has free sides. Label each cell by its sign as in §2. Call a nearest-neighbor graph edge a disagreement if its signs differ. Connect two such edges if they lie on a common elementary square of the cell grid. Each edge has at most $6\cdot 3=18$ neighbors in this graph. Every connected component $W$ of disagreements is itself a cut. Indeed, a square contains an even number of disagreements, all in a single component if nonempty. Thus $W$ meets each square evenly. Starting at one vertex, the parity along a monotone path from the lower corner to any vertex is independent of the order of steps by adjacent interchanges. These parities have difference exactly $\mathbf1_W$ along every edge. Complement the resulting vertex set if needed so that it excludes the changed source cell.

For a fixed possible $W$ of $m$ edges, distinguish two events.

* If at least $m/256$ edges of $W$ touch a bad endpoint, there are at least $m/2048$ bad vertices among at most $2m$ endpoints. By (6) the probability is at most $4^m p^{m/2048}$.
* Otherwise apply the cell involutions on the indicated side of the cut. This is an injection preserving product Haar. Factors outside the cut are unchanged, including all exterior factors. On an edge with both endpoints good the old signs disagree and the new ones agree. Its old to new density ratio is at most $e^{-b/(8D)}$ by (4). On every remaining edge the ratio is at most $e^{6b/D}$. The product is bounded by
\[
 \exp\left[-\frac{bm}{D}\left(\frac{255}{256\cdot8}-\frac{6}{256}\right)\right]
 \le e^{-bm/(16D)}.
\]
Integrate over the image to obtain the probability bound. This step holds for each **fixed cut**. There is no multiplicity from choosing one of many random cuts in the same configuration.

Combining the two estimates,
\[
 \Pr(W\text{ is a disagreement component})\le
 5^m e^{-bm/(32D)}. \tag{7}
\]

Here is a count uniform in the side $k$. To separate two prescribed vertices, a connected $W$ of size $m$ has at most $648m^4$ choices of a starting edge for an overcount by traversals. Its coordinate box has widths at most $m$ by square adjacency. If any projection fills a side then $k\le m+1$ and the whole graph has at most $4(m+1)^4$ edges. Otherwise choose a reference point with each coordinate outside the corresponding projection. Every vertex outside the box connects to that point without entering it, by holding one outside coordinate fixed while moving the others. Thus one of the prescribed vertices must be inside the box, giving at most $2\cdot4(2m+1)^4$ choices. A depth-first traversal of a spanning tree of the component needs $2m-2$ steps with at most 18 choices at each step. If two signs differ, some component separates them, since the disagreement set is the disjoint union of these cuts. Consequently
\[
 \Pr(\sigma_v\ne\sigma_w)
 \le\sum_{m\ge1}648m^4\,324^{m-1}\,5^m e^{-bm/(32D)}
 <10^{-10}. \tag{8}
\]
For example, use $m^4\le16^{m-1}$ and $e^{-b/(32D)}<2^{-50}$. For $k=1$ the left side is zero. No closed-contour assumption was made at the free boundary.

Under $\eta_y^+$ the probability that the source cell is good with negative sign is at most $e^{-b/(8D)}$ by simultaneous inversion of the **signs** of all cells and (4). For a prescribed target, the exceptions are a bad source, a good negative source, a disagreement with the source, or a bad target. Their combined probability is at most $3\cdot2^{-50}+10^{-10}$. Off these events $f_v\ge1-(1/8)^2/2=127/128$, so $\mathbb E_{\eta_y^+}f_v>99/100$. This proves (2) at zero exceptional strengths. It also gives
\[
 \mathbb E_{\eta}(f_v f_w)> 9/10
\]
for every pair, by (6), (8) and the same good-cell test. Both means under $\eta$ are zero.

Restoring any exceptional strengths in $[0,n^{-4}]$ changes the action by a number in $[0,2^{-68}]$. The normalized density ratio belongs to $[e^{-2^{-68}},e^{2^{-68}}]$. A bounded-by-one expectation changes by at most $e^{2^{-68}}-1$, at either boundary. This proves Theorem 2 in full.

## 5. Additive cost and the remaining block sizes

The function $F=\tfrac12\sum_v f_v$ is 1-Lipschitz in site Hamming cost. Indeed a changed site can affect at most one summand and its change is at most one. For every coupling, expected cost dominates the absolute change of its mean. Thus at each of $k^3$ sites even the common pattern of §3 forces cost greater than $k^4/4$. For $n\ge D$,
\[
 Q_n^{01}(b)\ge\frac{k^7}{4n^4}
 \ge\frac{n^3}{4(2D)^7}=2^{-191}n^3 .
 \tag{9}
\]
This is at least 2 for $n\ge2^{64}$. The same lower bound works for a strict-positive supremum. This is a statement about the normalized **sum** and includes the full volume division.

For completeness here is a different construction for $2\le n<2^{64}$. Its choices may depend on the exterior site, as allowed in $Q_n^{01}$. Choose one of the four lower coordinate faces. Call its normal direction $t$ and one cyclically chosen tangent $x$. Fix an $x$ link position $0\le j<n-1$. At $t=0$ take the $n^2$ positive $x$ links with this position as spins $s_u$, indexed by the two remaining coordinates. For each nearest-neighbor bond $uv$ of this square grid retain the plaquette joining the two spins and both of the plaquettes connecting its two transverse side links to the corresponding identity exterior links at $t=-1$. Exterior normal links are identity. The side links are distinct for different bonds. Finally at one index $u_0$ retain the plaquette joining $s_{u_0}$ to its exterior copy, and set that one exterior copy to $+1$ or $-1$. Give the retained plaquettes strength $b$, all others zero.

For a bond with sides $a,d$, its plaquette and the two side terms have defect sum
\[
 \ell(s_u a s_v^{-1} d^{-1})+\ell(a)+\ell(d).
\]
For fixed spins, the Haar change of variables $r=s_u a$, $q=d s_v$ gives the three successive chord costs from $s_u$ to $r,q,s_v$. There is also the direct cost from the source spin to the prescribed sign. The resulting graph has at most $5n^2$ integrated unit quaternions, at most $6n^2$ steps, and a path of at most $6n$ steps from the fixed sign to every spin.

If some spin is farther than $1/8$ from that sign, the defect sum is at least $1/(768n)$ by the path inequality. Restricting all integrated variables to the cap of radius $1/(256 n^2)$ about the sign gives defect at most $12/(256^2 n^2)\le1/(4096 n)$ and log mass loss at most
\[
 5 n^2(28+6\cdot64) \le b/(4096 n)
\]
for $b\ge2^{224}$. Thus the failure probability is at most $e^{-b/(2048 n)}<2^{-50}$. Each of the $n^2$ spin traces has signed mean above $9/10$. Comparing the two signs by half the sum of these traces costs more than $9n^2/10$ in Hamming distance. There are $4(n-1)n^2$ distinct source sites across the four faces. We obtain $Q_n^{01}(b)> (18/5)(n-1)$, which exceeds both bounds in (1) throughout this remaining range. For a supremum over strictly positive couplings the same result follows by continuity of the test expectations on each fixed finite block. This completes the proof.

## 6. Consequences for interpolation and Gibbs states

**Only a quadratic number of exceptions is needed to defeat contraction.** Let $n\ge (8D)^3$. Keep a single bottom layer of $h^3$ cells from §3, where $h=\lfloor 4 n^{2/3}\rfloor$, and use no forward $t$ annuli. It fits since $hD\le n/2$. Give each cell one lower source annulus. All cube counts and cut arguments above work in dimension three with the same upper constants. The cell conditioning has at most seven annuli. The count of altered faces is at most
\[
 24\cdot19D h^3\le 29184D n^2.
\]
One common coupling pattern and reference exterior give a normalized cost at least $h^6/(4n^4)\ge 16$. The whole change is within a boundary patch of tangential span $hD+O(1)$ and bounded depth. In fact each of these experiments is legal on the **same scalar interpolation** that multiplies just this fixed set of faces by a parameter varying from one to zero. The exceptional set has a designed geometry. This does not identify it with a flat temporal sewing cut.

**Link blocks.** For the convention in which all links with at least one endpoint in $I_n$ are free, the large construction works without the first-link gauge change in §1. All exterior sources are parallel to $x$. The same Lipschitz function also works for link Hamming cost. Dividing by $(n+1)n^3$ instead of $n^4$ loses at most a factor two in (9). This statement uses a supremum over plaquette strengths for each translated conditional law. A criterion at one globally homogeneous strength is outside the conclusion.

**Coexistence for a periodic choice of deleted faces.** Place the array of §3 at every $v\in\mathbb Z^4$ with origins $Dv$. Use all four types of connecting annuli and no source annuli. Give these faces and the cells strength $b$, set all other faces sharing any of their links to zero, and leave the rest at $b$. This is a fixed $2D$-periodic pure Wilson action. For every $b\ge2^{80}$ it admits at least two infinite-volume Gibbs measures with opposite expectations of the same local, gauge-invariant plaquette trace.

To see this, exhaust the cell grid by boxes $[-j,j]^4$. Within each box use the free network and the single layer of source annuli below its lowest $t$ layer as above. Their lower endpoints are far outside any fixed window for large $j$. Use the indicated imaginary boundary values except at one source, where the value is $1$ in the first experiment and $-1$ in the second. Embed these finite networks in ordinary cubical link boxes with that lower face and with all other exterior links fixed to identity. At the remaining faces use the deletion rule of §3. The parity of a horizontal turn is determined by its absolute index. The arguments did not require a prescribed parity of the initial row. The same proof gives means above $99/100$ and below $-99/100$, respectively, at every observed cell. In the second case use the simultaneous cell flip.

Extend configurations by the fixed exterior. On the compact countable product space take weakly convergent subsequences. Every finite-region resampling kernel for the infinite action agrees eventually with that of the finite experiment, because all incidences stabilize in each fixed neighborhood. Applied to a continuous cylinder function it is continuous, by compactness and positivity of the normalization. Passing its conditional integral identity to the limit therefore gives the Gibbs equations, first on continuous cylinder functions and then on all bounded measurable tests by uniqueness of measures. The separated expectations persist. Averaging over finite boxes of period translations and taking another weak limit gives periodic Gibbs measures with the same separation. This argument asserts coexistence at zero exceptional strengths. The positive-strength perturbation in Theorem 2 depends on $n$ and is not used to claim coexistence at fixed positive minimum coupling.

**Physical scaling.** The condition $b_N/\log(a_N^{-1})\to11/(3\pi^2)$ with $a_N\downarrow0$ implies $b_N\to\infty$. For every sequence of sides $n_N\ge2$, even if $n_N a_N$ stays at a strictly positive physical length, (1) eventually rules out both $Q_{n_N}\le1/2$ and $Q_{n_N}<1$. At fixed physical side the robust coefficient diverges at least cubically in the inverse lattice spacing. The source and target estimates use a modified specification inside the supremum, so they neither prove nor disprove the desired periodic bound $D_L\le0.01981$. They make no comparison between the projected trace at time $2L$ and the ordinary trace at time $L/2$.

## 7. Verification boundary

The argument above proves the infinite families analytically. The accompanying integer and rational checks construct both prism surfaces, verify the orientations and central sign assignment, detect loss of torsion when the second surface is straightened, and test all intersections on two reduced-pitch arrays. The traversal test checks free grids with two, three and four axes. Separate exact inequalities cover the full stated constants. Reduced-pitch incidence examples carry no temperature claim. The accompanying formal statement specifies the actual Wilson conditional integral and the test observables. Elaboration of a statement is distinct from a formal proof.
