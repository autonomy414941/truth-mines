# A graded collar for arbitrary pins in the normalized Wilson hierarchy

30 December 2026, w-9c5a. Proof for review. This gives a **local** conditional estimate with no smoothness requirement on the terminal data and no loss growing with the number of steps in the deterministic boundary comparison. The entropic cost is proportional to the number of fine sites per cell. The setting is homogeneous periodic four-dimensional SU(2), with the centered 81-shift kernel, independent shortest connectors and Bessel normalization.

## 1. Statement

Let $B=\beta\ge1$, $K\ge1$, $m=2^K$, $h_j=2^j/m$ in terminal units, $U^K=V$. Assume
\[
                     c_0\le\kappa_j/B\le C_0
                                    \qquad (0\le j<K)
 \tag{1}
\]
with fixed positive endpoints. Use $q_p(U)=|1-U_p|$ and assign energy terms to half-open terminal cells $x+[0,1)^4$ by their base, using the output base for a transition. The energy $E_x$ includes
\[
 \frac12 q_p(U^0)^2,\qquad
  \frac{\kappa_j}{B}\big(|M|-\langle U^{j+1}_e,M\rangle\big)
       +\frac1B\log\frac{g(\kappa_j)}{g(\kappa_j |M|)}
 \tag{2}
\]
for all the assigned positive bare squares and transition links, respectively. Here $g(t)=e^t/(2I_1(t)/t)$ with $g(0)=1$. Thus the conditional density of the history up to the prescribed $V$ is proportional to $\exp(-B\sum_x E_x)$. Set $Q_x=\sum_{p\ {\rm based\ at}\ x}q_p(V)^2$ at the terminal level. Use the terminal periodic maximum distance $d$.

**Theorem.** For some constants $c,C>0$ depending only on the endpoints in (1), if each terminal period is at least a sufficiently large constant, then for every $V$ and every set of terminal cells $S$,
\[
   \log\mathbb E\left[\exp\left(cB\sum_{x\in S} E_x\right)
                                           \,\middle|\, V\right]
    \le C m^4 |S|+ C B\sum_{x\in S}\sum_y e^{-c d(x,y)} Q_y .
 \tag{3}
\]
The estimate is conditional on the complete terminal field. It is uniform through arbitrary rough regions elsewhere, with no torus volume factor. In particular at a fixed cell surrounded to radius $R$ by terminal chords at most $\delta$,
\[
   \Pr\{ E_x>C(m^4/B+\delta^2+e^{-cR})+u\mid V\}
                                          \le e^{-c B u}\quad(u\ge0)
 \tag{4}
\]
with adjusted constants. A version given all exterior *history* links beyond $R$ has a larger boundary error $C m^4 e^{-cR}$, as shown below. On a globally small pinning the conditional plaquette estimates of [the connected expansion](localized.md) are much finer at individual small thresholds.

The first term of (3) cannot in general be replaced by $o(m^4)|S|$ at arbitrary strides. The [single-cell pressure and shrinking-window estimate](fibre.md) already rules this out at $V=1$ when (1) holds and $B=o(m)$. Our proof does not give the same constants for a ratio $\kappa_j/B$ tending to zero. The deterministic comparison, its constant independent of depth, and the local conditional estimate play different roles here.

## 2. Deterministic replacement

Write $\mathcal E(A)=\sum_{x\in A} E_x$ and $Q(A)=\sum_{x\in A}Q_x$. Fix an origin and write $A_t=[-t,t)^4$ in terminal units, using integer $t$ and an unwrapped box. We identify unions of terminal cells and their sets of indices. Let $c_1$ be a sufficiently large fixed stencil and backward-cone margin. Vary **all** positive links of levels $j<K$ with at least one endpoint in $A_t$. This includes the incoming exterior links, and no terminal links. All energy terms depending on these variables have bases in $A_{t+c_1}$.

There exist constants $a>c_1$ and $C_1$ independent of $K,B$ such that, for $t\ge 2a$ and sufficient period margin, the minimum over the varying links obeys
\[
      \inf \mathcal E(A_{t+c_1})
         \le C_1\left\{
             \mathcal E(A_{t+a}\setminus A_{t-a})
              + Q(A_{t+a})+m^4 |A_{t+a}|/B
                    \right\}.
 \tag{5}
\]
The right side is evaluated at **any** original history. The trial replacement may use the original history near the boundary. Its role is to bound an infimum for the same exterior.

We first discuss the geometric argument. A cut to identity need not preserve even an exactly flat pure gauge field. Also, for a smooth bounded potential, a jump across a macroscopic surface may cost order $m$ in bare action. We put a mesh of graded resolution inside the boundary, lifting original link data from the scale of each mesh element to a common connection. Coarser links are kept as given until the local mesh can represent them. Two summations are essential. At a mesh interface the regularity is only piecewise smooth, but the number of nearby fine links has a surface bound. And the shells used at different original input scales have bounded overlap **after** the backward enlargement in the pathwise comparison.

### A balanced mesh and its data

Let $s(x)=(t-|x|_\infty)_+$ be the inward depth. Use
\[
       H(x)=\min(1,\max(h_0,s(x)/A))
\]
with a sufficiently large **constant** $A$. All fixed geometric margins below are chosen with $A$ larger than their prescribed multiples. On any neighborhood of radius $C H(x)$ used in a local comparison we may suppose $H$ varies by a factor less than two. Its Lipschitz constant is $1/A$. Work on the full torus starting with terminal cubes, taking $H=h_0$ outside the box.

Subdivide each terminal cube by dyadic halving, accepting the first cubes of side $r\le\inf_{\rm cube} H$. The procedure stops by $r=h_0$. Everywhere in such a leaf,
\[
                          r\le H\le(2+2/A)r .
 \tag{6}
\]
Indeed its double parent failed the test unless $r=1$. Touching leaves differ by at most a factor of two. On a fixed multiple of any leaf the comparable lengths, numbers of neighbors and number of dyadic generations encountered are bounded by absolute constants.

Here are details giving a conforming simplicial mesh including at hanging faces. Process faces in decreasing dimension $d=3,2,1$, starting with the 4-leaves. Subdivide the $d$-facets of the already chosen $(d+1)$-cubes by the maximal dyadic test with $4^{d-4}H$ in place of $H$. A lower-dimensional tile may have side less than $h_0$. This does not introduce a new original lattice. On each processed plane the tiles are exactly the maximal dyadic cubes for that test on the covered facets, duplicates identified. Indeed a parent facet itself is too large to pass the smaller test at any of its points by (6) with the preceding multiplier. All original facet sizes through a point are larger than the new tile sizes there. Dyadic alignment therefore prevents a selected tile from crossing an original facet boundary in its relative interior. Overlapping coplanar facets give the same subdivision where they overlap. Different planes can meet only along boundaries of the new tiles, since their fixed coordinates are multiples of the larger facet sizes. These assertions apply down to the edges. Cone the subdivision of each tile boundary to its center in increasing dimension, including the 4-leaves in the final step. This yields a face-compatible triangulation. After rescaling a 4-leaf to unit side there are only finitely many shapes, with bounded condition numbers, by the dyadic size bounds. The number of pieces per leaf is bounded. This also explains why all subsequent constants in the mesh construction can be chosen before increasing $A$.

Associate to each mesh vertex $v$ a corner $\pi(v)$ of a chosen incident 4-leaf of largest side $r_v$, using $v$ itself if it is a corner of that leaf. Break ties deterministically. At a mesh edge $v,w$ prescribe a quaternion $P_{vw}$ from the frame of $w$ to that of $v$ using the original links along a coordinate path from $\pi(v)$ to $\pi(w)$ on the grid of spacing $\min(r_v,r_w)$. Choose once for an unoriented edge and use its inverse on reversal. These are bounded length paths on original grids. In a region of unit leaves use only terminal links.

On the original grids define
\[
 q_p(U^j),\qquad
 \delta_e^j=|U^{j+1}_e-
                       U^j_{2x,\mu} U^j_{2x+\hat\mu,\mu}|,\qquad
                         e=(x,\mu).
\]
The second quantity uses the straight double. It satisfies
\[
          (\delta_e^j)^2
            \le C\left(D_e^j+\sum_{p\ {\rm nearby}}q_p(U^j)^2\right),
       \qquad D_e^j=|M_e|-\langle U^{j+1}_e,M_e\rangle .
 \tag{7}
\]
When all required faces are sufficiently small, each staple is close to the double by bounded fillings, $|M_e|\ge1/2$, and the squared distance to the normalized mean is $2D_e^j/|M_e|$. Otherwise the local face sum pays a constant. This proves (7) also at zero means.

For each leaf $T$ use a number $b_T$ given by the maximum of the needed $q,\delta$ in a fixed enlargement of radius $C r_T$ and at spacings comparable to $r_T$. Concretely all the bounded paths just used, the local paths for the frame choices below, their straight dyadic refinements to a common grid and fillings there require only bounded multiples of the length and a fixed number of adjacent dyadic levels. Enlarge the constants to include the path and square stencils in the sampling estimates below. In a neighborhood consisting entirely of unit leaves where only terminal old links are needed, take just the terminal $q$ on this enlargement. The multiples and the adjacent-level count here depend only on the dimension, the mesh size ratios and the finite stencil. They do not depend on $K$. Choose $A$ so the specified comparabilities of $H$ hold also after these fixed enlargements.

Each mesh triangle holonomy in this patch has chord at most $C b_T$. Refine all old paths to the smallest of their finitely many comparable original spacings, paying a bounded sum of the $\delta$ by telescoping. The resulting closed path in a bounded grid box has a bounded filling by old squares, giving the assertion. This argument is independent of gauges and also applies to paths with repeated anchors.

### Piecewise smooth interpolation

We record the needed regularity since the mesh changes resolution. Use a quaternionic ambient coordinate for each mesh vertex, with a spare coordinate for each simplex of dimension at least two. Construct a rank-one orthogonal projection on the mesh, using only the coordinates of a simplex and its faces on that simplex. The image line has connection given by projection of the ambient derivative. In the vertex coordinate frames its parallel transports on the mesh edges shall be exactly $P_{vw}$. The projection is continuous and Lipschitz locally after scaling each leaf to unit size. On each simplex use finitely many smooth pieces with bounded derivatives through order three up to their boundaries. The curvature and its first covariant derivative on the interiors of these pieces in the rescaled units are bounded by $C b_T$. All piece counts, boundary sizes and derivative bounds for the projection itself are bounded independently of the old fields.

To construct this, on a simplex with small triangle chords let $\phi_v$ be its barycentric coordinates divided by their Euclidean joint norm. Use the top spectral projection above $1/2$ of
\[
                        (\phi_v\phi_w P_{vw})_{v,w},
                    \qquad P_{vv}=1.
\]
A tree gauge to one simplex vertex makes the entries $P_{vw}=1+O(b_T)$ there, since all pairs are joined. With the smallness cutoff on the triangle chords this gives rank one by a separated spectrum. The comparison to the real projection $\phi\phi^*$ holds in any fixed derivative norm with error bounded by $C$ times the largest triangle chord. The real projection has zero curvature. The formula $P\,dP\wedge dP\,P$ for the curvature of the image connection and differentiation give the desired estimates. Zero barycentric weights give exact agreement on common faces. On an edge, the real interpolation in the frame making its transport 1 is parallel, proving the requirement there.

On a remaining simplex extend from the boundary in order of increasing dimension. Its boundary line admits a continuous unit section because the base dimension is at most three and the unit fiber $S^3$ has vanishing $\pi_0,\pi_1,\pi_2$. For example extend over successive boundary cells in local trivializations. Approximate the section uniformly by a smooth ambient vector function, project and normalize with norm bounded away from zero. This gives a continuous, piecewise smooth unit section with uniform derivative bounds on the pieces. For the uniformity, the boundary projections belong to a precompact family in the uniform norm by the Lipschitz bound and bounded ambient dimension after relabeling. Every member of its closure is a rank-one projection with a section as above. Each fixed smooth approximation works on a uniform neighborhood of the corresponding projection. Take a finite cover, then use the already bounded piecewise derivatives of the actual projections in these formulas. Along rays from the barycenter extend the boundary section, rotating it to the unused simplex coordinate with a smooth radial angle constant near the boundary and near the barycenter. Use the projection onto this line. The radial construction is constant near the center, and piecewise smooth with bounded derivatives on the cones of the boundary pieces. The interfaces are contained in a bounded family of simplex faces and conical subdivisions. On such a remaining simplex its triangle cutoff failed, so $C b_T$ pays the absolute curvature bounds. This proves the asserted interpolation.

A loop of diameter and length $O(h)$ in the patch, $h\le C r_T$, with a polygonal filling of area $O(h^2)$, has holonomy chord at most $C b_T(h/r_T)^2$. For a piecewise flat filling subdivide it along the interpolation pieces, apply the ordinary curvature-area bound in each and telescope the transports along common edges. The bound on a smooth planar piece follows by varying straight paths across triangles and integrating the transported curvature. Tangential derivatives and parallel transport coincide on shared faces. A filling lying on an interface uses the common tangential restriction, or is obtained by a limit. This proof also applies to a loop made of a bounded number of straight segments of lengths $O(r_T)$ with filling in a fixed enlargement. Only a bounded number of mesh elements are involved.

### Frames and the mixed rule

At each lattice site $y$ across all grids choose one frame for the sampled connection. Take an incident simplex containing $y$ and a vertex $v$ of it. From the coordinate frame at $v$ first use the identification of the old site $y$ with $\pi(v)$ by an old coordinate path, then parallel transport to $y$ along the mesh segment. More precisely the unit map from the old coordinate at $y$ into the new fiber is the frame at $v$ composed on the right with the old transport from $y$ to $\pi(v)$, and on the left with the new transport from $v$ to $y$. Use the largest original spacing $\le r_v$ for which $y$ is a node. This choice works also for sites on several grids. Choose consistently once per site, taking the original vertex identification on an original mesh corner with $\pi(v)=y$. Denote the sampled links by $R^j$. Their straight doubles agree exactly with the corresponding $R^{j+1}$.

If an old link of length $h$ lies at $H\asymp h$, then
\[
                             |U^j_e-R^j_e|\le C b_T
 \tag{8}
\]
in its patch. In the frame prescription at its endpoints the required old paths now have comparable spacings, since each endpoint is a node at spacing $h$. Join the two representative mesh vertices by a bounded mesh edge path in the patch. Such a path exists by traversing the simplices met by the link and the two frame segments. A bounded neighborhood contains boundedly many simplices of comparable size. The sampled transport differs from the resulting transport using the mesh edge path by at most $C b_T$, by filling the loop in the new connection. The latter path in the prescribed frames is a product of the original edge data and the two old identifications. Refine the old comparison loop and fill it as in the triangle argument. This proves (8). For a terminal link deep in the unit mesh the representative vertices can be taken to be the terminal endpoints, and only old terminal paths are used.

Now put on each positive edge of base $x$ and length $h=h_j$
\[
        \widetilde U^j_e=
            \begin{cases}
                R^j_e,& h<3H(x)/4,\\
                U^j_e,& h\ge3H(x)/4 .
            \end{cases}
 \tag{9}
\]
Use inverses for negative edges. Outside $A_t$ nothing has changed and the terminal links are untouched. Consider terms of (2) with at least one sampled edge, and assign each term to the leaf at its base, with $h$ the bare spacing or the **input** spacing of a transition. We have $h\le C r_T$. If the term uses any unsampled edge then $h\asymp r_T$, by (9) and the slow variation of $H$. Every such old edge can be compared by (8), including an old output with sampled inputs. In the deep unit mesh the only old edges used in such a term are terminal. By the loop bound, the straight-double identity, the estimates (8) and bounded incidence, the squared chord or $D$ in such a term is at most $C b_T^2$. For the latter use
\[
           |M|-\langle Y,M\rangle
                 =\tfrac12\big(|Y-M|^2-(1-|M|)^2\big).
\]
The same estimate times a fixed constant works for purely sampled terms with $h\asymp r_T$. There are boundedly many terms of these comparable sizes per leaf.

For $h\ll r_T$ all edges are sampled. The bare squared chords are bounded by $C b_T^2 (h/r_T)^4$ and counted at just one level. For the transition costs $D$, the same estimate follows by comparison to the straight double with a filling of each difference loop. On a stencil lying in a single smooth piece it improves to
\[
                            D\le C b_T^2(h/r_T)^6 .
 \tag{10}
\]
For clarity, require the entire small box around the edge to lie in that piece. In a radial frame at its start the connection in rescaled units is $\tfrac12 x^\nu F_{\nu\mu}(0)+O(b_T |x|^2)$ by the curvature and covariant derivative bounds. In the first integrated term the oriented areas of the two connectors have opposite expectations by translation and reversal. The remaining parallelogram area is linear in the shift and has zero mean by the centered weights. Thus the mean differs from the straight double by $O(b_T(h/r_T)^3)$, including the higher ordered products which cost at most $C b_T^2 (h/r_T)^4$. This is exactly the local centered cancellation of the classical upper construction, including independent connectors. It gives (10).

There are at most $C(r_T/h)^4$ stencils in the leaf, of which at most $C(r_T/h)^3$ are within a fixed stencil width of a piece interface. The latter assertion follows by covering the bounded set of rescaled polyhedral interfaces by strips of width $C h/r_T$. The cost summed over all these fine levels is at most
\[
           C b_T^2\sum_{h\le C r_T}^{\rm dyadic}
                                  \big((h/r_T)^2+h/r_T\big)
                                  \le C' b_T^2 .
\]
This use of a surface count allows jumps in the normal derivatives at the mesh boundaries.

For the normalization in (2), $|M|\ge1/2$ costs at most $C/B$ per term by the polar formula. At $|M|<1/2$ among terms using sampled edges one must have $h\ge c r_T$ and $b_T\ge c$, by the preceding bounds on individual transport differences and $b_T\le2$. In that case charge the bounded quantity $C\log(2+B)/B$ to $C b_T^2$. There are only a bounded number per leaf. Summing the $C/B$ costs gives at most $C m^4 |A_{t+a}|/B$. Terms without any sampled edge keep their original full cost. In $A_{t+c_1}$ such terms are confined to a fixed boundary strip, since $h_j\le1/2$ on all inputs and $H=1$ in the deep interior.

### Summing the old data

It remains to estimate $\sum_T b_T^2$ over leaves assigned a term having a sampled edge. Enlarged comparable leaves have bounded overlap. A particular old spacing can contribute only for a bounded number of leaf sizes. Replace the maxima by sums of squared $q,\delta$ and use (7) for every $\delta$. The old $D$ terms so obtained are in a fixed boundary strip and have bounded multiplicity. The terminal squares are paid by $C Q(A_{t+a})$. This uses the restriction to old terminal data in neighborhoods entirely deep in the unit mesh.

We spell out why the sum of the other face costs has no factor $K$. An old nonterminal input spacing $h_j$ used in $b_T$ or (7) is within fixed dyadic factors of $r_T$. Away from the top and bottom fixed numbers of dyadic levels, (6) and the definition of $H$ place the corresponding old faces in
\[
                   c_2 A h_j\le t-|x|_\infty\le C_2 A h_j
 \tag{11}
\]
with fixed positive $c_2,C_2$. Enlargements by $C h_j$ preserve this assertion with adjusted constants by choosing $A$ sufficiently large. For the few bottom levels the inner bound can fail, but the used faces are still within $C A h_0$ of the boundary. For the few top levels all nonterminal data used are in a fixed-width strip, since unit leaves sufficiently far in use only terminal paths. These facts also follow for a leaf touching a transition of two resolutions by the fixed enlargement rule. Take $a$ larger than this entire boundary margin including all required cones.

At any one $j$, the **local** lower estimate for a set of faces from [the classical comparison](classical.md) bounds their squared chord sum by a constant times the original bare and transition costs on their backward cones, of radius $C h_j$ in terminal units. The same assertion at $j=0$ is immediate. By (11) these enlarged strips have bounded total overlap as $j$ varies, since $h_j$ doubles. Include the boundedly many endpoint levels separately. Using (1) and nonnegativity of the normalization costs yields the bound $C\mathcal E(A_{t+a}\setminus A_{t-a})$. This proves (5). A sum of the one-level estimate on the same spatial region at every depth would not give this conclusion.

## 3. Integration with frozen exterior

Fix all links outside the variation of Section 2, including $V$. Write
\[
               W_t=\mathcal E(A_{t+c_1}),\qquad
               w_t=\min W_t,\qquad N_t=m^4 |A_{t+a}|.
\]
The minimum is over the indicated varying links, with this exterior. We prove a uniform bound for the conditional law of density proportional to $e^{-B W_t}$,
\[
    R_t=(W_t-C_3 w_t)_+,\qquad
           \mathbb E\left[e^{B R_t/2}\,\middle|\,{\rm exterior}\right]
                                                       \le e^{C N_t}.
 \tag{12}
\]
This uses the normalization costs already included in $W_t$. The proof keeps the same number of free Haar factors in the two integral bounds. An independent small ball on every link without matching the gauge volume would introduce an extraneous logarithm in the estimate.

### Gauge fixing

In each grid of spacing $h_j$ take the positive links incident to its vertices in $A_t$. These vertices are a union of complete $2^4$ blocks anchored at even sites, since $t$ is an integer. Put the internal tree (15 links per block) at identity in each block inside $A_t$. Start at $j=K-1$ and descend. Gauge changes are identity at the block roots and outside, and are applied also at all retained sites on finer grids. No frozen link changes, because every edge incident to a varied site is in the integration. The tree Haar factors integrate to one. Conditional on them, the remaining reference variables have product Haar by invariance under left and right multiplications. This is a change in the reference measure, and every term in (2) is invariant under the joint changes. The minimum can be represented in this gauge as well. Denote the remaining link counts by $d_j$ and $d=\sum_{j<K}d_j$, with
\[
                  d_j\le C N_t16^{-j},\qquad
                  \sum_{j<K}(1+j)d_j\le C N_t .
 \tag{13}
\]

### Upper integral

For each free link $e$ of level $j$ there is a target $T_e$ depending only on coarser and frozen data, with
\[
                       \sum_{e\ {\rm free\ at}\ j}|U^j_e-T_e|^2
                                                     \le C W_t .
 \tag{14}
\]
For a link within a block use the path along its tree. For a crossing compare the path dressed with trees from the two block roots with the straight double between the roots, then with the coarser link. Tree paths in an exterior block are frozen, since that block lies entirely outside $A_t$. The targets are thus fixed during the integral at this level. Each difference is controlled by bounded fillings on the fine grid and (7). The required squares and transition errors have bounded overlap at this level. The local classical lower bound on the union of the squares charges their backward cones to $W_t$ by the original choice of $c_1$. This proves (14).

Weight these one-level bounds by $2^{-j-1}$ and sum. Integrate the resulting upper majorant for $e^{-B W_t/2}$ first in the finest variables and then toward the coarser ones. The Haar integral of a squared chord exponential with coefficient $b$ is bounded by $C(1+b)^{-3/2}$, independently of target. Thus
\[
                  \int e^{-B W_t/2}\le
                         B^{-3d/2}e^{C N_t}
 \tag{15}
\]
by (13). The factor $2^{3j/2}$ per link is summable in the logarithm after the grid counts. This step needs no uniform lower bound on every individual mean.

### Lower integral

Around a gauge-fixed minimizer take independent balls on the free links with radii $\epsilon\,2^{-j}/\sqrt B$ on level $j$, for a small fixed $\epsilon$. They have total Haar volume at least $B^{-3d/2}e^{-C N_t}$ by (13). On this product we have
\[
                             W_t\le C w_t+C N_t/B .
 \tag{16}
\]
Bare chords change by at most $C/\sqrt B$. At an affected transition from level $j$ with $|M|\ge1/2$ at the minimizer, the variation of the normalized mean is at most $C 2^{-j}/\sqrt B$ by finite path lengths. The new $D$ is bounded by $C D_{\min}+C 4^{-j}/B$. The normalization loss divided by $B$ is at most $C/B$ there. At the remaining affected transitions use the global Lipschitz bounds on $D$ and on $B^{-1}\log(g(\kappa_j)/g(\kappa_j |M|))$ in the link variables. The latter follows from $(\log g)'(t)\le C$ and (1), and holds even at a vanishing mean. At each $j$ there are at most $C w_t$ of these transitions by the fixed face witnesses for $|M|<1/2$ and the pathwise local comparison in the enlarged box, evaluated at the minimizer. The total added cost on them is at most $C w_t\sum_j 2^{-j}/\sqrt B$. This proves (16). Decreasing the radii at coarser levels is useful because the same old defect might witness bad means repeatedly.

Dividing (15) by the lower integral from (16) gives the conditional moment of $e^{B W_t/2}$ bounded by $e^{C B w_t+C N_t}$. Taking $C_3$ sufficiently large and using $e^{z_+}\le1+e^z$ proves (12). The variable $R_t$ is a function just of the history and terminal field in a fixed enlargement of $A_{t+c_1}$, since the definition of $w_t$ uses only the terms in $W_t$. It is measurable by compact minimization.

## 4. From boundary comparison to a joint exponential estimate

Combine (5) with $W_t\le C_3 w_t+R_t$. Since $\mathcal E(A_{t-a})\le W_t$, moving the inner energy from the annulus term to the left gives fixed $0<\rho<1$, $C<\infty$ with
\[
 \mathcal E(A_{t-a})\le \rho\,\mathcal E(A_{t+a})
         +C\left(Q(A_{t+a})+m^4 |A_{t+a}|/B+R_t\right).
 \tag{17}
\]
The same holds centered at any terminal site. Iterate $J$ times with radii increasing by $2a$, starting with inner radius $a$. Choose $J$ a sufficiently large **fixed** integer that, for $b=a+2aJ$, $\rho^J |A_b|<1/4$. This is possible by the fourth-power volume bound. All boxes of this fixed size fit with margins by the period assumption. Each cell at the origin is included in the inner box. In vector form this yields the pathwise inequality
\[
                 E\le T E+ C\,\mathcal B Q+C m^4/B+Y ,
       \quad
       T_{xy}=\rho^J\mathbf1_{\{y\in x+A_b\}},
       \qquad \mathcal B_{xy}=\mathbf1_{\{y\in x+A_b\}} .
 \tag{18}
\]
Here $Y_x$ is a nonnegative fixed linear combination of the $J$ variables $R_t$ at origin $x$. The sum of its coefficients is bounded independently of $K$. The inverse $G=(1-T)^{-1}$ is a positive series with uniformly bounded row and column sums, even after weighting entries by $e^{c d(x,y)}$ for some small $c>0$. For the weighted statement choose $c$ with $e^{c b}\rho^J |A_b|<1/2$ and use the triangle inequality. In particular $G\mathcal B$ has exponentially bounded entries. Multiplying (18) by $G$ bounds the deterministic terms as in (3), leaving $G Y$.

For $0\le v_x\le C_4$ and sufficiently small $\xi>0$,
\[
     \log\mathbb E\left[\exp\left(\xi B\sum_x v_x Y_x\right)
                                                      \,\middle|\,V\right]
                                      \le C m^4\sum_x v_x .
 \tag{19}
\]
To see this, color the terminal sites by a fixed finite number of colors so that all the required enlarged boxes for a single color are mutually disjoint, with a margin for their edges. A bounded-degree greedy coloring works on rectangular tori. For one radius and color, iteratively condition on the exterior in (12). Every other variable in this class is measurable there. For fractional coefficients use $\mathbb E Z^\lambda\le(\mathbb E Z)^\lambda$ for $0\le\lambda\le1$ on each conditional integral. This gives the desired bound in that class with coefficient-dependent exponent. Combine the fixed classes and radii by Hölder, reducing $\xi$ by a fixed factor. This proves (19), including the linear dependence on $\sum v_x$. Just the one-site unconditional moment would not imply this joint statement.

Use $v_y=\sum_{x\in S} G_{xy}$, bounded by a fixed constant and with sum at most $C|S|$. Equations (18)–(19) give (3). For (4) use the summable exponential kernel, $Q_y\le24$, and Markov. If in addition the earlier links exterior to an $R$-neighborhood are frozen, perform (18) only where the entire enlarged boxes are inside that neighborhood. Stop the positive series upon exiting those sites. The deterministic values on the exit sites are at most $C m^4$ per cell by (1)–(2) and the count of links. The total weight reaching them is $O(e^{-cR})$ by the weighted row bound. For the remaining variables (12) and the coloring argument still apply by conditional integration. This proves the stated exterior version, also for small $R$ after a constant adjustment. The same estimates hold for any prescribed finite interior set with that distance margin.

## 5. Checks and scope

`collar_checks.py` tests the following mechanisms.

* In a random flat pure gauge history an abrupt assignment of identity links on one side of a cut changes the action plus eight times the transition cost from less than $10^{-23}$ to more than $6{,}000$. Restoring the vertex identifications costs zero to numerical precision.
* Random graded boxes in four dimensions check (6) and the scale ratios. A simplex spectral calculation in a complex subgroup checks exact edge transports, gauge covariance and curvature. Three vertices with all three pair transports $-1$ and equal weights give two eigenvalues above $1/2$, demonstrating the need for a rough interpolation rule.
* A one-coordinate slab of $y$-link phases $a(x)$ has actual mean along $y$ equal to
\[
   \tfrac12 e^{2 i a(x)}
     +\tfrac14\sum_{d=\pm1}
         e^{2 i a(x+d)}
        \big[\tfrac12+\tfrac12\cos^2((a(x+d)-a(x))/2)\big]
\]
at the retained base $x$. The bracket comes from the two orders of the $x,y$ steps and the two independent connector choices. Omitting it fails against direct evaluation of all 81 shifts. For the small phases tested in the program the other means are nonnegative reals and have zero discrepancy. On a linearly tapered slab with a flat interior the graded sampling of the linearly interpolated potential has ratio one to the original cost. An abrupt cut has ratio about $12{,}792$ at depth 12. This slab is a simplified interpolation test. The two dyadic decay exponents measured for transition cost per unit volume are 2 in a smooth example and 1 with a kink.
* The checks also cover the bounded overlap of enlarged strips, the gauge counts including incoming edges, the geometric sum of the rank costs, a positive resolvent with column bounds, and a shared-event counterexample to multiplying one-site moments.

The proof of (3) uses the four-dimensional scaling, centered cancellation, the **local** comparison for sets of faces, and the product Haar rule at a frozen boundary. It permits arbitrary $K$ at comparable precisions. It leaves the extensive term $m^4$ and does not compare terminal marginal actions at neighboring scales. It is useful for excluding a rough exterior as an obstruction to the local variance argument in a shorter window.
