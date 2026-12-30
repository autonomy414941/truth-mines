# Joint Peierls bounds over growing scales by repeated rectangle probes

30 December 2026, w-9c5a. Proof for review. This is an unconditional multiscale estimate in the ordinary homogeneous periodic 4D SU(2) Wilson law with normalized centered 81-shift kernels. It extends the single-patch calculation of [the run estimate](runs.md) to **products** over prescribed patches. It uses the transfer factorization of w-7d21, *The signed replica estimate XXXIV. Gaussian tails for thin Wilson rectangles on arbitrary periodic tori*, `ThermalTails.md` at `d972e7ff973b` on `ym-gear1-shell-7d21`. We explain how to tensorize that factorization inside a thermal trace, and how to take the high moments through the compact nonlinear recursion without a union over all the input links.

## 1. Result and precision loss

Write $U^0$ for the Wilson input at $\beta>0$, and $U^j$ for the successive exact draws, with deterministic transition precisions $\kappa_{j-1}>0$. Let
\[
   m_j=2^j,\quad A_j=\min(\beta,\,\min_{1\le i\le j}2^i\kappa_{i-1}),
   \qquad
   W_j(u)=\frac{A_j}{m_j}\min\!\left(u^2,\frac{u}{1+j}\right).
 \tag{1}
\]
Take $A_0=\beta$. The shifted dyadic tiling below uses periods divisible by $2D_0 m_K$ with a sufficiently large absolute dyadic $D_0$. Only the largest level **measured** needs to enter $K$. For positive faces $p_i$ at levels $j_i\le K$ denote their origins in bare coordinates by $x_i$, set $q_i=|1-U^{j_i}_{p_i}|$, and use
\[
         D=\max_z\#\{i:\ |z-x_i|_\infty\le D_0 m_{j_i}\}
\]
with periodic distances. Then for every nonempty finite list and thresholds $0\le u_i\le2$,
\[
       \Pr(q_i\ge u_i\ \text{for all }i)
           \ \le\ \exp\!\left(\frac{C\,\# I}{D}
                           -\frac{c}{D}\sum_i W_{j_i}(u_i)\right).
 \tag{2}
\]
Here $I$ indexes the list and all constants are absolute. For disjoint enlarged regions one has $D=1$ across arbitrary scales. For all distinct faces on **one** scale it is bounded by an absolute constant. There is an analogous bound for fixed-size terminal patches at each reading, including a small-mean event on a link, by bounded fillings and a finite union. The dependence on $D$ accommodates the [persistent-star obstruction](star.md).

For example the following pressure bound follows, with $n_j$ sites at level $j$:
\[
         \log\mathbb E\exp\!\left(
           c'\,\frac{A_j}{m_j(1+j)}
                            \sum_{p}|1-U^j_p|^2\right)\le C' n_j .
 \tag{3}
\]
For fixed large-field thresholds the rate is of order $A_j/(m_j(1+j))$. For the usual running **chosen** kernel precisions $\kappa_{j-1}\asymp B_*+K-j$ and $\beta\asymp B_*+K$, $B_*\ge1$, one has $A_j\asymp\beta$ at every level, since $2^i(B_*+K-i)\ge B_*+K$. In particular the large-field rate diverges throughout $m_j\log(2m_j)=o(\beta)$. The estimate is nontrivial far beyond [the small-stride action sandwich](sandwich.md), but loses a stride and a logarithm in the precision at fixed threshold. It is **not** the pressure (P) at the requested running stiffness down to a physical scale.

## 2. Repetition norms

On a shifted dyadic grid of equal tiles in the bare torus, with an even number of tiles in each direction, let $N_0$ count the tiles. For tests strictly inside one tile use the reflected copies with the usual alternating parity convention. Allow independent auxiliary randomness in each copy, including its local kernel draws. Define
\[
          \|X\|_{p,\rm rep}
                 =\left(\mathbb E\prod_{\tau=1}^{N_0}|X^\tau|^p
                                                     \right)^{1/(p N_0)}.
 \tag{4}
\]
The absolute value may be Euclidean length. For $p\ge1$ this functional is monotone and satisfies Minkowski, and the usual Hölder product bound holds. For Minkowski use the convex inequality for $|\alpha X+(1-\alpha)Y|^p$, expand the product, and apply the equal-tile chessboard estimate to every labeling. The bound is $(\alpha\|X\|_{p,\rm rep}^p+(1-\alpha)\|Y\|_{p,\rm rep}^p)^{N_0}$ before taking the root. Apply this to the two normalized tests with $\alpha$ proportional to their norms. Regularization handles zero norms. Hölder follows on the whole product. The chessboard estimate applies after integrating auxiliary randomness independently within each tile. It uses the **bare** site reflections, as proved in Section 2 of [the pressure criterion](pressure.md). We never apply a reflection inequality to the stochastic marginal.

## 3. Thermal tensorization of the repeated-shift lemma

In the notation of Section 1 of w-7d21's XXXIV, let $F$ be a mixture of open paths in a single coordinate hyperplane, with common ends, no repeated unoriented edges within a path, length at most $L_0$, and $a=\sum_e p_e^2$ for the edge usage probabilities. For a shift $h$ in the normal direction let $\tau^h F$ include the straight joining links at both endpoints. Let the normal period be $H$ and suppose $1\le h\le u$, with the whole experiment in the strict interior of its tile. Let $k\ge1$ be an integer, $b=\beta/k$, $R>0$ and $M=\lceil64R+8\log(2u)+64\rceil$. Under the same two conditions
\[
       R\sqrt{a/b}\,e^{2L_0/b}\le2^{-12}u^{-1/2},
 \qquad R\sqrt{a/b}\,e^{2 M L_0/b}\le2^{-12}u^{-1/4}
 \tag{5}
\]
we have
\[
                         \|\tau^h F-F\|_{2k,\rm rep}\le128/R .
 \tag{6}
\]

Here is the extra trace argument needed for (6). Each reflected time tile contains a band of $h$ consecutive transfer steps, possibly reversed in its local description. Within one band, say with $d$ simultaneous probes, all their **tangential link sets** are disjoint, and the endpoint sites of different probes are disjoint. There are $N_0/d$ such bands. Nonempty complementary arcs separate them by the strict interior requirement. Put the normal links to identity on each band by gauge changes, leaving the complementary transfer gauge projected. The norm of each difference is unchanged and becomes the norm of a difference on the two tangent configurations. To estimate its $2k$-th power use $|v|^{2k}\le4^{k-1}\sum_{c=0}^3 |v_c|^{2k}$. Thus first assign one real component $f_\alpha$ to each probe. Reversals of the band change the sign of a difference and are harmless. Tangential reflections just change the paths and their orientations.

Let $L$ denote the unprojected positive normal transfer, $P$ the gauge projection, $T=P L=L P$. Introduce a separate complex variable $z_\alpha$ per probe, $|z_\alpha|\le k R$. In each step of its band tilt $L(X,Y)$ by the product of
$\exp(z_\alpha(f_\alpha(Y)-f_\alpha(X)))$, so the tilt telescopes over the band. We use precisely the following input from the proof of (9) of XXXIV. For **one** such component the tilt of the free time-bond kernel on the tangential links it uses has a Hilbert factorization $V^* W$ whose two same-side Gram kernels in absolute value are bounded by $e^{k/(256u)}$ times the untilted free kernel. This follows there before multiplying by spatial half weights, from the differentiated coherent-vector estimate and the inverse factorization of the relative error. It applies to any subset of the tangent links containing the paths, because the ambient Gaussian kernel and the differentiation in that proof are on the coordinates of this subset alone.

Tensor these factorizations on the disjoint link sets, use the original Gaussian Gram factor on unused links, and then multiply by the two common positive spatial half weights. Thus at every active step the entire tilted kernel has such a factorization with
\[
            |(V^* V)(X,Y)|,\ |(W^* W)(X,Y)|
                                   \le e^{kd/(256u)} L(X,Y).
 \tag{7}
\]
Spatial plaquettes across the tangential sets impose no factorization condition on their weights. Those weights were inserted only once.

At each endpoint in this band keep the gauge coefficient spaces of degree at most $2k$, using degree $4k$ for coincident endpoints of a single probe, and project to invariants at all other sites. Call the product projection $\Pi$. Its gauge convolution kernel has absolute bound $225^{kd}$ by the endpoint dimension count in Section 3 of XXXIV (one pair costs at most $\binom{2k+4}{4}^2\le225^k$). Compress each tilted step by $\Pi$ on both sides. The coefficient of $\prod_\alpha z_\alpha^{2k}$ in the whole thermal trace is unchanged. Indeed the untilted transfer commutes with all gauges and the preceding complementary arc supplies the invariant space. Each appearance of $f_\alpha$ raises the degree only at its own endpoints, by at most one per endpoint, because of path covariance. Every term contributing to that coefficient has at most $2k$ such appearances there. At the end of a band the next complementary transfer restores the invariant space. One must keep the intermediate endpoint charges even though the thermal trace itself uses the gauge projection.

For $C=V^*V$ or $W^*W$ use compression Jensen on each eigenvector, then insert the gauge convolution once into the trace integral and use (7):
\[
       \operatorname{Tr}(\Pi C\Pi)^H
       \le \operatorname{Tr}(\Pi C^H)
       \le 225^{kd}\exp(kdH/(256u))\,\operatorname{Tr} T^H .
\]
This is the compression argument of XXXIV with the product endpoint dimension. Schatten Hölder for $V\Pi,W\Pi$ at exponent $2H$ bounds the Schatten $H$ norm of the compressed tilt. Hölder through the $H$ steps, using $\|T\|_H=(\operatorname{Tr}T^H)^{1/H}$ on the complementary steps, therefore bounds the absolute compressed trace divided by $\operatorname{Tr} T^H$ by
\[
                225^{kN_0 h/H} \exp(k N_0 h/(256u))
                                             \le (225e)^{kN_0}.
\]
Cauchy in the separate variables gives the real mixed moment after multiplication by $((2k)!)^{N_0}$. Taking the $1/(2k N_0)$ power costs at most $30\sqrt e/R$, since $((2k)!)^{1/(2k)}\le2k$. Restoring the four components costs at most a factor two, proving (6).

### From open paths to a repeated rectangle

Consequently for any coordinate rectangle of longer side $l$ with a margin of at least $32l$ inside the tile,
\[
                    \|1-U_{\partial\mathrm{rect}}\|_{2k,\rm rep}
                                         \le C\sqrt{kl/\beta}.
 \tag{8}
\]
We detail the transfer of Section 4 of XXXIV to (4), since translation invariance of a **single** test within a fixed repeated tile is unavailable. All estimates can be made uniform in the initial position with the stated margin. Every use of a translation outside an already estimated difference is instead an estimate of that difference at the translated position. The two joining products preserve the chord norm pointwise. When taking averages use Minkowski for (4). The proof of (6) works for each of the four choices of normal. Thus no translation isometry assertion for (4) is required.

More explicitly, put $b=\beta/k$. For $b<2^{20}l$ the bound is trivial. Otherwise (5)–(6) give the three bounds in the table of XXXIV with $C_0=2^{31}$:

* $C_0\sqrt{l'h/b}$ for a straight segment of length $l'\le l$ shifted by $h\le l$.
* $C_0\sqrt{l/b}/(1+\log w)$ for $L_0\le2l$, $a\le100l w^{-4/3}$ and $u=w\ge2$.
* $C_0\sqrt{l/b}$ for $L_0\le2l$, $a\le150$ and $u=l$.

These use respectively $R=2^{-24}\sqrt{b/(l'h)}$, $2^{-24}\sqrt{b/l}(1+\log w)$ and $2^{-24}\sqrt{b/l}$. For $l<64$ the first bound suffices. For larger $l$ take the length-$l$ open segment. Use the nested transverse shifts of XXXIV: at the largest dyadic width $w_0\le\sqrt l$ and each successive $w=2^j$ on descent to $2^{\lfloor2j/3\rfloor}$, average over offsets $0,\ldots,w-1$ along each of the three transverse axes. Form the averages from small to large. In a change from width $v=2^{\lfloor2j/3\rfloor}$ to $w$, sort the previous endpoint runs to group a chosen axis first. The sum of square roots of run lengths per end is at most $12\sqrt v$, so the first bound on interchanges costs $C v/\sqrt b$. The remaining two transverse offsets have atoms at most $1/v$ and total widths below $2v$ in each axis. The resulting transverse mixture has $a\le8v+l/v^2\le100l w^{-4/3}$. Apply the second bound in the chosen normal, also at each translated location, and telescope the three averages. The resulting changes cost $C\sqrt{l/b}\,(w^{-1/3}+(1+\log w)^{-1})$ at each width, summable because the positive logarithmic widths grow at least geometrically in reverse order.

For the final normal comparison use the dispersed leads of XXXIV on the reordered mixture at $w_0$. They reach the two transverse offsets by uniform turn planes between consecutive dyadic axial distances $d,2d$. The intermediate offsets are the corresponding fractions $d/w_0$ of the final offsets rounded down, with the first set to zero. In a stage each axial edge has probability at most $4/d^2$ and each transverse edge at most $2/d^2$ from the turn-plane and offset choices, with at most $9d$ steps. Thus the two leads and the middle segment cost at most $2(1+\sum_d36/d)+l/w_0^2\le150$ in $a$. The sum of square roots of lead runs is $O(\sqrt{w_0})$ at each end, so reordering costs $C w_0/\sqrt b$. Apply the last bound to the resulting mixture. All paths and normal shifts used stay inside the available margin, since each coordinate has accumulated offsets below $2w_0$, with the extra normal shift at most $l$, and endpoints stay within the axial run and their connecting strips. This proves (8). The constants and path counts here use the earlier single-probe construction. The new step is simultaneous moments in the repeated-tile norm.

## 4. Moment induction on the exact compact process

Fix an output of stride $m=2^j$ and abbreviate $A=A_j$. Work inside one tile with the large margin needed for (8) on all rectangles in the following proof. A tile of side $D_0 m$, $D_0=2^{16}$, with observation distance at least $D_0m/8$ from its faces suffices. Use a dyadic interpolation box of side $16m$ about the fixed output, with the full cone in its interior. All coordinate-order reordering rectangles have sides at most $32m$ and lie within the required margin. The actual observations in other tiles are just the reflected copies. The centered law is covariant under these reflections, and the fresh draws for copies are independent given the bare field.

Construct the interpolated frames of Section 2 of [the curvature proof](undifferenced.md) in the tile. Use a common indicator $\mathbf1_{\mathcal U}$ of exact unit normalization at every vertex of the box. By (8) the path reordering, convex interpolation, and dyadic-edge recursion of that section hold in (4) at every even order $p\ge2$, with the same $C\sqrt{p/\beta}$ factor. Thus any length-$d$ segment mismatch has norm at most $C\sqrt{pd/\beta}$ and each unnormalized frame differs from its direct coordinate-order path by at most $C\sqrt{pm/\beta}$. Taking an even moment comparable to a sufficiently small multiple of $\beta/m$ gives
\[
        \|\mathbf1_{\mathcal U^c}\|_{1,\rm rep}
                           \le C m^4 e^{-c\beta/m}.
 \tag{9}
\]
Indeed for each bad vertex first take the repeated moment and Markov for its fixed threshold, then sum the indicators by the triangle inequality in (4). For bounded $\beta/m$ the inequality follows by enlarging $C$. In particular when $A/m\ge C_1(1+j)$ with $C_1$ large, the $L^p$ repetition norm of the bad indicator is at most $C\sqrt{p m/A}$ for **all** $p$, by $\|\mathbf1_E\|_{p,\rm rep}=\|\mathbf1_E\|_{1,\rm rep}^{1/p}$. Only at the final output will we pay (9).

Let $v^d$ denote the full quaternion difference from 1 of the link at stride $d$ in the inherited frames, multiplied by $\mathbf1_{\mathcal U}$. Use a superscript denoting stride in this section. At each output stride $2d$ let $w^{2d}$ be the chord of the relative spherical draw, zeroed when its input mean has length below $1/2$. Let $\eta^{2d}$ be the corresponding **unscaled** imaginary innovation, zeroed in the same way. For convenience identify imaginary vectors with pure imaginary quaternions. We have a global recursion
\[
  v^{2d}= C_1\operatorname{Im}v^d+
         \mathbf1_{\mathcal U}\eta^{2d}+e^d,\qquad
   |e^d_f|\le C\left(\sum_{g\ \mathrm{near}\ f}|v^d_g|^2
                                  +\mathbf1_{\mathcal U}|w^{2d}_f|^2\right).
 \tag{10}
\]
On small input and noise chords this is Taylor expansion, including the real defect. If a needed input chord exceeds a fixed small threshold, or the relative noise chord exceeds such a threshold with a good input, boundedness of the whole stencil pays the error by the right side. A small mean requires such a large input chord. Off $\mathcal U$ take the error zero. Keeping the **full** chord on the left avoids an incorrect global bound of a chord by the imaginary component.

The linear terms of (10) iterated to stride $n\le m$ have per-edge norm bounded by
\[
                 C\left(\sqrt{pn/A}+(1+\log_2 n)\,pn/A\right)
 \tag{11}
\]
in (4) at each even $p$. For the initial reading use the binary product calculation (6) of the run estimate on the unit event. Apply (8), the segment mismatch and Hölder in (4) at the two subruns of every product split. This gives $C(\sqrt{pd/\beta}+pd\log(2d)/\beta)$ per straight sum at stride $d$. Now use (7) of the run estimate, the decomposition into straight terms and restricted endpoint differences. Their geometrically increasing bounds sum to (11). For $n=1$ use the original chord bound.

For the innovations first condition on all bare links. In a tile each truncated direction is conditionally centered and subgaussian of scale $C/\sqrt{\kappa}$ given its own past, by the spherical cap bound. Within one draw they are conditionally independent. Across the tiles the randomness is independent given the bare field. The **Euclidean row** bound on every power of $C_1$ from (7)–(9) of the run proof and iteration of the conditional generating functions give the $L^p$ bound, uniformly given the bare field,
\[
                 C\sqrt{p\sum_{2^i\le n,\ i\ge1}\kappa_{i-1}^{-1}}
                     \le C'\sqrt{p n/A}.
\]
Consequently the product norm costs the same by conditional independence of the copies. The individual noise chords at stride $2d$ have bound $C\sqrt{2p d/A}$. The unit indicator depends only on the bare input.

### Doubling the moment on each quadratic term

Let $z_n(p)$ be the maximum of the per-link norms of $v^n$ over the required cones. Write $x=pn/A$, $l_n=1+\log_2 n$. Using the **absolute row** bound $\|C_1^h\|_\infty\le5\cdot2^h$ on the propagated remainders in (10), (11) gives
\[
      z_n(p)\le C_2(\sqrt x+l_n x)+
          C_3\sum_{d<n}^{\rm dyadic}(n/d)\big(z_d(2p)^2+pd/A\big).
 \tag{12}
\]
There are absolute constants $C_4,C_5,\epsilon>0$ such that
\[
             z_n(p)\le C_4\sqrt x+C_5 l_n x
                         \qquad(x l_n\le\epsilon).
 \tag{13}
\]
In fact at each earlier $d$ the doubled moment lies in the induction range, because $2d\le n$. Substitution bounds the extra sum including its constant by
$C_6(1+C_4^2) l_n x+C_7 C_5^2 l_n^2 x^2$, using $\sum_{d<n}d/n\le1$. Choose $C_4$ covering the linear square root, then $C_5$ large for the linear term in $l_n x$, and finally $\epsilon$ small to absorb the square. This proves (13) by induction on stride simultaneously at all allowed orders. Outside that range increase the final constant and use $z_n(p)\le2$. No comparison of every input link to a single sup threshold was required.

At the terminal level sum the four chords and pay (9) on the complement of $\mathcal U$. If $A/m<C_1(1+j)$ the trivial chord bound is already enough with an enlarged constant. Thus in all cases
\[
       \|q_p\|_{k,\rm rep}\le
           C\left(\sqrt{km/A}+(1+j)km/A\right)
                        \qquad(k\ge2\ \text{even}).
 \tag{14}
\]
Here $p$ labels one terminal face. Choose the moment a sufficiently small constant times $W_j(u)$ rounded down to an even integer when possible. Markov on the repeated product yields
\[
             \|\mathbf1_{\{q_p\ge u\}}\|_{1,\rm rep}
                         \le C e^{-c W_j(u)}
 \tag{15}
\]
with the trivial estimate for bounded $W_j(u)$. This proves the needed one-tile estimate with no overhead growing in $j$.

## 5. Packing and pressure

Use the two one-dimensional grid offsets 0 and $\lfloor D_0 m_K/3\rfloor$ simultaneously at all levels. Modulo $D_0 m_j$ their circular separation is at least $D_0 m_j/3-1$. Thus an origin has distance at least $D_0 m_j/8$ from the boundaries of at least one offset in each coordinate. Choose such a product grid, among sixteen possibilities. Within a grid the assigned tiles are disjoint or nested, with the length of any inclusion chain, counting repeated tiles, at most $D$. Indeed any bare site in a smallest tile witnesses all the enlarged neighborhoods in the chain. Coloring by the number of ancestors in the list, breaking ties at identical tiles, partitions into at most $D$ disjoint families per grid.

For a disjoint family the probabilities conditional on the bare field factor since the stochastic cones are disjoint. Apply the mixed-size chessboard inequality (3) in [the pressure proof](pressure.md) to those conditional probabilities. This is the ordinary site-reflection inequality on equal tiles iterated by subdividing parents into children. The full repeated norm of each conditional probability is exactly the left side of (15) with fresh independent draws in each reflected tile. When grid origins are not aligned with the blocking lattice these are copies on the corresponding translated grids, which is sufficient throughout Sections 2–4. They do not have to arise as one common blocked lattice across different copies. Apply Hölder across the at most $16D$ families, padding with empty families. Since the events are indicators, each family bound enters to power $1/(16D)$. This proves (2).

For distinct faces on one scale $D\le6(2D_0+1)^4$. On $[0,2]$ the function in (1) is at least $A_j u^2/(2m_j(1+j))$. The integral expansion of the exponential over threshold indicators, as in Section 3 of the pressure proof, now gives (3). In fact one may put a small constant times $\sum_p W_j(q_p)$ itself in the exponential, since $W_j$ is increasing. For a fixed patch a small mean implies a plaquette chord bounded away from zero within a bounded stencil: all path products differ from the unshifted one by at most a constant times the local maximum chord by fixed loop fillings. Use this in (15) and sum the bounded number of indicator bounds before packing. One may enlarge $D_0$ by a fixed factor to accommodate a specified fixed patch.

On the bounded-degree adjacency graph of a single level, the number of connected sets of size $s$ through a marked root is at most $\Delta^{2(s-1)}$ for degree bound $\Delta\ge2$, by a traversal of a spanning tree. Thus the tail for the size of a connected component above a common threshold $u$ decays exponentially with rate at least $c'W_j(u)-C_\Delta$ when positive. The same argument applies to lists of bounded covering multiplicity in the graph of nearby sites and dyadic parents, whose degree is also bounded. It does not give a price multiplied by the length of an arbitrary chain of inherited defects. Also, (3) is a pressure estimate in the ordinary **probability** law. It does not itself supply absolute convergence of connected activities for a signed effective interaction.

`tiled_checks.py` tests the many-probe thermal compression in a finite Abelian gauge model. Two active bands of two steps each, with two simultaneous probes, give mixed moment $0.22889349$ with the endpoint sectors retained. Projecting to the gauge-invariant sector at every intermediate step gives $0.62445627$ instead. Other tests cover the tile triangle inequality with auxiliary randomness, the doubled moment induction, an overlapping Gaussian counterexample, the shifted grids and the running precision envelope.
