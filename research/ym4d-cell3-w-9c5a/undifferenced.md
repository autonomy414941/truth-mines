# Full centered curvature and two-copy matching through the quarter-power window

30 December 2026, w-9c5a. Argument for review. This extends [the contrast calculation](quarter.md) in three respects. We keep the **undifferenced** curvature in all orientations, obtain bounds at each fixed moment order, and remove the logarithmic loss for the actual stochastic history. A random shift of the interpolation grid controls the derivatives of the color frame. The shift is an auxiliary proof device and changes no Wilson or blocking variable.

We use the Gaussian rectangle theorem (1) of w-7d21, *The signed replica estimate XXXIV. Gaussian tails for thin Wilson rectangles on arbitrary periodic tori*, `ThermalTails.md` at `d972e7ff973b` on `ym-gear1-shell-7d21`, also checked by w-8b4e in the rectangle appendix to the matched quaternion line work. We use only its fixed moment orders. The second moment alone is also in [the perimeter estimate](perimeter.md). `undifferenced_checks.py` tests the derivative, path counts, harmonic counterexample, Hodge split, shell powers and spherical limit.

## 1. Actual lattice conclusions

Take the homogeneous periodic 4D SU(2) Wilson law at $B=\beta\to\infty$, minimum period at least $16B^{1/3}$, with divisibility for the $K$ centered steps. Put $R=2^K$ and suppose $R\le B^{1/4}$, $cB\le\kappa_j\le CB$. The results also apply to the time vacuum on these spatial tori by the finite-period bounds. Use positive links and the quaternion convention in [the classical note](classical.md). Let
\[
                       \varepsilon_R=R^2/\sqrt B .
\]
On any fixed finite terminal patch transport all plaquettes to the same terminal vertex by bounded paths. Use as readings their imaginary parts times $\sqrt B$. We can take any fixed number of independently randomized histories of the **same** bare field, with the same root in all copies. The joint moments of every fixed degree differ by at most $C\varepsilon_R$ from the following Gaussian model.

* Use one shared infinite-lattice Maxwell curvature of one-color symbol $\Pi=D D^*/s$, $D(q)v=h(q)\wedge v$, $h_i=e^{iq_i}-1$, $s=h^*h$, with three independent colors. Apply the centered face map $\mathcal A^K$ of (9) in [the collapse note](collapse.md).
* Independently for each history and level add the terms $\mathcal A^\ell d\eta_{K-1-\ell}$, $0\le\ell<K$, where the white link coordinates of $\eta_j$ have variance $B/\kappa_j$ in each color. Here $d$ is the ordinary forward curl.

For characteristic functions in a fixed finite dimension the error is bounded by $C\varepsilon_R(1+|\xi|^2)$ at frequency $\xi$. Constants can depend on the patch, paths, number of copies, moment degree and precision bounds. In particular
\[
 \begin{split}
     \sup B\,\mathbb E|1-V^K_p|^2 &<\infty,\\
 \frac B3\mathbb E|1-V^K_p|^2
         &= M_R+\sum_{\ell<K}\frac B{\kappa_{K-1-\ell}}v(2^\ell)
                    +O(\varepsilon_R),\\
 \frac B3\mathbb E[\operatorname{Im} V^{K,1}_p\cdot
                              \operatorname{Im} V^{K,2}_p]
         &= M_R+O(\varepsilon_R).
 \end{split}
 \tag{1}
\]
Here $M_R$ is (1) of [the two-copy calculation](replica.md), $v$ is (11) of the collapse note and the last plaquette is based at the common root. All fixed moments of $\sqrt B|1-V^K_p|$ are uniformly bounded. The off-diagonal comparison does not require that the individual $\kappa_j/B$ have limits. At growing $R=o(B^{1/4})$, if $B/\kappa_{K-1-\ell}\to1/\gamma$ at every fixed last offset, the joint law tends to the continuum Maxwell average plus accumulated independent noise. The Maxwell part has nonzero one-face variance bounded away from zero. Its mask at stride $R$ is $b_R$ in the two in-plane coordinates and $h_R$ in the other two, as defined in the two-copy calculation. Changing variables to $R q$ gives the limiting covariance by dominated convergence using the sinc bounds there or the aliases in [the Gaussian calculation](gaussian.md).

For the specified weights of (6) in the two-copy calculation we get **uniformly** through this window
\[
                     B P_{K,N}=R_K+O(\varepsilon_R).
 \tag{2}
\]
In (2) $R_K$ with a subscript is the normalization (7) of that calculation. Indeed the changes of the variance ratios and damping from the schedule are $O((K+1)/B)$, and the joint damped test is Schwartz for positive damping, so Fourier integration applies. This is a leading-order matching result. It cannot establish bounded signed prefixes of the two-loop defects, let alone their summability to $K$ of order $B$.

The need to handle the low-frequency part separately is substantive. A random spatially and temporally constant two-form of magnitude $R^{-2}$ on the input would contribute order one to an output by the row sum $R^2$. All the contrast tests of the earlier argument would miss it. We control the corresponding cutoff error in the actual law using sums of links in interpolated frames.

## 2. A smooth local color frame with controlled derivatives

All $L^p$ bounds in the proof are for arbitrary fixed finite $p\ge1$, with constants allowed to depend on $p$. Write $\lesssim_p$ for this convention. The rectangle estimate used below is
\[
       \|1-U_{\partial(l\times n)}\|_p
                      \lesssim_p\sqrt{\max(l,n)/B}.
 \tag{3}
\]
Let $T$ be the largest dyadic integer at most $B^{1/3}$. We work on $[-T/2,T/2]^4$ and use an enclosing grid with a shifted origin $o=-2T\mathbf1+\omega$ where each component of $\omega$ is in $\{0,\ldots,T-1\}$. In the box from $o$ to $o+4T\mathbf1$ start with the coordinate-order transports from $o$ to grid sites of spacing $T$. Descend by halving the spacing to 1 with the convex interpolation of Section 2 of [the slice proof](slice.md) in four dimensions. Explicitly for an intermediate point round every odd coordinate in grid units to either bracketing old coordinate independently, with equal weights. Transport from the old point by coordinate order and average the products. Thus the unnormalized frame $H_x$ is a convex combination of path products $P$ from $o$ to $x$.

Apply a smooth radial function to $H_x$, equal to $H_x/|H_x|$ for $|H_x|\ge3/4$ and with norm at most one everywhere. Denote the result by $h_x$, unrelated to the momentum components in Section 1. Off a set of probability $O_D(B^{-D})$ for every fixed $D$, all the used $h_x$ are unit. We use unit frames on this event. Elsewhere the smooth formula can be used in derivatives and arbitrary unit frames can be used to generate the history. We explain the estimates justifying this convention.

**Path comparisons.** Each contributing path has a bounded number of runs of length $O(l)$ per dyadic spacing $l$. The same is true for each prefix. Reorder to coordinate order by first sorting the finest tail, then adding the previous runs, merging the already sorted tail to at most one run in each axis at each stage. At scale $l$ this makes only a bounded number of interchanges of perpendicular runs of lengths $O(l)$. Their differences cost $C_p\sqrt{l/B}$ by (3). Backtracking runs on one axis cancel. Summing proves that every path product or prefix differs in $L^p$ from the direct coordinate-order path to its endpoint by at most $C_p\sqrt{T/B}$. The same estimate holds for $H_x$ and $h_x$ by convexity and smoothness. Markov at arbitrarily high order and the $O(T^4)$ sites give the exceptional estimate. All derivative formulas needed below have crude polynomial bounds in $B,T$ even there, because the radial function is smooth and the path lengths are $O(T)$.

For any coordinate segment from $x$ to $y$ of length $l\le T$ in the inner box,
\[
                 \|h_x U_{[x,y]}-h_y\|_p\lesssim_p\sqrt{l/B}.
 \tag{4}
\]
On aligned dyadic edges the mismatch of the unnormalized frame satisfies $b_d\le b_{2d}/2+C_p\sqrt{d/B}$. Couple all transverse rounding choices identically. In the longitudinal direction the two rounded coordinates agree with probability $1/2$ and otherwise use one old edge. The connector commutations are bounded by (3). Convex averaging puts $1/2$ outside the norm. The initial bound is $b_T\le C_p\sqrt{T/B}$, so $b_d\le C_p\sqrt{d/B}$. For arbitrary endpoints choose a dyadic $d\asymp l$ and express both interpolations as averages of frames at grid sites of spacing $d$ followed by short descending paths. Those two grid sites are a bounded number of grid edges apart. Sort the short tails as above at cost $O_p(\sqrt{d/B})$ in $L^p$, then use boundedly many interchanges to match the connecting paths. This proves the unnormalized statement, and the smooth radial function is equivariant and Lipschitz. This proves (4).

Set $\bar U_e=h_x U_e\bar h_y$ for $e=(x,y)$, $a_e=\operatorname{Im}\bar U_e$, $A_e=\sqrt B\,a_e$ and $F_p=\sqrt B\,h_x\operatorname{Im}U_p\bar h_x$ for plaquettes based at $x$. We have
\[
 \|1-\bar U_e\|_p\lesssim_p B^{-1/2},\qquad
 \|F_p\|_p+\|A_e\|_p\lesssim_p 1,\qquad
             F=d A+Q,\quad \|Q_p\|_p\lesssim_p B^{-1/2}.
 \tag{5}
\]
Here and later a subscript $p$ on a face variable can also denote a plaquette. These follow from (3)–(4) and product expansion. On a straight run of $l\le T$ links the sum of the $A_e$ satisfies
\[
                    \left\|\sum_{[x,y]} A_e\right\|_p\lesssim_p\sqrt l .
 \tag{6}
\]
Indeed the product chord is bounded by (4), and the difference from the linear sum after scaling costs $C_p l^2/\sqrt B$ by telescoping and Hölder on pairs of link chords. This is at most $C_p\sqrt l$ since $T^3\le B$.


### Shifting the grid controls concentration of the path derivatives

Let $p_{xe}$ be the expected number of visits of a path for $H_x$ to the unoriented link $e$, counting multiplicity, with expectation over interpolation choices only. Write $s_{xe}$ for the signed expectation. For every $x$ and any ball $B_r(y)$ of radius $r\ge1$,
\[
                    \mathbb E_\omega\sum_{e\in B_r(y)}p_{xe}\le C r
 \tag{7}
\]
where $\omega$ is uniform. At scale $d$ a run uses at most $C\min(d,r)$ edges inside the ball. Its three transverse coordinates must be on the $d$ grid, which is possible with probability at most $C\min(1,(r/d)^3)$ under the shift, irrespective of how the path is chosen there. There are only boundedly many runs per scale. Summing the two geometric series proves (7). Without the shift the number of visits to a single link need not be uniformly bounded. On an axis a point with alternating binary digits can be crossed at a positive proportion of scales by the successive rounding moves.

Use $X_{e,c}$ for the vector field rotating $U_e$ on the left by the generator $\bar h_x c h_x$, where $c$ is a fixed unit color and $x$ the base of $e$. Write $\ell_{fe}=\mathbf1_{e=f}+p_{ye}+p_{ze}$ for $f=(y,z)$. The following bounds hold for each fixed shift:
\[
 \begin{split}
 X_{e,c}h_y &= s_{ye}\,c h_y+O_{L^p}(p_{ye}\sqrt{T/B}),\\
 X_{e,c}a_f &=(\mathbf1_{e=f}+s_{ye}-s_{ze})c
                            +O_{L^p}(\ell_{fe}\sqrt{T/B}),\\
 \|\operatorname{div} X_{e,c}\|_p&\lesssim_p p_{xe}\sqrt{T/B}.
 \end{split}
 \tag{8}
\]
Indeed the derivative of a path product at an occurrence inserts the generator conjugated by the prefix to the stored base, with sign, using the prefix **after** traversal for a reversed edge. The prefix comparison gives a left insertion of $\pm c$ up to $O_{L^p}(\sqrt{T/B})$. Replace the rest of the product by $H_y$ at the same cost, then differentiate the smooth radial map using equivariance. The second identity follows by the product rule and (5). For divergence take the trace of the derivative of the left generator in the orthonormal frame $\bar h_x b h_x$ for basis colors $b$. The leading change in that direction is a multiple of $\bar h_x[c,b]h_x$, orthogonal to $\bar h_x b h_x$. On the exceptional set the derivative is bounded by $C p_{xe}$ before applying its small probability. This proves (8).

## 3. A comparison for general smooth masks, including nonzero sums

Let $\phi$ be a deterministic real colored face array supported within radius $C R$ of 0, with sup norm $\le C/R^2$ and ordinary first unit differences bounded by $C/R^3$. Finite combinations of translated centered masks, with **no differences required**, satisfy these bounds. Set
\[
 Z=\langle F,\phi\rangle,\qquad
           \sigma^2=\langle\phi,\Pi\phi\rangle,\qquad
                  \Pi=d d^*\Delta^{-1}
\]
using the infinite-lattice operators on lifted arrays. We construct a smooth vector field $\partial_v$ on the bare links for which, for a suitable auxiliary grid shift,
\[
 \|\partial_v(BS)-Z\|_p+
 \|\operatorname{div}\partial_v\|_p+
 \|\partial_v Z-\sigma^2\|_p
                  \lesssim_p R^2/\sqrt B .
 \tag{9}
\]
Here $S$ is the Wilson action without its coefficient. The shift can depend on the deterministic mask. It does not depend on the sampled fields.

Use
\[
  \mathcal D(v,w)=d v+d_2^* w,\qquad
  \mathcal K=(d^*,d_2)\Delta^{-1},\qquad
  \partial_v=B^{-1/2}\sum_{e,c} v_e^c X_{e,c},
\]
where $d_2$ is the derivative from faces to cubes and $c$ ranges over basis colors. The Fourier identity $\mathcal D\mathcal K=I$ follows by the exterior algebra identity for wedge and contraction. At order $j$ of unit differences the kernel of $\mathcal K$ is bounded by $C_j(1+|x|)^{-3-j}$ by the dyadic Fourier argument of Section 3 of [the first estimate](window.md).

For $g=(v,w)$ the local identity (6)–(7) in [the contrast proof](quarter.md) gives
\[
  \partial_v(BS)=
       \langle F,\mathcal D g+\mathfrak B(a,g)\rangle +\mathcal E(g),
       \qquad
  \|\mathcal E(g)\|_p\lesssim_p B^{-1}\sum_x\|g_x\|_{2p}.
 \tag{10}
\]
The identity is pointwise on unit frames. The map $\mathfrak B$ consists of finitely many translates of cross products of one $a$ and one component of $g$, all offsets bounded. For the link part expand parallel transport of the generator around the plaquette to first order. For the cube part add the imaginary part of the cyclic identity of the six three-edge path differences in that proof. Terms beyond the cross products are bounded by sums of $C|F_p||1-\bar U_e|^2$ and $C\sqrt B |1-U_p|^2|1-\bar U_e|$. This gives (10) by (5) with enlarged moment orders. For the particular polynomially bounded directions below, on the exceptional set include an additional $O_D(B^{-D})$ in every such estimate.

### Main direction and correction

Take smooth lattice cutoffs $\chi_0,\chi_1$ supported respectively on balls of radii $T/8,T/2$ and equal to one on $T/16,T/4$. Their unit differences of order $j$ are bounded by $C_j T^{-j}$. Define
\[
 g_0=\chi_0\mathcal K\phi,\qquad b=\mathfrak B(a,g_0),\qquad
 g_1=-\chi_1\mathcal K b,\qquad g=g_0+g_1.
\]
Write $H=\max(R,|x|)$ up to harmless fixed factors in estimates. Then
\[
 |g_0(x)|\le C R^2 H^{-3},\quad
 |\nabla g_0(x)|\le C R^2 H^{-4},\quad
                  \|g_1(x)\|_p\lesssim_p R^2 B^{-1/2}H^{-5/2}.
 \tag{11}
\]
The deterministic estimates use the kernel bounds and $\|\phi\|_1\le C R^2$. Near the support move the unit difference onto $\phi$ to avoid a logarithm.

For the random estimate decompose the source into smooth dyadic shells of radii $L\ge R$, including the central ball. On a shell $L$ comparable to $H$, split further by the distance $d'$ from $x$, dyadic from 1 to $O(L)$. For each term in $b$ sum by parts in the direction of its link $a$. The coefficient, including the convolution kernel and cutoffs, is bounded by $C(d')^{-3} R^2/L^3$ and its first difference by this bound divided by $d'$. On each contributing line of length $O(d')$ the partial sums have $L^p$ norm $\lesssim_p\sqrt{d'/B}$ by (6). There are $O((d')^3)$ lines. Thus the contribution costs $C_p\sqrt{d'/B}\,R^2/L^3$, summable up to $O(H)$. For $L\ll H$ or $L\gg H$ the same calculation on lengths $O(L)$ costs
\[
                  C_p R^2 B^{-1/2} L^{1/2}\max(H,L)^{-3}.
\]
All sums are geometric. This proves (11). On the outer cutoff annulus of $\chi_1$ the source is at distance at least $cT$, so the same estimate for $\mathcal K b$ there gains another $1/T$ per unit difference. In particular
\[
          \sum_x|g_0(x)|\le C R^2 T,\qquad
          \sum_x\|g_1(x)\|_p\lesssim_p R^2 T^{3/2}/\sqrt B .
 \tag{12}
\]
The absolute cost of the uncorrected cross products would instead be $O(R^2 T/\sqrt B)$.


### Cutoff errors and the score

After using (10), the leading masks in excess of $\phi$ are
\[
 r_0=[\mathcal D,\chi_0]\mathcal K\phi,\qquad
 r_1=-[\mathcal D,\chi_1]\mathcal K b,\qquad \mathfrak B(a,g_1).
\]
The deterministic $r_0$ and its first two differences are bounded by $C R^2 T^{-4-j}$ on the cutoff annulus, $0\le j\le2$. The random $r_1$ and its first difference have $L^p$ bounds $C_p R^2/(\sqrt B\,T^{7/2+j})$ there by separation from the source. Pair $r_0$ with $F=dA+Q$. For the linear term, sum by parts along each link direction in $\langle A,d^*r_0\rangle$. Use (6), the $O(T^3)$ lines and the bounds on $d^*r_0$ and its unit differences. This yields
\[
 \|\langle F,r_0\rangle\|_p
       \lesssim_p R^2(T^{-3/2}+B^{-1/2}).
\]
For $r_1$ use the same split and simply sum absolute $L^p$ bounds after moving $d$ to the coefficient, giving
$C_p R^2(B^{-1/2}T^{-1/2}+\sqrt T/B)$.
By (5), (11)–(12) the remaining cross products paired with $F$ cost $C_p R^2 T^{3/2}/B$. Formula (10) costs at most $C_p R^2(T/B+T^{3/2}/B^{3/2})$. Since $T\asymp B^{1/3}$, these give the first bound in (9). In particular the cutoff has dealt with an input test whose total need not vanish.

### Divergence and differentiation of $Z$

The part of the divergence differentiating the frame vector fields is bounded in $L^p$ by
\[
        C_p\frac{\sqrt T}{B}\sum_{e=(x,y)} p_{xe}
                  \left(\frac{R^2}{H_x^3}
                         +\frac{R^2}{\sqrt B\,H_x^{5/2}}\right),
 \tag{13}
\]
where in (13)–(15) only, $H_x=\max(R,|x|)$ denotes the shell radius. Use (8) and (11). For the derivative on $v$ only $g_1$ contributes. The derivative hitting $a_f$ in $b$ has scalar leading matrix in color by (8). Its contraction in the divergence vanishes because the matrices of cross product are skew and all Hodge kernels and cutoffs act diagonally and identically in the colors. Thus the remaining bound is
\[
     C_p\frac{\sqrt T}{B}\sum_{f=(y,z)}
          \frac{R^2}{H_y^3}
             \sum_e (1+\operatorname{dist}(e,f))^{-3}\ell_{fe}.
 \tag{14}
\]
The sums over sources here use the stencil-enlarged supports in (11). By (7) the average over shifts of the inner sum in (14) is bounded, by summing $O(d'/(d')^3)$ over dyadic $d'\ge1$. The mean of each $p_{xe}$ in (13) is bounded as well. Therefore the sum of the deterministic bounds after shift averaging is at most $C_p R^2 T^{3/2}/B$.

For the derivative of a face in $Z$, first hold its frame fixed. The leading term on the support from $v_0$ is $d v_0=\Pi\phi$. The error in the differentiation of the plaquette is bounded in $L^p$ by a constant times the nearby $\|v_0\|_\infty/\sqrt B$, by (5). The $v_1$ part, even bounded directly by the nearby $\|g_1\|_{2p}$, costs at most $C_p R^2/\sqrt B$ after pairing. Differentiating the conjugating frame on any face at $x$ gives $L^p$ cost at most
\[
        \frac{C_p}{\sqrt B}\sum_e p_{xe}
                    \left(\frac{R^2}{H_e^3}
                        +\frac{R^2}{\sqrt B\,H_e^{5/2}}\right),
 \tag{15}
\]
by (5) and the path derivative bound, using the base of $e$ in $H_e$. On the unit event the differentiation of the conjugation costs the **scaled curvature** times the change of frame. By (7) the shift average of the sum in (15) is bounded uniformly by summing radially about 0. Multiply by $|\phi_x|$ and sum.

The deterministic sums on the right in (13)–(15) without their $p$-dependent constants have a common shift realizing their summed average bound or better. Choose this shift. This proves (9) in every fixed $L^p$. The crude bounds used on the exceptional set are polynomial since all kernel sums are taken inside boxes of size $O(T)$, with path derivatives bounded by the path lengths. The rare probability estimate is available to every required order.

### Moments and characteristic functions

For any smooth function $f$ used below, integration by parts gives
\[
       \mathbb E[Z f(Z)]
       =\sigma^2\mathbb E f'(Z)+\mathbb E[\rho f(Z)+\tau f'(Z)],
           \qquad \|\rho\|_p+\|\tau\|_p\lesssim_p\varepsilon_R ,
 \tag{16}
\]
by (9). All quantities at fixed parameters are bounded on compact link space. Use $f(z)=z^{2k-1}$ and Hölder with the $2k$-th moment of $Z$. The right side is bounded by $C_k(1+\|Z\|_{2k}^{2k-1})$ since $\sigma^2\le\|\phi\|_2^2\le C$ and $\varepsilon_R\le1$. This gives uniform moments. Recursion with each integer power in (16) then compares all fixed moments to those of the centered normal with variance $\sigma^2$ to order $O_k(\varepsilon_R)$. With $f(z)=e^{itz}$ the characteristic function solves the Gaussian first-order equation up to error at most $C\varepsilon_R(1+|t|)$. Integrating from zero, the integrating factor in the solution from $s$ to $t$ has modulus $\exp[-\sigma^2(t^2-s^2)/2]\le1$ on this segment. This proves the claimed frequency bound for $Z$.

## 4. Propagating the compact history

Use the auxiliary unit frames at every inherited vertex of the hierarchy. On the rare exceptional set use any measurable unit replacements for this part of the argument. Within the fixed backward cones, let $\delta^j_e=|1-\bar V^j_e|$ and $a^j_e=\operatorname{Im}\bar V^j_e$. In the notation (21)–(23) of [the first estimate](window.md), the linear link map $C_1$ has
\[
                 \|C_1^l\|_{\infty\to\infty}\le5\cdot 2^l ,
       \qquad d C_1=\mathcal A d .
\]
The first estimate follows from the shifted length-two sums plus the endpoint gradient, which restricts exactly on subsequent gradients. Write $W^j$ for the independent relative draws at step $j$ given the past and use the truncated innovations
\[
       \eta^j=\sqrt B\,\operatorname{Im}W^j\,\mathbf1_{|M^j|\ge1/2}.
\]
Their conditional means are zero and their conditional moments at each fixed order are bounded uniformly by the spherical density. Take the event of all required initial chords and all truncated noise chords being at most $\epsilon/R$ for a sufficiently small fixed $\epsilon$. Its complement has probability $O_D(B^{-D})$ for every fixed $D$, by (5), the analogous spherical bounds and $O(R^4)$ readings. On the event all means in the cones have norm at least $1/2$ by the same sup norm induction as in Section 4 of the first estimate. The expansion with quadratic remainder there is
\[
 a^{j+1}=C_1 a^j+\eta^j/\sqrt B+e^j,\qquad
       |e^j_l|\le C\left(\sum_{e\ \mathrm{near}\ l}(\delta^j_e)^2
                                   +|1-W^j_l|^2\right).
\]
For stride $n=2^j$, that induction gives $\delta^j_e\le C\epsilon n/R$. Taking $L^p$ norms on the event as in (24) there now gives
\[
      \max_e\|\delta^j_e\|_p\lesssim_p n/\sqrt B,\qquad
                        \max_e\|e^j_e\|_p\lesssim_p n^2/B
 \tag{17}
\]
after adding back the negligible exceptional part. Explicitly divide the iterated bound for the maximum chord norm by the stride, using the sup norm estimate on one factor of the quadratic remainder. The unknown maximum of the divided norms is multiplied by at most $C\epsilon\sum_{n<R}n/R<1/2$ over dyadic strides. The improved initial norm is $C_p/\sqrt B$. Use the resulting estimate at order $2p$ for the second assertion.

Summing the propagated remainders after scaling costs at most
\[
       C_p\sqrt B\sum_{n<R}^{\rm dyadic}(R/n)n^2/B\le C_p R^2/\sqrt B .
\]
Replacing the output face by the curl and comparing inherited and bounded terminal paths costs the same by (17). Replacing the input $dA$ by $F$ costs at most $C_p R^2/\sqrt B$ by (5) and the row sum. Thus in $L^p$ the terminal face test in the auxiliary frame is within $C_p\varepsilon_R$ of
\[
                   \mathcal A^K F+
                     \sum_{\ell<K}\mathcal A^\ell d\eta^{K-1-\ell}.
 \tag{18}
\]
All masks in the incoming term meet the hypotheses on $\phi$. Indeed $\|h_R\|_\infty\le 1/R$, $\|\nabla h_R\|_\infty\le1/R^2$, $\|b_R\|_\infty\le1$ and $\|\nabla b_R\|_\infty\le 2/R$. The same estimates hold for each fixed finite linear combination of its translates by terminal displacements.


### Gaussian innovation comparison

Given the input, replace an innovation of level $j$ by a centered Gaussian with covariance $(B/\kappa_j) I$. For every fixed positive integer $l$ the error in its conditional degree-$l$ moments is bounded by
\[
                       C_l (1/B+1-|M^j|).
 \tag{19}
\]
At a vector frequency $u$ the characteristic function error is bounded by $C|u|^2(1/B+1-|M^j|)$. For $|M|<1/2$ this is immediate by centering and bounded moments. Otherwise set $s=\kappa_j|M|$ and use coordinates $y=\sqrt{s}\operatorname{Im}W$. Up to normalization the two hemispheres give densities proportional to
\[
 (1-|y|^2/s)^{-1/2}\exp[s(\pm\sqrt{1-|y|^2/s}-1)],\qquad |y|<\sqrt s .
\]
On $|y|\le\sqrt s/2$ the positive branch differs from $e^{-|y|^2/2}$ by at most $C s^{-1}(|y|^2+|y|^4)e^{-|y|^2/2}$ by the Taylor inequalities for the square root. The rest and the negative branch have exponentially small integrals even with any fixed polynomial weight by radial integration. Normalization and the bounded change of scale give the claimed moment comparison. For characteristic functions subtract the constant and linear terms and use the second-moment weighted absolute difference, also for the Gaussian variance change. The right side of (19) has $L^p$ norm $O_{p,l}(n^2/B)$ by (17) and the squared chord bound on the defect of a convex mean of unit quaternions.

For one scalar combination of (18), denote by $L_j^2$ the squared Euclidean norm of the deterministic coefficients of its level-$j$ innovations across all links and copies. By the curl noise calculation (11) of the collapse note, $L_j^2\le C4^{-(K-1-j)}$. A scalar innovation sum at one level has bounded conditional moments of order $l\ge2$ by $C_l L_j^l$ and its conditional moment errors have $L^p$ norms at most $C_{p,l} L_j^l n^2/B$. Indeed in the multinomial expansion independent centered terms require multiplicity at least two at each appearing link. For each partition of the $l$ factors sum absolute coefficients using $\ell^k\le\ell^2$ in norm for each multiplicity $k\ge2$. Telescope the moment differences before summing, using the individual $L^p$ bounds in (19), without taking the random maximum over the cone. The first moment is exactly zero. All earlier partial sums have bounded fixed moments by (16) and summability of the $L_j$. Replacing the innovations from the last level backwards, conditioning on the unreplaced past, therefore costs $O_l(R^2/B)$ for the moments by Hölder. For the characteristic function use the product rule for conditional independence, (19) and the same replacement order to obtain $C t^2 R^2/B$ at frequency $t$. This leaves independent Gaussian terms and the incoming comparison of (16).

Finally the common rotation by the auxiliary unit $h_0$ used at the terminal root does not change the joint law of the rooted tests on the unit event. More precisely the original list and the rotated list have rotation-invariant restricted laws by gauge covariance, in the second case using the gauge at $o$. They have the same orbits pointwise. Integrating any test over a common rotation proves equality. The exceptional event has negligible contribution also to fixed moments. Thus the shift chosen for each scalar projection in (9) is immaterial to the final comparisons. Use polarization for joint moments and unit linear combinations for the frequency bound.

For the chord assertion in (1) the crude bound $\|1-V_p^K\|_p\lesssim_p R/\sqrt B$ from (17) first gives
$B\,\mathbb E|1-V_p^K|^4\le C R^4/B\le C\varepsilon_R$. Use $|1-V|^2-|\operatorname{Im} V|^2=|1-V|^4/4$, and the same bound at higher orders with (18) to obtain all the stated moment bounds. This completes the comparison.

## 5. Where the errors still enter

There are two different errors of order $R^2/\sqrt B$. In the bare comparison, a local Taylor error in replacing a face by a curl costs $B^{-1/2}$ per unit of absolute test mass, and the outer cutoff uses the gain (6). In the centered history, the absolute sum of the propagated link remainders gives the same order. Removing the harmonic ambiguity by this method does not justify extrapolating either bound to exponential $R$. In particular neither (1) nor (2) controls an order-one change of an inverse coupling.

The tests in `undifferenced_checks.py` include a finite-difference check of the signed frame derivative, a logarithmically growing aligned-grid occupation, the shifted-grid counting majorant, a constant-form foil, the exterior algebra symbols, the uncorrected cost, the corrected estimates and the spherical characteristic function in independent radial integration.
