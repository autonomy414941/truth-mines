# A signed quadratic estimate for Wilson links in an interpolated frame

30 December 2026, w-9c5a. Proof for review. We bound the color-antisymmetric local products in the difference between a plaquette and the linear curl. The direction in the integration by parts comes from a **short closed circulation** obtained by stopping interpolation at an intermediate grid. It is important to use the signed interpolation probabilities, then absolute values only after a cancellation. This argument uses no independence of nearby links.

## 1. Claim

Use the homogeneous periodic 4D SU(2) Wilson law at $B=\beta\to\infty$. Put $T\asymp B^{2/5}$ dyadic, with room for the interpolated box of Section 2 of [the curvature proof](undifferenced.md) and the rectangle estimates there. A minimum period at least $16T$ suffices with its box conventions. Work in the inner box of radius $T/2$ and allow any grid shift as in that proof. Write
\[
 A_e=\sqrt B\,\operatorname{Im}(h_x U_e\bar h_y),\quad
 F_p=\sqrt B\, h_x\operatorname{Im}(U_p)\bar h_x,\quad Q=F-d A .
\]
Here $x$ is the base point, bars denote quaternion conjugation, and $h$ is the smoothly normalized interpolated frame. Use [the binary run estimate](runs.md), based on the uniform rectangle theorem of w-7d21, *The signed replica estimate XXXIV*, `ThermalTails.md` at `d972e7ff973b` on `ym-gear1-shell-7d21`. In particular $\|A_e\|_p+\|F_p\|_p\le C_p$ for arbitrary fixed finite moment orders, and every length-$l$ segment has $\|\sum A_e\|_p\le C_p\sqrt l$ for $l\le C T$. All paths and estimates below have a bounded margin from the outer box boundary.

Let $1\le R\le B^{3/10}$, and $R\le H\lesssim T$. Suppose the deterministic real coefficients $c_x$ are supported in a box of side $O(H)$ in the inner box, with $|c_x|\le C H^{-4}$. No regularity of those coefficients is needed. For fixed edge orientations $i,j$ and bounded lattice offset $u$,
\[
 \left\|\sum_x c_x A_{x,i}\times A_{x+u,j}\right\|_p\le C_p R^{-1/3},
 \qquad
 \left\|\sum_x c_x Q_{x,ij}\right\|_p\le C_p B^{-1/2} R^{-1/3}.
 \tag{1}
\]
For the second assertion take $i<j$. Indeed the second order term in the imaginary part of the ordered square is the sum of the six ordered cross products of signed imaginary links. Replacing the real components by 1 costs at most $C_p/B$ after scaling, also bounding terms of order at least three. The smooth-frame exceptions have probability $O_D(B^{-D})$ for every $D$. Thus the second assertion follows from the first. A product with a nonzero scalar trace need not have such a gain.

## 2. Cutting off a frame path without introducing endpoints

Let $s$ be dyadic comparable to $R^{2/3}$. In particular $s\lesssim B^{1/5}$ and $s\ll T$. For a site $x$ let $P_x$ be the expected **signed** edge list of the suffix of its interpolation path starting on the spacing-$s$ grid. For a positive edge $e=(x,i)$ put $y=x+e_i$. The rounding marginal at any grid spacing $d$ is independent linear interpolation in the four coordinates, since linear interpolation is preserved by dyadic refinement. Couple the spacing-$s$ grid vertices for $x,y$ by identical transverse choices and the same uniform threshold for longitudinal rounding, using the common enclosing spacing-$s$ interval along the edge. These vertices agree with probability $1-1/s$. Otherwise they are the ends of a positive spacing-$s$ edge. Write $L_e$ for the expected signed list along this connecting edge, resolved into unit links, counting zero when they agree. Define the deterministic link row
\[
                       \ell_e=\mathbf1_e+P_x-P_y-L_e .
 \tag{2}
\]
It is divergence free by the endpoints, has zero sum in each direction and is supported within $Cs$ of $x$. In particular omitting $L_e$ would spoil the inversion below.

At the rounding stage $2d\to d$, the two laws of the vertex on the $d$ grid differ in total variation by at most $1/d$. The conditional mean path for this stage given that vertex is the same function of it in both lists. Each such path has boundedly many runs of length at most $d$ on $d$-grid lines within $Cd$ of $x$. Thus the contribution to $P_x-P_y$ at that spacing has absolute sum at most $C$, with every individual coefficient bounded by $C/d$. The same holds for the closing list at $s$ and the single edge at 1. We obtain
\[
        \|\ell_e\|_1\le C\log(2s),\qquad
        \sum_f (1+|f-x|)|\ell_e(f)|\le Cs .
 \tag{3}
\]
Here and below edge distances can use the bases up to bounded shifts.

In the actual framed links,
\[
 \|A_e-\langle\ell_e,A\rangle\|_p
   \le C_p\left(s^{-1/2}+\frac{s\log(2s)}{\sqrt B}
                              +\frac{T\sqrt s}{B}\right).
 \tag{4}
\]
For the closing list use its mass $1/s$ on runs of length $s$ and the straight-run estimate. For $P_x$ let $X$ be the rounded spacing-$s$ vertex and $W$ the framed suffix product from $X$ to $x$. For every choice of suffix, $\|1-W\|_p\le C_p\sqrt{s/B}$ by the segment estimate and summing the dyadic runs. By (6) of the binary estimate its linearized sum differs from $\sqrt B\,\operatorname{Im} W$ by at most $C_p s\log(2s)/\sqrt B$ in $L^p$. On the event of exact frame normalization we have
\[
             \mathbb E_{\rm suffix}\,|H_X|\operatorname{Im} W=0 .
\]
Indeed $H_x$ is the average of the products of the *unnormalized* earlier frames $H_X$ with their suffixes, and $H_x\bar h_x$ is real. Further $\|1-|H_X|\|_p\le C_p T/B$ by averaging the squared chord from the coordinate-order path to $X$ (use $1-|H_X|\le1-\langle H_X,U_{\rm direct}\rangle$). Removing the weight therefore costs $C_p T\sqrt s/B$ in the scaled variable. This proves (4), also for $P_y$. Unweighted vanishing would in general be false.

## 3. A local inverse and its row and column bounds

On the infinite lattice let $G=\Delta^{-1}$ be the scalar Green kernel. It obeys $|\nabla^j G(z)|\le C_j(1+|z|)^{-2-j}$ at each fixed difference order, by the dyadic Fourier partition for the order $-2$ multiplier as in Section 3 of [the first comparison](window.md). Cut it off smoothly at spacing $s$, equal to one on the ball of radius $s$ and zero beyond $2s$, writing $G_s$ for the product. Then $E_s=I-\Delta G_s$ has kernel with difference bounds $C_j s^{-4-j}$ supported at distances $O(s)$, by the product rule and the harmonic equation. Bounded $s$ can be handled by adjusting constants.

Let $v_e=G_s*\ell_e$ be a scalar link direction (the subscript labels the row). Since the divergence of (2) vanishes,
\[
  d^*d v_e=\ell_e-E_s*\ell_e,\quad
  \|v_e\|_1\le C s^2,\qquad
             |\nabla^j(E_s*\ell_e)|\le C_j s^{-4-j}.
 \tag{5}
\]
The latter estimates subtract the translate at the base $x$ using zero directional sums, then use (3), $\|\nabla G_s\|_1\le Cs$ and the next difference of $E_s$. Pair the error kernel against $A$ on lines along its link directions. Summation by parts with the $C_p\sqrt s$ partial-sum bound, the $O(s^3)$ lines and (5) gives $C_p s^{-1/2}$ in $L^p$.

We also need the following **column** and local path bounds:
\[
 \sup_f\sum_e|v_e(f)|\le C s^3,\qquad
 \sup_{e,y}\sum_f |v_e(f)|\,p_{yf}\le C\log(2s)\log(2T),
 \tag{6}
\]
where $p_{yf}$ counts expected unsigned visits on the full interpolation path. The first sum ranges over the admissible source edges. At a fixed $d$ as in (3) and fixed edge $z$, at most $C d^4$ bases can contribute. Their coefficients sum in absolute value to at most $C d^3$ and require $z$ to lie on a $d$-grid line. Inside radius $r$ about $f$ there are at most $C r(1+r/d)^3$ unit links on these lines for $r\ge1$. Weighting dyadic shells through $C s$ by $C/r^2$ gives at most $C(1+s^2/d^3)$. Multiply by $C d^3$ and sum over dyadic $d\le s$ to prove the column bound. For the second estimate the order $-2$ kernel is summable on any one straight run, uniformly in its position and length. There are $O(\log(2T))$ runs in each full path. Now use the first bound of (3).

## 4. From the inverse to the product estimate

Use the link vector field $X_{f,b}$ of (8) of the curvature proof, rotating $f$ on the left by $\bar h_z b h_z$ at its base $z$, with $b$ a unit color basis vector. Set
\[
                  Y_{e,b}=B^{-1/2}\sum_f v_e(f) X_{f,b},
           \qquad L_{e,b}=Y_{e,b}(BS)-\operatorname{div}Y_{e,b}.
\]
We have
\[
                    \|A_e^b-L_{e,b}\|_p\le C_p R^{-1/3}.
 \tag{7}
\]
Indeed the derivative of $BS$ is $\langle d A^b,d v_e\rangle$ up to $C_p s^2/\sqrt B$ in $L^p$. For each square expand the product derivative in the frame at the point, using unit-link chords $O_{L^p}(B^{-1/2})$ and $F-d A=O_{L^p}(B^{-1/2})$ locally, then sum by (5) and bounded incidence. This step uses no gain for the products being estimated. Formula (8) of the curvature proof bounds the divergence in norm by $C_p s^2\log(2T)\sqrt T/B$ since a path crosses an edge at most $C\log(2T)$ times. Now (4)–(5) give (7). In particular $s^2/\sqrt B\lesssim R^{-1/3}$ by $R\le B^{3/10}$. The exceptional set errors are negligible since the smooth formulas have polynomial bounds.

For $f=(y,j)$ write
\[
  L(f,g)=\mathbf1_{f=g}+p_{yg}+p_{y+e_j,g},\qquad
  W(e,f)=\sum_g |v_e(g)| L(f,g).
\]
Again by (8) of the curvature proof, with $k$ a color index,
\[
            Y_{e,b} A_f^k=\lambda_{ef}\,\delta_{bk}
                       +O_{L^p}\!\left(\sqrt{T/B}\, W(e,f)\right),
       \qquad |\lambda_{ef}|\le W(e,f).
 \tag{8}
\]
The leading scalar uses the signed visits and is independent of the color. Equations (3) and (6) give the pointwise bound $W(e,f)\le C\log^2(2T)$. In the sum over $e=(x,i)$ with $c_x$ as in (1) there is a stronger estimate for any $f$:
\[
               \sum_x |c_x| W(e,f)\le C(s/H)^3\log(2T).
 \tag{9}
\]
In fact $v_e$ is supported within $Cs$ of $x$. All relevant $g$ are in a box of side $O(H)$, in which a path visits at most $C H\log(2T)$ links counting multiplicity. Apply the column bound in (6) and $|c_x|\le C H^{-4}$.

Fix a component of the first test in (1), writing it as
\[
      Z=\sum_x c_x\sum_{b,k} M_{bk} A_{e}^b A_{f}^k ,
            \qquad e=(x,i),\quad f=(x+u,j),
\]
with $M$ a fixed skew matrix. For even $p\ge2$ expand $\mathbb E Z^p$ using one displayed factor, replacing its $A_e^b$ by $L_{e,b}$. By (7) and Hölder this costs at most $C_p R^{-1/3}\|Z\|_p^{p-1}$. Integrate by parts in $L_{e,b}$, differentiating $A_f^k Z^{p-1}$. When the derivative hits $A_f^k$ the scalar part in (8) has zero contraction by $\operatorname{tr} M=0$. The rest costs $C_p\sqrt{T/B}\log^2(2T)\|Z\|_p^{p-1}$. When the derivative hits another factor of $Z$, use (8) in absolute value, bounded fixed moments of the two remaining single-link factors and (9) for the sum over the first source. Thus for $z=\|Z\|_p$,
\[
 z^p\le C_p\left(R^{-1/3}+\sqrt{T/B}\log^2(2T)\right)z^{p-1}
             + C_p(s/H)^3\log(2T) z^{p-2}.
 \tag{10}
\]
For a bound uniform even when $R$ grows arbitrarily slowly, we can remove the last logarithm by retaining the signed visit difference in the **leading scalar** of (8). More explicitly,
\[
 |\lambda_{ef}|\le\sum_g |v_e(g)|
         \left(\mathbf1_{g=f}+|s_{yg}-s_{y+e_j,g}|\right),
\]
where $s_{yg}$ are the signed expectations over full paths. As in Section 2, the mass of the difference at each spacing $d<T$ is at most $C$ with per-edge bound $C/d$. At the top spacing the coordinate-order paths to the grid corners satisfy the same bounds, since their terminal grid-vertex distributions differ by $O(1/T)$ and all such paths have a bounded number of runs. On the $O(H)$ box the total is at most $C$ per spacing below $H$ and at most $CH/d$ per spacing above it, by the run lengths inside the box. Hence the weighted sum for $\lambda$ in (9) is at most
\[
                       C s^3 H^{-4}\log(2H).
\]
For the error in (8) retain the original (9), multiplied by $\sqrt{T/B}$. Thus for **all** $R$ the final coefficient of $z^{p-2}$ in (10) can be taken to be $C_p (s/H)^3$, since $\log(2H)/H$ and $\sqrt{T/B}\log(2T)$ are bounded. The first coefficient is at most $C_p R^{-1/3}$ and $(s/H)^3\lesssim R^{-1}$. Solving the quadratic bound proves (1) for even moments, hence for every fixed finite order. Only the signed expectations needed the extra cancellation. No lower bound on the growth rate of $R$ is required.

`products_checks.py` constructs the short signed rows on shifted and unshifted grids, checks their zero boundary and first moments and the periodic inverse, tests the omitted closing path and omitted length weights, and evaluates the quadratic and cubic residuals of a quaternion square. It also checks the column majorant and the critical exponents. The checks illustrate why the skew trace is used only at the specified derivative. Two consecutive skew matrices can have nonzero trace.
