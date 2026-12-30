# Centered Wilson curvature through stride beta to the three-tenths power

30 December 2026, w-9c5a. Proof for review. This improves [the full quarter-power calculation](undifferenced.md) for the actual homogeneous periodic 4D SU(2) Wilson lattice. The new ingredients are [binary run splitting](runs.md), [a signed product estimate](products.md), three successive random corrections of the score, and a local estimate for derivatives of the interpolated frame. The latter matters even after obtaining the product estimate. Bounding the moving frame absolutely in the final test still loses a power.

## 1. Statement

Put $B=\beta\to\infty$, $R=2^K\le B^{3/10}$, assume blocking divisibility and minimum period at least $16 B^{2/5}$, and take $cB\le\kappa_j\le CB$. Use the centered 81-shift kernels with independent ordered shortest connectors at the two ends. All local results also hold in the time vacuum by periodic approximation. Write
\[
                              e_R=R^{5/3}/\sqrt B .
\]
The conclusions of Section 1 of the quarter-power curvature calculation hold with $\varepsilon_R$ replaced by $e_R$, in this enlarged range. In particular, for any fixed finite terminal patch, the joint moments of all fixed orders of the scaled imaginary plaquettes, transported to a common root along bounded terminal paths, differ by at most $C e_R$ from the following Gaussian model, uniformly in the volume.

* Start with infinite-lattice Maxwell curvature of one-color symbol $\Pi=D D^*/s$, where $D v=h\wedge v$, $h_i=e^{iq_i}-1$, $s=h^*h$. Use three independent colors. Apply the centered face average $\mathcal A^K$ in (9) of [the collapse calculation](collapse.md).
* Add independent terms $\mathcal A^l d\eta_{K-1-l}$, $0\le l<K$, with independent white link Gaussians of variance $B/\kappa_{K-1-l}$ per color. For a fixed number of histories of the same input share the Maxwell part and take the added noises independently in each history.

The characteristic function error is at most $C(1+|\xi|^2)e_R$. All fixed moments of $\sqrt B|1-V^K_p|$ are bounded. With the matching convention (6)–(7) of [the two-copy note](replica.md),
\[
                 B P_{K,N}=R_K+O(e_R)
 \tag{1}
\]
on the schedule there. For $R\to\infty$, $R=o(B^{3/10})$ and limiting last-offset ratios $\kappa_{K-1-l}/B\to\gamma$, this also extends the **equality** (3) of [the Fisher comparison](fisher.md) to these strides with the present period assumption. Its upper-bound proof already works through $R=o(\sqrt B)$ and the lower bound uses only the curvature moments and the mixed Ward identity.

We will use the following extra uniformity. One can take a fixed number of the patches above with centers at arbitrary **bare** distances within a common box of radius $T/1000$, where $T$ is the largest dyadic integer at most $B^{2/5}$. For products of local polynomials invariant under independent common color rotations in the different patches the same moment comparison holds, with the Gaussian covariance evaluated at their actual displacements. No long connecting path between the patches is asserted to preserve the colored estimate. This includes the case $K=0$.

## 2. Work in the shifted frame

Use the definitions and proofs in Sections 2–3 of the quarter-power curvature calculation, changing $T$ as above. The only straight-run assertion there requiring $T^3\le B$ is (6). It now follows from (6) of the binary run estimate since $T\log^3 B=o(B)$. The estimates use the uniform rectangle moments of w-7d21, *The signed replica estimate XXXIV*, `ThermalTails.md` at `d972e7ff973b` on `ym-gear1-shell-7d21`. In particular all fixed $L^p$ estimates for $A,F,Q=F-dA$ are available at the present $T$. Use the smooth radial definition on the full space. All exceptional-event errors in the following are negligible to every fixed power of $B$ by the path estimates and polynomial bounds on the finite formulas.

We need a refinement of (8) in that calculation. Split the expected unsigned visits $p_{xe}$ by the spacing $d$ of the run containing the occurrence (assign the top coordinate paths spacing $T$). Put
\[
       p^\#_{xe}=\sum_d\sqrt d\,p^d_{xe},\qquad
       L^\#(f,e)=\mathbf1_{f=e}+p^\#_{ye}+p^\#_{ze},
                         \quad f=(y,z).
\]
Write $s_{xe}$ for signed expected visits, $a_f=A_f/\sqrt B$, and $X_{e,b}$ for left rotation at $e$ with color $b$ expressed via the base frame. Then
\[
 \begin{split}
 X_{e,b} h_x&=s_{xe} b h_x+O_{L^p}(B^{-1/2}p^\#_{xe}),\\
 X_{e,b} a_f&=(\mathbf1_{e=f}+s_{ye}-s_{ze})b
                      +O_{L^p}(B^{-1/2}L^\#(f,e)),\\
 \|\operatorname{div}X_{e,b}\|_p&\le C_p B^{-1/2}p^\#_{x_e e}
 \end{split}
 \tag{2}
\]
with $x_e$ the base of $e$.

Indeed for each differentiated occurrence at spacing $d$, fix the run at that stage and the later suffix, and **average the earlier prefix first**. The contribution has an earlier factor $H_w=|H_w|h_w$ at a spacing-$2d$ vertex $w$ (or the identity at the initial root). This grouping is valid occurrence by occurrence in the product rule, including when some earlier run also traverses the same edge. In the inherited frames all remaining partial runs and suffix products differ from 1 by $O_{L^p}(\sqrt{d/B})$, by the segment estimate and dyadic summation. A reversed insertion uses the stored base **after** traversing the reversed link. Thus the leading derivative of the unnormalized product for that occurrence is $\pm |H_w| b h_x$. Both $1-|H_w|$ and $1-|H_x|$ are $O_{L^p}(T/B)$ as in the product estimate, at most $O_{L^p}(\sqrt{d/B})$. Replace the length by $|H_x|$ and differentiate the smooth radial normalization using equivariance. This proves the first line. The second and third follow by the same product rule and vanishing bracket trace as in the quarter-power proof. We will also use the deterministic bound $|X_{e,b}a_f|\le C L(f,e)$ with unsigned visits without the $\sqrt d$ weights.

For a uniform shift $\omega$ of the interpolation grid and any ball of radius $r\ge1$,
\[
 \mathbb E_\omega\sum_{e\in B_r(y)}p^\#_{xe}\le C r^{3/2},
       \qquad
 \mathbb E_\omega\sum_{e\in B_r(y)}p_{xe}\le C r .
 \tag{3}
\]
As before, sum $\min(d,r)\min(1,(r/d)^3)$ over dyadic $d$ with or without the additional factor $\sqrt d$. The grid-line condition applies regardless of the choice among runs. In particular the average of a single $p^\#_{xe}$ is bounded uniformly.

## 3. Three corrections

Take a deterministic colored face test $\phi$ of sup norm at most $C/R^2$ and first unit differences at most $C/R^3$, supported within distance $C R$ of a center $x_0$ as in Section 1. The proof works for a bounded sum of such tests by linearity. Write
\[
      Z=\langle F,\phi\rangle,\qquad
              \sigma^2=\langle\phi,\Pi\phi\rangle .
\]
Use $\mathcal D(v,w)=d v+d_2^*w$ and $\mathcal K=(d^*,d_2)\Delta^{-1}$ on the infinite lattice, with $\mathcal D\mathcal K=I$ and difference bounds $C_j(1+|x|)^{-3-j}$ on $\mathcal K$. For $g=(v,w)$ let $\partial_v=B^{-1/2}\sum_{e,b} v_e^b X_{e,b}$. The local identity (10) of the quarter-power calculation gives
\[
 \partial_v(BS)=\langle F,\mathcal D g+\mathfrak B(a,g)\rangle+\mathcal E,
               \qquad \|\mathcal E\|_p\le C_p B^{-1}\sum_x\|g_x\|_{2p}.
 \tag{4}
\]
The map $\mathfrak B$ is a finite sum of color cross products of bounded translates of $a$ with components of $g$. This identity uses the product derivatives on squares and the cyclic three-link word identity on cubes, so does not require $F$ to be exactly closed.

Take fixed smooth nested cutoffs $\chi_i$, $0\le i\le3$, centered at 0, equal to one on the sup ball of radius $(2i+1)T/20$, vanishing outside $(2i+2)T/20$, with order-$j$ differences bounded by $C_j T^{-j}$. Put
\[
   b_0=\phi,\quad g_i=\chi_i\mathcal K b_i,\quad
   b_{i+1}=-\mathfrak B(a,g_i),\quad
             r_i=[\mathcal D,\chi_i]\mathcal K b_i .
\]
For $g=\sum_{i=0}^3 g_i$ the excess over $\phi$ in the pairing of (4) is exactly
$\sum_{i=0}^3 r_i-b_4$. The gaps between the cutoffs cover all bounded stencil translations at large $B$.

Let $H=\max(R,|x-x_0|)$ and $(a_0',a_1',a_2',a_3')=(3,5/2,3/2,1/2)$. The required bounds are
\[
 \begin{split}
 \|g_i(x)\|_p&\le C_p R^2 B^{-i/2} H^{-a_i'},\\
 \|\nabla^j r_i(x)\|_p&\le C_{p,j} R^2 B^{-i/2} T^{-a_i'-1-j}
                             \quad(0\le j\le2),\\
 \sum_x\|g_i(x)\|_p&\le C_p R^2 B^{-i/2} T^{4-a_i'} .
 \end{split}
 \tag{5}
\]
The first two directions are (11) of the quarter-power proof. In detail, $g_0$ uses the kernel bound and moving a difference onto $\phi$ on the central ball, giving $|\nabla g_0|\le C R^2/H^4$. For $g_1$ split into dyadic shells of input radius $L\ge R$. At $L\asymp H$ split further by distance $d'$ from $x$ and sum along the direction of each $A$ in $\mathfrak B$. The $O((d')^3)$ lines, partial sum bound $C_p\sqrt{d'}$ and coefficient with sup plus line variation $C (d')^{-3} R^2/(H^3\sqrt B)$ give $C_p\sqrt{d'}R^2/(H^3\sqrt B)$. For $L\ll H$ or $L\gg H$ use the radius $L$ for the line lengths, giving $C_p\sqrt L\, R^2/(\sqrt B\max(L,H)^3)$. Smooth partitions give the stated line variation by one difference. These geometric sums give the exponent $5/2$.

For each subsequent correction just convolve $(1+|x|)^{-3}$ with the preceding power, losing one power in $H$. Indeed for $1<a<4$ the shells inside $H/2$, comparable with $H$, and outside $2H$ cost at most $C_a H^{1-a}$ together for the convolution against $\max(R,|\cdot-x_0|)^{-a}$. The $r_i$ are on cutoff annuli at distance comparable to $T$ from their sources, so every extra difference on the kernel gains $1/T$ there, also in the line calculation. The cutoff commutator itself costs $1/T$. This proves (5).

### Score errors

The Taylor remainder in (4) costs at most $C_p R^2 T/B$ by (5) since $T/\sqrt B$ is small. The final $\langle F,b_4\rangle$ costs at most $C_p R^2 T^{7/2}/B^2$. The analogous absolute bound if one stops at $g_2$ is $C_p R^2 T^{5/2}/B^{3/2}$, which would grow at the endpoint.

In $\langle F,r_0\rangle$ split $F=d A+Q$. Use (5) and summation by parts on each link line in $\langle A,d^* r_0\rangle$ with the $\sqrt T$ bound on partial sums. For $Q$ use (1) of the signed product estimate with $H$ there comparable to $T$, since $r_0$ is deterministic. Thus
\[
         \|\langle F,r_0\rangle\|_p
          \le C_p\left(R^2 T^{-3/2}+R^{5/3}/\sqrt B\right).
 \tag{6}
\]
For $1\le i\le3$ move the curl onto $r_i$ in the linear term, then just use the absolute bounds on $A$ and $Q$ and Hölder, for cost
\[
        C_p R^2 B^{-i/2}
                  \big(T^{2-a_i'}+B^{-1/2}T^{3-a_i'}\big).
\]
All these bounds are $O_p(e_R)$ at the present $R,T$. In particular $R^2 T^{-3/2}$, $R^2 T/B$ and $R^2 T^{7/2}/B^2$ are all of order $R^2 B^{-3/5}$, at most $e_R$. Thus $\|\partial_v(BS)-Z\|_p\le C_p e_R$.

## 4. Divergence

All shift averages below are of **deterministic majorants** for the $L^p$ bounds, not claims of independence from the grid. Constants can depend on $p$. For the frame part in the divergence, use the last bound of (2), the single-edge average of $p^\#$ and (5). The cost after shift averaging is at most
\[
                       C_p B^{-1}\sum_{i=0}^3 R^2 B^{-i/2} T^{4-a_i'}
                       \le C_p R^2 T/B .
 \tag{7}
\]

For the derivatives of the coefficients, expand by the product rule through the iterates. Classify a term by the number $l$ of $\mathcal K$ kernels outside the differentiated $a$, including the adjacent kernel. For a contribution from $g_i$ this ranges from 1 to $i$. The undifferentiated inner direction is $g_{i-l}$. The absolute convolution of $l$ kernels is bounded by $C_l(1+|x|)^{l-4}$, $1\le l\le3$, by the same shell estimate as in (5). Bounded translates are harmless.

* If $l=1$, the leading scalar in the middle line of (2) has **zero trace** in the divergence. Indeed the remaining color map of the differentiated factor is cross product with a fixed vector at the point, and all exterior kernels and cutoffs act identically on each color. This applies also when that vector is a random earlier direction. Only the current product-rule term is being differentiated. The error uses $B^{-1/2}L^\#$ in (2), and the convolution against $L^\#$ is bounded in shift average by $\sum_r C r^{-3}r^{3/2}$ from (3), over dyadic $r\ge1$. Including $B^{-1/2}$ from $\partial_v$ gives $C_p B^{-1}$ times the sum bound of (5) for $g_{i-1}$.
* If $l=2,3$, use just $C L(f,e)$ and the bounds on each of the $l-1$ remaining exterior factors $a$. The shift-averaged kernel cost is $\sum_{r\lesssim T} C r^{l-4}r$ over dyadic radii. It is bounded for $l=2$ and at most $C\log(2T)$ for $l=3$. Thus the cost is at most $C_p B^{-l/2}$ times the sum bound for $g_{i-l}$, with one logarithm when $l=3$.

These estimates follow by fixing the differentiated source, summing over the differentiated link at the outer end, and applying Hölder to undifferentiated random factors before using (5). For example $l=2,i=2$ costs $C_p R^2 T/B$, and $l=3,i=3$ costs $C_p R^2 T\log(2T)/B^{3/2}$. Together with (7) they bound the divergence by $C_p e_R$ in the indicated averaged-majorant sense. Using the coarser $\sqrt{T/B}$ prefix error in the first case would give $R^2 T^{3/2}/B$ at $i=1$, too large at the endpoint. Taking the scalar trace to vanish through two cross products would also be invalid.

## 5. Differentiating the target

First differentiate each face holding its conjugating frame fixed. The contribution of $v_0$, the link part of $g_0$, is the ordinary curl $d v_0=\Pi\phi$ on the test supports, up to $L^p$ error at most $C_p/(R\sqrt B)$ per face by the local product rule. The leading pairing is $\sigma^2$. The higher directions cost at most
\[
                  C_p R^2\sum_{i=1}^3 B^{-i/2} R^{2-a_i'}
\]
by (5), including for a finite sum of separated masks. These costs and $C_p R/\sqrt B$ are $O_p(e_R)$.

For the derivative of the conjugation on a face, the angular velocity multiplies the **scaled** $F$. For $i\ge1$ we may use the unsigned path estimate (3) and the envelope of $v_i$ in (5). The shift-averaged bound on the total pairing from $g_i$ is
\[
        C_p R^4 B^{-(i+1)/2}
          \begin{cases}
           R^{1-a_i'}, & a_i'>1,\\
           T^{1-a_i'}, & a_i'<1 .
          \end{cases}
 \tag{8}
\]
Indeed sum the path loads over dyadic balls centered at the source center, starting at $R$, then multiply by the $O(R^2)$ mass of the test. All terms in (8) are $O_p(e_R)$.

### The leading change of frame requires a signed first difference

The same unsigned argument at $i=0$ would cost $C_p R^2/\sqrt B$. Instead put
\[
                      \lambda_x=\sum_f s_{xf} (v_0)_f .
\]
By the first line of (2), or the weaker earlier prefix bound, the leading frame change in $F$ is $B^{-1/2}[\lambda_x,F_x]$. Its error after pairing costs at most $C_p R^2\sqrt T/B$ by (3) and the $v_0$ envelope. In particular $\mathbb E_\omega|\lambda_x|\le C$ uniformly, by summing $R^2 H^{-3}$ against the $O(H)$ expected path mass out to radius $H$ from the source center.

We claim the deterministic bound
\[
                    |\lambda_{x+e_j}-\lambda_x|\le C\log(2R)/R .
 \tag{9}
\]
The signed path difference at spacing $d$ comes from a difference of rounding laws of total variation at most $1/d$, as in Section 2 of the signed product estimate, including the analogous top-path difference. An individual stage uses boundedly many runs of length $O(d)$. The absolute sum of the envelope of $v_0$ along a run is at most $C\min(d/R,1)$ by the sup bound and summability of the radial power on a line. Multiply by $C/d$ and sum over dyadic $d$. This proves (9) even for a mask centered elsewhere.

Move the bracket onto the deterministic test, then split $F=dA+Q$. The shift-averaged $\ell^1$ bound on the new coefficient before the factor $B^{-1/2}$ is $C R^2$, and that on its first differences is $C R\log(2R)$ by (9) and the smooth test hypothesis. Thus moving $d$ onto the coefficient costs at most $C_p R\log(2R)/\sqrt B$ and the local $Q$ bound costs $C_p R^2/B$. These are at most $C_p e_R$. This proves the differentiated test estimate, with no assumption of global gauge smoothness.

## 6. Completing the comparison

Choose a fixed grid shift achieving the average bound on the sum of the deterministic majorants used in Sections 4–5. For a fixed finite set of masks one may use a single shift for all bounded linear combinations by summing the majorants over the finitely many masks and pairs of masks. This works since the corrected directions are linear in the test and its differentiated pairing is quadratic. All $p$-dependence in the majorants is in their multiplicative constants. Thus
\[
 \|\partial_v(BS)-Z\|_p+\|\operatorname{div}\partial_v\|_p+
                   \|\partial_v Z-\sigma^2\|_p\le C_p e_R .
 \tag{10}
\]
Haar integration by parts yields (16) of the quarter-power proof with $e_R$ in place of $\varepsilon_R$. For clarity, using the test $Z^{2k-1}$ and Hölder bounds the $2k$-th moment by $C_k(1+\|Z\|_{2k}^{2k-1})$, since $e_R\le1$ and $\sigma^2\le C$. Then the fixed moment recursion differs from the Gaussian recursion by $O_k(e_R)$. For $e^{itZ}$ the Gaussian differential equation has residual bounded by $C e_R(1+|t|)$. Integrating from zero uses a decaying factor of modulus at most one, so gives the stated characteristic error. Polarize to obtain joint moments.

To pass to the actual compact hierarchy apply (4) of the binary estimate. The incoming centered mask at stride $R$ satisfies the test bounds by the one-dimensional masks in the quarter-power proof. Replace $d A$ there by $F$ using the second estimate in (1) of the signed product proof with $H=R$ and mass $O(R^2)$. This costs $C_p e_R$. The propagated nonlinear cost $C_p R\log(2R)/\sqrt B$ is also at most $C_p e_R$. The moment replacement of the innovations goes through exactly as in the last section of the quarter-power proof, now with one-link errors $O_p(n/B)$ at input stride $n$ by (2) of the binary estimate. In detail, for a scalar sum of coefficient norm $L_j$ at that stage, each term of multiplicity at least two at every appearing independent link sums with absolute coefficient at most $C_k L_j^k$ in degree $k$. Telescope the conditional moment differences, then use Hölder and the preceding moment bounds with $L_j^2\le C4^{-(K-1-j)}$. Replacing last to first costs $O_k(R/B)$. The characteristic estimate follows from the conditional product bound there.

For a single bounded patch a common rotation by its auxiliary root frame preserves the joint law on the unit event by gauge invariance and equality of the color orbits. For separated patches the stated polynomial tests are unchanged by each of their local root rotations separately. This explains the scope of Section 1 without having to bound products of many terminal links between distant centers. Finally $|1-V_p|^2-|\operatorname{Im}V_p|^2=|1-V_p|^4/4$ and (2) of the binary estimate give a cost $O_p(R^2/B)$ after multiplication by $B$. The calibrated two-copy assertion follows by the same Schwartz integration and schedule comparison as (2) of the quarter-power proof.

`three_tenths_checks.py` checks 30 power comparisons by rational arithmetic, including the critical balances, and tests what goes wrong with fewer corrections, unsigned frame bounds and premature normalization. It also checks a finite model of the cutoff commutators and the final residual. The statement concerns leading moments and characteristic functions. At the endpoint $e_R$ can be order one. The result gives no $1/B$ relative expansion, signed beta-function prefix control, or physical-scale non-collapse.
