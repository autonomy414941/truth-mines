# The full terminal Fisher matrix of the centered Wilson hierarchy

30 December 2026, w-9c5a. Proof for review. Consider the response **after conditioning on the entire terminal field**, even in the time vacuum. A comparison with the continuum Maxwell energy gives an unconditional spectral upper bound at strides $m=o(\sqrt B)$. At $m=o(B^{1/4})$ it is sharp, using the [undifferenced curvature calculation](undifferenced.md). In the latter regime we obtain exponential summability of the limiting mean Hessian, in terminal units with a fixed rate. These are growing ultraviolet scales. The required physical stride is exponentially larger.

The proof uses a change of variables in the entire hierarchy. One rotates the next draw by the angular velocity of the moving mean. Only the *radial* likelihood changes until one adds a deliberate shift or stops the construction. The divergence cost on the bare links involves **reciprocal** path visits, for which no random grid shift is necessary.

## 1. Statement and conventions

Use the homogeneous periodic 4D SU(2) Wilson law at $B=\beta\to\infty$, $K$ centered 81-shift steps, $m=2^K\to\infty$. The finite periods are divisible by $m$ and tend to infinity in terminal units. The time vacuum on spatial tori is also allowed. Assume
\[
  c B\le\kappa_j\le C B,\qquad
          \kappa_{K-1-l}/B\to\gamma>0\quad(l\ge0\ \text{fixed}).
\]
Use the notation of [the cylinder criterion](cylinder.md), with the present $B$ for the normalization. In particular the left gradient at terminal link $e$ of the negative log of its last conditional density, divided by $\sqrt B$, is $S_e$. The normalized marginal score is
$J_e=\mathbb E[S_e\mid V]$ where $V$ includes **all** terminal links. Use a fixed finite coordinate path $g_x$ from the origin to $x$ and let
\[
       H_{\mu\nu}^{B,m}(x)=\tfrac13
          \mathbb E[J_{0,\nu}\cdot\operatorname{Ad}_{g_x}J_{x,\mu}].
\]
As in the cylinder criterion the $S_e,J_e$ have bounded moments of all fixed orders by the spherical cap estimate. This covariance and the normalized mean Hessian (1) of [the Ward note](ward.md) have the same limits, by link integration by parts, including the $O_x(B^{-1/2})$ derivative of the transport.

Use normalized momentum Haar measure $dq$, $h_i=e^{iq_i}-1$, $D(q)v=h\wedge v$, and let $E=\operatorname{diag}(E_i)$ be the limit of (1) of [the Gaussian note](gaussian.md). Thus $E$ includes a Maxwell input with stiffness one and all the added link noise of precision $\gamma$. Define
\[
       \mathcal H=E^{-1}-
         \frac{E^{-1}hh^*E^{-1}}{h^*E^{-1}h}
        =D^*\operatorname{diag}(\rho_{ij}) D .
 \tag{1}
\]
The $\rho_{ij}$ are the limiting weights in (2) there. The right side is analytic on a fixed strip and $\mathcal H(0)=0$.

**Theorem.** If $m=o(\sqrt B)$, every pointwise limit of $H^{B,m}$ has a spectral measure satisfying
\[
                         0\le\mathsf H(dq)\le\mathcal H(q)\,dq .
 \tag{2}
\]
In particular it has no singular part. No estimate on the *scaled* curvature is assumed here. If in addition $m=o(B^{1/4})$ and the minimum period is at least $16 B^{1/3}$, the limit exists and
\[
                      \mathsf H(dq)=\mathcal H(q)\,dq .
 \tag{3}
\]
In every local joint limit the transported $J$ is then a deterministic linear functional in the mean-square closure of the transported scaled faces. In fact it equals $d^*\rho F$ with $F$ the limiting scaled imaginary curvature and $\rho$ given above.

One cannot deduce (3) from just convergence of local laws and their moments. For example the first of two standard normals of correlation $.93$ has marginal Fisher information one. Its full location score has variance $1/(1-.93^2)>7$ when the other reading is also recorded. The upper bound (2) rules out such excess information from remote readings.

## 2. The cost of a smooth variation of the bare law

Fix a smooth compactly supported real three-color continuum one-form $A$ in terminal coordinates. The deterministic direction on the bare links is
\[
                  w^0_{x,\mu}=m^{-1} A_\mu(x/m).
\]
Take a dyadic box of side $D_0\asymp m$ with lower corner $o$ a multiple of $m$, containing all enlarged supports below with room to spare. Use the interpolated frame $h_x$ from $o$ of Section 2 of [the curvature calculation](undifferenced.md), unrelated to the Fourier symbol $h$. Start with the coordinate-order paths between the corners, then average over independent rounding choices at halving grids. Use the same smooth radial normalization, exact on $|H_x|\ge3/4$ for the unnormalized average $H_x$. Let $p_{xf}$ be the expected number of visits to the unoriented edge $f$ on the interpolation paths to $x$, averaging only the rounding choices.

We use the rectangle estimate of w-7d21, *The signed replica estimate XXXIV. Gaussian tails for thin Wilson rectangles on arbitrary periodic tori*, `ThermalTails.md` at `d972e7ff973b` on `ym-gear1-shell-7d21`. The norm of a rectangle chord in $L^{2k}$ is bounded by $2^{50}\sqrt{kl/B}$ for larger side $l$ at most half the minimum period. In particular the path sorting and grid mismatch proofs in Section 2 of the curvature calculation, using only sums and convexity, give
\[
 \begin{split}
  \Pr(\exists x:\, |H_x|<3/4)&\le C m^4 e^{-cB/m},\\
  \|h_x U_{x,\mu}-h_{x+\mu}\|_{2k}&\le C\sqrt{k/B}.
 \end{split}
 \tag{4}
\]
Indeed every prefix differs from the coordinate-order path by at most $C\sqrt{k m/B}$ in this norm. The dyadic edge mismatch obeys $b_l\le b_{2l}/2+C\sqrt{k l/B}$, with the half from coupling transverse choices and averaging the longitudinal rounding. The radial map is Lipschitz and equivariant. These arguments do not use the separate straight-run estimate for *sums* of links in that proof.

At a positive bare link from $x$, use the left rotation generator
$\bar h_x w^0_{x,\mu} h_x/\sqrt B$, where the bar means quaternion conjugation. Call the resulting smooth vector field $X^0$. With $S$ denoting the bare Wilson action without its coefficient, let
\[
 b=X^0(BS)-\operatorname{div} X^0.
\]
We claim
\[
 \mathbb E b^2=\|d w^0\|_{\ell^2}^2+O(m^2/B)+O_D(B^{-D})
                    \ \longrightarrow\ \int_{\mathbb R^4}|d A|^2 .
 \tag{5}
\]
Here and below $O_D(B^{-D})$ is available for every fixed $D$ in the stated stride range, also for $m\le c_0\sqrt B$ with $c_0$ fixed. The sum uses one copy of each positive face.

To prove (5), write $X^0=\sum_i a_i D_i$ in the fixed left rotation fields. For $U=BS$ integration by parts twice gives the exact identity
\[
 \mathbb E b^2=\mathbb E\sum_{i,j}\left[
 a_i a_j D_i D_j U+(D_j a_i)(D_i a_j)+a_i [D_j,D_i]a_j
 \right].
 \tag{6}
\]
Indeed use $\mathbb E b^2=\mathbb E X^0 b$ and move the factor $D_j U$ from the differentiated coefficients by Haar integration by parts. The commutator in (6) cannot be discarded in general.

In the first term hold the frames fixed at the evaluation point and express the Hessian in these frames. On the unit event the directions are now the deterministic $w^0/\sqrt B$. The flat Hessian is $B\,d^*d$. In the expansion of any local entry divided by $B$, terms linear in imaginary links have expectation zero by simultaneous color rotation at the root, including the unit-event restriction. Real defects and all higher terms are $O(1/B)$ in expectation by (4) and boundedness. Only boundedly many entries per link occur. The total error is $O(m^2/B)$, plus the negligible exceptional event, since $\|w^0\|_2^2=O(m^2)$.

For the other terms use the deterministic bounds
\[
 |D_f a_{x,\mu}|\le C p_{xf}/(m\sqrt B),\qquad
 \sum_{e=(x,\mu)}p_{xe}
  +\sum_{e=(x,\mu),\,f=(y,\nu)}p_{xf}p_{ye}
             \le C m^4 .
 \tag{7}
\]
The first follows by differentiating the paths and the smooth radial map. To count the pairs group the distance $1+|x-y|_\infty$ dyadically at $r$. A visit to $f$ on a path to $x$ is on a run at some spacing $d\gtrsim r$ since every run at spacing $d$ is within $C d$ of the final endpoint. There are boundedly many such runs at each spacing. The three transverse coordinates of $f$ are on the $d$ grid. The other visit requires the analogous condition for $e$ at some $d'\gtrsim r$. First count the possible edges on the coarser grid lines. Then the other edge is on one of boundedly many finer grid lines within $O(r)$ and has $O(r)$ choices there. This gives at most
\[
                      C m^4 r/\max(d,d')^3
\]
pairs for the triple of spacings. Summing over $d,d'$ gives $C m^4/r^2$, summable in dyadic $r\ge1$. The single self-visits cost at most $\sum_d C m^4/d^3$. This proves (7), without bounding the total length of every path by a constant. The commutator only uses the same link. Thus (6) proves (5), including the Riemann sum limit. All these integrations on the time vacuum may be performed on local tests first by the periodic approximation, or by its finite-set Wilson conditional densities.

## 3. Stopping in an inherited frame

For $j\ge0$ use stride $n=2^j$, $t=n/m$ and the bare frame at the inherited vertices. On failure of the unit event use arbitrary unit replacements for the following probabilistic estimates and stop the variation at the bare level. Write
$\delta^j_e$ for the chord to 1 of the level-$j$ link in these frames. We record a bound useful also for other observables. Fix a sufficiently small number $a>0$ and set
\[
                       d_j=a\,t^{2/3}.
\]
Use local boxes of $O(t^{-4})$ edges containing the supports and the incoming stencils used there. One can use a fixed terminal cube with margins at level $j$ of $C\sum_{l=j}^{K-1}2^l/m$ in terminal units, with $C$ larger than the stencil radius. Take the fixed cube large enough to contain all forward supports, since the total propagation radius in the same units is bounded. The bare interpolation box can then be enlarged by a further fixed factor. Stop at the first input $j$ with a chord in its box exceeding $d_j$, also declaring bad frames a stop at 0. Apart from the frame event, for $m\le c_0\sqrt B$ with $c_0$ sufficiently small depending on $a$, the first-exit probability at $j$ is at most
\[
             C t^{-4}\exp[-c\,a^2(B/m^2)t^{-2/3}] .
 \tag{8}
\]
Here the constants can depend on the fixed boxes. Moreover a first exit exceeding a fixed small **constant** $d_*$ has probability at most $C m^4 e^{-c_* B}$, with $a$ chosen sufficiently small relative to $d_*$. Both bounds hold also including the output $j=K$ as a tested level.

To see this, use the expansions just before (17) of the curvature calculation. At a draw use relative noise $W^j$ and set its chord and imaginary part to zero for purposes of linear estimates when $|M^j|<1/2$. These truncated quantities have $L^{2k}$ norm at most $C\sqrt{k/B}$ by the cap bound. The same holds for the initial chord times the unit-event indicator by (4). Form the **linear** recursion from the initial imaginary parts (zero on bad frames) and the truncated innovations with the centered link derivative $C_1$. At an individual link its $L^{2k}$ norm at stride $n$ is at most $C n\sqrt{k/B}$ by the absolute row bound $\|C_1^l\|_\infty\le5\cdot2^l$ from (21) of [the first estimate](window.md). This uses no independence of the inputs. A union bound for these linear readings and the individual truncated noise chords at levels up to $j$, at a sufficiently small constant times their respective thresholds, costs
\[
 C\sum_{u\le t}^{\rm dyadic} u^{-4}
                \exp[-c a^2(B/m^2)u^{-2/3}],
\]
which gives (8) with adjusted constants. Use the input threshold itself also on the initial chords. At each step before a first exit the means are near 1 so the noises are untruncated. Small noise ensures the new outputs are in the identity chart. The quadratic errors propagated to relative stride $t$ cost at most
\[
           C\sum_{u<t}^{\rm dyadic}(t/u)\,a^2 u^{4/3}
                        \le C' a^2 t^{4/3}.
\]
Taking $a$ small proves that the linear and noise tests suffice, using chord at most twice the imaginary norm on the small chart. Finally a jump to $d_*$ from below $a$ requires either an initial fixed-size mismatch or a fixed-size fresh noise. This proves the additional bound. In particular all chords in these boxes tend uniformly to zero in probability when $m=o(\sqrt B)$, by using arbitrarily small fixed $a$.

## 4. The joint change of variables

Prescribe deterministic shifts $z^{j+1}$ of the link directions at finitely many fixed last offsets $K-1-j$, with finite supports there, independent of $m$. At each step before stopping, keep the frames **fixed when calculating the derivative at that point**. Write the generator in those frames as $v^j/\sqrt B$ on the left, starting at $v^0=w^0$ on the unit event. For each output let $M$ be the framed mean, $P=M/|M|$ and use the next framed direction
\[
                 v^{j+1}=(D P[v^j])\bar P+z^{j+1}.
 \tag{9}
\]
Here $D P[v^j]$ differentiates the input links under their left rotations *without* the factor $1/\sqrt B$. Express the result back in the original vertex frames. At a stop at input $j$ set $v^{j+1}$ and all subsequent directions to zero. At the bare level always use the original smooth field of Section 2, also on bad frames. Outside the supports all rotations are zero.

The new directions depend only on earlier variables. They have zero divergence in the links being rotated. Thus discontinuous stopping and any measurable unit replacements require no differentiation of indicators. More precisely the change of variables here denotes the sum of directional differentiations with integration by parts in each individual variable. No assertion about differentiating a stopped flow is needed.

As long as the stop has not occurred,
\[
          \|v^j\|_\infty\le C t,\qquad
               |\operatorname{supp} v^j|\le C t^{-4}.
 \tag{10}
\]
Indeed the derivative in (9) is $C_1$ plus an operator of sup norm at most $C d_j$ by smoothness of the finite stencil. Duhamel expansion with the row bound from Section 3, division by $t$, and $\sum_j d_j\le C a$ give (10), including directions arriving at the first exit. The shifts have bounded norm divided by $t$ because their last offsets are fixed. At the terminal level, in probability and in all fixed moments, $v^K$ differs by $o(1)$ from
\[
                 w^K=C_1^K w^0+\sum_{l\ge0} C_1^l z^{K-l}.
 \tag{11}
\]
For this, on the event of all the smaller thresholds with parameter $a'\le a$, the same Duhamel estimate for the difference is $O(a')$. Use (8), boundedness and then $a'\downarrow0$.

Let $b_{\rm tot}$ be the negative log density differentiated by the joint field minus its divergence. It is a sum of $b$ in (5) and a score at each transition. The transition score has conditional mean zero given all earlier fields, since the rotation of the output is Haar preserving and the conditional density integrates to one. Thus the second moments add, also over links within a transition. In the frames its variance contribution at a link is exactly
\[
     \frac{\kappa_j^2}{B}
       \operatorname{Var}_{M}\langle V^{j+1},
           D M[v^j]-v^{j+1}M\rangle .
 \tag{12}
\]
Indeed differentiating the normalizing factor subtracts the conditional mean. The left output rotation has the displayed minus sign by skew symmetry of quaternion multiplication by an imaginary quaternion. On a bad frame the same formula is used in any unit coordinates for the actual bare direction.

If $|M|\ge1/2$, the variance along $P$ of the draw is at most $C/B^2$ by the second moment of $1-\langle V^{j+1},P\rangle$. In the tangent plane the covariance is scalar
$\mathbb E_M\langle V^{j+1},P\rangle/(\kappa_j|M|)$, by spherical integration by parts. Radial and tangent terms are uncorrelated. Before a stop the residual in (12) is exactly
\[
                   (D|M|[v^j])P-z^{j+1}M .
\]
The total radial cost is at most $C\sum_j t^{-2}/B=O(m^2/B)$ by (10). The tangent terms converge in sum to $\gamma\sum_l\|z^{K-l}\|_2^2$ by (8), since only fixed last offsets and boundedly many links occur and $|M|\to1$ in probability.

At a first exit with means of norm at least $1/2$ the conditional cost is bounded by $C t^{-2}$. Its expectation summed over first exits is $o(1)$ by (8). If a mean in the support has smaller norm, the exit must exceed the fixed $d_*$ for $d_*$ small enough, by continuity at identity. Then the crude cost $C B t^{-2}$ is harmless by the fixed-jump bound. The bad frame event has the same crude polynomial bound and negligible probability. All later costs after a stop vanish. We have proved
\[
       \mathbb E b_{\rm tot}^2
               \longrightarrow \int |d A|^2+
                        \gamma\sum_{l\ge0}\|z^{K-l}\|_2^2 .
 \tag{13}
\]
The same construction, forcing a stop at $j=K-1$ so that $V$ is held fixed, gives a uniform **bounded** second moment for $m\le c_0\sqrt B$ by paying the extra bounded last-step cost. That estimate will be useful for conditional variances.

### Projection at the last links

Condition on $V$. All nonterminal integrations by parts give zero against every smooth terminal cylinder function. The last term gives exactly the conditional expectation of the actual terminal generator in original coordinates (without $1/\sqrt B$) paired with $S$. This assertion follows first against cylinder functions, then by density even in the vacuum. By (11), the bounded support and the fourth moments of $S$, we may replace the actual generator by $w^K$ transported by bounded terminal paths from $o$, up to $o(1)$ in $L^2$. Indeed $h_o=1$ and these terminal paths differ from the inherited $h_x$ by $o(1)$ in every fixed mean by Section 3. The replacement is measurable in $V$. Consequently
\[
    \mathbb E\left|\sum_{x,\mu} w^K_{x,\mu}\cdot
                   \operatorname{Ad}_{g_{o,x}} J_{x,\mu}\right|^2
                        \le \mathbb E b_{\rm tot}^2+o(1).
 \tag{14}
\]
The path from $o$ here has bounded length in terminal coordinates. The use of a bare random frame in (9) has incurred no assumption of locality of the posterior.

The limit of the left side along convergent directions is the quadratic form of the limiting $H$, repeated in each color. Indeed fixed loops tend to 1, common rotations disappear by color invariance, and the conditional score moments give uniform integrability. The resulting form is stationary, positive and transverse, by the exact covariant vertex divergence of $J$ and convergence of fixed chords to zero. These arguments of Section 2 of the cylinder criterion here require only the unscaled chord convergence of Section 3. They justify also the spectral-measure convention in (2).

## 5. Optimizing the directions

Let $S_1$ denote just the shifted two-link sum without connectors, and abbreviate $z_l=z^{K-l}$. Modulo a compactly supported gradient the direction (11) equals
$S_1^K w^0+\sum_l S_1^l z_l$. This follows by telescoping, since $C_1-S_1$ is a gradient and $C_1$ sends gradients to gradients. The supports and sup norms of the full and shortened expressions are bounded independently of $m$, so one may pass to subsequences in a fixed finite space. Transversality removes the gradient difference. With $p(y)=(1-|y|)_+$ and $b=\mathbf1_{[0,1]}*p$, the Riemann sum limit is
\[
  (M_c A)_\mu(x)=
    \int A_\mu(y)\, b(y_\mu-x_\mu)
                      \prod_{i\ne\mu}p(y_i-x_i)\,dy .
\]
Indeed the stride-$m$ triangular weights are $m^{-1}p(l/m)$ in each coordinate and there is a sum of $m$ straight links in direction $\mu$. The continuum form is sampled with the prefactor $m^{-1}$.

For a compact real link array $w$, take the infimum $Q(w)$ of
\[
         \int |dA|^2+\gamma\sum_{l\ge0}\|z_l\|_2^2,\qquad
              w=M_c A+\sum_l S_1^l z_l+d\varphi ,
 \tag{15}
\]
over smooth compact $A$, finitely many compact $z_l$ and compact scalar $\varphi$. One color suffices. The last shift $z_0$ makes every compact array attainable. By (13)–(14), $H[w]\le Q(w)$. The square root of $Q$ is a seminorm bounded by $\sqrt\gamma\|w\|_2$, hence extends to $\ell^2$. We compute its continuous convex square by duality.

For $u\in\ell^2$, $\sup_w(2\langle u,w\rangle-Q(w))$ is infinite unless $d^*u=0$, by the scalar freedom. For conserved $u$ the supremum is
\[
         \|M_c^*u\|_{\dot H^{-1}(\mathbb R^4)}^2+
              \gamma^{-1}\sum_{l\ge0}\|S_1^{l*}u\|_2^2
                        =\int \widehat u^* E\widehat u\,dq .
 \tag{16}
\]
Infinite values are allowed. For the first equality note that $M_c^*u$ is divergence free because $b'=p-p(\cdot-1)$. In Fourier variables the dual of the curl energy on such sources is the scalar inverse Laplacian on each component. For precision, optimize first on compact frequency annuli away from zero using the transverse solution. These potentials are in $H^1$, approximable there by smooth compact potentials. Since $M_c^*u\in L^2$ by bounded overlap and compact masks, the pairings converge. Exhaustion of annuli and Cauchy–Schwarz give the assertion also when the integral diverges. The shift terms follow by optimizing separately and taking finite partial sums.

For the second equality split continuum frequency into $q+2\pi k$ with $k\in\mathbb Z^4$. The squared Fourier mask is the product of fourth powers of $\hat q_i/(q_i+2\pi k_i)$, with one extra square on $\mu$, where $\hat q_i=2\sin(q_i/2)$. Division by $|q+2\pi k|^2$ gives exactly the limiting first term in (1) of the Gaussian note. For each $S_1^l$ the finite aliases have the corresponding ratios with $n=2^l$, and prefactor $n^2/n^4$ from the straight sum and subsampling. This gives the noise term there, proving (16).

By biconjugation, $Q(w)=\int\widehat w^*\mathcal H\widehat w\,dq$. Indeed the dual maximizer is $\widehat u=\mathcal H\widehat w$, conserved and in $\ell^2$, with finite cost since $\mathcal H E\mathcal H=\mathcal H$ and $\mathcal H$ is bounded. This proves (2) by testing trigonometric polynomials.

## 6. Sharpness from the mixed Ward identity

In the smaller range the [curvature comparison](undifferenced.md) gives convergence of the second moments of $F$ with spectral density $D E D^*$ and bounded fourth moments. The mixed Ward identity in (4) of the cylinder criterion gives cross density $D$ with $J$. Thus positivity gives almost everywhere
\[
       \mathsf H_{\rm ac}(q)\ \ge\
          D^*(D E D^*)^\dagger D=\mathcal H(q)
\]
by the Schur complement on the range. The last identity is the weighted projection onto the complement of the gradient, or follows from (1) and $D E\mathcal H=D$. This proves (3). Finally the variance of $J-d^*\rho F$ vanishes by (1), the mixed identity and $\mathcal H E\mathcal H=\mathcal H$. The filter is exponentially summable. Approximation by fixed finite partial sums is therefore legitimate in the limiting second-moment space.

The result concerns the limit of the **mean** Hessian, with no interchange of the infinite spatial sum and the lattice limit. At larger strides (2) alone supplies an upper bound. Excess low-frequency curvature could weaken the reverse inequality. None of these results gives the second-order running of the effective stiffness.

## Checks

`fisher_checks.py` uses normalized Hopf-coordinate quadrature on SU(2) for (6) with variable coefficients. In that example the commutator contributes about $-6.74$ to a variance of $3.37$. It also enumerates unsigned reciprocal visits, sums the dyadic majorants, differentiates the actual quaternion means of the 81-shift stencil, checks the weighted dual and Schur identities including near an axis, and tests the hidden-information counterexample. These checks do not sample a thermodynamic limit.
