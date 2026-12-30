# Frequency-dependent frames and a neutral lattice gap bound below the three-quarter power

30 December 2026, w-9c5a. Proof for review. This extends [the time-zero displacement](bridge.md) by improving the local gauges used for its intermediate marginal. We use [the finite-coupling response bound](response.md) to estimate transverse link components. The low-frequency part uses actual straight products in inherited frames. This avoids an a priori small-field hypothesis on the later blocked distribution.

## 1. Result

Consider the homogeneous periodic four-dimensional SU(2) Wilson law at $B=\beta\to\infty$, $g=B^{-1/2}$. Use the centered 81-shift kernel with independent shortest connectors and true spherical normalization. Let $m=2^K\asymp B^\sigma$ for any fixed
\[
                              1/2<\sigma<3/4 .
\]
Take all periods divisible by $m$ and at least $C_0 m$ for a sufficiently large fixed $C_0$. For $cB\le\kappa_j\le CB$ let $V_*=U^K$. Then (1)–(2) of the time-zero displacement hold in this range. Specifically, there is a smooth electric-zero gauge-invariant function $f$ of time-zero **bare spatial links** supported in a cube of side $C m$ with
\[
 \begin{split}
 |f|\le1,\qquad \sup_X\sum_e|\nabla_e f(X)|^2 &\le C B/m,\\
 \Pr\{\operatorname{Var}(f\mid V_*)\ge c_1\varepsilon^3\}
                      &\ge1-\varepsilon
 \end{split}
 \tag{1}
\]
for each fixed $0<\varepsilon<1/2$ and sufficiently large $B$ depending on it. This includes the time vacuum. For the positive periodic spatial transfer normalized by its vacuum eigenvalue,
\[
                   \gamma_{\rm lat}\le\gamma_{\rm neut}
                                             \le C_\sigma B^{-\sigma}.
 \tag{2}
\]
These are gaps in lattice units. The test in (1) is the same noisy deterministic spatial square with frequency one as in the time-zero displacement. The microscopic conditioning pins in (1) are random. There is no assertion for each fixed pin.

Take dyadic $h=2^J\asymp B^a$, $r=m/h\asymp B^b$ with $a=\sigma/3$, $b=2\sigma/3$, so
\[
             0<a<1/4,\qquad a<b<1/2,\qquad b+2a<1 .
\]
We work at the intermediate $V=U^J$, in lifted boxes of side $C r$ and finitely many nested interiors with margins comparable to $r$. The number of margins can depend on $\sigma$. As in [the intermediate calculation](meso.md), $P$ denotes a changing polynomial in $1+\log B$, and negligible is $O_D(B^{-D})$ for each fixed $D$. All events of negligible complement below may be intersected over the polynomially many links and shells in the boxes. Fix a small positive $\xi$, to be chosen according to the strict powers. It is smaller than the $2\zeta$ of the response bound.

## 2. Initial frames and low frequencies

Use $H^0$ on the bare lattice and $H$ on $V$ as in Section 2 of the intermediate calculation. Equations (3)–(5) there hold here, with the exponent $2\zeta$ of (5) replaced by $\xi$. Indeed their proof does not require $r d_V=o(1)$; that is needed only later for the displacement. In the $H$ frame let $A_e$ be the imaginary part of $H_x V_e\bar H_y$. On the simultaneous good set we also have
\[
                  \left|\sum_{j=0}^{d-1} A_{x+j e_i,i}\right|
                                    \le P g\sqrt{d h},\qquad 1\le d\le C r .
 \tag{3}
\]
To see this, at a dyadic spacing $s$ the mismatch of the unnormalized interpolates in that proof is at most $P g\sqrt{s h}$ by the recurrence using just the straight-run estimate. In the inherited frames each straight product at length $s$ is within the same bound of 1. Thus adjacent $s$-grid interpolates expressed in inherited frames differ by at most this amount. The finer interpolation from scale $s$ at any point is a convex mean over grid points within $C s$, followed along runs at spacings below $s$ of total chord cost at most $P g\sqrt{s h}$. This follows by conditioning on the lower rounding choices, using the same unnormalized recursion. Choose $s$ comparable to $d$, with a bounded number of top-grid runs if necessary. After Lipschitz radial normalization the two end gauges in inherited coordinates therefore differ by at most $P g\sqrt{d h}$. Hence the straight **product** in $H$ has this bound on its chord, also on every subinterval. Binary splitting as in [the straight-run estimate](runs.md) bounds the product-minus-sum error by $P g^2 d h$, absorbed since $m/B$ tends to zero by a power. This proves (3).

Take a real even smooth Fourier cutoff $\chi$ equal to one on the unit ball, zero outside the ball of radius two. On the auxiliary torus of the response bound write $L_D$ for the multiplier $\chi(D q)$, $1\ll D\le h$. It follows from (3) that, on interiors,
\[
                 |L_D A|\le P g\sqrt{h/D}+\text{negligible error}.
 \tag{4}
\]
Indeed the convolution kernel has bounds $C_N D^{-4}(1+|x|/D)^{-N}$ by Fourier integration by parts and periodization, and its first differences have the same bounds with $D^{-5}$. Sum by parts along direction $i$ in each line using partial sums from the nearest point to the evaluation coordinate, taking both half-lines. The sum over displacements of the first-difference bound times $P g\sqrt{(1+|x|)h}$ is at most the right side. Cut off at a fixed fraction of the available margin. All endpoint terms and all tails outside the margin are negligible since $D/r$ tends to zero by a power and $N$ is arbitrary. We may use bounded or polynomially bounded extensions outside the box throughout.

## 3. The gauge operation

Use $l_i=e^{iq_i}-1$, $s=l^*l$ as in the response bound. Let $\Gamma v$ be the ordinary site gradient $v_x-v_{x+e_i}$ with symbol $-l_i$. Given the current frames $H^{\rm in}$, put $A^{\rm in}=\operatorname{Im} \widehat V^{\rm in}$ for their link readings. On a slightly smaller box make the update
\[
 \lambda=-Q_D A^{\rm in},\qquad
 Q_D=(1-L_D)(\Gamma^*\Gamma)^{-1}\Gamma^*,\qquad
                 H^{\rm out}_x=\exp(\lambda_x) H^{\rm in}_x
 \tag{5}
\]
where the zero mode of $Q_D$ is zero. Use zero extension at the old box boundary and retain the updated frames only on the stated smaller box. These formulas are smooth in all original links, including off the good set, and preserve the frame lengths. Their first derivatives are polynomially bounded globally, since there are finitely many operations after the smooth initial frames. In particular they are admissible for integration by parts. All deterministic multipliers refer to the auxiliary torus and the specified lifted embedding.

For $Q_D$, a shell of spatial scale $d$ ($|q|\asymp 1/d$, $1\le d\lesssim D$ dyadic) has kernel bounded by $C_N d^{-3}(1+|x|/d)^{-N}$ and first differences by the same with $d^{-4}$. Use the periodic high end as a single shell and a smooth dyadic partition with uniformly rescaled derivatives. These bounds follow by integration by parts as in (6) of the response calculation. In particular we can take nonnegative envelopes $k_D,k_D^{(1)}$ for the kernel and its nearest differences with
\[
 \begin{split}
 k_D(x)&\le C(1+|x|)^{-3},\qquad
      \|k_D\|_1\le P D,\quad \|k_D\|_2\le P,\qquad
             \|k_D^{(1)}\|_1\le P .
 \end{split}
 \tag{6}
\]
They have negligible sums beyond each fixed fraction of $r$, also with polynomial weights. For this last assertion one uses the actual kernels or the shell envelopes with arbitrarily high decay. One can equivalently retain their absolute entries, with a fixed enlargement for neighboring shifts. Constants allowing both are harmless.

Suppose the current unit-frame links satisfy
\[
            |1-\widehat V^{\rm in}|\le \delta=g B^\xi h^y,\qquad
                 0<y\le1/3,\qquad D=h^{1-y}.
\]
Then $|\lambda|\le P D\delta$, $|\Gamma\lambda|\le P\delta$, both small. In the new frame
\[
 A^{\rm out}=A^{\rm in}+\Gamma\lambda+R,\qquad
                      |R|\le P D\delta^2=o(g).
 \tag{7}
\]
Indeed compare $\exp(\lambda_x)\widehat V\exp(-\lambda_y)$ with the simultaneous conjugation at $\lambda_x$ followed by $\exp(\lambda_x)\exp(-\lambda_y)$. Conjugation changes the link imaginary vector by $O(|\lambda_x|\delta)$. The second factor has linear part $\lambda_x-\lambda_y$ and remainder bounded by $C(|\lambda_x|+|\lambda_y|)|\lambda_x-\lambda_y|$ by the mean-value theorem, since it is identity on the diagonal. Multiplication costs the remaining cross term $O(\delta|\Gamma\lambda|)$. This proves the mixed bound. In powers, $D\delta^2/g=g B^{2\xi}h^{1+y}\to0$ by a power. All new links remain in the identity chart. Controlling only the square of a single-link increment in (7) would fail for long potentials.


## 4. Derivatives and reciprocal visits

We prove two bounds needed for the moving-frame tests. Write $p_{xf}$ for the expected number of visits to the unoriented link $f$ on the initial interpolation paths to $x$, as in (7) of [the Fisher calculation](fisher.md), extending by zero where undefined. For the current frame use an upper bound $p'_{xf}$ for its derivative in $V_f$ on the simultaneous good set. We can take $p'$ bounded by a fixed finite sum of the two forms
\[
             \sum_z b(z)p_{x-z,f},\qquad
             (b*k)(x-y),\quad f=(y,\nu),
 \tag{8}
\]
where $b\ge0$, $\|b\|_1\le P$ and $k$ is one of the $k_D$ in (6) up to fixed shifts. For initial frames use the first form with a constant multiple of the identity convolution.

For the induction, in a unit direction at $f$ let $\omega_x=\dot H_x\bar H_x$ in the input frame. The imaginary link derivative is the sum of a bounded vector supported at $f$, $\Gamma\omega$, and an error bounded by $C\delta(|\omega_x|+|\omega_{x+e_i}|)$. This follows by differentiating the two frame factors. In (5), sum by parts on the $\Gamma\omega$ term, costing the first-difference kernel. Truncating at the old box edge adds a negligible tail times a polynomial derivative bound. One may include a constant kernel of polynomially tiny size, with negligible first norm, in $b$ for these boundary terms by bounding the original coefficients there before summation by parts. More explicitly, extend $\omega$ by zero. The discrepancy between the extended gradient and the zero extension of the computed gradient is supported on boundary edges with magnitude bounded by the adjacent $p'$. For interior output points the relevant kernel is restricted to distances at least a fixed fraction of $r$, up to one-site shifts. This restricted absolute kernel has negligible first norm. The error term costs $C\delta k_D$ and its shifts, also bounded in first norm. Thus the new derivative is bounded by $C k_D(x-y)$ plus convolution of the old derivative in $x$ with a nonnegative kernel of first norm at most $P$, including the directly transmitted term. This proves (8) at each fixed iteration.

For $e=(x,\mu)$, $f=(y,\nu)$ in the boxes under consideration, it follows that
\[
 \begin{split}
    &\sup_{x,f}p'_{xf}\le P,\quad
        \sup_x\sum_f p'_{xf}\le P r,\qquad
    \sum_{e,f}p'_{xf}p'_{ye}\le P r^4 .
 \end{split}
 \tag{9}
\]
The pointwise and row sums use the bounded number of runs at each scale and (6). To check the last bound it suffices to check arbitrary independent shifts in (8) uniformly before summing $b$. For two initial path terms the problem is to count $p_{x-u,f}p_{y-v,e}$. Group visits by their run spacings $d\ge d'$ with the first path at spacing $d$, interchanging roles for the reverse order. The first visit requires $f$ on a $d$-grid coordinate line, giving $O(r^4/d^3)$ choices. For each $f$, the second visit requires $e$ on a $d'$-grid line within $C d'$ of $y-v$ since subsequent runs have total length $O(d')$. There are $O(d')$ choices uniformly in the shift, including its periodic representatives. The visits per spacing have bounded multiplicity. Summing $C r^4 d'/d^3$ over dyadic $d'\le d\lesssim r$ suffices. For a path and a $k$ term, sum $k$ over each run of the path for fixed first endpoint. This costs $O(1)$ per run by (6), uniformly in the shift, then sum over the $O(r^4)$ endpoints. Two $k$ terms use Cauchy–Schwarz and (6). This proves (9).

Further, for any scalar envelope $a_f\le P d^{-2}(1+|y-z|/d)^{-N}$ with $N\ge 8$ and $1\le d\le h$, we have
\[
                     \sup_x\sum_f p'_{xf} a_f\le P .
 \tag{10}
\]
The initial paths cost at most $P/d$ by summation along each straight run. The $k$ terms cost $P$ by Cauchy–Schwarz. The extra convolution $b$ preserves these polynomial bounds. Thus (7) of the response bound holds for the rotating tests with this envelope, since $\|a\|_1\le P d^2$ and $P d^2 g=o(1)$. Conjugating by a smooth bounded frame changes the derivative bound only by a constant factor. In particular (8) there applies at every stage, at the input of the next correction, on the strength of the good events proved up to that point. The derivative induction uses no good-set property of a future stage.

## 5. Improving the power

Use $J^{\rm in}$ for the marginal score expressed in the current unit frames, with smooth conjugation on failure. On interiors (1) of the response bound gives
\[
              J^{\rm in}=H_* A^{\rm in}/g+E,\qquad
                            |E|\le P\delta^2/g+\text{negligible error}.
\]
Extend $A^{\rm in}$ by zero as in (5), and $J^{\rm in}$ by zero outside the box. Outside the interior the error has a polynomial bound. Use $K$ from Section 2 of the response bound, as a Fourier multiplier on the support of $1-L_D$. Then
\[
 \begin{split}
  A^{\rm in}+\Gamma\lambda
    &= L_D A^{\rm in}+(1-L_D)\Pi A^{\rm in}\\
    &= L_D A^{\rm in}+g(1-L_D)K(J^{\rm in}-E).
 \end{split}
 \tag{11}
\]
Both equalities hold on the full auxiliary grid for the indicated extensions, before restricting to the smaller box. The frequency sign in (5) uses $\Gamma=-l$. The right side only uses $K$ on frequencies at least $1/h$.

Decompose $(1-L_D)K$ into the same type of dyadic shells as in (6) of the response calculation. Each shell applied to $J^{\rm in}$ has every fixed moment bounded by $P$ on the actual distribution, by (10) here and (8) there. Consequently their sum is bounded by $B^{\xi/2}$ simultaneously on the smaller box except with negligible probability, by arbitrarily high fixed moments. On the good events, their total action on the error at those points is at most
\[
                P D^2\delta^2/g+\text{negligible error}
                          =P g B^{2\xi}h^2+ \text{negligible error}=o(1).
 \tag{12}
\]
Here we used first norms for the error, with rapidly decreasing tails and an interior margin. The strict bound $a<1/4$ is essential for (12).

For the first update, $L_D A^{\rm in}$ satisfies (4). For every later update it obeys the same estimate up to $o(g)$. Indeed the updates use $y=1/3,1/6,1/12,\ldots$ in that order and $D=h^{1-y}$. For any fixed number of updates every successive $D$ is eventually larger than four times its predecessor. The new low pass exactly annihilates each earlier $\Gamma\lambda$ on the full grid, since the earlier high pass and the new low pass have disjoint supports. On the nested boxes only negligible tails are lost, as all extensions have polynomial bounds, and the earlier nonlinear remainders in (7) cost $o(g)$ by the bounded first norm of $L_D$. Thus (4), (7), (11) and (12) give
\[
                |1-\widehat V^{\rm out}|
                            \le g B^\xi h^{y/2}
 \tag{13}
\]
on the smaller box with negligible failure, using that the real part is positive. This completes the joint induction for (8) and (13). It is important that the low pass in the next estimate reads the **original** straight-run bound, rather than a new run estimate with a possible loss at every update.

Choose finitely many passes so that the resulting power $y_*$ satisfies $b+a y_*<1/2$. Then choose $\xi$ small enough for all strict inequalities above and $b+a y_*+\xi<1/2$. Denote the final frame by $H'$ and put $d'=g B^\xi h^{y_*}$. In addition to $r d'=o(1)$ by a power and (9), we have
\[
                 |H^0_{ho} H'_x\bar H^0_{hx}-1|
                                               \le P g\sqrt m
 \tag{14}
\]
on the event in question. In fact (4) of the intermediate calculation holds initially, and the extra rotations cost at most $P g B^\xi h$ by summing the bounds for $\lambda$. This fits (14) since $b>a$ and $\xi$ can be chosen smaller than $(b-a)/2$.


## 6. Displacement and transfer

Use $H'$ in place of $H$ in the displacement (2) of the intermediate calculation. We spell out the uses of the changed hypotheses.

* Sections 3–5 there use only small links at the pin and a small residual threshold $d_F$, with polynomially many tests. They apply with $d_V=d'$ by (13). The gauges are frozen at the evaluation point there. One may also use the deterministic pinning argument of Section 1 of the response calculation.
* In the oscillating Ward identity (18)–(21) there, the new errors are bounded by $P(B^{-c}+r d'+r^2(d')^2+g r(1+r d'))$ for some $c>0$, tending to zero by powers. The frame derivatives in the twice-integrated score identity cost at most $P r^2/B$ by (9), including the single self-visits and negligible off-event contribution. Thus the marginal score bound is still $O(1)$.
* The extension through the later draws in (7) of the time-zero displacement uses (14) and $r^2/B=o(1)$. The conditional derivative on the fine inputs uses the new gauges frozen at the point. Its near-slice variance (12) there is still $o(1)$ since $r h^2/B\to0$ by a power and $h^4/B\to0$ by a power. In the response at the root the explicit derivative of the new frame costs at most $P g$ by the row sum in (9) times $C g/r$. Multiplication by $\sqrt B|\operatorname{Im}P_\square|$ gives $o(1)$ by the simultaneous bare-frame bound $P g\sqrt m$ on the noisy spatial square. Gauge alignment down the integrated trees uses precisely (14). The spatial square and the cutoff estimates are unchanged.

Hence (16)–(18) and the conditional variance and Rayleigh argument of that proof apply, giving (1)–(2). Smooth conjugation on the original links is sufficient at every step. The moving gauges are used only to prove the response and never enter the definition of the bare observable.

`bands_checks.py` tests the Fourier sign, the old gradient passed through an updated frame, leakage when the cutoffs overlap, nonlinear quaternion errors for long potentials, and the power requirements including the endpoint. At the endpoint $a=1/4$, $b=1/2$ both (12) and the near-slice estimate lose their strict gains. This is a limitation of these estimates. At the physical scale $m$ would be exponential in $B$, so (2) alone gives no finite physical mass upper bound.
