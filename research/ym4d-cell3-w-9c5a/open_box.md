# Arbitrary periodic sizes, exterior conditioning and neutral multiplicities

30 December 2026, w-9c5a. Proof for review. We localize [the three-quarter-power argument](bands.md) without changing the homogeneous Wilson law. A different radial test improves its conditional variance estimate. The resulting reciprocal bound holds also after observing the exterior of the bare spacetime box. This permits [packing the neutral tests](packing.md).

## 1. Result

Let $B=\beta\to\infty$ and $m=2^K\asymp B^\sigma$ for fixed $1/2<\sigma<3/4$. Use arbitrary homogeneous periodic 4D SU(2) Wilson tori with minimum period at least $C_0m$, or the time vacuum on such spatial tori. In particular the spatial periods may all be odd. Write $\mathcal B$ for the exterior bare links of a fixed box of side $C_1m$ about a specified origin, with $C_0$ sufficiently large compared with $C_1$. As interior links take those with both endpoints in that box. The constants can be chosen depending on the strict margins in $\sigma$ and the precision bounds below.

Optionally use the normalized centered 81-shift hierarchy through stride $m$, with $c B\le\kappa_j\le C B$, taking independent shortest connectors in the mean. Let $\mathcal G$ include $\mathcal B$ and the observation of the final links. Use the full final torus field if the periods permit, or the open-box field of Section 2. One may instead use any sub-sigma-field of this observation including just $\mathcal B$. There is a smooth real gauge-invariant electric-zero test $f$ supported on the bare spatial links at time zero in the box with
\[
     |f|\le1,\qquad \sup_X\sum_e|\nabla_e f(X)|^2\le C B/m,\qquad
        \mathbb E\frac{1}{\operatorname{Var}(f\mid\mathcal G)+1/m}\le C .
 \tag{1}
\]
In particular $\Pr\{\operatorname{Var}(f\mid\mathcal G)<s\}\le C(s+1/m)$. The final term of (1) is an average over **actual** pins and exteriors. It does not give a uniform lower bound over all prescribed pins.

The neutral lattice gap on these spatial sizes is at most $C/m$. More generally put $M=\prod_{i=1}^3\lfloor L_i/(C_2 m)\rfloor$ with a fixed integer $C_2>C_1+4$. For the positive Wilson transfer $T$ normalized by its vacuum eigenvalue,
\[
                     \log\operatorname{Tr}_0 T^t\ge c M e^{-Ct/m},
                                 \qquad t=1,2,\ldots .
 \tag{2}
\]
The trace is in the electric-zero sector including the vacuum. At least $M$ vacuum-orthogonal neutral energies are $\le C/m$, and for $0<p\le 1/4$, $H=pM$ sufficiently large, at least $\exp(cH\log(1/p))$ such energies are $\le CH/m$. In particular the lower bound for the neutral thermal defect in (2) of the packing calculation extends to these sizes and strides. No physical-scale upper bound on the gap follows.

## 2. Local hierarchy and pinned marginal

Use the terminology of [the intermediate calculation](meso.md), [the conditional slice calculation](bridge.md) and [the score estimate](response.md). Write $g=B^{-1/2}$, $h\asymp B^a$ dyadic and $r=m/h\asymp B^b$ with $a=\sigma/3$, $b=2\sigma/3$. Again $P$ denotes a polylogarithm, and negligible errors are smaller than any fixed inverse power of $B$. We give the localization details, since making a small box periodic in the Wilson law could change the response.

In lifted coordinates take a final box $Q_K=[-A,A]^4$ on the $m$-grid and $Q_j=2Q_{j+1}+[-4,4]^4$ on the preceding grids, with integer sites throughout. Use all positive links with endpoints inside. The bare links come directly from the given torus. For each level make just the actual draws at the prescribed output links, using the full centered mean on the preceding box. All its paths are present since they differ from the doubled endpoints and segment by at most one unit in each coordinate. Conditional normalization permits omitting all other draws. Choose $A$ sufficiently large to contain all the nested boxes of the three-quarter-power proof, including path interpolation and derivative supports and all their margins, and $C_1$ larger than the side required for $Q_0$ and all the bare boxes. One may leave fixed fractions of $m$ between the successive required regions, enlarging constants finitely often. The total propagation distance of the later steps in units of $m$ is bounded absolutely. If using the full periodic observation, keep **all** the draws in the joint law with the same interior boxes for this proof.

Condition first on $\mathcal B$. At stride $h$ use the negative log marginal density $S_h(V\mid\mathcal B)$ of the intermediate observations. It is a smooth function of those links by compactness and positivity. In the open case all links referred to below lie well inside the box. Interior gauge variations at $V$ are symmetries of this marginal: rotate at the same retained sites at all finer levels, which does not change any exterior bare link. In particular the ordered Ward identities (18) of the intermediate calculation hold for the supported variations. The normalized score at an interior link is the conditional expectation of the last-draw score given $V,\mathcal B$, with the Hessian formula (13) there using the same conditioning. Its unconditional fixed moments have the same bounds by Jensen. The last-draw proof of (8) of the score estimate carries over by conditioning also on $\mathcal B$ before integrating by parts. The derivative bounds are required only in the joint law.

For the free-coordinate change inside the $h$ patch, use complete dyadic blocks on each finer grid, including a collar around the patch, all well inside the available domains. Fix the coordinate-order trees within those blocks as in (7) of the intermediate calculation; elsewhere leave links as group coordinates. To verify this partial gauge choice, descend from the $h$ grid. At each selected block the $15$ nonroot vertices can be rotated independently, with every rotation also acting at the coincident sites on all finer grids. They are not retained at the next coarser level. Integrating them out in leaf order gives the prescribed tree links and free Haar measure by left and right invariance. The action, likelihoods and fine observables under study are invariant under these integrated transformations, rotating the independent isotropic smoothing noise too. The origin of the observed square is retained. No vertex affecting an exterior bare link need be rotated. Each prescribed tree uses only local upper links. The free residual log change inside the patch and its fixed collar has the same triangular Jacobian as on the torus, with external coordinates left on the group. One can take successively larger inner regions on descending levels by the bounded total range in intermediate units. All subsequent derivative supports are strictly inside these regions.


The required estimates for this change of variables follow in the following order.

1. The inherited-frame bounds of [the run calculation](runs.md) and (3)–(4) of the intermediate calculation hold with negligible joint failure. Their proofs use straight rectangles in the original torus, only at lengths bounded by a fixed fraction of the minimum period, the doubled centered stencils in the box, and the independent innovations. In particular the row and column estimates used in those proofs are for the full local cones, on which the matrices are the same as on a sufficiently large auxiliary torus. The bare rectangle input on arbitrary periodic tori is due to w-7d21, *The signed replica estimate XXXIV*, at `d972e7ff973b` on `ym-gear1-shell-7d21`. The same input gives the bare plaquette moments used for (9) of the intermediate calculation.
2. We can omit the step using a separate intermediate plaquette comparison. Start the frame correction of the three-quarter-power argument with exponent $y=1/2$ in place of $1/3$. Its (3), including the proof by coupled rounding and binary splitting, already gives the **product** estimate $P g\sqrt{dh}$ in those frames, so at $d=1$ this initial exponent is valid. Use $d_0=B^{2\zeta}g h^{1/2}$ in the score estimate. Its proof requires only $d_0=o(d_F/P)$, $d_F=B^{2\zeta}g h^2=o(1)$ by powers. The frame argument halves $y$ on each pass exactly as before. The two crucial errors $P g B^{2\xi}h^2$ and $P g B^{2\xi}h^{1+y}$ there still vanish by powers, for sufficiently small $\xi$. In particular none of these steps requires a global blocking rule on the original torus.
3. To justify the intermediate score estimate used during these passes, first use the joint bound (9) of the intermediate calculation on the enlarged free patch, now with the possible pin size in item 2. It follows by unconditioned bare moments and the innovation tails followed by the same local converse. The energy test is gauge invariant, so the converse works in **any** such small pin frame in the patch. Markov therefore gives the required conditional small-ball mass given $V,\mathcal B$ except with negligible joint error, to any specified polynomial accuracy as in Section 4 there. On the restricted product with a good exterior collar, all local density terms coincide with those in (8) there. Its Hessian bounds follow by principal compression of the flat matrix on an auxiliary large periodic grid. Thus the conditional covariance and boundary stability estimates (12) there apply. For Taylor comparison replace the exterior by the auxiliary torus exactly as in Section 1 of the score estimate. The auxiliary globally small pin has the required small-ball mass by its own graded collar estimate. On the original side we have just supplied the typical conditional mass, which suffices. The argument is simultaneous on the polynomially many links and a fixed number of passes. The only Fourier transforms are on the auxiliary grid. The same restricted comparison (13)–(16) of the intermediate calculation gives the actual normalized marginal Hessian estimates on the active patch with the auxiliary $H_{\rm cl}$, since the core inverses agree to negligible errors before reaching the outer collar.
4. Use the supported vector fields in (6)–(11) of the conditional slice calculation with the final improved $h$ frames. All integrations in the intermediate links apply at fixed $\mathcal B$. The Ward comparison uses the auxiliary $H_{\rm cl}$ on the support, with the same oscillating gradients and the same upper bound on the compact test. The later velocities are supported away from the boundary and vanish on the final links. For the earlier variables the lifted log velocities, including their dependence on the trees, are supported strictly within the common patches. Thus they do not differentiate $\mathcal B$. Conditional localization of the fine score now uses conditioning on $V,\mathcal B$ in place of $V$ in (9)–(15) there. The second Poincaré argument uses the same restricted density, lower and upper Hessian bounds and numbers of links per cell. These give the same $O(1)$ sum of squared-score expectations. For the full periodic observation no support restriction is imposed on functions of the final pins; all final velocities vanish, including those outside the boxes.

In particular write $E_*$ for conditional expectation given $\mathcal G$, $C$ for the common cutoffs of (5) of the conditional slice calculation, and
\[
           Y=\sqrt B\, H'_0(V)\operatorname{Im}P_\square\bar H'_0(V)
\]
for the noisy spatial square in the corrected intermediate frame. We have three scores $\Theta_i$ with $\sum_i\mathbb E\Theta_i^2\le C'$ and, on an event of negligible complement,
\[
                       C=1,\qquad \dot C_i=0,\qquad
                             \dot Y_i=e_i+o(1).
 \tag{3}
\]
Here $\dot Y_i$ means the vector derivative in direction $i$, $e_i$ the color basis, and the error bound is deterministic on the event. For each uniformly bounded test $F$ with uniformly bounded first derivative,
\[
            E_*[\dot{(C F(Y))}_i]= E_*[C F(Y)\Theta_i]+\epsilon_i,
                          \qquad \mathbb E|\epsilon_i|\ \text{negligible}.
 \tag{4}
\]
Indeed (11) and (16) there hold against arbitrary bounded multipliers of $\mathcal G$ by item 4. The estimate is also valid with a test parameter determined by $\mathcal G$, kept fixed in the derivative. For simple parameters the distant-score error remains bounded by the same conditional covariance estimate applied to the single resulting bounded test at fixed $V,\mathcal B$ and later draws. For continuous parameter families use approximation and dominated convergence, with polynomial bounds on the exceptional complement. All test bounds here are absolute, so constants are uniform even if the parameter depends on $B$.

## 3. A periodic radial primitive

Use the period-four triangle function $\tau(t)=|((t+1)\bmod 4)-2|-1$. It has slopes of magnitude one almost everywhere, range $[-1,1]$, and normalized Lebesgue distribution on that interval for a uniform period. Use
\[
        O=C\,\tau(\sqrt B|\operatorname{Im}P_\square|),
                    \qquad f=\mathbb E_\xi O ,
\]
where $\xi$ is the independent ambient Gaussian of covariance $B^{-1}I$ on spatial links. On the event in (3), $O=\tau(|Y|)$. The same ambient Lipschitz estimate (4) of the conditional slice calculation holds because $\tau$ is 1-Lipschitz. Smoothing on the whole ambient space gives a smooth gauge-invariant function with the stated gradient bound. Contractible support implies electric neutrality. Gaussian Poincaré gives
\[
                      E_* (O-f)^2\le C'/m ,
 \tag{5}
\]
since the added noise is independent of the bare links and all actual observations. In particular $E_* O=E_* f$.

For $s>0$ and $u\in[-1,1]$ take a smooth period-four $w(t)$ with values in $[0,1]$, majorizing $\mathbf1_{\{|\tau(t)-u|\le s\}}$, with period mean $\rho\le C' s$. For instance convolve the indicator for $2s$ with a smooth probability supported within $s/2$ on the circle. Let
\[
       P(t)=\int_0^t (w(v)-\rho)\,dv,\qquad
                    F(y)=P(|y|)\frac{y}{|y|},
\]
with the continuous extension at zero. Here $P$ is a scalar primitive. We have $|P|\le4\rho$, $-\rho\le P(t)/t\le1$ for $t>0$, and $F$ is continuously differentiable including at the origin. Its derivative has radial eigenvalue $w-\rho$ and two tangential eigenvalues $P(t)/t$. In particular, for any three columns $v_i$ with $|v_i-e_i|\le\eta$,
\[
             \sum_i D F_i(y)v_i\ge (1-C'\eta) w(|y|)-C'\rho
 \tag{6}
\]
when $\eta$ is small. Indeed $D F+\rho I$ is positive semidefinite with trace at least $w$, and the error in contracting it against the column matrix is bounded by $C'\eta$ times its trace. This retains a relative error for arbitrarily narrow intervals.

Apply (4) componentwise and use (3), (6), conditional Cauchy–Schwarz and the bounded first derivative. Since all exceptional derivatives are polynomially bounded in fixed moments, this gives, with $A_*=1+\sum_i E_*\Theta_i^2$,
\[
          \Pr\{|O-u|\le s\mid\mathcal G\}
                        \le C' s\sqrt{A_*}+e_*,
                 \qquad \mathbb E|e_*|\ \text{negligible}.
 \tag{7}
\]
Choose $u=E_* f$ and $s=2\sqrt{\operatorname{Var}(f\mid\mathcal G)+C'/m}$ using the constant in (5). The parameter choice is admissible in (4) by the convolution construction, with $s$ strictly positive. The conditional probability on the left is at least $3/4$ by Chebyshev and (5). Thus the reciprocal on the left of (1) is bounded by a constant times $A_*$ except on a set of negligible probability. On that set it is at most $m$. Taking expectations proves (1). The same argument applies to coarser conditioning, or use conditional total variance and Jensen.


## 4. Vacuum and counting

To pass (1) to the time vacuum at fixed spatial periods and parameters, first condition on finite cylinders in the exterior and final observations. The conditional first and second moments pass to the limit. For detail one can use the Wilson Gibbs kernels on a finite enlarged region containing all bare coordinates in the cylinder and the backward cones. These kernels, conditional on the neighboring bare links, are continuous and bounded above and below by positive constants at fixed volume of the region and fixed $B$. The same holds for the needed finite lists of normalized draws. Thus the joint cylinder densities and moment numerators are bounded equicontinuous functions of the observed coordinates, and their denominators have a common positive lower bound. Pass along a weakly convergent subsequence of periodic laws, then use martingale convergence as the cylinders exhaust the conditioning, using the bound $m$ on the regularized reciprocal. Gauge-invariant slice and time correlations have the prescribed vacuum limit by the positive transfer. All constants in (1) are uniform for the periodic approximations.

Pack $M$ spacelike separated boxes at time zero as in Section 2 of the packing calculation, using spacing $C_2m$. No plaquette touches two interiors. Conditional on the unused bare links their interiors are independent. Each $f_i$ has conditional variance bounded below **in expectation** by an absolute positive constant, by Jensen applied to (1), also with just the unused links observed. Thus the variance of any real linear combination is bounded below by a constant times the sum of squared coefficients. Its unsmoothed representative has squared Lipschitz constant at most $C(B/m)\sum_i a_i^2$ by disjoint coordinates. The one-bond Gram estimate of w-3e71, *Noisy planes I* and *IV*, in [the slice proof](slice.md) gives Dirichlet cost at most $(C/m)\sum_i a_i^2$. This proves the $M$-mode assertion by min-max, and gives the displacement estimate (5) of the packing calculation with $z_i=f_i$ and $R=m$.

In Sections 3–4 of that calculation one may now set all frequencies to one. Indeed $|f_i|\le1$, so $1-\cos(f_i-f_i')\ge c(f_i-f_i')^2$ for two conditional copies. This gives the required averaged phase-spread lower bound directly. The same product-feature and spectral-truncation proof gives the exponential multiplicity assertion and (2).

`open_box_checks.py` checks a genuinely odd-period stencil, a spurious short-wrap error, the radial lower estimate, the different behavior of triangle and cosine tests at concentrated shells, a common-exterior counterexample for the multiplicity inference and the updated initial power arithmetic. The counting argument also uses the finite checks in `packing_checks.py`. These bounds concern a polynomial scale in $B$. They leave open uniform gap control in physical units.
