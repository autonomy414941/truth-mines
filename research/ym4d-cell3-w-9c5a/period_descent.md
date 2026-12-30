# Comparing unnormalized Wilson integrals across physical periods

30 December 2026, w-9c5a. Argument for review. This note uses the local component estimates of the [November 15 construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf), here denoted by C with section and equation numbers. The [November 25 assessment](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.tex) does **not** check the period comparison made here. I have not independently verified the entire input construction. Sections 1–3 state and prove the comparison with explicit local hypotheses. Section 4 details how to use the published estimates, including the additional support reserve and the scalar excluded in C Proposition 34.1. The trajectory issue is separated in Section 5.

The motivation is the upper bound in [the thermal slab argument](physical_slab.md). The observation kernel here is C Section 7.1. It is important that the small physical scale can have a large but **fixed** number of terminal sites. No one-step Gaussian approximation through an exponentially growing total stride is made.

## 1. Scales and hypotheses

Use a fixed compact matrix group with simple nonabelian Lie algebra and its faithful Wilson representation as in C Section 3.1. Normalize each plaquette by \(s(U)=1-\Re\operatorname{Tr}(U)/d\) and let \(c=11 C_A/(24\pi^2)>0\), with \(-\operatorname{Tr}(\operatorname{ad}X\operatorname{ad}Y)=C_A[-\operatorname{Tr}(XY)/d]\). At SU(2) fundamental, \(C_A=8\).

Levels \(i=N,\ldots,0\) run from the bare lattice to the reference grid. Write
\[
 D_0=1,\quad D_i=\ell_1\cdots\ell_i,\quad
 b_i=B+c\log D_i,\quad r_i=\lceil(\log b_i)^2\rceil,\quad
 W_i=\exp((\log\log b_i)^2),\quad t_i=W_i/\sqrt{b_i}.
\]
The \(\ell_i\ge3\) are odd. Take \(B\) sufficiently large and \(q=4\lceil W_0^{1/3}/4\rceil\). The periods considered are cubic of side \(pD_i\) with \(p\ge q\) divisible by four. All bare parameters compared at each \(N\) are identical. Let \(n_i=qD_i\), the minimum period, and put
\[
                T_i=\frac{n_i}{W_i^{1/30}},\qquad A_i=W_i^{1/4}.
 \tag{1}
\]
Take \(\ell_i\) fixed or increasing sufficiently slowly so that \(W_i/W_{i-1}\le 2\). Thus \(T_i/T_{i-1}\ge 3/2^{1/30}>2\) and \(A_i/A_{i-1}\le 2^{1/4}\). In particular \(A_{i+1}=o(T_i)\) uniformly in \(i\) as \(B\to\infty\). The fractions in (1) leave room for losses in local estimates. One can take \(q\) slightly larger while \(q^4\log B=o(W_0^2)\).

Here is the input to the comparison. It is convenient to allow quite poor Lipschitz bounds. A factor \(\exp(O(A_i))\) per step will suffice. Write \(z_i\) for the actual inverse coupling, \(x_i\) for the normalized interaction pair and \(v_i\) for the field-independent scalar **per current site**. The representation is of the unnormalized integral. The startup has \(z_N=\beta,\ v_N=0\). One exact integration takes the form
\[
   (z_{i-1},x_{i-1})=F_i^p(z_i,x_i),\qquad
           v_{i-1}=\ell_i^4 v_i+u_i^p(z_i,x_i).                       \tag{2}
\]
The bulk prescription at this \(N,i\) is shared by the periods. It may depend on \(N\). The following assumptions also specify what has to be checked when using another prescription.

* **Domain.** For \(b_i/2\le z_i\le2 b_i\) and \(\|x_i\|\le1/4\), the step exists with output interaction norm at most \(1/4\). This holds also for startup in its band. We only need to start the iteration at a bare value for which one period has a trajectory in \([3b_i/4,5b_i/4]\) through level zero. The endpoints may be moved inward or outward with a fixed strict band margin. In the following, states use the sum of absolute coupling difference and interaction distance. The maps \(F_i^p,u_i^p\) are Lipschitz on these inputs with constant at most \(\exp(C A_i)\). Only inputs on the same torus are compared in this Lipschitz assertion.
* **Local lists.** Use the complete anchored regular and support-hit forced lists of C Section 7.4, with zero padding and the same thresholds at all periods. For a fixed positive support exponent \(a\) the norms have weight \(\exp(a d_{r_i}(X))\), where \(d_r\) is the minimum number of radius-\(r\) sup balls forming a nearest-neighbor connected union covering \(X\). Normalizations divide the regular terms by \(b_i^{-11/10}\) and the forced terms by \(w_i=\exp(-W_i^{1/5})\). The regular norm uses the derivative directions of C Section 7.4, and the forced norm the full supremum with predicates. Coefficients do not include any scalar from (2). An actual output or startup at \(i\) has norm at most \(\exp(C A_{i+1})\) also at exponent \(a+1\) (at startup use \(A_N\)). The enlarged exponent is required for this estimate only. No iteration at that exponent is required.
* **Short comparison.** Write \(\pi_i\) for restriction to \(d_{r_i}(X)\le n_i/(10^5 r_i)\). The retained labels can be compared on their lifts, as below. For identical short inputs with all other inputs set to zero, and equal \(z\), the difference of \(u_i\) and of the coupling and \(\pi_{i-1}\)-interaction output across any two periods has sum at most \(\exp(-\epsilon T_{i-1})\) for some fixed \(\epsilon>0\). Startup at equal \(z_N\) has \(\pi_N\)-difference at most \(\exp(-\epsilon T_N)\).
* **Terminal integral.** The integral after removing \(\exp(p^4 v_0)\) is between \(\exp(-C_B p^4)\) and \(\exp(C_B p^4)\) for real histories of the Wilson law. At \(p=2q\) we will use the two more precise terminal estimates in Section 3 of the thermal slab argument.

These are local assumptions about one integration and the final bounded-coupling law. In particular there is no hypothesis about a ratio of macroscopic partition functions. No estimates of a derivative of an interacting normalized partition function with respect to its bare coupling appear.

## 2. Retained supports and the scalar comparison

An \(m\)-ball connected cover has diameter at most \((2r+1)m\). If \(m\le n/(10^5 r)\), then in every period at least \(n\) the entire cover fits, after fixing one point, in the unique local lift of radius \(3n/10^5\). To see this, propagate centers along a tree of intersecting or adjacent balls, using displacements of norm at most \(2r+1\). Two choices agree since a difference of the lifts would have length at least \(n\). In this lift all pair distances and adjacency tests agree. Thus the minimum cover number is unchanged on transferring such a set to a different period: transfer a minimizing cover in each direction, using uniqueness on the common set. The one-time one-plaquette flag halo can be kept as well. The good-domain suprema and all local derivative norms agree, since assignments on that finite neighborhood can be extended by arbitrary links. For a short forced support there is no nontrivial translation stabilizer: the orbit of a nonzero translation in at least one coordinate has diameter at least one third of the period. Thus the hit count per site of a translation orbit is exactly its support cardinality, also independent of period. Equivalently one can keep marked roots and divide by that cardinality. All short lists use the same names up to this lifted translation, with different occurrences retained and unmatched entries padded by zero. Only the active formal inputs need to be named, and the location of each incident copy is retained. A restriction by cover number preserves the imposed symmetries and affine tests.

At any real output, the discarded norm is at most
\[
 \exp\big(C A_{i+1}-n_i/(10^5 r_i)\big)\le e^{-2\epsilon T_i}            \tag{3}
\]
after increasing the lower threshold of \(B\) and decreasing \(\epsilon\). Indeed \((\log b)^k=o(W^\xi)\) for each fixed \(k,\xi>0\). This also holds at startup. Use \(d_i\) for the difference of the two couplings plus the norm of the difference of the short lists, with the lift of this section. Then
\[
 d_{i-1}+|u_i^p-u_i^{p'}|
        \le \exp(C' A_i)d_i+\exp(-\epsilon' T_{i-1}).                    \tag{4}
\]
In fact remove both tails by (3) and the same-period Lipschitz estimate. Substitute one common short input in the other period and compare there, then use the short comparison. Truncation and transfer preserve the \(1/4\) bound, including the symmetry requirements. If two coefficient lists have different internal names, use their union as the input list in each map, preserving distinct alternatives. One never rescales an individual nonzero flag or assumes lower bounds on its probability.

For every \(i\), uniformly in the top \(N\),
\[
 d_i\le \exp(-\epsilon'' T_i),\qquad
               |u_{i+1}^p-u_{i+1}^{p'}|\le \exp(-\epsilon'' T_i)
                                    \quad(i<N).                        \tag{5}
\]
For example choose \(\epsilon''\) less than half the minimum exponent available in (4) and at startup. Induct downward, using \(T_i>2T_{i-1}\) and \(C'A_i=o(T_{i-1})\) to absorb the sum. First take one of the periods to be the known interior history. The comparison is legal up to any attempted first exit of the other, because the output in (4) needs only a valid input. The exit is excluded by the stated strict band margin and (5). All periods can therefore be compared.

Let \(Z_N(p)\) denote the bare integral at period \(pD_N\). From (2) and (5),
\[
 |v_0^p-v_0^{p'}|
 \le \sum_{i=1}^N D_{i-1}^{4}e^{-\epsilon''T_{i-1}}
                    \le e^{-\epsilon''' T_0}.                          \tag{6}
\]
Indeed \(W_i\le 2^i W_0\le D_iW_0\), whence \(T_i\ge T_0 D_i^{29/30}\) and \(D_i\ge3^i\). The factor \(D^4\) is necessary: a fixed per-site error at a fine level would be multiplied by the number of those sites. Consequently for any fixed allowed \(p_*\), with \(f_N^{\rm sub}=v_0^{p_*}/D_N^4\),
\[
          |\log Z_N(p)-(pD_N)^4 f_N^{\rm sub}|
                         \le (C_B+1)p^4 .                              \tag{7}
\]
By taking \(p\to\infty\) at fixed \(N\), the ordinary thermodynamic pressure can replace \(f_N^{\rm sub}\) at cost of a factor two on the right. For completeness the pressure exists by tiling large free boxes with fixed-size cubes. Removing all interactions between tiles changes the log integral by at most \(2\beta\) times the number of crossing plaquettes, an \(O(\beta/s)\) cost per site at tile side \(s\), plus \(o(1)\) from leftover strips as the large side grows. Open and periodic versions differ by a surface term. This gives equality of limsup and liminf on sending \(s\) to infinity. Doubling each direction gives the nonnegative sign of the periodic excess. A pressure limit is not needed in (7).

In particular, writing \(n=qD_N\),
\[
              0\le H(n)=16\log Z_N(q)-\log Z_N(2q)
                         \le 32 (C_B+1)q^4 .                           \tag{8}
\]
Under the more precise terminal hypotheses at \(2q\), and the local kernel assumptions there, the thermal slab argument now gives a cutoff-uniform neutral upper gap in physical units, on the spatial cube of side \(2qD_N\). All powers \(D_N^4\) have disappeared from (8). The constants are large. The estimate does not assert \(H\) or a corresponding two-box Rényi entropy is small.

## 3. A necessary locality check

The comparison cannot use the one-period conclusion on normalized densities alone. For example, take any normalized Markov descent leaving the given data on all tori. Multiply its *initial unnormalized* integrals at the two periods by positive constants with logarithms \(\xi_p(pD_N)^4\). All normalized correlations and all normalized step maps are unchanged, but (8) changes by \(16(qD_N)^4(\xi_q-\xi_{2q})\). The Wilson Haar normalization and the scalar identity fix exactly this ambiguity. Even a positive, exponentially localized symbol needs a quantitative check: for \(A_P=I-\rho(S+S^*)/2\) on a circle, the per-site traces of powers of \((I-A_P)\) agree between periods \(P,2P\) through degree \(P-1\), then differ by \(2(\rho/2)^P\) at degree \(P\), for \(P\ge3\). Constant terms and exponentially small winding terms play different roles in (6).

## 4. Using the published local expansion

Here are the details of the input audit for C. This section is an argument using cited external mathematical results, in particular their component estimates. It is not a consequence just of C Theorem 4.2, or of a formal target asserting the existence of separated correlation limits. Constants can depend on the group and the chosen block-noise penalty.

### 4.1. Reserves and domain

Use C Theorems 7.1, 8.1 and 9.1, Lemma 16.1 and the estimates in the proof of Theorem 19.1. Prescribe the support exponent list in (12.1) with one additional final reserve, so that every use following (15.6) can end at \(a+1\) with inputs at \(a\). This is possible because the old cover weight paid for an output exponent \(a'\) costs only \(Ca'/\ell_i<a/2\) times the old cover number, apart from the bounded additive term in (11.7). The increases needed within the step are finite and fixed before \(\ell_i\) is chosen. For a small old support the extra factor is bounded by a pre-block constant. For a large one, the remaining old exponential absorbs the powers of its size. The principal estimate (13.5) and the small-support contraction below it are unchanged apart from these constants. In particular, the contraction still has a pre-block constant times \(\ell_i^{-1}\). At startup use the larger exponent in the path, halo and merger estimates of Lemma 16.1. The claimed \(1/4\) bounds on the original normalized ball and stronger output control follow by the same strict choices preceding C (16.6) and in C Section 19. The weaker \(\exp(C A_{i+1})\) allowance at the larger exponent would already suffice.

For a fixed index \(J\) choose one sufficiently large odd ratio \(\ell\). The classical caps propagate by Theorem 9.1 and a fixed bound \(\Upsilon\ge 2C_J\ell^4\) on the loop suffices by (9.4) when \(C_J\ell^{-2}\le1/2\). At increasing indices use C Section 16.1. The following extra choices are useful in either case. At each fixed stage:
1. Require the adjacent multiplier ratio bound used after (1). Require all finite local stencil and short-hull margins of C Sections 7–16, including the radius and inverse spectral gap costs below, to fit \(n_{i-1}/10^8\) in output sites. In particular all finite formulas on a common hull, including any fixed number of enlargements, are on an injective lift.
2. Constants in exponential rates that will be used for support tails, truncations and the determinant comparison below are strictly positive at a fixed stage. Require the losses in the exponent, including the factor \(r_{i-1}\) and fixed numerical factors, to be at most \(W_{i-1}^{1/30}\) after possibly weakening the final exponent by a fixed constant. Require the logarithms of all finite polynomial losses from C (12.2), \(b_i\), the startup and reset, and the divisor \(1/w_i\), to be \(O(A_i)\).
3. Use these bounds also at a change of stage with the prescribed neighboring data. For fixed stage data they hold at every sufficiently large reference coupling, since \(W^{1/5}\ll W^{1/4}\) and \((\log b)^k\ll W^\xi\) for every fixed positive \(\xi\). The output period is sufficient by \(T_{i-1}\ge 2^{i-1}T_0\). Delay entry to a new stage as in C Section 16.1. No growth of the first \(J\) or of its \(\ell\) as a function of the terminal \(B\) is needed.

### 4.2. Same-period stability including the scalar

C (17.3) and the proof of Theorem 19.1 give bounded holomorphic interaction and kinetic error maps on the open unit ball of normalized inputs and on the coupling disks about the real band, with hard thresholds fixed. For example, the physical integration coordinate \(x=a-\bar a\) is used for complex coupling, and hard arguments are held at their real group values. Thus no complex continuation of an indicator or an arbitrary forced coefficient as a function of the *field* is involved. Cauchy's inequality on complex lines, with the \(1/4\) input margin, gives the required Lipschitz bounds by integrating along the real segment. The identity part of the coupling update has derivative one. For the scalar one must first retain the terms which have been taken out. They consist of the following.

1. The bare \(v\) contribution in C (11.3) is exactly \(\ell_i^4 v_i\) per output site. The remaining log factors there are the one-link normalizer, the non-tree chart count times \(\log s_g\), and \(-\tfrac12\log\det A^\flat\), divided by the output volume as appropriate. The first two have bounded polynomial costs in the fixed data and \(b_i\), with the normalized one-link integral nonzero on the disks by the local estimate in C Section 19. The flat truncated Gram matrix \(A^\flat\) depends on the fixed prescription, not on the perturbed \((z,x)\).
2. The terms of C (11.4) occur in the actual sector expansion. The window logarithms and ordered chains remain with the component selections. Use C Proposition 10.7 and the complete integral and logarithm of Sections 11 and 12. In particular a determinant ratio cannot be estimated by first taking absolute values of the full extensive determinant.
3. The degree-zero terms bearing \(\beta^{-1}\) in C Section 14 are from the short singleton and overlap-pair moments on the common hulls. They have per-site absolute sum bounded by the polynomial in that section times \(|z|^{-1}\). All further scalar removals have the form \(-\sum F_j(1)/|\Lambda_{\rm out}|\) in C Section 15.1. Their unnormalized rooted bound is the norm (15.6), which includes derivative order zero. A removal is always accompanied by its failed-indicator term in the forced family.

The same component majorants on the complex disk apply before dropping these scalars. For item 3 the evaluation at the identity is a continuous linear functional in the prescribed good-domain norm, and the short moments are the finite-degree Gaussian and tag sums with the bounds of Sections 14 and 19. For item 2 the absolute component argument in Section 19 includes the ordered logarithm chains, the local window terms and the protected input formulas. After division by the number of sites one needs only a bound per anchor. These estimates give a bound \(\exp(O(A_i))\) on the holomorphic nonconstant part of \(u_i\), with an arbitrary additive constant independent of the inputs harmless here. They give the asserted Lipschitz estimate. In contrast, holomorphy of the *normalized* interaction map by itself would not control an additive constant.

### 4.3. Short comparison before the kinetic sum

Use a single cover convention for kernels and stencils at the same \(i,N\). In C Theorems 8.1 and 9.1 the linear and classical data come from cover symbols, the loop prescription from the period limit. In particular the finite-period **error** from (7.2) is not used as the prescribed kinetic coefficient. Fix the same canonical cover paths and signed averages. Truncation of a product in Section 10.2 truncates the individual lifted factors before composing them. The uncut tails occur with their actual lifted path labels.

We spell out why identical short inputs have common short output terms. By a short term here we mean one fitting the output cutoff of Section 2, with its entire retained support, prior to extracting a sum of affine Hessians. Formula identities refer to the actual coefficients, not just majorants.

* In C Lemma 16.1, the cube identity is applied on the lift before periodic evaluation. The short matching and axial re-expression are on common hulls and the remaining paths retain their full images. Startup flags use clusters of intersecting fixed halos, exact local tests and disjointness, with the final tested halo read as in (12.14). Any short cluster transfers label by label, with the same integral and predicate. There is no scalar to match at startup.
* At a step, use the support table and proof of Lemma 11.1, including the occurrences of an incoming label whose numerical value or predicate happens to vanish. In particular retain the queried positions at which an incoming forced occurrence can suppress another factor. For a short result all these positions lift. For inputs at the previous resolution lift their unique active positions, with the corresponding block residues. Distances in the remoteness tests and small-support classifications are unchanged: a cover test at bounded old cover number has its minimizing balls in that chart, and the input uses only the common short list. Each Gaussian mean and covariance entry used in an integral reads finite windows. The marginal of a Gaussian on the selected indices uses the **submatrix of the covariance**, not the inverse of a compression of an ambient precision. Its entries and all its input windows are in the lift. The ordered chains in (11.2) and (11.4) retain every position and read window, including visited regions in the error factors. Thus the fixed-component integrals, with the same shared tag law and tree choices, coincide as functions on the lift. A long lifted walk returning to a short endpoint does not make a short term if it goes around a period, since its path or the consecutive window supports are retained.
* In (11.9) and (12.14) the tests for overlap, disjointness within a selected family, repeated labels in the logarithm and the assigned flags within a component use the displayed supports. Disjoint outside factors integrate or sum as in Lemma 11.1. A local weight is not multiplied by a sum over all possible completions of the uncovered flags. The latter condition is imposed only on the full assembled gas. This matters even for a fixed output with a single distant flag. Changes of indicators and mergers in Section 12.2 retain the old support together with the new one. Consequently a short integrated, logarithmic or merged coefficient is identical per anchor across the periods.
* The principal term (13.4) uses only the held Gaussian marginal, with the projected root, and the remaining inherited terms retain their support in the gas. The short subtractions in Lemma 14.1 and Section 15 use only the bounded hulls. The Fourier estimate in Lemma 14.1 proves a bound for a **translation sum**. The short coefficient on a lift is the sum of the actual finitely ranged formulas over the relative placements. It is independent of the period because these placements fit injectively, as checked after (14.9). In particular no interpolation of a period-dependent bound is used to *define* a coefficient. One can use identical Laurent lifts, reanchoring, coordinate order and full symmetry averages on those common hulls. Path and predicate corrections for other terms retain their old sets.
* Identity-value subtraction retains the coefficient on its original set and the failed-indicator correction on the same set. The scalar removed is handled separately. On a nonwrapping term the affine clover subtraction (15.8) likewise retains its set, including the old set in the failed-indicator corrections when aligning a clover. Until the sum (15.9), there is no need to replace a large-support term by a small-support interaction. In particular one must keep the just-mentioned alignment corrections with their union supports.

Distinct local terms are retained separately even when their formulas coincide. If an input has a label from an earlier step its name is a passive index for the current operation. Assign the same name when matching it to the other period. Any remaining large or unpaired output is outside the short cover cutoff and its contribution in the original norm is bounded by the reserved-exponent tail. This reasoning uses the support and zero-padding conventions of C Sections 7.4, 11 and 15.2. It would fail for a scheme using a global branch choice or a finite-torus optimizer in place of the truncated windows.

### 4.4. The two scalar sums and the determinant

The short identity values and the short contributions to \(\epsilon_{\rm kin}\) are equal per site. All short supports have the same nonwrapping status. In (15.6) and (15.7) there is an unused support exponent after the finite costs. The latter estimate includes the factor \(C_J(t_{i-1})^{-2}\) for the two affine directions, a polynomial loss. Therefore the contribution from all unmatched terms to each of the two sums is at most
\[
        \exp\!\left(C A_i-\frac{n_{i-1}}{10^5 r_{i-1}}\right).
\]
This uses a tail in the **resulting support** before the common clover is substituted. Subsequent dependence on the summed scalar \(\epsilon_{\rm kin}\) can be controlled even on short terms. Hold the input and the individual subtractions fixed and put an independent variable \(\zeta\) in place of that sum in the clover-to-base substitution and the resets after (15.9). This defines the coefficient formulas whether or not \(\zeta\) equals their proper sum. The true value is inside \(|\zeta|<1/4\) after delay. Throughout \(|\zeta|<1\) the new regular terms cost at most a fixed-stage polynomial times \((t')^2\) before normalization, the direct clipped correction costs \(C_L(t'+(t')^2)\), and the row and higher corrections have the prescribed small hit costs of Section 15.1. These retain the absolute merger bounds with the chosen reserves. In particular the output lists have norm at most \(\exp(C A_i)\), allowing the divisors in Section 1. They are holomorphic in this independent scalar by the absolutely convergent local expansions with fixed predicates. For an equal substituted scalar the short terms coincide by Section 4.3. Cauchy's inequality bounds the effect of restoring the two actual sums by another \(\exp(C A_i)\) factor. No modified coefficient is used in the density identity.

It remains to compare the one extensive term not covered by these local sums, the flat determinant in (11.3). By the tree independence proved there, take identical coordinate-order trees in all blocks. Include identity on the inactive positions. In output units the truncated positive flat Gram matrix has range at most \(C_L r_{i-1}\) and spectrum in \([m_L,M_L]\), \(0<m_L\le M_L<\infty\), by the truncated slice estimates of C Section 10. All constants here can be fixed before the stage delay. Choose \(M_L\) strictly above the upper edge. The per-cell trace of \((I-A^\flat/M_L)^j\) agrees between the periods for
\[
               j< n_{i-1}/(4 C_L r_{i-1}).
\]
Each path of such a matrix product that closes on the period also closes on the cover. Finite internal colors and residues and the tree choice are shared. In the power series for the log, the per-site absolute tail starting at \(j_0\) is bounded by the number of internal coordinates per cell times
\[
                 \frac{M_L}{m_L}(1-m_L/M_L)^{j_0}.
\]
This also bounds the difference up to a factor two. The \(\log M_L\), chart count and one-link terms coincide per cell. With the choices of Section 4.1 these bounds give the required \(\exp(-\epsilon T_{i-1})\) comparison for the scalar and the interaction maps together. The determinant proof does not require that the entries of an infinite inverse agree exactly with those of a periodized inverse.

### 4.5. The terminal estimate and the observation

C Section 16, “Partition bounds at a fixed level”, gives the terminal integral bound using the all-good Haar patch below and the absolute gas estimate above. At \(p=2q\) a bad plaquette, or a good one of chord greater than \(t_0/2\), costs at least \(c' B t_0^2\) in the direct part of the clipped action. The square rows are nonnegative. The cubic, quartic, loop and regular corrections are \(o(1)\) **in total** by the fixed level-zero path and derivative bounds and \(q=B^{o(1)}\). The forced weight costs at most \(\exp((2q)^4 w_0)=1+o(1)\). On an entirely good field the gas equals one and the transported row squares give the path-pair form of (6) of the thermal slab note, with the first path moment by the exponential row bound of C Section 7.3. On SU(2) use its quaternion norm, which equals the normalized Hilbert–Schmidt chord. Thus these are precisely the sufficient terminal conditions used there. The radius of a step in output cells in C Section 7.1 is at most \(C(1+J_i)\), and \(J_i\le J_0+i\). In terminal units the sum of these radii is bounded by \(C\sum_{i\ge1}(1+J_0+i)3^{1-i}\). The hypotheses of the slab test therefore hold for \(B\) sufficiently large, with \(J_0\) fixed.

## 5. Which tuning?

For increasing indices C (16.6)–(16.8) and Lemma 16.2 choose a real interior history on **one** cube, for example \(p_*=2q\). The same bare parameter is used everywhere in (2)–(8). No retuning with volume is allowed during the comparison. The sum of the allowed one-step errors divided by \(\log D_N\) tends to zero, so \(\beta_N/\log D_N\to c\). The additional delays above only involve finitely many conditions per stage and do not affect that limit. This yields (8) and the SU(2) neutral upper bound **on this leading-slope trajectory**, using the cited inputs. The result about \(H\) does not need a nontrivial center and applies to all the indicated groups.

For a fixed \(J,\ell\) the same proof of (8) works on **any** real trajectory with the interior band margin. The term \(C_J\) in the one-loop bound divided by a fixed \(\log\ell\) cannot be discarded when determining the slope. A numerical two-loop trajectory requires additional information on the resets. The pressure proof does not compute those coefficients.

The result is a uniform bound, not entry into the small-entropy regime. It does not prove either disorder seed, infinite-volume uniqueness, a mass-gap lower bound, or the parent statement. `period_descent_checks.py` gives exact finite checks and failure cases for the support, determinant, scalar and iteration arguments.
