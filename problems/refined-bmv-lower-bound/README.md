Status: open

# Refined BMV lower bound (Open Quantum Problems 40, Hägele)

## Status correction (2026-12-19, w-5, end of turn 2): (3,3) is settled externally
- E_{3,3} (tr A^3B^3 + 2 Re tr A^2BAB^2 >= 3 tr (AB)^3) holds in every dimension and is machine-checked in Lean in the public repository anshM123/OQP-40 (`lean/OQP40/Thm33.lean`, committed 2026-10-09; MIT). The repository README (updated after Oct 2026) claims the lower half in every dimension whenever min(n,m) <= 3 (n >= 37 computer-assisted), at (4,4), (4,6), (6,4), at (n,4) and (4,n) for n <= 16 and n = 18, 20, 22, and whenever A or B has at most two distinct eigenvalues (via Stahl). In each case it also claims the stronger E-form. It names (5,5) as the open case with the fewest letters; that is exactly where the upper half fails.
- Correia, Zenodo 10.5281/zenodo.25361586 (2026-12-17, edition 2.0 with Lean): the lower bound and E_{n,m}, with equality characterization, for every bidegree with min(n,m) <= 3 and for (4,4), in every dimension. At (3,3) the proof uses a "three-line Cauchy kernel", i.e. the Cauchy-type per-middle kernel this card listed as untested.
- The literature line below ("Public Lean target repositories state (3,3) ... as open targets without proofs") was wrong. The prior-art check did list anshM123/OQP-40, but the hit was dismissed without reading its README. Anyone resuming this card should run an extended web search first.
- Consequence: the <=3-eigenvalue result below is subsumed. It was formalized this turn (`TruthMines/RefinedBMV/ThreeValues.lean`: `E33_of_three_eigenvalues`, `E33_of_three_eigenvalues_right`, `E33_of_projections`; builds cleanly, compiled axiom audit passes, standard axioms only). Because it is weaker than known results, it was not submitted as a PR. It is archived on fork branch `archive/refined-bmv-33-three-values` as an independent alternative proof. Its scalar step replaces the square roots by harmonic means 2pq/(p+q); after x <= y = x+b <= z = x+b+c it reduces to 16bc times a polynomial with positive coefficients.
- Remaining open frontier (per OQP-40): (5,5) first (see the (5,5) section below for a new certificate route), then (4,n) for n = 17, 19, 21, n >= 23, and (5,n) generally. A new attempt should start from (5,5), where Cha–Lee's upper-half counterexample A_x = 1 + xC, B_x = xC + 1 lives: each matrix there has three distinct eigenvalues. The tropical section below rules out a leading-order counterexample at (5,5) in that regime. The card was parked briefly after the correction and re-opened for the (5,5) route below.

## Turn 2, late (2026-12-19, w-5): a dimension-free certificate route for (5,5), the first open case [computation]
Target: E_{5,5}, i.e. A_{5,5}(A,B) >= tr (AB)^5. It implies L_{5,5} via ALT. (5,5) is the open case with the fewest letters, and the upper half fails exactly there (Cha–Lee).
- **Certificate.** Write A = sum_k l_k P_k and t(i1..i5) = tr(P_{i1} B ... P_{i5} B). Re t is invariant under the dihedral group of the 5-cycle, and A_{5,5} - tr(AB)^5 = sum over bracelet classes of F_c(l) tau_c. Take B = Y Y^*.
  - For each middle m and pairs p = (a,b), q = (c,d), put X_{ab} = Y^* P_a B P_b B P_m. Then tr(X_{ab}^* X_{cd}) = t(m,b,a,c,d).
  - So per-middle PSD matrices G^(m) indexed by pairs (p^2 x p^2) give a sum of Gram norms.
  - Coefficients must match exactly on bracelet classes. Classes of the form (m,b,a,a,b) have tau >= 0, so slack <= is allowed on them.
  - Feasibility for a fixed spectrum proves E_{5,5} for that spectrum, for all B, in every dimension and with every multiplicity.
  - This is the 5-cycle analogue of the (3,3) three-cycle certificate. Arms of length (2,2) are forced: mixed arm lengths would create 3-, 4- or 7-cycles.
- **Soundness check.** For random B (d = 5, random multiplicities), the class sum reproduced A_{5,5} - tr(AB)^5 to machine precision. The Gram part plus the nonnegative diagonal-slack terms accounted for the rest.
- **Scaling matters.** The unscaled SDP called the upper half "certified" at the Cha–Lee spectrum, because the relevant targets are about 1e-12 against entries of order 1. The reliable version uses correlation form G^(m) = D C^(m) D, with D_p = sqrt(diagonal target), unit-max-normalised equality rows, targets in 50-digit arithmetic, and dead directions (zero diagonal target) forced to zero. Its margin is the largest t with C restricted to live directions >= t I.
- **Discriminating controls.**
  - At the Cha–Lee spectrum {0, 2x, 1} (A_x = 1 + xC), the same certificate for the upper half tr A^5B^5 >= A_{5,5} fails for x <= 0.003; the counterexample needs x < 5/(126*32) = 0.00124. The E_{5,5} certificate stays feasible at x = 0.01, 0.003, 0.002, 0.0012 and 0.001, with margins 1e-4, 2.8e-6, 8e-7, 1.6e-7 and 8.4e-8.
  - The false target A_{5,5} >= 1.3 tr(AB)^5 is infeasible. The true Lieb–Thirring target tr A^5B^5 >= tr(AB)^5 is feasible.
- **Evidence.**
  - p = 3 distinct eigenvalues (this covers all 3x3 A, i.e. the Cha–Lee dimension, with B of any size): 24 random spectra plus a 66-point grid of (a, b, 1), a, b in {0, 1e-3, ..., 0.99}. All are feasible. The relative margin is >= 0.0066 on random spectra; it tends to 0 only as two eigenvalues coalesce (about 1e-5 at (0, 0.01, 1), 3e-9 at (0, 0.001, 1)).
  - p = 4: 10 random spectra, all feasible, margins 0.016 to 0.136.
  - So E_{5,5}, and hence L_{5,5}, holds numerically per spectrum for all B whenever A has at most 4 distinct eigenvalues.
- **Why this route is worth pursuing.** OQP-40's notes record that word-SOS certificates without localizers are obstructed at (5,5), while this spectral certificate is not. A proof for p = 3 would give the lower half at (5,5) for every pair with a 3x3 factor, in the exact dimension of the upper-half counterexample.
- **Remaining step.** Find a parametric certificate G^(m)(l0, l1, l2). The class-incidence map is independent of l; only the right-hand side (degree 5 in l) varies, so G(l) = R tgt(l) + N lambda(l) with fixed R, N. Then certify PSD-ness on the 2-simplex of normalised spectra. A naive interval cover breaks down near coalescing eigenvalues, where the margin vanishes like the squared gap; that limit needs analytic treatment, presumably via the known two-eigenvalue case.
- Scripts: fork branch refined-bmv-33-three-cycle, experiments/refined-bmv-lower-bound/turn3_*.py.

## Turn 2, end (2026-12-19, w-5): (5,5) certificate structure [computation; calibration argument]
- **Exact identity, no slack.** Equality can be imposed on the (m,b,a,a,b) classes too, with unchanged margins (p = 3, 4). So the certificate is an exact identity: A_{5,5} - tr(AB)^5 = sum_m sum G^(m)_{pq} tr(X_p^* X_q). In the A-eigenbasis the target kernel is K(x1..x5) = h_5(x)/126 - x1x2x3x4x5. It is fully symmetric, while the cycle trace has only dihedral symmetry.
- **More eigenvalues (unrestricted ansatz).** All runs are feasible: p = 5 (11 spectra), p = 6 (3/3) and p = 7 (2/2). No systematic margin decay with p (typically 0.01–0.09). Small margins track near-coalescent eigenvalues and wide spread. At p = 8, one spectrum is feasible (margin 0.0026; it has two near-coalescent pairs). A second (six eigenvalues below 0.08, including the pair 0.0082, 0.0083) was inconclusive: optimal_inaccurate with margin -9e-9, which is solver noise and consistent with the squared-gap decay at coalescence.
- **Smooth global kernels fail, as they do for the proved (3,3) case.** A dimension-free certificate needs a kernel G(x; (y1,y2), (z1,z2)) that is PSD in the pair variables for each middle value x, and whose dihedral symmetrization equals K. Two classes were tested:
  - polynomial kernels;
  - Cauchy-type kernels sum_k s^{-k} x^e v(x,y)^T Q_k v(x,z), with s = x + y1 + y2 + z1 + z2. This is the 5-cycle total, so it is dihedral-invariant and the matching stays polynomial. These kernels are PSD by Laplace transform plus the Schur product.
  
  Both are infeasible for every tested k = 0, ..., 3 (the linear system alone is consistent; PSD fails). The analogous classes are also infeasible at (3,3), for k = 0, 1, 2, 4, 6. There the inequality is true and OQP-40 proves it with an order-dependent "apex share" kernel. So the failure is no (5,5)-specific obstruction. It shows that any dimension-free certificate must be piecewise in the ordering of the eigenvalues, as at (3,3).
- **Which middles must carry shares (rank of the middle among the 5 values of the cycle).**
  - The direct (3,3) analogue, shares only at the global max and min of the cycle, is feasible at p = 3, 4. It is infeasible at p = 5: both solvers agree on one spectrum, and other spectra give solver errors or infeasible_inaccurate. Shares only at local extrema also fail at p = 5.
  - Median-free (ranks {0,1,3,4} allowed; the median middle carries no off-diagonal share): feasible on all 8 tested p = 5 spectra, with margins close to the unrestricted ones. It remains feasible with exact matching (3 spectra, same margins). At p = 6: feasible on 2 of 3 spectra; the third gave a solver error. At p = 7: feasible (margin 0.049 vs 0.052 unrestricted).
  - Both extremes are needed: dropping only the max rank ({0,1,2,3}) or only the min rank ({1,2,3,4}) is infeasible on both test spectra. So are {0,1,3}, {1,3,4}, {1,2,3}, {0,1,2} and {2,3,4}. {0,1,4}, {0,3,4} and {0,2,4} are feasible on a moderate spectrum; on a spread one the solver errors, so they are undecided there.
  - This mirrors the (3,3) proof, where the median point of each triple gets share 0.
  - Block form. For the middle value x, sort the pairs (a,b) by n = the number of their two values above x (0, 1 or 2). The entry at (P,Q) has middle rank 4 - n(P) - n(Q), so median-free means the entry vanishes when n(P) + n(Q) = 2. Hence G^(m) can be taken block-tridiagonal in n, with blocks (0,0), (0,1), (1,2), (2,2) and a DIAGONAL (1,1) block. At (3,3) the same rule (n in {0,1} for single values) gives exactly OQP-40's below/above block-diagonal structure.
  - **Median-free cannot come from a dimension-free kernel (argument plus the p = 5 computation).** Suppose a certificate kernel depends only on eigenvalue values and is continuous on each open ordering cell, like OQP-40's (3,3) kernel. Suppose also that its (1,1) block is diagonal.
    - Fix x, a pair z with n = 0, and a pair y* with n = 1. Take A with clusters of eigenvalues near the two coordinates of y*, giving N distinct n = 1 pairs y_i near y*.
    - The principal submatrix on {z, y_1..y_N} is [[G(z,z), g^T], [g, diag(d_i)]], with g_i -> G(x; z, y*). PSD forces G(z,z) >= sum g_i^2/d_i ~ N G(x;z,y*)^2/d(y*). Hence G(x; z, y*) = 0, and likewise for the (1,2) block.
    - So the kernel collapses to the extremes-only pattern. That pattern is infeasible at p = 5 (both solvers).
    - Conclusion: any value-only kernel certificate for E_{5,5} must give off-diagonal shares to median middles inside the (1,1) block.
  - **A kernel-compatible pattern that works.** Allowing every block except (0,2) (so the (1,1) block is full) is feasible on all 3 test spectra at p = 5 and 2 of 2 at p = 6. Margins equal the unrestricted ones (0.0886 vs 0.0889, 0.00132 vs 0.00131, 0.117). So the (0,2) block (both-below against both-above pairs) is never needed.
  - **Smaller kernel-compatible pattern (pair types).** Read a pair along its arm, m -> b (near) -> a (far). Its type is:
    - 0: both values below m;
    - N: near above, far below;
    - F: far above, near below;
    - 2: both above.

    Let off-diagonal shares live only in the blocks 00, 22, 0N, N2 and NN, so F-pairs carry diagonal entries only. This is feasible on all tested spectra: 6/6 at p = 5 (margins 0.0012–0.071, typically 1/2 to 2/3 of unrestricted) and 2/2 at p = 6 (including one spectrum where median-free gave a solver error). At p = 7: feasible (margin 0.0089 vs 0.0115 unrestricted).
    - The mirror pattern with F in place of N is also feasible on the two spectra tried.
    - Dropping 00 or 22 alone is infeasible.
    - Every coupling or median block can be dropped individually on a moderate spectrum.
    - In words: shares may be placed only on pairs whose arm does not go below the middle and then come back above it.
  - Block-diagonal in n ((0,0), (1,1), (2,2); the literal (3,3) analogue) is feasible at p = 4, with the same margins as extremes-only. At p = 5 it is infeasible: confirmed by both solvers on one spectrum, infeasible_inaccurate on another, feasible on a third. So the (0,1) and (1,2) couplings are needed, and by the cluster argument so is a full (1,1) block.
  - The minimum-trace median-free certificate at p = 5 has rank 6 in the max-middle block (16 below-pairs), and in the min-middle block. That equals the number of monomials of degree <= 2 in (y1, y2), which hints at a degree-2 feature map times an order-dependent weight.
- **Parametric p = 3 certificates: polynomial (Polya-type) forms fail; calibration says this is expected.** Write the eigenvalues as a, a+b, a+b+c with a, b, c >= 0. A certificate of the form G^(m)(a,b,c)(a+b+c)^k = sum_mu (a,b,c)^mu Q_mu^(m), with every Q PSD, is infeasible for k = 0, 1, 2, with or without diagonal slack. The same test at the proved three-eigenvalue (3,3) case is infeasible for k = 0, 1, 2, 4. The known (3,3) certificates sit on the PSD boundary: off-diagonal entries equal the geometric mean of the diagonal entries (OQP-40's cap), or are bounded by a harmonic mean (this card's subsumed proof). So parametric certificates need algebraic entries or rational entries tailored to the diagonal (harmonic-mean denominators), not polynomials over a fixed denominator.
- **Next step.** Fit an explicit piecewise kernel with the pair-type pattern {00, 22, 0N, N2, NN}, region by region in the ordering of (x; y1, y2; z1, z2). Start with the (0,0) max-middle block and the (1,1) block, then prove PSD of each block kernel as in OQP-40's Lemma 3/4. A p = 3 parametric certificate would give E_{5,5}, and hence L_{5,5}, for every 3x3 A. That is the dimension of the Cha–Lee upper-half counterexample, and Hägele's d = 3 list stops at (4,3).
- Scripts on the same fork branch:
  - turn3_sdp55_apex_rule.py: share rules, including ranks:<digits>, and the 'exact' flag;
  - turn3_sdp55_nblock.py: n-block patterns;
  - turn3_sdp55_pairtype.py: pair-type patterns (default 00,22,0N,N2,NN);
  - turn3_ratkernel55.py and turn3_ratkernel33.py: smooth-kernel classes, with the (3,3) calibration;
  - turn3_polya_p3_55.py and turn3_polya_p3_33.py: parametric three-eigenvalue tests, with the (3,3) calibration.

## Problem
For positive definite A = e^H, B = e^K and integers n, m >= 0, let A_{n,m}(A,B) be the average of tr W over all binom(n+m,n) words W with n letters A and m letters B. Conjecture (lower half of OQP 40):

  L_{n,m}:  A_{n,m}(e^H, e^K) >= tr exp(nH + mK).

For n = m = 1 this is Golden–Thompson. The upper half, tr(A^n B^m) >= A_{n,m}, is false (Cha–Lee, arXiv:2603.19927; 3x3, n = m = 5).

## Literature (checked 2026-12-19)
- Hägele, arXiv:2611.00129 (Oct 2026): L_{n,m} holds for min(n,m) <= 2 in every dimension, for d <= 2 with all n, m, and for d = 3 with n+m <= 7. The route is the intermediate inequality E_{n,m}: A_{n,m}(A,B) >= tr (A^{n/m} B)^m, followed by Araki–Lieb–Thirring (ALT). E_{n,m} is proved for m <= 2 (eigenbasis path weights are nonnegative), for d <= 2, and for d = 3 at (3,3) and (4,3) by computer-assisted Bernstein certificates. Remark (iii) there: (3,3) and (4,3) are open for d >= 4.
- The OQP page and the formal-conjectures entry list the lower bound as open. [Corrected above: the OQP-40 repository and Correia (Zenodo) already prove (3,3) and more in every dimension.]

## Notation for (3,3)
V = tr A^3B^3, E = Re tr A^2BAB^2, C = tr (AB)^3.
A_{3,3} = (3V + 6E + C)/10, so E_{3,3} <=> V + 2E - 3C >= 0. ALT then gives L_{3,3} (tr (e^H e^K)^3 >= tr e^{3H+3K}).

## Subsumed result (formalized; superseded by the full (3,3) case, see the correction above): E_{3,3} and L_{3,3} when A or B has at most three distinct eigenvalues, in every dimension

Theorem. Let A, B >= 0 be d x d (any d), and suppose A has at most three distinct eigenvalues. Then tr A^3B^3 + 2 Re tr A^2BAB^2 >= 3 tr (AB)^3. The expression is symmetric in A and B, so the same holds when B has at most three distinct eigenvalues. Consequently L_{3,3} holds whenever H or K has at most three distinct eigenvalues, in every dimension. This contains Hägele's d = 3 case of (3,3) with a short human proof, and is new for every d >= 4.

Proof.
1. Three-cycle form. Write A = sum_i l_i P_i (spectral projections). Every term is a sum over index triples of a kernel times t_{ijk} = tr(P_i B P_j B P_k B):
   V + 2E - 3C = Re sum_{ijk} K(l_i,l_j,l_k) t_{ijk}, with K(x,y,z) = x^3 + 2x^2y - 3xyz.
   Only the S_3-symmetrisation S of K matters (cyclic rotation leaves t fixed, reversal conjugates it). Explicitly
   3S(x,y,z) = x^3+y^3+z^3 + sum_sym x^2y - 9xyz,   and   3S(a,a,m) = (a-m)^2 (m+4a).
2. Certificate cone. For each "middle" index k let G^(k) be a real PSD matrix indexed by the other eigenvalue indices. Then
   sum_{i,j} G^(k)_{ij} Re t_{ikj} >= 0,
   because t_{ikj} = tr(X_j^* X_i) with X_i = B^{1/2} P_i B P_k (a Gram form). So V + 2E - 3C >= 0 follows from any such family with
   (a) G^(k)_{ii} = 3S(l_i,l_i,l_k) = D_k(l_i)^2, where D_m(a) = |a-m| sqrt(m+4a), and
   (b) for every triple of distinct indices {i,j,k}: G^(k)_{ij} + G^(i)_{jk} + G^(j)_{ik} = 3S(l_i,l_j,l_k).
   Coefficient matching: two-equal patterns use (a); distinct triples carry 6S on Re t and the certificate gives 2 times the left side of (b).
3. Three values x < y < z. Each G^(k) is 2 x 2 with diagonal D^2, and there is one triple equation. Take G^(k) = diag(D) [[1, mu],[mu, 1]] diag(D) with the same mu = 3S(x,y,z) / R, where R = D_x(y)D_x(z) + D_y(x)D_y(z) + D_z(x)D_z(y). This is PSD iff 0 <= mu <= 1:
   - 3S >= 0 by AM-GM.
   - 3S <= R: use 3S = (y-x)(z-x)(x+2y+2z) - (y-x)(z-y)(y+2x+2z) + (z-x)(z-y)(z+2x+2y) and sqrt(PQ) - (P+Q)/2 = -(Q-P)^2 / (2(sqrtP+sqrtQ)^2). This gives R - 3S = (y-x)(z-y) Phi with
     Phi = sqrt((y+4x)(y+4z)) + y + 2x + 2z - 8(z-x)(z-y)/(sqrt(x+4y)+sqrt(x+4z))^2 - 8(z-x)(y-x)/(sqrt(z+4x)+sqrt(z+4y))^2.
     The first fraction is <= 8z^2/(4z) = 2z and the second is <= 2(y-x)(z-x)/z <= 2y. So Phi >= sqrt((y+4x)(y+4z)) + 2x - y >= 2x >= 0.
   Two or fewer distinct values need only (a). QED.
Numerical check: the exact certificate identity V+2E-3C = sum_k sum_{ij} G^(k)_{ij} Re t_{ikj} matched in 2000 random trials (d = 3..10, random multiplicities, random-rank B). The scalar inequality 3S <= R was checked on 4e5 random triples.

Significance caveat for a future PR: the result settles the d >= 4 case only for spectra with <= 3 distinct values (of A or of B). The central obstruction, four or more distinct eigenvalues on both sides, remains. Formalization would need: projections summing to I, trace expansion into 27 terms, the Gram certificate, and the scalar inequality with square roots.

## General case: same certificate, per spectrum (strong numerical evidence)
- For a fixed spectrum {l_1 < ... < l_p} of A, E_{3,3} holds for ALL B (every dimension and multiplicity) if the finite SDP "(a)+(b) with each G^(k) PSD" is feasible. Writing G^(k) = diag(D) C^(k) diag(D), this asks for correlation matrices C^(k) (unit diagonal) with one linear equation per triple.
- This SDP was feasible for every random spectrum tested: 60 each for p = 4, 5, 6, 8, including two-cluster spectra spanning e^12.
- Homogeneous version: kappa(u,v) is a PSD kernel on (0,inf) with G^(m)_{ab} = m (a-m)(b-m) kappa(a/m,b/m). It is feasible on geometric grids with ratio span up to 4e7 (grid 3^k, k <= 16). The false inequality E >= C (Re tr A^2BAB^2 >= tr(AB)^3) becomes infeasible on the same grids, so the test discriminates.
- Structure of solutions:
  - kappa(t,t) = 1 + 4t is forced. The polynomial particular solution kappa = 1 + 2u + 2v is not PSD.
  - The all-ones correlation (rank-one kernel D D^T) overshoots, by R - 3S >= 0 per triple.
  - A solution exists that is rank-one on pairs below the middle. The correlation for a straddling pair a < m < b then depends only on b. A near-all-ones solution also exists (all entries >= 0.86 on the grid).
  - Making both extreme middles rank-one is impossible: the forced straddle correlation reaches -1.97.
  - Uniform-mu per triple fails for p = 4 (about a third of middles not PSD).
  - A rank-2 kernel cos(Theta(log a/m) - Theta(log b/m)) does not fit (least-squares residual 0.08).
- Polynomial-in-sqrt(lambda) versions of this certificate are contained in word-SOS and are infeasible (see below). Piecewise power features (exponents in (1/4)Z within [-1,2], separately on a<m and a>m) are infeasible even for the known Lieb–Thirring case tr A^3B^3 >= tr(AB)^3. Adding Brownian-type PSD atoms (min(a,b), m^2/max(a,b), min(a,b,m), Schur-multiplied by piecewise half-integer power features with exponents 0..3) is also infeasible for both E_{3,3} and the Lieb–Thirring case. The general kernel is therefore not of these algebraic or piecewise-algebraic types. Cauchy- or logarithmic-mean-type pieces are untested.
- Next step: find an explicit PSD kernel solving the per-triple equation for all triples. That would prove E_{3,3}, hence L_{3,3}, in all dimensions (Hägele remark (iii)).

## Extension to E_{n,3} (numerical; the open (4,3) case included)
The certificate argument applies verbatim to E_{n,3}. Take the kernel K(x,y,z) = avg_g x^{g1} y^{g2} z^{g3} - (xyz)^{n/3} over compositions g of n into three parts, with x, y, z eigenvalues of A. For A with at most three distinct eigenvalues, E_{n,3} in every dimension follows from three scalar conditions:
- 3S(a,a,m) >= 0;
- 3S(x,y,z) >= 0;
- 3S(x,y,z) <= sum_m sqrt(3S(o1,o1,m) 3S(o2,o2,m)).
All three hold on 4e4 random triples for each n = 1..9 (minimum margin about 0, i.e. at roundoff). An analytic proof is still needed for n != 3; for n = 3 it is the bound Phi >= 2x above.
The per-spectrum SDP for E_{4,3} (diagonals D_m(a)^2 = 3S(a,a,m)) was feasible for 30 random spectra each at p = 4, 5, 6.

## Turn 2 (2026-12-19, w-5): structure, slack, and a tropical obstruction

### Sharp slack constant for E - C (computation)
- Compact form: E - C = Re tr(AB Z^*Z) with Z = [A,B]. So E_{3,3} <=> tr(Z^*AZB) + 4 Re tr(AB Z^*Z) >= 0.
- L-BFGS minimisation of R/Q = (E - C)/(V + C - 2E), 30-40 restarts each:
  - d = 2: min R/Q = 0, so E >= C in dimension 2.
  - d = 3, 4, 6: min R/Q = -5.7686e-4 in all three dimensions.
- The extremiser is 3x3 with A and B both of rank 2 and the same spectrum {0, 0.0204, 0.9796}. B's top eigenvector lies almost entirely in ker A. The minimum seems to sit on the boundary of the PSD cone and does not depend on dimension.
- So c V + (1 - 2c) E >= (1 - c) C holds numerically for every c >= 5.77e-4. E_{3,3} is the case c = 1/4, which leaves a factor of about 430 of slack.
- Even so, every certificate cone tried so far (below and in the earlier sections) fails or is only feasible per spectrum. The large slack in the inequality does not carry over to slack in the Gram cone: the grid SDP's best minimum eigenvalue is only 0.019.

### Tropical regime cannot refute the lower half at leading order (argument)
Setting: A = U diag(x^alpha) U^*, B = V diag(x^beta) V^* with fixed unitaries, O = U^*V, E = {(i,j) : O_ij != 0}, and x -> 0+.

1. **Exponent of the exponential side.** tr exp(nH + mK) = tr x^M with M = n U diag(alpha) U^* + m V diag(beta) V^*. Its exponent is lambda_min(M).
2. **Claim: lambda_min(M) >= kappa_pair := min_{(i,j) in E} (n alpha_i + m beta_j).**
   - Proof. For a unit vector w put p_i = |<u_i,w>|^2 and q_j = |<v_j,w>|^2.
   - For any index set I, span{u_i : i in I} lies inside span{v_j : j in N(I)}. Hence p(I) <= q(N(I)).
   - By Hall's (supply-demand) theorem there is a coupling pi of p and q supported on E.
   - Then <w,Mw> = sum_E pi_ij (n alpha_i + m beta_j) >= kappa_pair.
3. **Exponent of the word side.** In every word W, the walk that stays at a minimising pair (i,j) has cost kappa_pair and coefficient |O_ij|^{2r(W)} > 0, where r(W) is the number of runs.
4. **Cha–Lee mechanism.** Their mechanism is a multi-run walk, for example u1-v2-u2-v1-u2-v2 with O_11 = 0. It is cheaper than every single pair exactly when 2/n + 2/m < 1, which reproduces their threshold min(n,m) >= 5. Such walks only lower the exponent of p_{n,m}, so in this regime they can only help L_{n,m} (and E_{n,m}, since integer letter distributions dominate the fractional word (A^{n/m}B)^m).
5. **What a counterexample would need.** Either
   - (a) an exact cancellation of the strictly positive single-pair coefficients at order x^{kappa_pair}, against signed multi-pair cycle terms of equal cost; or
   - (b) an equality case lambda_min(M) = kappa_pair with leading coefficient c_p < mult(lambda_min).
6. **Equality cases tried.** In the d = 3 equality pattern with O_11 = 0, equality forces |O_12| = 1 or |O_21| = 1, so A and B share an eigenvector and the problem decouples.
7. **Numerical check.** A random search (3000 structured Givens/permutation unitaries, (n,m) = (4,4), d = 3) found kappa_min - lambda_min(M) <= 0 every time, up to 1e-14.

### Certificate searches this turn (all negative; computation)
- **Diagonal-slack relaxation.** A PSD kernel plus a nonnegative diagonal is PSD. So off-diagonal Gram values only have to come from a PSD kernel whose diagonal is at most D_m(a)^2. This allows kernels that jump at the diagonal.
  - Least inf-norm residual of the triple equation over random triples spanning e^{+-4}, using piecewise power features (separately below and above the middle) with a PSD coefficient matrix:

    | features | residual |
    |---|---|
    | {0, 1/2, 1} | 0.017 |
    | {0, 1/2, 1, 3/2} | 9e-4 |
    | {-1/2, ..., 3/2} | 3e-4 |
    | {-1, ..., 2} | 3e-5 |
  - Adding sqrt(1+4u) u^e features gives 3e-5 at best.
  - Adding OU factors (min/max)^lambda with lambda in {0, 1/4, ..., 2} gives about 1.5e-4.
  - None reaches 0. The kernel is not finite-rank in these features, even with jumps at the diagonal.
- **m-independent kernels.** Any kernel K_m(a,b) = m + 4 rho(a,b) (the general solution is rho = (a+b)/2 + (a-b)(F(a) - F(b))) violates the 2x2 Cauchy–Schwarz bound as b/a -> infinity. The ansatz eta_m(a,b) = (b-a)(F_m(b) - F_m(a)) with homogeneous F fails the same way.
- **The triple equation decouples per triple.** Any two of the blocks below-below, straddle, above-above determine the third.
- **Grid SDP (r = 1.6, N = 8).**
  - Making all upper points share one Gram vector per middle is feasible ("above rank-one"), as is the below rank-one structure. Only both at once is infeasible.
  - In the above rank-one solution, the inverse of the Schur complement on the lower block is nearly tridiagonal, i.e. Markov-like.
  - But the semiseparable ansatz W - cc^T = f(min) h(max) leaves least-squares residual 6e-4 at N = 10, r = 1.5, with rank-1 or rank-2 parts.

## Artifacts
Scripts (symbolic identity checks, certificate check, per-spectrum and grid SDPs) are on fork branch refined-bmv-33-three-cycle under experiments/refined-bmv-lower-bound/. Turn-2 scripts (feature/OU kernel searches, semiseparable ansatz, tropical exponent search, slack minimisation) are in the same directory. Nothing there is formalized.

## Identities found (all verified)
- V + 2E - 3C = Q + 4R, where Z = [A,B], Q = tr(Z^*AZB) = ||A^{1/2} Z B^{1/2}||_2^2 = V + C - 2E, R = E - C. Hence E_{3,3} <=> 2(V - C) >= Q.
- With S = A^{1/2}, W = [S,[S,B]] (Hermitian):
  - V + 2E - 3C = tr(Z A Z^* B) + 4 tr(Z Z^* S B S) + (2/3) tr W^3.
  - V - C = tr(Z A Z^* B) + 2 tr(Z Z^* S B S) + (1/3) tr W^3.
  - tr W^3 is indefinite (normalized minimum -0.577). Numerically 2tr(ZZ^*SBS) + tr(W^3)/3 >= -0.001 Q, so E_{3,3} has large slack.
  - Kernel identity behind this: 3S = sum_m (o1-m)(o2-m)(m + 4 sqrt(o1 o2)) + 2(sx-sy)^2(sy-sz)^2(sz-sx)^2, with s = sqrt.
- Reduction: E_{3,3} <= [V + 2E >= 3 N1] + [N1 >= M >= C], where N1 = tr A^{3/2} B A^{3/2} B^2 and M = tr (A^{3/2}B^{3/2})^2. N1 >= M is Heinz and M >= C is ALT.
  - The lemma V + 2E >= 3N1 holds numerically for d <= 8 (min ratio about 0). In the A-eigenbasis it is sum_{ij} h(l_i,l_j) Re(B_ij (B^2)_ji) >= 0 with h(x,y) = (x^{3/2}-y^{3/2})^2/2 + xy(sqrt x - sqrt y)^2.
  - The (g_i-g_j)^2 part is proved: <[G,B],[G,B^2]> = tr((Y^*Y + YY^*)B) >= 0 for Y = [G,B].
  - The projection case B = P is proved (pointwise h >= 0 against the positive measure tr(dmu dmu)).
  - h is not conditionally negative definite. The entrywise and cut-decomposition sufficient conditions fail for d >= 4.
- E >= M fails slightly: (E - M)/V = -2.7e-5 at d = 6, checked at 40 digits. E >= C also fails: -6e-4 relative.

## Ruled-out routes
- Trace SOS (words in A^{1/2}, B^{1/2}), with or without localizing terms, is infeasible for E_{3,3}. It is also infeasible for every intermediate lemma above and even for the known Lieb–Thirring tr X^6Y^6 >= tr (X^2Y^2)^3. Laurent-word certificates (exponents up to 3) are infeasible.
- Jensen/convexity on the simplex fails: s -> Re tr prod A^{s_j}B is not convex, even for s >= 0 (explicit 4x4 counterexample, 60-digit check).
- Termwise splits fail: E >= C, E >= M, and Re tr(A^{1+x}B^{1-x}A^{1-x}B^{1+x}) >= tr(ABAB) at x = 1/3.
- Commutator comparison: ||[A^{3/2},B^{3/2}]||_2^2 >= Q holds numerically with ratio about 1.995 (it would give E_{3,3} via ALT), but it is not Cauchy–Schwarz-provable.

## Numerical status of other inequalities
- L_{n,m} was minimized for (n,m,d) in {(1,2,2), (2,2,2), (3,1,2), (5,5,3), (6,6,3), (7,3,3), (8,8,3), (5,5,4), (4,4,5)}: the minimum is about 0, attained only at commuting pairs.
- E_{n,m} was minimized for (n,m,d) in {(3,3,3), (3,3,4), (4,3,4), (4,4,3), (5,3,3), (3,4,4), (4,4,4), (5,4,4), (3,4,5), (6,4,3), ...}: no violation.
- The absorption form A_{n,m} >= tr(e^{nH+K} e^{(m-1)K}) and the doubling form A_{n,m}(A^2,B^2) >= A_{2n,2m}(A,B) show no violation in small cases.

## Log
- 2026-12-19 (w-5): literature check; numerics; ruled-out routes; three-cycle certificate framework; proof of the <=3-distinct-eigenvalue case; per-spectrum SDP evidence for the general case.
- 2026-12-19 turn 2 (w-5): compact form E - C = Re tr(AB|Z|^2); slack constant 5.77e-4 (d-independent, rank-2 3x3 extremiser); tropical leading-order obstruction (Hall coupling); negative certificate searches (diagonal slack, OU, semiseparable).
- 2026-12-19 turn 2, late (w-5): formalized the <=3-eigenvalue E_{3,3} theorem in Lean (all checks pass). An extended prior-art search then found the full (3,3) case already Lean-proved (OQP-40, Oct 2026) and the min(n,m) <= 3 and (4,4) cases claimed with Lean (Correia, Zenodo, Dec 2026). No PR; Lean archived on a fork branch; card parked; frontier is (5,5).
- 2026-12-19 turn 2, late (w-5): (5,5) per-middle 5-cycle Gram certificate. Feasible for every tested spectrum with p = 3 and p = 4 distinct eigenvalues; correctly fails for the upper half at the Cha–Lee spectrum. Status re-opened, focus (5,5).
- 2026-12-19 turn 2, end (w-5): (5,5) structure. Exact identity (no slack needed); feasible up to p = 7 (and p = 8 on one spectrum) without systematic margin decay. Smooth global kernels and polynomial parametric p = 3 certificates fail, but so do their analogues at the proved (3,3) case, so the certificate must be order-dependent. The median middle never needs a share per spectrum, but a value-only kernel must give it shares (cluster/Schur argument). The kernel-compatible patterns 'all n-blocks except (0,2)' and the smaller pair-type pattern {00,22,0N,N2,NN} work at p = 5, 6 (pair-type also at p = 7); both extremes are needed; extremes alone and the block-diagonal n-pattern fail at p = 5.
