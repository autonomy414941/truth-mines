# 4D Pure SU(2) Yang-Mills Gap 1 & Gap 2 Rational and Interval Certificates

Declarative, zero-dependency Python standard-library (`fractions.Fraction` and outward-rounded
`RatInterval`) proof certificates for the 4D pure `SU(2)` Wilson lattice gauge theory
intermediate-coupling bridge (`Gap 1` and `Gap 2`):

1. **`su2-wilson-shortbox-1195651`**: Exact rational 8-bin/5-bin degree-4 Bernstein/de Casteljau
   spectral-dual certificate (`C_0 <= 0.359082700924`, `C_1 <= 0.449186990092`) and 28-term
   modified-Bessel curvature enclosure (`48 G + 192(1/8 + q_{1.20} * 1.20 / (2 * 1.19^2)) < 117.78161`)
   certifying positive physical log transfer gap `c >= 0.001` and parabolic string tension
   `tau = 16 / n_0^2` across `[0, 1.195651]` on all integer spatial cubes `L >= 4` at the
   74-ray carry threshold `w_* = 0.020975`.
2. **`su2-arbitrary-aspect-klein-bottle-bridge`**: Outward-rounded rational-interval certificate
   for arbitrary rational short aspects `alpha = t / L in (0, 3/4]` (`theta = 3 / (4 alpha) >= 1`),
   proving `3.5785x` Klein-bottle trigger relaxation (`A_* >= 0.070891242` vs `e_0 = 0.01981`),
   `1.701x` to `6.806x` inductive and `2.805x` to `67.163x` terminal 4D spatial-doubling budget
   gains across `alpha in {1/2, 3/8, 1/4, 3/16, 1/8}`, extended all-integer `J(A, y)` contraction
   from `A = 0.02750` into `< 0.01981` across all even `L >= 28` (`14 <= n <= 500` exhaustive plus
   uniform interval window above `n = 500`), and `Foil S68-A1` (`dA/d(log L) > 0.026` and
   `J^(4)(0.045) > 0.090` inside `(0.0312, A_*]`).
3. **`su2-schatten-ode-and-crossover-staircase`**: Monotone Riemann lower-quadrature certificate
   for the exact transformed Schatten ODE advance `Delta b = (1/(3 L^3)) int du / ((1+u)(1-u^t))`
   (`u = (x/(1+x))^(1/t)`), certifying `>= 7.90x` (`alpha = 1/2`) and `>= 28.34x` (`alpha = 1/4`)
   larger non-perturbative single-step coupling advances than `0.050 L^(-4)`, positive right-hand
   non-perturbative collars from `b_0 = 1.195`, `3.5785x` target relaxation for the spectrally
   augmented multi-scale functional `Q_tilde_N`, and `Foil S68-A2` (`K`-scale crossover plateau).
4. **`su2-pure-lean-f1-f2-and-ward-budgets`**: Outward-rounded rational-interval certificate
   closing Stage-1 Audit Findings `F1` and `F2` with zero C++ dependency (`w_Lean = 0.004975`):
   all integer finite cubes `4q <= L <= 6q` have physical transfer gap `>= 1.044838 / q >> 0.00552 / q`
   at `eps_dots = 0.02919142` (and `>= 0.151674 / q` through `eps = 0.072`) via `y = 3/2`
   coordinate monotonicity; pure-Lean short-aspect signed Green-projected Ward step-scaling
   budgets expand up to `6.806x` inductive and `44.110x` terminal vs the `m_4 / (48 L^4)` junction
   ledger at `alpha = 1/8`; and fixed-`b` spatial doubling from any even `L >= 28` eliminates the
   `[0, b]` strong-coupling integral (`Foil S69-A1`: `1 - I_2(1)/I_1(1) > 0.753`) while landing on
   `(4L)^3 x L` (`4 | 4L`, `F_2 < 0.08725 < f_2(eps_{dots,1/4})`).
5. **`su2-multicomponent-and-mixed-parity-140`**: Exact rational certificate for multi-component
   binary matroids (`r >= 2`) and mixed-parity spin assignments through `b = 1.40`: inter-component
   cut girth `>= 4` forces singular surplus `Delta(A) - sum_i Delta(A_i) >= 2r >= 4` and incidence
   weight multiplier `>= 1.27^(2r) >= 2.60144641`, `3 R_2(1.40) / Q(1.40) < 0.673160 < 1`, and
   the constructive 11-face two-cube mixed-parity witness `A_11` (`Foil S69-A2`) has 4 degree-3
   odd-boundary links on `d(p_*)` with strictly nonzero cumulant `12 Q(1.40)^10 R_2(1.40) > 1.13174e-5`.
6. **`su2-mayer-vietoris-cuprank-and-integer-spin-140`**: Exact `GF(2)` potential cup-product and
   rational Bessel-Chebyshev certificate proving sharp Mayer-Vietoris cup-rank collapse
   `d(A_1) + d(A_2) - 2 rho_S <= d(A_1 uplus A_2)` across matroid-disconnected circuits (`Foil S70-A1`:
   22-face Clifford 2-torus + 3-cube `d: 2 -> 0` at `r = 2`, 46-face genus-2 surface + two 3-cubes
   `d: 4 -> 0` at `r = 3`, non-decaying cumulant `c_hat = +4`), exact all-integer-spin telescoping
   `sum_{j>=1} (2j+1) q_{2j}(b) = (b/2) Q(b)` (`0.7 Q(1.40)` at `b = 1.40`), quadratic/alternating
   identities, and contractive mixed-parity chord weight `p * alpha * g * sigma_even(1.40) < 0.576205 < 1`.
7. **`su2-two-torus-bare-transfer-os-clustering`**: Exact rational two-torus (`1:1` and `3:4`)
   bare transfer-gap and replica-ratio OS clustering certificate for UV-unbounded positive-time
   observables (bypassing both coarse Balaban reflection-positivity loss and the 4D Bounded-Field
   OS No-Go), paired with `Foil S70-A2` certifying Landau-gauge fixed-block failure `> 1` for all
   `n >= 15`, coarse-box 4-volume polymer oscillation blowup `> 4e10` at `beta_* = 2.48` (`> 10^44`
   at `beta_* = 10`), and the 4D deconfined `U(1)` zero-momentum electric-rotor spatial-doubling
   step `(3/2) log 2 > 1.03972`.
8. **`su2-anisotropic-cylinder-ward-all-short-aspects`**: Exact rational 3-color spanning-tree
   transverse Green certificate closing the `RT-383` short-aspect spatial-spatial wrap guard
   (`2 alpha L >= 4r + 1`) across **all** integer temporal periods `2t = 2 alpha L >= 2` (including
   `2t in {2, 4, 6, 8}`, i.e. `L in {8, 16, 24, 32}` at `alpha = 1/8`): proves `Foil S71-A1`
   (folding isotropic `[-2r, 2r]^2` onto `Z / 4Z` wraps frustrated annular links onto the origin
   core `y = 0`, raising variational energy from `3` to `4 > R_2(2)^(-1)`), and proves full-circle
   spatial-wing cylinder coercivity `G_{*, (2L, 2t)}(0, 0) >= R_{2, 2t}(r) I_3 >= R_2(r) I_3`
   with strict 2D-to-1D dimensional resistance enhancement `R_{2, 2}(2) = 1/2 > 1/3`,
   `R_{2, 2}(3) = 3/4 > 23/60`, and `R_{2, 4}(3) = 11/24 > 23/60`.
9. **`su2-mixed-parity-bipartite-cuts-and-torus-commutator-140`**: Exact rational certificate for
   arbitrary-`r` multi-component incidence surplus `(127/100)^(2r) = (260144641/10^8) * (16129/10^4)^(r-2)`,
   exhaustive `GF(2)` hypercube `{0,1}^4` chordal-diaphragm bound `|Chord(A_odd)| <= (1/2) |A_odd|`
   (attained at `8/16 = 1/2` on Clifford tori), `Foil S71-A2` (24-face and `(12 + 4 ell)`-face
   disconnected-odd adjoint cylinder bridges `O_1 uplus E_ell uplus O_2` with `c(O_1 uplus O_2) = 0`
   yet `c_J > 0` and total 4D turning-bridge SV derivative sum `< 1.25e-12` at `b = 1.40`), and
   exact `S^3` quaternionic Pauli transfer `K = diag(1, -1/3, -1/3, -1/3)` giving genus-1
   intersecting meridian/longitude spin-1 chord expectation `(-1/3)^(s_1)` (`c_J = (-1)^(s_1) * 3 Q^(m_1) q_2^(s_1+1)`).
10. **`su2-polycube-diaphragm-sv-budget-and-multistep-ward-bridge`**: Outward-rounded rational-interval
   certificate proving that all 4D opposite-face turning polycube chains (`m >= 21`, arbitrary
   nonempty integer-spin internal diaphragms) contribute `0` negative signed-vacancy charge and
   `< 0.00000805` absolute derivative charge at `(b = 1.40, g = 1.017, alpha = 1.001)` (`< 0.0415%`
   of the `0.0194` residual target), together with a Machin-`pi`-certified 5-step 2-loop dyadic
   short-aspect crossover staircase from `b_0 = 1.195648` past `1.40` (in 1 step: `b_1 > 1.48688`)
   and past `2.50` (in 5 steps: `b_5 > 2.60377`) with `< 24.03%` quadratic replica carry per step
   versus `Foil S71-A3` (`> 3.7986x` fixed-scale 5-step budget overflow without spatial doubling).
11. **`su2-sharp-schur-0669579-and-disjoint-block-dobrushin-nogo`**: Exact rational sextic-root
   certificate for the sharp fractional-time `Psi_{3/2}` Schur-convexity threshold
   `s_Schur = (4(7 - 2 sqrt(10))/9)^(1/3) in (0.669579921871307, 0.669579921871308)` (`1.9128x`
   wider than `0.350049567`, enclosing all short-aspect thresholds up to `alpha = 1/8`), paired
   with the exact Brahmagupta-Fibonacci rational-square reversal witness `Foil S72-A1` at
   `s = 198029801 / 295702416 = 0.6696928746` (`1.13e-4` above `s_Schur`) and the canonical-coupling
   (`b_std = 1.195648`, `e^(b_std cos theta)`) all-size disjoint-block (`8 Q > 2.26047 > 1` for
   `s >= 2`, `4 Q > 1.13023 > 1` for `s = 1`) and single-link (`18 D_std > 8.44018 > 1`, crossing
   `1` at `b_link,std in (0.131030771115, 0.131030771116)`) total-variation Dobrushin no-go theorem.
12. **`su2-non-disjoint-flaps-and-singular-spin2-mixed-140`**: Exact rational certificate for
   mixed-parity Wilson sectors at `b <= 1.40` outside regular-odd and vertex-disjoint-even
   hypotheses (`0.024` residual SV target at `g = 1.016, alpha = 1.001`): constructs the 25-face
   orthogonal double-prism singular-equator spin-`J = 2` witness `Foil S72-A2` (`c_J = 80 Q^24 q_4 > 0`
   via `(1 + chi_1)^2 = 2 + 3 chi_1 + chi_2`), certifies the all-higher-integer-spin (`j >= 2`)
   singular-chord tail `alpha * g * sigma_{even, j>=2}(1.40) < 0.008860` (`< 4%` of `j = 1`,
   `> 250x` below `x^4 = 1.22^4`), and proves `3^(k-1)` crease cancellation on `k`-face hinged
   polyomino flaps (`3(alpha g q_2)^2 < 0.016455` at `k = 2`), bounding all 4D turning polycube
   chains (`m >= 21`) with `>= 1` hinged 2-face flaps to `< 0.00001760` (`< 0.0734%` of `0.024`).
13. **`su2-purity-gronwall-short-aspect-advance`**: Outward-rounded rational Riemann lower-quadrature
   certificate unifying the non-perturbative Wilson multiplicative purity-Gronwall differential
   inequality (`r(b) >= 11/40` for all `b >= 1.191`) with pure-Lean short-aspect Klein-bottle
   ceilings `f_2(eps_dots(alpha)) < 1/e`: certifies `L^4 Delta b > 3.730` at `alpha = 1/4` and
   `L^4 Delta b > 8.314` at `alpha = 1/8` from `D_0 = 10^(-3)` (`> 34.33x` over the `alpha = 1/2`,
   `10^(-3) -> 2*10^(-3)` baseline `0.242176`), paired with the exact rational `2x2` local
   coexistence diagonal-response counterexample `Foil S72-A3` (`D(b_0) < 0.00050 < 10^(-3)` yet
   `(mu_1 - mu_0)/L^3 > 0.999999` and `D'(b_0)/q^4 > 0.0545` at `L = 16`).
14. **`su2-degree-graded-harmonic-gaussian-wick-140`**: Exact rational 4-variable polynomial
   certificate extending the Gaussian-radius contact polynomial and Wick link-deletion formalism
   to arbitrary half-integer and integer spins `j = d/2` (`1 <= d <= 8`) and mixed parities:
   proves `R^4`-harmonicity `Delta_{R^4}(R^d chi_{d/2}(U)) == 0` (placing `R^{2j} D^{(j)}_{mn}(U)`
   purely in the `2j`-th Wiener chaos of `G ~ N(0, (1/4) I_4)`), certifies the trace-free
   symmetric spin-1 Wick identities for `1_even + 2_odd` (`(4/3)<v_1,v_3><v_2,v_3> - (1/3)<v_1,v_2>`
   vs `Foil S73-A1a` naive self-loop discrepancy `+48/65` and `Foil S73-A1b` `5x` ungraded radial
   mismatch `m_8 / m_4 = 5`), `3 spin-1` (`(1/24) Tr(M_1 M_2 M_3)`), and `4 spin-1` (`100%`
   connected 4-cycles in `I_{e}(A)` with rational contact probability `p_{4,4} = 7/10`), and
   verifies the universal `pi`-free rational pairwise-independent `K_3` subgraph law across all
   `12^3 = 1,728` degree triples `(2k_1, 2k_2, 2k_3)`.
15. **`su2-contact-tree-contraction-and-vertex-hinged-mixed-140`**: Exact rational certificate for
   forest-averaged block and contact-tree edge prices at `T = 24576, p = 47/50, A = 167/125`
   (`x < 1.268, y < 1.783, L_{2+2} < 0.25001, L_{2+4} < 0.39513, L_{2+2+2} < 0.28868, L_{4+4} < 0.5829`),
   `Foil S73-A2` (1-link double-cube split `+(16/3) Q^12 - (16/3) Q^12 = 0`), 4D contact-tree
   child-sphere (`< 0.01560` at `2+2`, `< 0.02460` at `2+4`) and closed-polycube (`< 0.02550`)
   attachment contraction at `b = 1.40`, link-disjoint vertex-sharing chords, and the combined
   4D polycube-chain (`m >= 21`) signed-vacancy derivative bound `< 0.0000985` (`< 0.411%` of
   `0.024`) across all intra-cube `1 <= k <= 6` hinged polyomino clusters plus `j >= 2` chords.
16. **`su2-canonical-cell2c-repair-and-multimode-ward-junction`**: Exact rational audit, repair,
   and junction certificate unifying `Exit Cell 2C` and `Exit Cell 2D` with `Theorem 10` in
   canonical normalization `b_std in [1.195648, 2.50]` (`b_{Tr_2} = b_std / 2`): certifies
   `Foil S73-A3a` (`Cell 2C` 4-step `(4,3,5)` witness has `K_min = (44/125) b_std < K_c` and
   `|Tr_2| >= 3/2` gives `9 e^(-2 K_min) > 1.49 > 1`), constructs the repaired `(Z/8Z)^4`
   12-plaquette `(24, 7, 25)` rational thick center vortex (`q_1^11 q_{12} = -I_2`, `Omega = -1`,
   `sigma_p = +1, m_Q = +1`, `K_min = 448368/390625 > 2.60 K_c`, and dual-Peierls rate `< 0.9063 < 1`),
   certifies continuous-interval Griffiths I & II violation on `[1.195648, 2.50]` and `2^4`
   coarse `SO(3)` Neumann fiber gap `2` (`||T_cond||_op <= 15625/18682 < 1`), and proves that
   at `L >= 64` the eighth-aspect pure-Lean signed Ward budget exceeds `Cell 2D`'s 6-mode
   constant-physical-box RG step (`Foil S73-A3b`, `1.64976x` over half-aspect `m_4`) by `> 19.85x`.
17. **`su2-helical-budget-and-nonseparating-torus-patches-140`**: Exact rational certificate
   reconciling the `(5, 9, 11, 12)` helical stream pressure upper bounds (`20` distinct step/pair/diff
   offsets, `111` open-end cuts, `452,984,832` active-link states, `P_N < 0.001852, 0.001936, 0.002872`)
   with the shared-even-surface ranked decoder (`SW + MM = (.010127, .672991)`), expanding the
   sufficient `[0, 1.40]` residual SV derivative budget `5.018x` from `0.0239` to `> 0.11995`;
   constructs the 26-face non-separating torus+domino witness `Foil S74-A1` (`O_24 uplus P_2`,
   failing `MM` Condition 3 with `c_1 = 3 Q^24 q_2^2` and `c_{h>=2} = 0`), proves the all-spin
   handle commutator identity `(1/(2t)) 1_{1 <= h <= 2t-1}`, and bounds all `f >= 2` non-separating
   patches on 4D product and polycube-ring tori (`m_1 >= 24`) to `< 0.0000010` (`< 0.00084%` of
   `0.11995`).
18. **`su2-branched-odd-theta-books-and-mixed-surplus-140`**: Exact rational certificate for
   branched odd supports (`E_4(O) + E_6(O) >= 1`) with even decorations at `b <= 1.40`: constructs
   the 21-face 4-cap branched-odd + spin-1 equator theta-complex `Foil S74-A2` (`O_20 uplus {p_*}`
   in `Z^4`, `E_4(O_20) = 4`), certifies its sign-reversed connected cumulant `c_{h=1} = -144 Q^20 q_2 < 0`
   alongside `c_{h=2} = +80 Q^20 q_4 > 0` and exact vanishing `c_{h>=3} == 0`, proves `> 9.58x`
   (`1.22^4`), `> 11.25x` (`1.27^4`), and `> 65.17x` (`1.97^4`) seam-surplus absorption over all
   integer spins, and bounds all 4D 4-branch polycube theta-books (`m_tot >= 21`, all `h >= 1`) to
   `< 10^(-7)` negative and `< 0.00000150` derivative SV charge (`< 0.00126%` of `0.11995`).
19. **`su2-zero-flint-theorem10-prime-and-staticfree-junction`**: Pure-stdlib zero-`flint`
   `fractions.Fraction` / `RatInterval` certificate for `Signed Replica VIII + IX` (`Theorem 10'`):
   verifies the 16-variable 4-link quaternionic creation series `[1, 4, 24, 64, 64, 0, 0]` and
   `[1, 0, 48, 160, 624, 1152, 768]`, neutral log-gap ceilings `< 8.073, 7.668, 7.667, 6.415, 5.956, 5.722`,
   all `192` single-step intervals and all `41 + 612 = 653` rectangular `(Q, w)` cover leaves
   proving `F_p(b; 2L, L) <= 32 F_p(b; L, L)` for all integers `L >= 3.6 L_0` (`b >= 1`), `3 L_0`
   (`b >= 2.48`), `2.8 L_0` (`b >= 4`) (`1024x` smaller than `3072 L_0`), proves 4-doubling
   (`h = 8 L_0`, `32,768x` smaller than `2^18 L_0`) discharge of the `1/65536` winding/static-potential
   purity test (`< 1.89e-6 < 1/65536`), and certifies mid-link RP necessity `Foil S74-A3`.
20. **`su2-higher-nullity-odd-and-crossing-torus-sv-140`**: Exact rational certificate for
   higher-nullity odd supports and vertex-intersecting mixed patch boundary networks outside `MX`
   and `PSC` at `b <= 1.40`: constructs the 24-face pure-fourfold (`E_4 = 4, E_6 = 0, k = 3`) and
   62-face sixfold (`E_6 = 4, E_4 = 0, k = 5`) odd theta-complexes `Foil S75-A1a` in `Z^4` whose
   fundamental Ursell cumulants `c = -16 Q^24` and `c = +320 Q^62` strictly exceed `PSC` Eq. `(1)`
   (`13.9001 Q^24`, `11.217 Q^24`) and raw sixfold incidence (`60.441 Q^62`) without the binary-kernel
   sheet-basis hypothesis while summing over all odd spin tuples and all 4D polycube caps (`m >= 24`)
   to `< 0.00000040` negative and `< 0.000240` derivative SV charge; constructs the 27-face Clifford
   torus + two transversely vertex-crossing patches `Foil S75-A1b` (`c_{1/2;1,1} = -3 Q^24 q_2^3 < 0`),
   proves the doubly-unital Kraus-channel Cauchy-Schwarz sewing bound `|(2t) J(t; h_1, h_2)| < 1`
   (`1 - 4/(4 t^2 - 1)` at `h_1 = h_2 = 1`) and `< 0.00000110` 4D crossing-torus SV derivative sum;
   and certifies `Foil S75-A1c` (55-plaquette conditional two-color correlation `-531441 / 281476198 < 0`
   at `t = 0.36`) plus the incidence-only `X = 1.293` helical SV reconciliation (`(.014636, .84003)`,
   residual `> 0.02787`, `< 0.90%` consumed).
21. **`su2-zero-flint-signed-replica-ix-full-and-x-first-box`**: Pure-stdlib zero-`flint`
   `fractions.Fraction` / `RatInterval` certificate completing all six rows of `Signed Replica IX`
   (`121` leaves at `Q in [2, 4], d_0 = 0.014, K = 32` and `236` leaves at `Q in [2, 4], d_0 = 0.01981,
   K = 41 < K_crit = 49.006668`, proving relative spatial doubling down to `L >= 2 L_0`, `1,010`
   leaves total across `IX`) together with `Signed Replica X` first-box (`q_0 = 1`) two-axis
   Gamma-contour spatial doubling `8 a_3(theta) <= 32` (`24964/1635 < 15.2686` at `theta = 3`,
   `1752305071616/157501916481 < 11.1257` at `theta = 4`, `< 8.1854` at `theta = 8`), rational-interval
   kernel concavity `(a+1)^2 (log^2(a+1))' >= 4 log 2 > 2 - (log 2)^2 >= (a+1)^2 ((a/(a+1)) z(2-z))'`,
   the sharp 4-variable separate-Laplace endpoint polynomial `Foil S75-A2` saturating `32`, and the
   rational partition-function gap equivalence `(RF)`.
22. **`su2-rainbow-halmos-heatbath-and-so3-z2-ward-junction`**: Exact rational audit, repair, and
   `SO(3) x_eta Z_2` thin-wrapping crossover certificate for `Exit Cell 2`: proves `Foil S75-A3a`
   (`1276307` Theorem 2 unweighted block anticommutator bound `1 - 18/r + 3/r^2 < 0` fails even at
   `b = 0` for all `1 <= r <= 17`, requiring `4 * 18^4 = 419,904` links for `+1/108`) and repairs it
   via the Halmos two-projection + Birkhoff cross-ratio inequality `{Q_e, Q_f} >= -tanh(b)(Q_e + Q_f)`
   (recovering `1` at `b = 0` for all `r >= 1` and global heat-bath gap `1 - 18 tanh(1/19) > 0.0535`
   on all `L >= 4`); constructs the optimal Hurwitz-`A_4` rainbow 4-coloring of all `4 |V|` links on
   every even 4-torus (`chi(G_link) = omega(G_link) = 4`, `(0, 6, 6, 6)` neighbors by color, `2x`
   fewer macro-projections than 8-color checkerboard) alongside `Foil S75-A3b` (`3 Q(5/2) > 1.5215 > 1`);
   and certifies that on Peierls-ordered `SO(3)` backgrounds (`|Tr_2 U_p| >= 48/25`), the `Z_2`
   thin-plaquette finite-size wrapping defect across `[1.195648, 2.50]` is `> 859x` (`b = 1.195648,
   L = 384`) and `> 9,200x` (`b >= 1.40, L = 64`) smaller than the eighth-aspect pure-Lean Ward budget.
23. **`su2-irregular-shared-seam-and-multicrossing-unit-sv-140`**: Exact rational certificate for
   `(2 odd + 2 even)` irregular link-incidence seams and multi-crossing (`deg_X >= 2`, `K_3` and `K_4`)
   unit-perimeter vertices outside `TB` and `IU` at `b <= 1.40`: constructs the 31-face embedded
   `(Z/5Z)^4` mixed witness `Foil S76-A1a` (`O_24 uplus {p_lon} uplus E_6`) having strictly positive
   joint moment `m = +18 > 0` yet strictly negative connected cumulant `kappa = 18 - 3*9 = -9 Q^24 q_2^7 < 0`,
   certifies `F_2` cap solvability of a 12-plaquette Mobius twist collar around a single unit square in
   `[0, 3]^4 \ {p_0}` versus Alexander-Whitney mod-2 linking two-sidedness when a closed 14-face 2-sphere
   meets `O` along `d(p_0)`, establishes the `C^2 x C^2` swap-operator multi-crossing law `|m_{RP^2}(K_k)| = |(-3)^k - 3|`
   (`6, 6, 30, 78` for `k = 1..4`, `15x` and `351x` above naive `(1/3)^binom(k,2)` and violating `IU`'s
   uncharged `w^k = 0.456^k` ceiling at `R = 1`, `Foil S76-A1b`) alongside the embedded 44-face pure-degree-2
   orientable torus `O_{K_3} subset (Z/5Z)^4` realizing `(1, 3, 3, 3, -3, -3, -3, +15)` at one 6-ray
   vertex, and bounds all `d in {6, 7, 8}` multi-crossing local ratios (`< 0.0052` of `Lambda_1^d`) and
   all 4D `(2 odd + 2 even)` closed-polycube seam attachments (`< 0.0000050` neg, `< 0.000120` der,
   `< 0.23%` of `IU`'s `0.05448` residual SV budget).
24. **`su2-star-decimation-kp-obstruction-and-cutlink-block-resummation`**: Exact rational certificate
   auditing spatial-checkerboard 6-staple star decimation (`max K_{b_0} in (18.0641, 18.0642)`, strict
   midpoint log-concavity `Foil S76-A2a` proving negative spin-1 pair-character projection of `log K_b`),
   certifying the 2-family `[1.19330325, 1.19330328]` and 3-family `[1.17134262, 1.17134266]` link-based
   Kotecky-Preiss failure thresholds below `b_0 = 1.195648` and Gruber-Kunz failure at `b = 1.19`
   (`Foil S76-A2b`), proving the 4D 3-cube overlap dichotomy (`60` single-cut-link vs `18` single-face
   neighbors per 3-cube, `30` vs `36` pairs per link) and exact cut-link block-cumulant cancellation
   `kappa_b(C_1, C_2) = 16 u_1^12 - (4 u_1^6)^2 = 0` (eliminating the `690 w^2 e^(23 a)` family, reducing
   3-cube incompatibility degree `78 -> 18`, and keeping the 2-connected plaquette-block test `< -0.121 < 0`
   at `b = 1.40`), plus explicit rational cylinder-gap interpolation constants (`q(2 b_0) < 4.731,
   K < 12.66, D < 0.472 => b_1 > 1.19878 > b_0` at `m_0 = 1/10`).
25. **`su2-bianchi-monopole-exclusion-and-coforest-equator-concentration`**: Exact rational certificate
   for `SO(3) x Z_2` monopole exclusion and equator-defect concentration across intermediate and weak
   coupling: proves Non-Abelian Bianchi geodesic `Z_2`-monopole exclusion `m_c = +1` whenever
   `|Tr_2 U_p| > sqrt(3)` (`6 arccos(24/25) < 1.703 < pi` at `48/25`) paired with 12-link rational
   Pythagorean `SU(2)(Q)` 3-cube monopole witnesses `Foil S76-A3a` (`(56/65, 33/65)` and `(209/241, 120/241)`,
   `m_c = -1`, `min |Tr_2 U_p| > 1.7197` approaching `sqrt(3)`), verifies Hurwitz-`A_4` rainbow color-0
   partition of all `6 L^4` plaquettes into `L^4` link-disjoint 6-stars and certifies intermediate-coupling
   equator-defect lower bounds `P(|Tr_2 U_p| < 48/25) >= 0.728, 0.658, 0.202` at `b = 1.195648, 1.40, 2.50`
   (`Foil S76-A3b`), and constructs the exact `3 L^4 - 3` triangular leaf-peeling co-forest (`765` plaquettes
   on `(Z/4Z)^4`) combined with cotree vMF(`8 b`) variational bounds to certify volume-uniform (`all L >= 4`)
   weak-coupling concentration `b * E[1 - Tr_2 U_p / 2] < 6.10` (`P(Tr_2 U_p < 48/25) < 0.0610` at `b = 2500`).
26. **`su2-nonunit-double-crossing-and-open-partial-seam-sv-140`**: Exact rational certificate for
   non-unit (`f >= 2`) multi-edge zero-genus sphere crossings and open-patch `(2 odd + 2 even)`
   partial boundary-link overlaps at `b <= 1.40`: constructs `Foil S77-A1a` on `(Z/5Z)^4` (24-face
   pure-degree-2 odd torus `O_{24,dom}` with 8-face open arch `P_1` and 3-face open Z-bridge `B`
   sharing `3` boundary links while retaining `3` and `5` private `(2 odd + 1 even)` links on `O`,
   giving `m_{P_1 u B} = 0`, `m_{O u P_1 u B} = kappa = +9`, and crossing-longitude `36`-face
   cumulant `kappa = -1 < 0` decomposed via length-independent Clebsch-Gordan seam fusion `H = 0`
   singlet `-3` + `H = 1` triplet theta-cut `+2` + `H = 2` `0`), constructs `Foil S77-A1b` (sharp
   minimal `|O| = 10` `19`-face unit+arch and symmetric `|O| = 24` `34`-face domino+arch double
   transverse crossings on genus-zero 2-spheres `delta = 0` with `m = +4` and normalized ratio
   `(-1/3)^2 = 1/9`), and bounds the 4D SV negative (`< 0.000058`) and derivative (`< 0.000780`,
   `> 70.4x` inside `IU`'s `0.05448` and `> 36.0x` inside `SW+MX+PSC`'s `0.02787` residual budgets)
   contributions across `[0, 1.40]`.
27. **`su2-rainbow-conditional-kl-and-subtracted-ward-tail`**: Exact rational certificate for
   unconditional Hurwitz-`A_4` rainbow conditional KL subadditivity (`sum_{e in C_c} E_P[D_KL(P_e(.|V)
   || Q_e(.|V))] <= D_KL(P || Q)` with constant `1` across all `b > 0`), DLR twist-seam cancellation
   outside `d*(Sigma_tw)` (`3,136 / 2,458,624 = 1/784` links at `L = 28`), two-sided convex
   Birge-Massart binary KL bounds (`-sqrt(2 Q(A) eps) <= P(A) - Q(A) <= sqrt(2 Q(A) eps) + 2 eps`),
   `Foil S77-A2a` (unsubtracted union-bound Ward defect blowup `> 2.76e7 >> 1` at `L = 28, b = 2.50`),
   and `Foil S77-A2b` (`> 74x` failure of unconditional marginal Shearer KL subadditivity on `M = 81`
   correlated links without complement conditioning).
28. **`su2-so3-adjoint-concentration-and-antipodal-star-chernoff`**: Exact rational certificate for
   volume-uniform (`all L >= 4`) `SO(3)` adjoint plaquette defect concentration `b * E[3 - chi_3(U_p)]
   <= 6089/125 = 48.712 < 48.80` and hemisphere recovery `1 - Tr_2 U_p / 2 <= (3 - chi_3(U_p))/4 +
   2 * 1_{Tr_2 U_p < 0}` via `3 - chi_3 = 4(1 - x)(1 + x) <= 8(1 - x)`, `Foil S77-A3a` (pure `SO(3)`
   center-vortex blindness `3 - chi_3(-I_2) = 0` and exact `2^6 = 64`-twist degeneracy on `T^4`),
   `Foil S77-A3b` (`5`-anti-aligned staple single-plaquette negative conditional trace `< -1.42 < 0`
   vs positive 6-star sum `> +5.74 > 0` at `b = 1.40`), and exact `S^3` antipodal pairing (`U_e <-> -U_e`)
   proving `E[exp(-b sum_{r=1}^6 Tr_2 U_{p_{e,r}}) | V] = 1` identically and conditional sub-exponential
   Chernoff domination `P(sum_{r=1}^6 Tr_2 U_{p_{e,r}} <= -2 alpha | V) <= exp(-2 b alpha)` (`< 2.26e-4`
   at `b = 1.40` and `< 3.1e-7` at `b = 2.50` for `alpha = 3`).
29. **`su2-higher-spin-nonregular-connectors-and-odd-remainders-sv-140`**: Exact rational certificate
   for higher-spin (`j >= 3/2`) odd remainders and non-regular inter-surface tube connectors above size
   `20` (`|F| >= 21`) inside the `0.03568` residual SV derivative budget across `[0, 1.40]`: proves the
   closed-form odd-remainder Bessel telescoping identity `sigma_{odd,>=3/2}(b) = sum_{k>=1} (2k+2)
   u_{2k+1}(b) = (b/2) q_2(b)` (`< 0.0510` at `b = 1.40`), constructs `Foil S78-A1a` on `(Z/5Z)^4`
   (`24`-face 4-page book sharing one 4-link degree-4 seam where `3x j=1/2 + 1x j=3/2` activates the
   unique `V_3 subset V_1^(x3)` quartet channel to give `+32 Q^19 q_3^5 > 0` while `3x j=1/2 + 1x j=1`
   vanishes by parity), constructs `Foil S78-A1b` (`36/37/38`-face signed 4-square spin-1 tube connector
   between two link-disjoint 16-face Clifford tori flipping stripped 3-cluster cumulants `+1 -> -1 -> +1`),
   and bounds all 4D Klarner (`50^k` per 4-face cube step) higher-spin odd remainders and non-regular
   inter-surface tubes above size `20` by `< 0.000019` SV negative and `< 0.000470` SV derivative
   (`> 77x` margin inside `0.03568`).
30. **`su2-green-ward-commutator-cancellation-and-rainbow-tail-coupling`**: Exact rational certificate
   for quaternionic `SU(2) subset H` 6-staple collapse `sum_{r=1}^6 U_{p_{e,r}} = k_e (U_e V_e^dagger)`
   (`k_e in [0, 6]`), pointwise Pythagorean conservation `|(div* F)_e|^2 + (sum Tr_2 U_p / 2)^2 = k_e^2 <= 36`,
   `Foil S78-A2b` (`SU(3)` failure of real-linear scalar-multiple group closure via `det(I_3 + diag(-1,-1,1)) = 0`),
   exact `O(4)`-isotropic `S^3` conditional sub-Gaussian MGF domination `E[exp(lam u.(div* F)_e) | V] =
   Phi_{S^3}(k_e sqrt(b^2+lam^2)) / Phi_{S^3}(k_e b) <= exp(k_e lam^2 / (2b)) <= exp(3 lam^2 / b)` across all
   `b > 0` (where `Phi_{S^3}(x) = 2 I_1(x)/x`, tensorizing over the 4 Hurwitz-`A_4` rainbow color classes to `E[exp(lam <alpha, div* F>)]
   <= exp(48 lam^2 ||alpha||_2^2 / b)`), and `Foil S78-A2a` (`5`-orthogonal-staple `k_e = sqrt(26)`
   single-plaquette `O(1)` field-strength bias `> 0.779` at `b = 1.40` vs zero-mean 6-star cancellation).
31. **`su2-precrossover-broad-iv-horizon-vs-ir-ward-seed-separation`**: Exact rational certificate
   separating the pre-crossover UV thermal horizon `(b / ln b)^(5/28)` from the 2-loop physical IR
   crossover scale `R(b)/13 = b^(-51/121) exp((3 pi^2 / 11) b) / 13` (`> 5.95e9x` at `b = 10` and
   `> 2.06e21x` at `b = 20`, `Foil S78-A3a`), proving the 4D periodic torus Green Parseval dichotomy
   between unpaired point-source `l^2`-growth (`||G_4||_2^2 = 2257441/80281600 < ||G_6||_2^2 =
   22110946085201/673190764646400` and dyadic octave constant `15/(4096 pi^4) > 3.7e-5`, `Foil S78-A3b`)
   and uniform dipole/gradient contraction `||grad G_L(d_mu phi)||_2^2 <= ||phi||_2^2` (`all L >= 2`),
   and certifying volume-uniform (`all L >= 28`) sub-Gaussian Green-Ward decay `< 0.037` (`b = 2500`)
   and `< 0.00014` (`b = 6000`) at the `Seed(r_*)` threshold `0.01981` on `L_0 = 28` sheet probes.
32. **`su2-forest-contact-factorization-and-noncactus-2k3-sv-140`**: Exact rational certificate for
   acyclic forest-contact factorization of pure-degree-2 multi-sheet Haar moments (`Foil S79-A1a`,
   certifying exact vanishing of connected cumulants on 16-face `6+10` L-corner and 22-face `6+10+6`
   3-sheet forest contacts vs the sharp minimal `16`-face `6+10` shared 4-cycle contact `kappa = +16`),
   `Foil S79-A1b` (`42`-face `10+14+18` pairwise face-disjoint odd cluster on `(Z/5Z)^4` with `E_6 = 0,
   E_4 = 13` whose vertex corner multigraph at `v_0 = (1,1,1,1)` is the 2-connected non-cactus doubled
   triangle `2 K_3` of nullity `4 >= 2`, producing fractional connected cumulant `kappa = +2816/9 != 0`
   via `6j` denominator `3^2 = 9`), exact minimum face count `>= 26 > 20`, and 4D Klarner (`50^k`) SV
   negative (`< 0.000055`) and derivative (`< 0.001350`, `> 27x` margin inside `0.03568`) bounds across
   `[0, 1.40]`.
33. **`su2-complex-fisher-zerofree-disk-and-first-quadrant-cube-zero`**: Exact rational certificate
   proving simultaneous all-spin complex Bessel majorization `|u_m(z)| <= u_m(1)` and `|2 I_1(z)/z| >
   0.928` on `{|z| <= 3/4}` (establishing `Z_n(z) != 0` on `{|z| <= 3/4}` wherever the absolute character
   cluster expansion holds, unconditionally for all `n >= 320` of either parity via `Signed Replica XIX`,
   discharging the left-collar zero count `Q_left = 0` on coprime consecutive pairs vs `gcd(14, 16) = 2`
   `Foil S79-A2a`; see Claim 37 for buffered Harnack anchors and small-torus signed-vs-absolute separation),
   paired with an exact rational `Q(i)` Rouche + Taylor remainder proof (`Foil S79-A2b`, `rouche_ratio <
   0.67 < 1`) that the 6-face 3-cube partition function `Z_cube(z) = sum_{d>=1} d^2 (2 I_d(z)/z)^6` has
   a simple Fisher zero strictly in the open first quadrant inside `|z - z_0| < 1/50000` around `z_0 =
   1.78084758 + 2.71716985 i` (`Re z_* > 7/4, Im z_* > 27/10`), refuting naive Lee-Yang imaginary-axis
   zero localization.
34. **`su2-coforest-replica-cancellation-and-spinwave-seed-dichotomy`**: Exact rational certificate
   proving two-sided `(3|Lambda| - 3)` co-forest cancellation of both extensive bulk `48 b L^4` and
   one-loop `36 L^4 ln b` divergences in the replica free-energy shift `D_{2L}(b)` (reducing the `ln b`
   coefficient at `L = 14` from unpeeled `5531907/4` `Foil S79-A3a` to exact constant `21/4`, with
   certified single-plaquette domination `2 I_1(b)/b < e^b / b^(3/2)` at `b in {10, 50}`), and establishing
   the all-`L >= 14` (`2L >= 28`) massless vs massive spin-wave replica dichotomy: massless 4D `U(1)`
   (`> 12 e^(-pi) > 0.518 > 26 * 0.01981`) and free 3-color spin waves (`> 36 e^(-pi) > 1.555 > 78 *
   0.01981`, `Foil S79-A3b`) strictly violate `Seed(r_*)`, whereas massive 3-color modes at physical
   crossover scale `M = L m_lat = 12` satisfy `D_{2L} < 0.0100 < 0.01981` (`> 2x` margin) uniformly
   across all `L >= 14`.
35. **`su2-defect-shifted-halfdisk-jensen-strip-zero-compression`**: Exact rational certificate for the
   zero-preserving defect-shifted partition function `hat_Z_Lambda(z) = e^(-6|Lambda| z) Z_Lambda(z)`,
   proving right half-disk non-growth `|hat_Z_Lambda(x + R e^(i theta))| <= hat_Z_Lambda(x)` (`cos theta
   >= 0`), the half-disk Jensen inequality `n_Lambda(x; r) <= (1 / (pi ln(R/r))) ln(hat_Z_Lambda(x-R) /
   hat_Z_Lambda(x))`, and exact two-step telescoping across `[11, B] + i[-1/10, 1/10]` for all `L >= 4`
   replacing linear `O(|Lambda| (B - x_1))` disk-covering bounds (`Foil S80-A1a`) by logarithmic `O(|Lambda|
   ln(B / x_1))` growth (`< 29` zeros per site at `B = 2500`, `> 325x` compression; `< 31` zeros per site
   at `B = 6000`, `> 725x` compression) and `O(1/B)` local collar zero-density decay (`< 0.0006` per site
   at `B = 6000`).
36. **`su2-universal-fourcycle-fusion-and-mixed-noncactus-parity-flip-140`**: Exact rational certificate
   proving the universal all-spin 4-cycle fusion law `m(S_A u S_B) = min(d_A, d_B) d_A^2 d_B^2` (`kappa =
   (min(d_A, d_B) - 1) d_A^2 d_B^2`) across `(d_A, d_B) in {(2,2), (2,3), (3,3), (4,3), (4,4)}`, certifying
   `Foil S80-A2a` (`42`-face non-cactus `2 K_3` mixed `6j`-denominator cancellation `(1,1,2) -> +624`,
   `(1,2,2) -> +2430` vs pure spin-1 quintet `5^2 = 25` denominator `(2,2,2) -> +438858/25`), certifying
   `Foil S80-A2b` (`28`-face crossed Clifford torus `T_16 + C_mer + C_lon` negative-to-positive spin-parity
   flip `(1,1,1) -> -16/3`, `(1,1,2) -> -12`, `(1,2,2) -> -27` vs `(2,1,1) -> +8`), and bounding all mixed
   odd-even non-cactus and crossed-torus SV contributions across `[0, 1.40]` by `< 0.000005` negative and
   `< 0.000020` derivative (`> 1,500x` margin inside the `0.03369` residual budget above size `20`).
37. **`su2-sr-xix-buffered-collar-anchors-and-signed-vs-absolute-foil`**: Exact rational certificate
   proving the sharp imaginary-axis Bessel ratio maximum `0.19205504 < |u_1(3i/4)| = J_2(3/4)/J_1(3/4) <
   0.19205506 < u_1(1)`, verifying the all-parity periodic cut-and-pin log-slack inequalities at `n = 320`
   (`|z| <= 0.750`) and `n = 2^18` (`|z| <= 0.980546`, `D_{2n} < e^(-159)`), certifying buffered
   three-circle Harnack collar anchors at `r = 1/10` (`x_buf = 3/5` saving `192` steps for `n >= 320`, and
   `x_buf = 17/20` saving `272` steps for `n >= 2^18`, vs unbuffered boundary spillover `Foil S80-A3a`),
   and constructing `Foil S80-A3b` (reflection-positive nonnegative `2x2` transfer matrix `T(b) = [[1, b],
   [b, 0]]` with real log-gap `> 0.81 > 0` at `b = 1.19652` across all even `L_t` yet complex Fisher zero
   at `z = +/- i/sqrt(2)` inside `|z| < 3/4`).
38. **`su2-all-parity-infinite-halfstrip-zero-decay-and-cap-compression`**: Exact rational and
   outward-rounded interval certificate establishing the non-asymptotic two-sided continuous Bessel
   Gaussian enclosure `sqrt(2/pi) y^(-3/2) (1 - 3/(4y)) < e^(-y) (2 I_1(y)/y) < sqrt(2/pi) y^(-3/2)`
   (`y > 3/4`), the three-point convex secant bound `ln hat_Z_Lambda(t/2) - ln hat_Z_Lambda(t) <
   18.40 |Lambda| + 6 ln t + 1.3` across all real `t >= 2` and all `L >= 4` (canceling `-(9/2)|Lambda|
   ln t` identically via `(3|Lambda| - 3)` co-forest peeling vs `(3|Lambda| + 1)` cotree vMF Gibbs
   conditioning), and the `C^(1,1)` Green-tent + superharmonic Poisson-Blaschke `O(|Lambda| / x_0)`
   Fisher-zero decay bound on the entire semi-infinite two-loop half-strip `[x_0, +inf) + i[-0.644,
   0.644]` WITHOUT center symmetry (covering BOTH even `n` and odd `m = n + 1`, where unshifted
   `Signed Replica XV` gives `> 4.91 |Lambda|` `Foil S81-A1a`, reducing to `< 1.70 |Lambda| < 2|Lambda|`
   at `x_0 = 56`, `< 0.66 |Lambda|` at `x_0 = 100`, `< 0.013 |Lambda|` at `x_0 = 2500`, and `< 0.0053
   |Lambda|` at `x_0 = 6000`), plus `O(|Lambda| / X)` right-return cap bounds (`< 1.50 |Lambda|` at
   `X = 57.5`).
39. **`su2-bad-rung-trichotomy-and-mixed-sign-flip-140`**: Exact rational binary-matroid (`F_2`-closed
   cycle) moment-cumulant certificate resolving the leaf/tree and mixed odd-even incompatible-link
   regimes at `b <= 1.40`: certifying exact disconnection on the `80`-face zero-rung control (`E_4 = 8`,
   nullity `4`, `M = 128, C = 0`), strictly positive all-spin cumulants `M = C = d^2 in {4, 9, 16}` on
   the `22`-face nullity-`1` single-bad-link pinched leaf surface (`E_4 = 1`, `Foil S81-A2a`), strictly
   positive cumulant `M = 256, C = +64 > 0` on the `38`-face (`26+6+6`, `E_4 = 9`, nullity `5`)
   single-bad-rung cut-edge bridge (`T = 0`), and on the compact `80`-face (`68+6+6`, `E_4 = 10`,
   nullity `5`) two-bad-rung cycle certifying pure-fundamental `(1,1,1) -> (1792/9, -512/9)` alongside
   complete negative-to-positive integer cumulant flips across every mixed odd-even promotion
   (`(1,1,2) -> (448, +16)`, `(1,2,2) -> (1008, +36)`, `(2,1,1) -> (468, +36)`, `Foil S81-A2b`), with
   mixed bad-rung 4D Klarner SV derivative envelope `< 3e-10` (`> 1.1e8x` inside `0.03369`).
40. **`su2-conformal-twoloop-rim-geometry-and-5d-u1-obstructions`**: Outward-rounded rational-interval
   certificate for `Signed Replica XXI`'s conformal two-loop domain `Omega_1` (`alpha = 11/(3 pi^2)`,
   `k = 51/121`, contraction `alpha k < 0.157`, strip heights `< 0.652` on `u > -0.481`, `< 0.634` on
   `u >= 0`, `< 0.620` on `u >= 0.73`, left-edge containment `0.73^2 + 0.652^2 < 0.980^2 < 0.980546^2`,
   right-edge conformal expansion `0.04(1/alpha - k/2) > (k/2)(0.652/3)^2`, and conservative bit
   thresholds `2^(-3831)` at `X = 19`, `2^(-11763)` at `X = 57.5`), paired with `Foil S81-A3a` (exact
   4D `{0,1}^4` 8-edge binary matching hitting all `24/24` squares once vs 5D `{0,1}^5` vertex-disjoint
   matching ceiling `64 < 80` squares and `8 < 10` plaquettes/site) and `Foil S81-A3b` (4D `U(1)`
   `D_{2n}(8) > 0.105 > 5 * 0.01981` forcing `liminf_{n->inf} Q_n^(U(1))(8)/n > 0` in the exterior rim).
41. **`su2-odd-parity-fullstrip-center-twist-and-all-parity-ibp-threshold`**: Exact combinatorial and
   outward-rounded rational-interval certificate extending `Signed Replica XX`'s full-strip `< 4 V`
   Fisher-zero theorem (`|Im zeta| <= 0.644`, no restriction on `Re zeta`) to EVERY ODD lattice side
   `m >= 6553` (`< 3.99986 m^4` at `m = 6553`, `< 3.99672 m^4` at `m = 65537`, hence ALL integers
   `L >= 6552` of either parity) via the hyperplane-seam center twist `(tau U)_{(v,i)} = (-1)^{sum_{j<i}
   v_j} U_{(v,i)}` (`|Sigma_seam| = 6 m^3 = (6/m) V` unflipped seam plaquettes) and antipodal-`S^3`
   invariance on `(m - 1)^4` unbroken parity-matched interior links, paired with an outward-rounded
   integration-by-parts + Abel-summation harmonic-subtractor bound certifying `< 1.983 L^4 < 2 L^4` on
   `[2.1, +inf) + i[-0.644, 0.644]`, `< 0.401 L^4` on `[11, +inf)`, `< 0.0689 L^4` on `[56, +inf)`
   (`24.3x` sharper than `Claim 38`), and `< 0.0380 L^4` on `[100, +inf)` for EVERY integer `L >= 2`
   of either parity.
42. **`su2-complex-bessel-strip-contraction-2d-zero-freeness-and-rim-pole-foil`**: Outward-rounded
   rational-interval certificate proving via Turan's Bessel inequality, Weierstrass-Mittag-Leffler
   real-part domination `Re(I_j(x+iy)/I_{j+1}(x+iy)) >= (x/r) I_j(r)/I_{j+1}(r)`, and the exact
   parabolic factorization `(x sqrt(r^2+1))^2 - (r^2-x)^2 = (2x - y^2)(x^2+y^2)` seamlessly overlapping
   `Claim 32`'s disk `|z| <= 3/4` at `x = 1/4` that `|I_{j+1}(z)/I_j(z)| < 1` across the entire infinite
   half-strip `[0, +inf) x [-0.644, 0.644]` and `< 0.952` on `[0, 20] x [-0.644, 0.644]`, forcing exact
   exterior zero-freeness `Q_n^(2D)(19) = 0` for all `n >= 8` in 2D periodic `SU(2)` and 4D decoupled
   2D-torus stacks (`tail < 0.190 < 1`), paired with `Foil S82-A2a` (`|u_1(12+i)| > 0.87870 > 0.87826 >
   u_1(sqrt(145))`, refuting radial real-ratio domination) and `Foil S82-A2b` (Pythagorean-angle
   `zeta_k = 3 + k/n + (3/5)i` moment-matched consecutive pair matching `SR XIX/XX/XXII` left-disk and
   strip hypotheses to `< 8.7e-9` at `n = 4` yet retaining `Q_n^(foil)(5) = 2n` exterior rim poles).
43. **`su2-spin3half-and-mixed-badrung-sign-flips-140`**: Exact rational binary-matroid (`F_2`-closed
   cycle) moment-cumulant certificate resolving the higher-odd-spin `j = 3/2` (`d = 4`, `u_3 = I_4/I_1`)
   and three-spin `(j = 1/2, 1, 3/2)` incompatible-link & terraced regimes on `(Z/6Z)^4` at `b <= 1.40`:
   certifying on the `38`-face single-bad-rung bridge `(1,1,3) -> (1024, -256)`, `(1,3,3) -> (4096, +1024)`,
   `(3,1,1) -> (1024, +256)`, `(3,3,3) -> (65536, +4096)`, `(1,2,3) -> (2304, +576)`, on the `90`-face
   4-component terraced zero-rung attachment `(1,1,1,1) -> (1024, 0)` and `(1,1,1,3) -> (4096, 0)`, and
   on the `80`-face two-bad-rung cyclic-good-core cluster refuting `C <= 0` for BOTH pure higher odd
   spin `(3,3,3) -> (396427264/11025, +69028864/11025 > 0)` and mixed odd-odd / three-spin sectors
   (`(1,1,3) -> +256/9`, `(1,3,3) -> +1024/9`, `(3,1,1) -> +30976/225`, `(1,2,3) -> +64`, `Foil S82-A3`),
   while certifying `u_3(1.40) < 0.0125` and absolute SV derivative envelope `< 5e-8` (`> 6.7e5x` inside
   `0.03369`).
44. **`su2-sr-xxv-unit-disk-strip-map-and-indented-contour-equivalence`**: Outward-rounded rational-interval
   certificate analyzing `Signed Replica XXIV & XXV`'s fixed-physical-side mean-logarithm criterion:
   proving via the open-unit-disk factorization `xi = exp(-u(x+i*theta)) in D` (`1 - xi = rho exp(-i*phi)`,
   `0 < rho < 2 cos phi`) that `b(z) = alpha[L(z) + kappa ln(1 + L(z))]` is globally holomorphic on the
   entire open strip `R x (-pi/2, pi/2)` with `sup |Im b(x + i*theta)| < 0.640 < 0.644` (strictly inside
   `SR XX` / `Claim 41`'s `< 4 V` strip), locating the boundary kinematic branch lattice `x_l = ln(256/(pi l))`
   at `x_1 in (4.400, 4.401) < 6` (`Foil S83-A1a`), enclosing the vertical indent bridge `|b(6 + i*theta)| <
   0.50 < 0.936`, and certifying four-segment indented contour dominance (`k >= 15` right-edge chirp
   `(2/pi) exp(2k) > pi B(k)/(2k)` and `k >= 48` strong-bridge `SR XIX` suppression `2 N ln(0.936/0.50) >
   pi^2 B(k)/(4k) + 1000`, yielding `L_k^(2D) = B_k^(loc,2D) = 0` unconditionally in 2D `SU(2)` and 4D
   decoupled stacks), alongside `SR XXV`'s degree-`51` symmetric convolution kernel fixture (`a_0 > 1/306`).
45. **`su2-unpaid-tree-good-components-and-isolated-vertex-clusters-140`**: Exact rational binary-matroid
   (`F_2`-closed cycle) certificate classifying unpaid tree-good-component supports above area `20` and
   auditing the `0.05020` turning-vacancy budget (`D_* <= 25/21`, `g = 1.016`, `alpha = 1.001`) at `b <= 1.40`:
   proving exact vanishing `C == 0` across all spins whenever `E_4` is a forest (`22`-face `P_3` U-tree and
   `30`-face `P_2` L-tree), constructing the minimal unpaid isolated-vertex non-circuits outside BOTH
   nullity-`1` circuits and `DD` cyclic-good-core (`28`-face `E_4 = 5, nul = 3, good = (0, 4)`: `(1,1) -> -16`,
   `(1,2) -> +36`, `(2,1) -> +36`; `34`-face `E_4 = 10, nul = 5, good = (0, 4, 4)`: `(1,1,1) -> +64`,
   `(1,1,2) -> -144`, `(2,1,1) -> +144`, `102` faces smaller than `136`-face `B = (0, -1)`), compactifying
   the terraced suite by `34` faces/rung on `(Z/8Z)^4` (`58`-face `-512/9`, `80`-face `-10112/81` & mixed
   `+64/9`), and certifying turning-vacancy nonlinear negative margin `0.0168107 > 0.0168079` and full 4D
   Klarner animal SV load `< 2e-7` (`> 2.5e5x` inside `0.05020`).
46. **`su2-fourfold-circuit-density-and-sextic-multiclass-cumulants-140`**: Exact rational `F_2`-closed
   moment-cumulant certificate resolving multi-class sixfold (`E_6 >= 1`, degree-`6` link!) contacts on
   `(Z/6Z)^4` at `b <= 1.40`: certifying exact factorization `C = 0` on the `18`-face 3-cube single-sixfold
   star (`E_6 = 1, E_4 = 0, nul = 3`), computing the complete 7-sector table on the `48`-face (`6+10+32`)
   pure-sixfold 4-cycle (`E_6 = 4, E_4 = 0, nul = 4`: `(1,1,1) -> (80, -48)`, `(1,1,2) -> (96, -32)`,
   `(1,2,2) -> (324, +144)`, `(2,2,2) -> (1215, 0)` exact pure-adjoint cancellation, `(1,1,3) -> (96, -32)`,
   `(3,3,3) -> (8704, +3072)` `Foil S83-A3`, `(1,2,3) -> (360, +180)`), verifying the sixfold singular
   density inequality `4e + 2e_6 <= 4(h + k) + (15/8)n`, all `60` external single-link 3-cubes (`5` per edge
   with occupancy gain `824/5 > 160` at `x = 1.27`), and sixfold SV derivative load `< 1e-16` (`> 3.6e13x`
   inside `0.00360`).
47. **`su2-sr-xxv-real-signed-kernel-criterion-and-pole-obstruction`**: Outward-rounded rational-interval
   certificate establishing a purely real signed-kernel quadratic criterion `I_k^real` on `[-2k, 2k]^2`
   for `Signed Replica XXV`'s fixed-physical-side mean-logarithm bounds (`Seed(r_*)`): proving exact
   Parseval factor-of-`2` domination `int_{-2k}^{2k} |G_k(v + i*pi/2)|^2 dv <= 2 I_k^real` across all
   degree-`51` Fourier modes (`a_0 > 0.0368`), sharp global fractional-power control `log^+(x) <=
   (3/(4e)) x^(4/3)` with `(3/2, 3)`-Holder constant `3 * 2^(1/3) / (2e) in (0.69525, 0.69526)` (`L_k <=
   sqrt(8 k I_k^real)`, `B_k^loc <= 2 sqrt(I_k^real)`, and `int ell_k(v)/sqrt(1+|v|) dv < 0.69526
   (I_k^real)^(2/3)`), critical Watson-Macdonald `K_{i*omega}(2*sqrt(m_*))` exponent cancellation
   `cosh(pi*omega) exp(-pi*|omega|) <= 1` (`I_k^real < 0.15 << 2k` at `k = 48`), and `Foil S84-A1`
   showing interior-strip poles (`theta_0 = pi/4`) amplify mode `51` by `> 2100x`.
48. **`su2-3d-minimum-pinch-handle-and-multipinch-invariance-140`**: Exhaustive 3D polycube and exact
   rational `F_2`-closed matroid certificate closing all higher-order multi-pinch isolated-vertex
   non-circuits inside the `0.05020` turning-vacancy budget at `b <= 1.40`: enumerating all `1 + 3 +
   15 + 86 + 534 = 639` canonical connected 3D polycubes (`|P| <= 5`) to prove zero pinched polycubes
   (`E_4 >= 1`) exist for `|P| <= 4` and every `|P| = 5` pinched polycube (`24` orientations) has `22`
   faces (`+16` faces over a `6`-face cube, `E_4 = 1`, `nul = 1`), certifying exact pinch-handle Haar
   and `F_2`-matroid invariance on the `44`-face two-isolated-vertex double-pinched 4-cycle cluster
   (`E_4 = 6`, `nul = 3`: `(1,1) -> -16`, `(1,2) -> +36`, `(2,1) -> +36`, `(2,2) -> 0`, `(1,3) -> +64`),
   and bounding the entire all-order `r`-pinch (`r >= 1`) geometric series below `5e-7` (`2.08e-8 <<
   0.05020`, per-pinch damping `< 1e-6`).
49. **`su2-sixfold-fourcycle-allspin-fusion-law-and-adjoint-trichotomy-140`**: Exact rational
   representation-theoretic and binary-matroid certificate giving the universal closed-form moment and
   cumulant formulas across ALL spins `(d_1, d_2, d_3) in Z_{>=2}^3` on the `48`-face (`6+10+32`)
   pure-sixfold 4-cycle `A_48^(6)` (`E_6 = 4`, `E_4 = 0`, `nul = 4`): verifying `27/27` exact identity
   on `(Z/6Z)^4` for `d_i in {2, 3, 4}` (`M = d_1^2 d_2^2 dim Inv(End V_{d_1} x End V_{d_2} x End V_{d_3})`,
   `C = d_1^2 d_2^2 N_3^int` for `d_1 != d_2` and `d^4(N_3^int - 4(min(d,d_3)-1))` for `d_1 = d_2 = d`),
   proving the infinite-lattice sign trichotomy across `[2..16]^3 = 3,375` triples (`C < 0` ONLY at
   `(2,2,2) -> -48` and `(2,2,d_3>=3) -> -32`; `C = 0` ONLY at `(3,3,2) -> 0` and `(3,3,3) -> 0`;
   `C > 0` everywhere else with `(3,3,4) -> +243` and `(3,3,d_3>=5) -> +324`), and bounding the
   convergent all-spin infinite series SV load below `2e-16` (`7.11e-17 << 0.00360`).
50. **`su2-zero-flint-sr-xxvi-first-crossing-and-sr-xxix-sublinear-barrier`**: Pure stdlib `Fraction` and
   outward-rounded `RatInterval` certificate eliminating `python-flint` (`arb`, `arb_series`) from `Signed
   Replica XXVI` while certifying `Signed Replica XXIX`'s sub-linear non-entry geometry: proving `SR XXVI`
   Eq. (7) `2 A_2 >= (d - J^4(d, 2^(1/4)))/delta - (26 d)^8 / (26(1 - 3 delta)) > 0.039745 > 0.03974` at
   `d = 0.0172 < 0.01981` (`J^4 in (0.0068955, 0.0068956)`), sharp factorial rate `6*pi/11 in (1.713595,
   1.713597)`, positive backward-difference coarsening across `2 <= p <= 12, 1 <= m <= 6`, exact rational
   power-series + `|x| = pi/2` Cauchy-enclosure verification of the 4D `N = 8` (`4,096`-mode `Z[sqrt(2)]`)
   Gaussian sharpness tower at `p in {12, 24, 48}` (`1.31665 < r_12 < 1.31666 < 1.33865 < r_24 < 1.33866 <
   1.49077 < r_48 < 1.49078 < 6*pi/11`), and `SR XXIX` exact rational dyadic fan squared-loads (`1973/512`
   at `w = 31`, `15873/4096` at `w = 63`, both `< 32`), `(3/2) ln 2 > 1.0397 > 0.01981` non-entry floor,
   and two-loop physical scale separation `R(12) > 8.8e12 >> 12 > B(12)`.
51. **`su2-higher-nullity-star-hub-factorization-and-multibranch-sv-140`**: Exact rational `F_2`-closed
   matroid certificate closing arbitrary-branch (`r >= 1`, nullity `k = 2r + 1 >= 3`) star-hub non-circuits
   inside the `0.05020` turning-vacancy budget at `b <= 1.40`: certifying `C == 0` on the `42`-face (`24 +
   6 + 6 + 6`) 4-component open good-tree star (`E_4` forest of `6` edges, `nul = 4`), verifying on `(Z/6Z)^4`
   the `40`-face (`22 + 6 + 6 + 6`, `E_4 = 10`, `E_6 = 2`, `nul = 7`) 3-branch isolated-vertex star cluster
   against the universal `r`-branch star factorization law `C(d_0; d_1..d_r) = d_0^(2-2r) prod_a C_4(d_0, d_a)`
   (`(1,1,1,1) -> -256`, `(1,1,1,2) -> +576`, `(2,1,1,1) -> +576`, `(1,1,2,2) -> -1296`, `(2,2,2,2) -> 0`),
   and bounding the all-order multi-branch SV derivative generating function below `3e-7` (`1.64e-7 << 0.05020`).
52. **`su2-minimum-26face-mixed-fourfold-sixfold-noncircuit-law-140`**: Exact rational geometric and
   `F_2`-matroid certificate establishing `26` faces (`6 + 10 + 10`, `E_6 = 1`, `E_4 = 6`, `nul = 5`) as
   the sharp global minimum area of any face-disjoint multi-component cluster with `E_6 >= 1` and `C != 0`
   on `(Z/6Z)^4` (`22` faces smaller than the `48`-face pure-sixfold 4-cycle `A_48^(6)`): proving the
   single-edge intersection lemma on `6`-face 3-cubes, exhaustive `C == 0` vanishing across all `18`-face
   (`6+6+6`) and `22`-face (`10+6+6`) `E_6 >= 1` clusters plus `46`-face open/contractible 7-cube partial
   rings (`Foil S85-A3`), `54/54` exact spin evaluations on symmetric (`c_A`-hub) and asymmetric (`S_B`-hub)
   `26`-face clusters matching `C = C_4(d_h, d_l1) C_4(d_h, d_l2) / d_h^2` (`(1,2,3) -> +576` vs `+1152`),
   and bounding the full `26`-face mixed `(E_4, E_6)` SV derivative load below `2e-6` (`1.10e-6 << 0.00360`).
53. **`su2-sr-xxv-to-xxvi-strip-zero-freeness-bridge-and-fisher-zero-threshold`**: Exact `RatInterval` and
   Gaussian-rational `Q(i)` certificate establishing the Osterwalder-Schrader + Herglotz-Caratheodory +
   B-spline Peano real-mesh bridge between complex strip bounds (`SR XX` / `SR XXV`) and `Signed Replica XXVI`'s
   fixed-order real-mesh factorial rate `A_p^(1/p) < 6*pi/11`: certifying critical Fisher-zero strip half-width
   `R_crit = pi*alpha/2 = 11/(6*pi) in (0.583568, 0.583570) < Y_{SR XXV} = 0.6395 < Y_{SR XX} = 0.644 < pi/4`
   (`1.0958x` and `1.1036x` strip-width safety margins), exact B-spline Peano degree-`p` polynomial identities
   and Herglotz extremal kernel `g_R(z) = 2 M z / (R - z)` bounds across `p in {2, 4, 6, 8}`, unconditional
   all-`N = 2^k` strong-coupling closure on `[0, 0.39]` from `SR XIX`'s zero-free disk `|z| <= 0.980546`
   (`1 / 0.590546 in (1.69334, 1.69335) < 6*pi/11`), and `Foil S86-A1` certifying in pure `Q(i)` arithmetic
   that a single uncancelled conjugate Fisher-zero pair at `b_0 +- i/2` (`y_0 = 1/2 < 11/(6*pi)`) forces the
   order-`48` real-mesh increment root above `1.723 > 6*pi/11`.
54. **`su2-minimum-30face-cyclic-c3-sixfold-wigner-6j-law-140`**: Exact geometric, `F_2`-matroid, and
   Racah-Wigner `6j`-symbol certificate proving that `30` faces (`10 + 10 + 10`, `E_2 = 39`, `E_4 = 9`,
   `E_6 = 1`, `nul = 6`) is the sharp global minimum area of any cyclic `C_3` 3-component cluster of closed
   2-cycles sharing `>= 4` edges pairwise (`12` faces below the `42`-face pure-fourfold `E_6 = 0` `2 K_3`
   cluster, with exhaustive `L = 8` exclusion of `(6,6,*)`, `26`-face `6+10+10`, and `28`-face `6+10+12`),
   proving exact Ponzano-Regge `K4_hat` 9-disk Wigner `6j`-symbol identity across all `27` spin triples in
   `{2, 3, 4}^3` and topological `K4_hat` invariance between `30`-face (`E_6 = 1`) and `42`-face (`E_6 = 0`)
   cyclic clusters (`(2,2,2) -> 2816/9`, `(2,2,3) -> -168`, `(2,3,3) -> +648`, `(4,4,4) -> 294436864/11025`),
   and certifying `Foil S86-A2` (`(3,3,3) -> -5832/25 != 0`, refuting star-hub factorization and pure-sixfold
   adjoint selection rules on cyclic `C_3` component graphs).
55. **`su2-all-spin-infinite-series-diagonal-sign-flip-and-cyclic-sixfold-envelope-140`**: Exact rational
   and interval certificate proving the universal diagonal 4-cycle sign trichotomy `C_4(d, d) = d^4(d - 3)`
   (`-16` at `d = 2`, `0` at `d = 3`, and strictly positive `+256, +1250, ...` for all `d >= 4`, flipping the
   odd-branch `r = 3` `40`-face nullity-`7` star diagonal cumulant from `-256 < 0` at `d = 2` to `+65536 > 0`
   at `d = 4`, `Foil S86-A3`), certifying the super-factorial modified-Bessel ratio majorant `u_{d-1}(b) =
   I_d(b)/I_1(b) <= (b/2)^(d-1) / d!` and Wigner `6j` orthogonality bound `M_{K4_hat} <= d_1^3 d_2^3 d_3^3
   min(d)`, and closing the untruncated all-spin (`2 <= d < infinity`) infinite-series SV derivative envelope
   across `26`-face mixed stars (`< 1.2e-6`), `30`-face `K4_hat` cyclic `C_3` clusters (`< 4e-7`), and all
   `r >= 1` isolated-vertex stars (`< 2e-7`) with combined load `1.40e-6 < 1.8e-6 << 0.00360` at `b <= 1.40`.
56. **`su2-zero-float-sr-xxxiii-three-fibers-and-sr-xxx-xxxii-controls`**: Zero-float exact rational and
   outward-rounded `RatInterval` certificate eliminating all floating-point checks from `Signed Replica XXXIII`
   while certifying `Signed Replica XXX` and `XXXII` controls: verifying the leading `2 N`-order Wilson winding
   source across 4D `U(1)`, 5D `SU(2)`, and 4D `SU(2)` (`N in {16, 28, 32, 64}`), Ahlfors-Schwarz curvature and
   Mobius `1/202` separation constants, exact algebraic two-loop widened strip edge `Im b(x + i*pi/2)` sandwiching
   `R_crit = 11/(6*pi) < Im b(x + i*pi/2) < 0.6375 < Y_{SR XXV} = 0.6395 < Y_{SR XX} = 0.644` for all `x >= 4`
   while mapping the inner collar `[-1/4, 1/4] x [-pi/2, pi/2]` inside `|b| < 0.735 < 3/4`, Koebe radial-slit
   quadratic cost and `q > 1` non-Wilson foil `Foil S87-A1` (`D_N > 0.45 > 0.01981`), `SR XXX` high-pass free
   seminorm `> 10^15` and `q = 1 + 51/(121 k)` moving-pole `log H_32 > 19000`, and `SR XXXII` real `SU(2)`
   bimodule trace and Householder open-to-closed moment bounds (`O(b log b)` periodic non-entry).
57. **`su2-minimum-40face-four-component-c4-ring-allspin-law-140`**: Exact geometric, `F_2`-matroid, and
   12-region 4-wheel `W4_hat` certificate proving the Unique-Throat Lemma (no `10`-face closed 2-cycle can
   bridge two face-disjoint `6`-face 3-cubes, excluding all `32`-face `6+10+6+10` `C_4`-rings), certifying
   `40` faces (`10 + 10 + 10 + 10`, `E_2 = 48`, `E_4 = 16`, `E_6 = 0`, `nul = 8`, `255` Eulerian cycles) as
   the sharp global minimum area of any 4-component `C_4`-ring, Diamond `K_4 - e`, or `K_4`-clique in `Z^4`
   (with exhaustive `L = 8` exclusion of `36`-face `6+10^3`, `38`-face `6+10^2+12`, and `40`-face `10^4`
   `K_4`-cliques), and proving across `256/256` spin quadruples in `{2, 3, 4, 5}^4` the closed-form all-spin
   polynomial `C_{C4} = (prod d_i^2)[w_1 w_2 w_3 w_4 + sum_i (1 + delta_i) prod_{j!=i} w_j]` (`(2,2,2,2) ->
   -1792`, diagonal `d^8(d-3)^3(d+5)` with `(3,3,3,3) -> 0`, and `Foil S87-A2` single-`(3,3)`-edge `(2,3,3,4)
   -> +20736 != 0`).
58. **`su2-4d-eightfold-exclusion-and-40face-sixfold-tadpole-bridge-law-140`**: Exact combinatorial,
   `F_2`-matroid, and `RatInterval` certificate proving identical eightfold link vanishing `E_{2r >= 8} == 0`
   for pairwise face-disjoint closed 2-cycles in 4D `Z^4` (`6` plaquettes/link `=> <= 3` components vs `8`
   plaquettes/link `=> 4` components in 5D `Z^5`), excluding `36`-face (`10+10+10+6`) Tadpoles on `L = 8`,
   certifying universal cut-leaf bridge factorization `C = C_{K4_hat}(d_1, d_2, d_3) C_4(d_3, d_4) / d_3^2` on
   both `E_6 = 1` and `E_6 = 2` `40`-face (`10^4`, `nul = 8`) mixed sixfold Tadpoles (`(2,2,2,2) -> -11264/9`,
   `(2,2,2,3) -> +2816`, `(3,3,3,3) -> 0`, and `Foil S87-A3`: `(3,3,3,2) -> -23328/25 != 0`), and bounding the
   untruncated all-spin (`2 <= d < infinity`) 4+-component cyclic SV derivative load below `1e-8` (`3.74e-9 <<
   0.00360`) at `b <= 1.40`.
59. **`su2-zero-assert-sr-xxxiv-xxxv-four-thirds-exclusion-and-sr-xxxiii-strong-collar`**: Zero-assert,
   zero-float exact rational and outward-rounded `RatInterval` certificate proving the exact first-order ODE
   Newton-binomial normalization deficit identity `1 - (1 - u) S_p(u)^2 = (2 p + 1) c_p sum_{j=0}^p (c_j /
   (p + j + 1)) u^(p + j + 1)` across `1 <= p <= 49` (`S_p(u) = sum_{j=0}^p 4^(-j) C(2 j, j) u^j`), certifying
   `Signed Replica XXXIV` (`15` differentiated coherent-vector Gram pairings and recenterings, `42` finite
   endpoint charge-compression traces with `Foil S88-A1a` `36/36` `h >= 2` failures of vacuum-only truncation,
   and `1,936` dyadic smoothing schedules `<= 2^50`) and `Signed Replica XXXV` (`6,561` reflected `SU(2)`
   adjoint quaternion pairings, `7` disjoint Taylor norm products, exact planar dyadic-fan loads `A(m) <= 6 +
   4 log_2 r` through `A(128) = 11735/1024`, and the `4/3`-power 4D periodic Wilson non-entry exponent vs `3/2`
   in 5D and `1` in 3D `Foil S88-A1b`), and extending `Signed Replica XXXIII`'s zero- and pole-free strong-coupling
   strip collar `6x` to `[-3/2, 3/2] x [-pi/2, pi/2]` inside `SR XIX`'s consecutive-cube disk `|b| < 0.9775 < 0.980546`.
60. **`su2-minimum-44face-bicyclic-diamond-double-6j-law-140`**: Exact geometric, relative-Euler `E_2`-contraction,
   and Coupled Double-Wigner-`6j` certificate proving `44` faces (`10+10+10+14` and `6+10+14+14`, both with
   `E_2 = 54, E_4 = 14, E_6 = 2, nul = 9`, `511` `F_2`-cycles) as the sharp global minimum area of any
   4-component bicyclic Diamond (`K_4 - e`) cluster of embedded 2-manifold circuits in 4D `Z^4` (exhaustively
   excluding `36/38/40/42`-face candidates on `L = 8`), certifying topological 14-disk 7-branch invariance and
   exact Coupled Double-`6j` evaluation across all `81` spin quadruples in `{2, 3, 4}^4` (`(2,2;2,2) -> -462848/81`,
   `(2,2;3,2) -> +12416/3`, `(2,2;3,3) -> +36`, `(3,3;2,2) -> +13122`, `(2,3;2,3) -> -3024`), and proving
   `Foil S88-A2`: pure-adjoint `(3,3;3,3) -> +682344/625 > 0` (refuting unicyclic `C_4`/Tadpole and naive
   disjoint-circle punctured-sphere adjoint vanishing on bicyclic 4D clusters).
61. **`su2-minimum-52face-complete-k4-clique-and-all-4component-closure-140`**: Exact geometric, relative-Euler
   `E_2`-contraction, and spin-network certificate proving `52` faces (`10+14+14+14`, `E_2 = 62, E_4 = 18,
   E_6 = 2, nul = 10`, `1,023` `F_2`-cycles; `0` at `<= 50` faces) as the sharp global minimum area of any true
   6-cycle-seam Complete `K_4`-clique of embedded 2-manifold circuits in 4D `Z^4`, proving the Open-4-Path
   Pseudo-`K_4` Collapse Theorem (`Foil S88-A3`: `52`-face `6+10+18+18` with `E_6 = 3` shares `>= 4` links on all
   `6` pairs yet one acyclic open-path pair collapses `F_2`-nullity `10 -> 9` and cumulant `-1608704/81 ->
   -429056/81`), certifying the 16-patch (`14` `chi = 1` disks + `2` `chi = 0` annuli) Annulus-Double-`6j` law
   (`(2,2,2,2) -> -1608704/81`, `(3,3,3,3) -> +1364688/625`), and closing the untruncated all-spin (`2 <= d <
   infinity`) bicyclic Diamond + tricyclic `K_4` SV derivative envelope (`9.15e-12 < 1e-9 << 0.00360`) across all
   `6` connected 4-component overlap topologies at `b <= 1.40`.
62. **`su2-sr-xxxiii-crossover-window-reduction-and-u1-maxwell-window-foil`**: Zero-assert, zero-float rational
   and outward-rounded `RatInterval` certificate proving the exact top-right modulus monotonicity polynomial
   identity `(1 + v)^2 [u^2 + (1 - v)^2] - (1 - v)^2 [u^2 + (1 + v)^2] == 4 v u^2`, establishing the sharp
   `Signed Replica XXXIII` half-strip crossover-window trichotomy (`7`-box collar `|b(z)| < 0.979 < 0.980546`
   on `[-77/50, 77/50] x [-pi/2, pi/2]` vs exit `|b(39/25 + i*pi/2)| > 0.980546`; `SR XX` `0.644` entry in
   `(169/50, 17/5)`; `SR XXV` `0.6395` entry in `(94/25, 189/50)`), proving `2 ln cosh(l/2) <= l^2/4` and
   `arctanh(u / cosh d) <= arctanh(u) / cosh d` analytically from termwise power-series dominance (eliminating
   all `10,370` float checks in `threefibers.py`) with `3`-cell cardinality-independent bounded-crossover cost
   reduction, and certifying `Foil S89-A1` (`Projected Photons III` compact 4D `U(1)` exponential-window
   `ln(1/a) <= 5 b` Maxwell continuum foil across `255` nonzero 4D Hodge exact-2-form projectors with
   `C(16)/C(8) > 1/20000` and mass gap `0`).
63. **`su2-exact-schur-shell-coarse-factorization-and-2to1-kink-elimination`**: Exact rational (`fractions.Fraction`
   and `Q(i)`) certificate for `Cell 2` real-axis `2:1` blocking proving exact single-link kink-splitting
   elimination `kappa(2) = 463/448` on `(Z/4Z)^4 -> (Z/2Z)^4` (vs bare coarse `3` and unrelaxed split-kink `3/2`
   `Foil S89-A2a`), proving the 16-branch Brillouin transverse eigenvalue rational identity `lambda_bl(x) =
   (1/x + 6/(32 + x) + 5/(96 + x))^{-1} = x - (23/96) x^2 + O(x^3)`, and certifying bit-for-bit over `Q(i)` the
   Woodbury-Faddeev-Popov UV-shell x coarse-Schur charged-`W` determinant factorization (`14641/244140625 =
   11^4 / 5^12`) on periodic `(Z/4Z)^2 -> (Z/2Z)^2` at uniform `u_p = i` flux (`M D == 0`), proving strict
   UV-shell positivity `H_i|_{ker Q} > 0` (`24/24` pivots `> 29/25`) while isolating all `4` Atiyah-Singer
   Landau negative modes inside `(Q H'^{-1} Q^*)^{-1}` (vs `0` negative modes in bare coarse `M_c` `Foil S89-A2b`).
64. **`su2-4d-block-averaging-fixed-point-vs-1d-haar-collapse-and-orbit-rigidity`**: Exact homological,
   algebraic, and `RatInterval` certificate for `Cell 2` multi-stage 4D RG proving `d(Sigma_z) == Gamma_z -
   Gamma_0` and `Z_2` center-twist covariance across all `64` `(mu, z)` paths of the 4D `16`-path hypercubic
   block-averaging kernel `M_mu(X)` (vs unweighted twisted staple cancellation `Foil S89-A3a`), proving the
   closed-form `O(4^{-n})` continuum Gaussian fixed point `G_0^(n)(0, pi, 0, 0) = (1 + 2 * 4^{-n}) / 12 -> 1/12`
   (`K_4D -> 12`, accumulated kernel noise `< 4/3`) vs `O(2^{-n})` 1D straight-decimation collapse
   `K_1D^(n)(0, pi, 0, 0) < 6 / 2^n` (`K_1D^(1) = 15/7`), proving the finite-`t` Two-Loop Orbit-Merging Rigidity
   bound `B'_t - B >= (kappa_2 - kappa_1) sum 1 / T_{kappa_2}^s(B)`, certifying Frobenius-Schur `SU(2)`
   commutator moments `E[(1 + t)^2] - E[(1 - t)^2] = 11/6 - 5/6 = 1`, and certifying `Foil S89-A3b` two-loop
   large-field proliferation exponent `12*pi^2/11 - 6 > 19/4 > 0`.
65. **`su2-cell3-continuum-noncollapse-pythagorean-so4-and-anisotropy-nogo`**: Zero-assert, zero-float rational
   and outward `RatInterval` certificate for `Cell 3` continuum non-collapse and `SO(4)` restoration proving the
   `K`-independent rational telescoping UV-to-`r_*` Cauchy envelope `|y_K - y_bar_K| < C_2 / (a_0 * (Y_min -
   alpha))` under `O(y_k^{-2})` two-loop step scaling (`b_1 / (2 * b_0^2) = 51/121`, `alpha = b_1 / b_0 < 1/25`)
   versus `Foil S89-A4a` `O(y_k^{-1})` harmonic `ln ln(1/a_N)` drift divergence, proving `(RG)+(OBS)` `u_K^2`
   two-time ratio cancellation, universal Bessel bound `I_2(x)/I_1(x) < 2x/(2x + 3)` via `2(1 - c) - (1 - c^2)
   == (1 - c)^2 >= 0` (`Foil S89-A4b` six-plane 2D `SU(2)` gap blow-up with zero continuum correlation), and
   positive-time 4D heat-flow reflection-positivity violation (`det H = -243/16384 < 0` across `t = -1/2`),
   proving single-angle Pythagorean `arccos(3/5)` `SO(4)` generation via `(3 + 4i)^m === 3 + 4i (mod 5)` and
   `W(B_4)` Lie-span `rank == 6 == dim so(4)` alongside `W(B_4)` quadratic invariant dimensions `(F^2: 1,
   spin-2: 2, dA: 4)` and `Foil S89-A4c` broken-symmetry radiative anisotropy accumulation `eta_K -> s/gamma !=
   0`, and certifying exact 3-cube `SU(2)` Haar color-odd connected covariance `Cov(Q_0, E_cube) = -9/256 *
   beta^2 + O(beta^3) != 0` (`E[Q_0] = +3/256 * beta^3 + O(beta^4)`) versus `U(1)^3` identical vanishing
   (`Foil S89-A4d`).
66. **`su2-81shift-wb4-block-repair-bessel-variance-cancellation-and-chebyshev6-fixed-point`**: Exact rational
   certificate for `Cell 2` and `Cell 3` multi-scale 4D block-averaging RG proving exact `Z`-chain homology
   `d(Sigma_{mu,z}) == Gamma_{mu,z} - Gamma_{mu,0}` (`[(0, 12), (2, 72), (4, 144), (6, 96)]` plaquettes) and
   `Z_2` center-twist covariance across all `324` `(mu, z)` pairs of the centered `81`-shift `{-1, 0, 1}^4`
   stencil (`w(z) = prod 2^{-1 - |z_nu|}`), exposing `Foil S90-A1a` (`749` shortest-path pairs per link on
   one-sided `{0, 1}^4` yield `12` nonzero off-diagonal `+-1/24` path-variance terms breaking single-axis
   reflection `R_1` by `-1/6 != 0`) while certifying exact `SO(4)`/`W(B_4)` isotropy across all `10,473`
   shortest-path pairs of `{-1, 0, 1}^4` (`diag = 9/4`, `0 / 15` nonzero off-diagonal entries), proving exact
   Bessel normalizer cancellation `z'(x) == 2 I_2(x)/x` (`d/dx ln(e^x / z(x)) == 1 - I_2(x)/I_1(x)`, vs
   unnormalized `O(kappa)` drift `Foil S90-A1b`) and exact coordinate-axis Wilson dispersion matching at
   `gamma = 8` (`{0, 1}^4`) and `gamma = 16/3` (`{-1, 0, 1}^4`), and proving via Chebyshev-6 Newton-Vieta root
   sums `sum sin^{-6}((2l+1)*pi/(2m)) == m^2 * (2*m^4 + 5*m^2 + 8) / 15` the closed-form `O(4^{-n})` fixed point
   `G_0^(n),81(0, pi, 0, 0) = (2 + 5 * 4^{-n} + 8 * 16^{-n}) / 60 -> 1/30` (`K_81^* = 30`).
67. **`su2-cell2-ir-disorder-anchor-equivalence-weak-rg-nogo-and-peierls-island-floor`**: Exact rational
   certificate for `Cell 2` proving `SU(2)` Frobenius chord subadditivity on `S^3`, exact weighted squared
   homological surface area `E[|Sigma_{mu,z}|^2] = 12` for both `16`-shift and `81`-shift stencils, and exact
   Peierls fine-plaquette action lower bounds `max_p delta(s_p U_p) >= 1/24` and `sum_p delta(s_p U_p) >= 1/12 >
   2/225` whenever `|M_ell| <= 1/2` (absorbing all small-`|M_ell|` configurations into large-field islands on
   `Omega_c`), proving the `J`-uniform rational telescoping equivalence `|F_{2^J L_1}(beta_J) - F_{L_1}(B_*)| <
   C_T * (1 / (delta_0 * (B_* - delta_0)) + 4 / (3 * L_1^2))` with the fixed-coupling infrared disorder anchor
   `F_{L_1}(B_*) <= 0.040425 - eps_1`, and certifying `Foil S90-A2a` (pure weak-coupling RG non-creation No-Go:
   valid two-loop trajectories wholly inside `beta_j >= B_1 >= B_*` obeying `|Delta_j| <= C_T * (beta_j^{-2} +
   L_j^{-2})` yet exceeding any `A in {1, 10, 50} >> 0.040425` via toron zero-mode `(3/2) ln B_1` growth).
68. **`su2-cell3-localized-ball-curl-flow-exact-maxwell-cross-and-total-variance-noncollapse`**: Exact rational
   certificate for `Cell 3` constructing the `72 x 72` rational 3D Hodge exact-2-form projector `P_ex` (`rank =
   46`, `26`-dimensional non-exact Bianchi subspace) on `(Z/6Z) x (Z/2Z) x (Z/2Z)`, proving `P_ex (K_x - I) ==
   K_x - I` and zero boundary/truncation error (`0 / 400` disjoint cross-entry differences, `Cross_loc[0, 36] ==
   P_ex[0, 36] == -3631/83160`, plus `20 / 20` strictly positive link-reflected OS inner products `>= 83/20790 >
   0`) for disjoint positive/negative-time ball-localized curl flows `K_x = (I - (1/8) d M_x d^T)^2` versus
   `380 / 400` distorted cross-entries under global curl flow (`Cross_glob[0, 36] = -412793/10644480`, `Foil
   S90-A3a`), and certifying the Law-of-Total-Variance infrared non-collapse bound `m_N <= 4 * C_1 / v_1 = E_*`
   together with pairwise-monotone covariance positivity `Cov(S, S / (1 + S)) > 0`.
69. **`su2-coupled-twoloop-symanzik-normal-form-bianchi-dim6-and-single-measure-seam-cancellation`**:
   Zero-assert rational and `RatInterval` certificate for `Cell 2` and `Cell 3` multi-stage RG proving over
   all `384` elements of `W(B_4)` that the `20`-dimensional Bianchi-constrained dimension-6 curvature-gradient
   module `V_Bianchi` admits `dim Sym^2(V_Bianchi)^{W(B_4)} = 3` (`Q_cross == Q_grad - Q_aniso` pointwise) vs
   `dim Sym^2(V_Bianchi)^{O(4)} = 2` (`0 / 20` Pythagorean `R_{3/5,4/5}` diffs on `Q_div, Q_grad` vs `8 / 20` on
   `Q_aniso`, isolating the unique `1`-dimensional hypercubic rotational defect `sum_{mu!=nu} (D_mu F_{mu,nu})^2`),
   proving the exact 2-channel coupled marginal-irrelevant (`d = 4 + d = 6`) Balaban-Symanzik normal-form
   transformation `(y_tilde_k, d_k) = (y_k + (4/3)*mu_6*c_k, c_k - 4*s_6/(3*y_k))` that cancels linear `c_k`
   identically, extracts scheme-independent `a_1^{univ} = a_1^{bare} - (4/3)*mu_6*s_6`, and preserves `K`-uniform
   `O(y_k^{-2})` Cauchy bounds across `K in {8, 16, 32, 64}` (vs `O(ln K)` harmonic drift `Foil S91-A1a`), and
   certifying single-measure center-twist contractible-polymer exact seam cancellation (`16 / 16` `2x2` polymers
   gauge-disjoint from half of the translated seams vs `O(L^4)` independent-sandwich explosion `Foil S91-A1b`).
70. **`su2-cell2-hyperbolic-crossover-neck-bridge-26plaq-rp2-and-z2-sheet-subcritical-foil`**: Zero-assert
   rational and outward `RatInterval` certificate for `Cell 2` constructing the explicit `7`-cube `26`-plaquette
   embedded `RP^2` in `[0, 2]^2 x [0, 1]^2 subset Z^4` (`(V, E, F) = (27, 52, 26)`, `chi = 1`, `H_2(S; F_2) = 1`,
   `H_2(S; Q) = 0`) and contracting all `52` `SU(2)` links symbolically via exact Weingarten word rules to prove
   `int prod_{p in S} chi_{1/2}(U_p) dU = -1/33554432 = -2^{-25} < 0` (`-2^{-51}` for `(1/2) Tr U_p`, refuting
   termwise character positivity `Foil S91-A2a`) alongside dual-seam mod-2 intersection origin vanishing
   `W^+(beta) - W^-(beta) = O(beta^{L^2})`, proving via elementary finite-`L` half-disk hyperbolic Schwarz-Green
   inclusion (`|sinh(u+iv)|^2 - sinh^2 u == sin^2 v`, `e^{-Delta} sinh U - sinh(U-Delta) == e^{-U} sinh Delta > 0`)
   that any positive subcritical crossover neck (`[0, 11/5] x [-3/20, 3/20]`, `3/20 < 0.18 < h_* = 11/(12*pi)`)
   joined to the weak-coupling critical tail shifts `C_0` only by an `O(1)` finite constant while certifying
   `D_L(c ln L - 5) < 1981/100000` (`L in {2^60, 2^80, 2^100}`) plus Fisher-zero pinching, and certifying `Foil
   S91-A2b` (`2D` `Z_2`-sheet subcritical counterexample at `h_0 = (9/10) h_* < h_*` with `D_k(c ln 2^k - 5) >
   48/100 >> 0.01981`).
71. **`su2-cell3-homogeneous-anomalous-symanzik-decay-vs-macroscopic-blockspin-so4-nogo`**: Zero-assert rational
   and outward `RatInterval` certificate for `Cell 3` proving `Foil S91-A3a` (macroscopic hypercubic block-spin
   observables iterated to fixed physical block scale `r_* > 0`, including both `16`-shift `{0, 1}^4` and
   `W(B_4)`-repaired `81`-shift `{-1, 0, 1}^4` stencils, retain permanent `O(p^4)` fourth-cumulant anisotropy
   `1 - (3^4 + 4^4)/5^4 = 288/625 != 0` with `kappa_4 = 1/2880` and `1/1440` and Pythagorean `(3,4,0,0)` vs
   `(5,0,0,0)` form-factor gaps `> 11/2000` and `> 17/2000` across all `K -> infinity`, proving `Cell 3` must use
   Euclidean-ball-smoothed / shrinking-support fine-lattice observables), and proving purely over `Q` via
   binomial-telescoping dominance `1 + gamma_6 * u_{K-m} <= ((Y_min + m*a_0)/(Y_min + (m-1)*a_0))^{N_pow}` the
   exponential continuum decay `|c_K^{aniso}| <= |c_0^{aniso}| * 4^{-K} * (1 + (a_0/Y_min)*K)^{N_pow} -> 0`
   (`< 10^{-19}` at `K = 32`) of the bare fine-lattice dimension-6 Symanzik rotational defect for any positive
   anomalous dimension `gamma_6 > 0` (vs broken-`W(B_4)` marginal `d = 4` source persistence `Foil S91-A3b`).
72. **`su2-cell2-seed-hierarchy-forbidden-fulltime-interval-rp-4to1-contraction-and-q8-dic3-foils`**:
   Zero-assert rational and outward `RatInterval` certificate for `Cell 2` proving over the 4-vertex
   spatial-permutation charge-sector cone (`z + 3x + 3y + w == 1, q = x + 2y + w, x >= w >= 0, x - 2y + w >= 0`,
   sharp attainment at `(1 - 2q, q/2, 0, q/2)`) that `e^{D_L^{rep}} >= sqrt(1 - 2q) + 2*sqrt(2q) > e^{0.01981}`
   throughout the full-time center-twist forbidden interval `F_{100}(L) in [100586/10^9, 40425/10^6]` (`Foil
   S92-A1a`), certifying two constructive repairs without any forbidden interval (half-time electric-neutral
   anchor `D_L^{rep} <= D_0(L) - ln(1 - 3*q_{100}(L/2)) < 1981/100000` at `D_0 <= 1/100, q_{100}(L/2) <= 13/4000`,
   and untwisted isotropic one-box RP hierarchy `0 <= D_{2m}^{rep} <= 8*u_m` paired with self-improving `4:1`
   contraction `Psi_{4,1}(37/100000) < 37/100000` driving `F_{16q} < 100586/10^9` in `2` steps), and exhaustively
   enumerating all flat 4-torons of non-Abelian discrete subgroups `Q_8 subset SU(2)` (`96 / 736 == 3 / 23`,
   `F_infty = ln(23/3) > 2` despite zero-action twisted torons) and `Dic_3 subset SU(2)` (`0 / 2016 == 0`,
   `-1 notin [Dic_3, Dic_3]`) to rule out discrete-subgroup RP/chessboard arguments (`Foil S92-A1b`).
73. **`su2-81shift-step-renormalized-axial-strip-repair-chebyshev32-transient-disjointness-and-jacobian384`**:
   Zero-assert rational certificate for `Cell 2` and `Cell 3` multi-scale `81`-shift `{-1, 0, 1}^4` block-averaging
   RG verifying the exact Chebyshev-4 axial alias operator `L(1/x, 1, x) = (1/x - 3/16, 1/4 - x/32, x/16)`,
   exposing unrenormalized running-weight holomorphic-strip collapse `A_K * b_K -> +infty` (`Foil S92-A2a`), and
   proving the Step-by-Step Quadratic Schur Renormalization Repair (matching each step's kernel stiffness to the
   incoming coupling `kappa_r = (16/3) * b_{r+1}` cancels `-3/(16*b_{r+1}) + 1/kappa_r == 0` identically at every
   scale and maintains `|A_0 * b_0| < 3/40`, `|T_0 * b_0| < 1/200` uniformly across all `K -> infty`), proving via
   pure integer/rational degree-`32` Chebyshev binomial Fourier moments (`pi < 22/7`, zero quadrature) that raw
   plaquette matching intervals `gamma_{0->2} < 981/100 < 994/100 < gamma_{0->1}` are strictly disjoint (`Foil
   S92-A2b`, repaired by the damped two-copy Gaussian ratio `R_j`), and certifying across all `10,473` shortest-path
   pairs the period-2 radial Jacobian `det(4*I_4 + 1*w^T) == 384 != 0` (`w = (1/2, 1/2, 1/2, 1/2)`).
74. **`su2-cell3-amgm-entropy-twist-gap-sandwich-proca-subphysical-nogo-and-ball-curl-perturbation-margin`**:
   Zero-assert rational and `RatInterval` certificate for `Cell 3` proving via `(A + B)^2 - 4*A*B == (A - B)^2 >= 0`
   the exact Two-Ratio Entropy-Twist physical gap upper bound `-ln(lambda_-/lambda_0)/a_N <= (2/(L*a_N)) * [E_L -
   ln(2*(1 - e^{-F_L}))]` together with both `6`-plane decoupled `2D` `SU(2)` necessity counterexamples (`Foil
   S92-A3a`: `E_L -> 0` yet `F_L -> 0 => m_N -> infty`; `Foil S92-A3b`: `F_L > 1/4` yet `E_L -> infty => m_N ->
   infty`), certifying `Foil S92-A3c` (sub-physical box `3`-color Proca total-variation indistinguishability
   `d_TV^2 <= 3/(2048*R^12) -> 0` while `m_phys >= 2^R / R^5 -> +infty` across `R in {8, 16, 24, 32}`), and
   computing the exact rational perturbative OS signal-to-norm stability margin `min == 1328/155925 > 0` (`max ==
   255872/3898125`) across all `20 / 20` ball-localized 3D Hodge curl-flow observables on `(Z/6Z) x (Z/2Z)^2`
   (guaranteeing interacting OS norm `>= 83/41580 > 0` whenever `||Delta Sigma||_op <= 664/155925`).
75. **`su2-cell2-adaptive-forest-deletion-32triangle-price-and-spin2-critical-strip-neck-extension`**:
   Zero-assert rational and outward `RatInterval` certificate for `Cell 2` verifying across `1,022` `Q(i)` subsets
   and both low/high BFS link orders on a `9`-plaquette hinged `4D` cube patch the exact adaptive spanning-forest
   Haar deletion identity `P(S) = P(S \ {p}) + sum_B m_f(B) P(S \ N(K(B)))` (`|K| = e - v + 1`) paired with the
   `12`-link symbolic `SU(2)` Weingarten `3`-cube integral `int prod_{p in dC} 2*chi_{1/2}(U_p) dU = 4 != 0*0 = 0`
   across a cyclic `4`-link cut (`Foil S93-A1a`), certifying both algebraically (`81` occupancy vectors) and
   geometrically (`256` signed-link masks x `32` `3`-axis vertex triangles) the `32`-position triangle price table
   `[0, 24, 48, 48, 48, 40, 36, 32, 32]` (`sum == 308`, `max/(4*32) == 3/8 < 1/2`), vertex-eliminating convex
   combination `A_0 = 168369/68024 < 619/250`, and closure inequalities at `b_0 = 107/100, mu = 10079/10000`, and
   enclosing complex Bessel ratios across `j = 1..23` plus `j >= 24` tail to certify the critical-height zero-free
   Wilson strip `[0, 257/250] x [-h_*, h_*]` (`delta = 27/100000`, maximized strictly at twice-spin `j = 4` / spin
   `2`), `Foil S93-A1b` (at `10281/10000 + i*h_*`, fundamental `j = 1` passes `< mu` while `j = 4` exceeds `mu`),
   and `> 47,300x` hyperbolic crossover-neck amplification reduction (`[0, 11/5] -> [257/250, 11/5]`).
76. **`su2-cell2-untwisted-two-slice-hellinger-identity-mermin-wagner-jensen-nogo-and-twoloop-conjugacy`**:
   Zero-assert rational and `RatInterval` certificate for `Cell 2` verifying over an exact rational non-factorized
   two-slice parity-coupled distribution `P, Q` the conditional one-link Hellinger identity `1 - e^{-F_L} =
   H^2(P, Q) = sum_i E_P[w_i h_i] = 1/13 + 0 + 24/221 = 41/221` (`w_{2,3} = 12/13 != 1`) together with exact
   contractible sub-cut marginal blindness (`P_sub == Q_sub == 1/8` on all proper sub-cuts of a `3`-link odd-winding
   loop), proving `Foil S93-A2a` (discrete `Q_8` quaternion vertex gauge-averaging `(1/4)*sum g^{-1} m g ==
   (m_0, 0, 0, 0)` projects deterministic `SU(2)` link rotations onto real inner products `c_{p,r} in [-1, 1]`, and
   the exact `4`-vector sum-of-squares identity `8*sum_{k=1}^4 (1 - |c_k|) - 4 == sum_{j<k} ||v_j - v_k||^2 >= 0`
   forces per-plane defect `>= 1/2 >= 1/8`, giving deterministic Mermin-Wagner Jensen cost `>= (beta*u_L(beta)/8) *
   L^2 >= (ln(1 + beta^2/8)/192) * L^2 = Theta(L^2)` vs Abelian `U(1)` `O(1)`), and enclosing the Two-Loop
   Abel-Schroder conjugacy coordinate `T(g(x)) - T(x) = ln 2` (`a = 51/121`) with `|T(x) - (x - a*ln x)| < x^{-2} +
   (x*ln 2)^{-1}` across `x in {8, 12, 16, 24}`.
77. **`su2-cell3-open-cube-schur-entropy-determinant-pure-noise-mutual-info-nogo-and-two-copy-gronwall`**:
   Zero-assert rational and `RatInterval` certificate for `Cell 3` verifying with exact `32 x 32` `Fraction`
   determinants on the `4D` open hypercube `Q = {0, 1}^4` (`R = 2`, `16` vertices, `32` internal links, `17`
   fundamental cycles, both min-axis and max-axis spanning trees, depths `ell in {1, 2}`) unimodular tree minors
   `|det(d_tree)| == 1`, connector-gradient annihilation `D_2 * grad == 0`, and the open-cube Schur entropy
   determinant identity `det(D_2 C_2 D_2^T) == det(C_2) * det(d^T C_2^{-1} d)` paired with `Foil S93-A3a` (at
   `ell = 1`, `det(C_2) == 1` while `det(d^T d) == 2^{19} * 3^4 == 42467328`, exposing the extensive error of
   omitting the gauge-orbit Schur cofactor), proving from exact `81`-shift elliptic bounds (`1/10 * (1/3)^3 ==
   1/270`) the pure-noise positive mutual information bracket `0 < (9/2)*ln(1 + 4^{-ell}/270) <= H_ell - H_noise <
   6 * 4^{-ell}` across `ell in {1, 2, 3, 4}` (`Foil S93-A3b`: fixed-depth `I([V_{b+ell}]; [V_b]) > 0` alone cannot
   refute pure-noise gap blow-up), and certifying across `N in {32, 64, 128, 256}` steps (`b = 8`) the one-sided
   signed-prefix discrete Gronwall two-copy non-collapse bound `Y_{N-b} / B_b < 11/10` under linearly diverging
   `sum |e_{j,N}|` (`max_k sum_{j<k} e_{j,N} == 3/2`) vs consistent-sign `+2/Y_j` divergence (`Foil S93-A3c`).
78. **`su2-cell2-endpoint-phase-compensation-directed-buffered-transfer-and-dispersed-turn-flux`**:
   Zero-assert rational and `RatInterval` certificate for `Cell 2` verifying over unit-normalized quaternion frames
   (`|a| = 5/13, |b| = 4/5, s = 4/13`) the exact endpoint phase-compensation identity `<A, B> = (s/2)*[(1-s)^2*(|f|^2 +
   |g|^2) - (1+s^2)*|f - g_al|^2]` and projector bound `1 - s <= (1/2)*(||P_x - P_y||^2 + ||P_t - P_w||^2)` paired with
   uncompensated frame mismatch `<A_f, B_f> = s*(1-s)^2 = 324/2197 > 0` and reversed-line sign cancellation `<A, B> =
   -4*|f|^2 == -4` vs `|<f, -f>|^2 == 1` (`Foil S94-A1a`), certifying across `(L, m) in {(8, 1), (10, 2), (12, 2)}` on
   an exact `4 x 4` rational positive-transfer parity model directed slab log-convexity `C(s)^2 <= C(s-1)*C(s+1)`,
   parity-split midpoint bounds `C_-(L/2)^2 <= q_L`, `(C_-^*(L/2))^2 <= q_L`, `C(s_0)^4 <= 16*q_L`, and `C(s_0) <=
   2*q_L^{s_0/L}` despite strict time-reversal asymmetry `max_s |C(s) - C(R-s)| > 1/100` (`Foil S94-A1b`) plus
   even-power signed-spectrum tangent validity vs odd-power failure `E[X] = 89/100 > 0, E[X^3] = -901/100 < 0` (`Foil
   S94-A1c`), and certifying exact marginal edge-count conservation and dyadic dispersed-turn vs abrupt-connector
   (`A_k^{abrupt} = (r-1)*(2r-1)/(3r)`) squared vertical edge-load gains (`int(A_k^{abrupt} // A_k^{disp}) == 3, 9, 17`
   across `(N, r) in {(16, 32), (64, 128), (128, 256)}`, giving `> 17x` squared-load reduction at `N = 128`).
79. **`su2-cell3-nonabelian-cube-6word-bianchi-cancellation-open-word-odd-gram-and-quarter-power-window`**:
   Zero-assert rational certificate for `Cell 3` verifying over `12` distinct Cayley-parameterized rational `SU(2)(Q)`
   links on the `3`-cube boundary the exact non-Abelian `6`-word cyclic Bianchi identity `sum_{cyc} [U_i(x)*P_{jk}(x+e_i)
   - P_{jk}(x)*U_i(x+e_j+e_k)] == (0, 0, 0, 0)` and plaquette commutator factorization `P_{jk} == (U_{jk}-1)*U_k*U_j`,
   exposing `Foil S94-A2a` (bare Abelian `|d_2 F|^2 / eps^4 > 1/10` fails to vanish beyond `O(eps^2)`, whereas adding
   the cross-product bilinear connection term `d_2 F + B(a, F)` satisfies `60 < |d_2 F + B|^2 / eps^6 < 80` across all
   `eps in {1/4, 1/16, 1/64, 1/256}` and cuts `|d_2 F + B|^2 / |d_2 F|^2` down to `< 1/100` at `eps = 1/256`), certifying the exact two-sided
   differential Gram identity `K^{-1} L_{k,X} L_{k,Y} K` for odd orders `k in {1, 3, 5}` (`alpha = 0` strictly negative,
   `alpha = 1` strictly positive) vs even-order sign reversal `k in {2, 4}` (`Foil S94-A2b`) and unprojected transfer
   trace second-difference convexity `lambda_i^{L-l-2}*lambda_j^l*(lambda_i - lambda_j)^2 > 0`, and certifying exact
   exponent algebra for the quarter-power mesoscopic transfer-gap window (`r = 1/4 > 1/6 > 1/7`, spatial period
   exponent `5/16`, cutoff difference `12 - 10*(5/4) = -1/2 < 0`, shell decay `2a - 12 <= -4 < 0`).
80. **`su2-cell3-binary-run-splitting-vs-coherent-commutator-foil-exact-81shift-gradient-restriction-and-row-l2-attenuation`**:
   Zero-assert rational certificate for `Cell 3` verifying over `S^3(Q)` the exact two-quaternion binary run-splitting
   identity `||Im(xy) - Im x - Im y||^2 + (Re((x-1)(y-1)))^2 == ||x-1||^2 * ||y-1||^2` paired with the coherent
   perpendicular-axis commutator foil `u_x(n)^n * u_y(n)^n` across `n in {4, 8, 16}` (`lin_k == 0` vs `prod_k >
   99/10000`, `Foil S94-A3a`), certifying bit-for-bit on the periodic `4 x 4 x 4 x 8 -> 2 x 2 x 2 x 4 -> 1 x 1 x 1 x 2`
   `4D` lattice (`512` fine sites) the `81`-shift `{-1, 0, 1}^4` linear link operator `C_1 = S_1 - d_0 H_1` (`||S_1|| ==
   2`, mean connector length `2`), exact gradient restriction `C_1(d_0 h) == d_0(R h)`, and exact `2`-step endpoint
   decomposition `C_1^2 w == S_1^2 w - d_0(H_1 S_1 w + R H_1 w)`, and proving across `k = 0..6` (`d = 2^k`) via exact
   `1D` tent/box `l_2` sums `(2d^2+1)/(3d^3)` and `(11d^4+5d^2+4)/(20d^3)` and the degree-`12` polynomial identity
   `540 d^{12} - d^2*(2d^2+1)^3*(11d^4+5d^2+4) == 452 d^{12} - 172 d^{10} - 158 d^8 - 89 d^6 - 29 d^4 - 4 d^2 >= 0`
   strict monotone white-noise row `l_2`-attenuation `d^2 * ||S_1^k||_{row,2}^2 <= 135/512` (`k >= 1`, asymptotic limit
   `22/135`) vs row `l_1` growth `2^k`.
81. **`su2-cell2-past-dependent-projective-gauge-sequential-inversion-and-balanced-renyi-mixture`**:
   Zero-assert rational and `RatInterval` certificate for `Cell 2` verifying over `SU(2)(Q)` the past-dependent delayed
   projective Cayley-quaternion frame interpolation (`parents` temporal lag `x_0 - 2m`, exterior slice `-4M`), exact
   antipodal `[I, -I]` pole cancellation, `Z_2` link-sign gauge invariance `d(h_x(U), h_x(eta*U))^2 == 0`, and strict
   past causal dependency `max t_used == t - 1 < t` vs undelayed future-access `t_used >= 0` (`Foil S95-A1a`), proving
   exact slice-by-slice sequential triangular inversion `B == U` and conjugation-invariant squared displacement vs
   single-pass output-frame inversion failure `max ||W_wrong - U||^2 > 2` (`Foil S95-A1b`), certifying the sharp SOS
   contraction recurrence `q = 17/32` (`32*q + 11 == 28 < 32`, `2*q^2 == 289/512 < 1`, `8*q^4 == 83521/131072 < 1`,
   `1/(1 - q*sqrt(2)) < 5`, clipped root-box cuts `<= 3*a^2` and cyclic seams `<= 2*L/B`), and certifying exact
   partition-function-free balanced two-sided Renyi mixture normalization `sum G/Z == 1`, `H >= e^{-F}*B`, and
   `E_nu[H^{-s}] <= e^{sF}*E_nu[B^{-s}]`, `E_nu[H^{1+s}] <= e^{-sF}*E_mu[A^{-s}]` across `s in {1, 2, 3}`.
82. **`su2-cell3-curvature-corrected-gradient-metric-four-thirds-cancellation-and-magnetic-landau-foil`**:
   Zero-assert rational, `Q(i)`, cyclotomic `Q[X]/(X^{16}+1)`, and `RatInterval` certificate for `Cell 3` verifying
   across dimensions `d in {2, 3, 4}` (`9`, `27`, and `81` shifts) exact parity-class equidistribution (`4/2^d` for
   translated `2x2` faces and `1/2^d` for signed connector-difference strips), even-lag autocorrelations `3/16 + 1/8 =
   5/16`, and unique first-order curvature cancellation `-(4 + 3*lambda) == 0` at `lambda = -4/3` in `M_X(b) = ||b||^2 -
   (4/3)*R_X(b)`, certifying bit-for-bit over `Q(i)` (`6x6 -> 3x3`, zero square roots via `Y^2 = m/conj(m)`) nonlinear
   centered pullback gauge equivariance and vertical adjoint identity `<G_U f, pull_raw(U,b)> == <G_Y f_even, b>`, and
   certifying symbolically in `Q[X]/(X^{16}+1)` on the periodic `16x16 -> 8x8` constant-flux magnetic torus (`256`
   quantized seam/interior plaquettes `== X^1`, exact `G_Y^* b == 0` and `G_F^* ((DP_F)^* b) == 0`) that the uncorrected
   norm suffers first-order Landau growth `gain/v > 17/100 > 0` (`Foil S95-A2a`), `lambda = -4/3` achieves strict
   dissipation `corr/v < -1/40 < 0`, and wrong-sign `lambda = +4/3` amplifies growth `> 38/100` (`Foil S95-A2b`).
83. **`su2-cell3-lacunary-quadratic-drift-symbol-rank-ancestor-dilution-and-restarted-peierls-exponent`**:
   Zero-assert rational and `RatInterval` certificate for `Cell 3` verifying by exact `9`-shift path enumeration the
   lacunary quadratic phase symbol `{1: 7/8, 2: -3/4, 3: -1/8}` (`b(lambda) = sin(lambda)*(1 - (3/2)*cos(lambda) -
   (1/2)*cos^2(lambda))`), exact period-`4` zero drift `c_4 == 0`, and outward `RatInterval` series-plus-tail enclosure
   `-1373/1000 < c_infty < -1371/1000 < 1 - sqrt(2) < 0` (`Foil S95-A3a`: sharp `O(1)` pathwise drift under `eta =
   O(K^{-1/2})`), certifying ordered-rank ancestor dilution `2^{-j/2} * (16^j)^{1/8} == 1` (`sum < 4*r^{-1/8}`) vs naive
   `r^{-1/2}` explosion `2^{3j/2}` (`Foil S95-A3b`), borderline `r^{-1/4}` harmonic divergence `H_{4096} > 44/5`, and
   sparse-site cell-average factor-`k` underestimation (`Foil S95-A3c`, repaired by cell log-sum-exp + entropy Jensen),
   and certifying across `48/48` dyadic `(m, R)` schedules optimal energy-restart `x = min(m, R^{1/3})` (`x^4 <= x*R`,
   `(x*R)^3 >= (1/8)*min((R*m)^3, R^4)`) together with the smooth constant-flux mixed-scale rectangle packing cap
   `<= min(R*m, R^{4/3})` (`Foil S95-A3d`).
84. **`su2-cell2-reversible-schatten-skew-bound-banded-fifteen-quarters-flux-and-periodic-forest-nogo`**:
   Zero-assert rational certificate for `Cell 2` verifying across dimensions `d in {2, 3, 4}` and even Schatten orders
   `p in {2, 4, 6, 8}` the skew-perturbation bound `||H + D||_{S_p}^2 <= ||H||_{S_p}^2 + 4*||D||_{S_p}^2` for SPD `H`
   and skew `D` paired with `Foil S96-A1a` (indefinite `H = diag(1, -1)` singular-value splitting `(1 + 1/10)^6 + (1 -
   1/10)^6 > 2*(26/25)^3` at `p = 6`) and `Foil S96-A1b` (non-skew `D = +(1/10)*I` failure at `p = 2`), certifying on a
   `3`-state reversible `SU(2)(Q)` periodic slab chain (`L = 8`) with genuinely negative self-adjoint kernel spectrum
   (`v^T K v == -9/5 < 0`) the second-moment bound `||U^{[r]} - W^{[r]}||_2^2 <= 2*r*||U - W||_2^2` (`<= r*d_1` for even
   `r`) vs non-reversing ballistic drift `> 40*d_1` (`Foil S96-A1c`), certifying exact banded vertical turn-height loads
   `A_b(N, r, s)`, the `15/4` aspect balance `(r/s)/(m*N) == N/r` at `N = m = s^2, r = m^{7/4}` (upgrading all-volume
   flux to `b^{15/4 - nu}` and open Fisher sectors to `2*pi/15 < pi/7` vs `r = m^2` factor-`s` overextension `Foil
   S96-A1d`), all `63` active-height support-pivot Cauchy-Schwarz splits (`<= 2^{|S|}` vs discarded-pivot factor-`64`
   loss `Foil S96-A1e`), and quaternion polar covariance join vs noncommuting order-reversal `1024/337 > 3` (`Foil
   S96-A1f`), and proving on periodic `(Z/4Z)^4` (`256` vertices, `1024` links, `1536` plaquettes) the graph-theoretic
   No-Go that `<= 1` fixed link per plaquette and `<= 12` free partners per free link forces `|T| == |V| == 256 > 255`
   (`64` closed `4`-cycles on the `8` transverse-parity line classes, `Foil S96-A1g`, while cutting any cycle edge
   forces `18` free links to `13 > 12` free partners).
85. **`su2-cell3-interpolated-residual-gauge-833var-hessian-conditioning-and-color-trace-cancellation`**:
   Zero-assert rational certificate for `Cell 3` constructing the `4D` coarse-to-fine block multilinear potential
   prolongation and link interpolation `I` (`64 x 4` per cell, `49` free links per cell, `D = 147*(m^4 - 1)/15`) and
   verifying exact row sums `1/2`, column sums `8` (`||I||_{inf} = 1/2, ||I||_4 <= 1, ||I||_2 <= 2` vs unsplit
   crossing-only tree gauge `l_2^2` ratio `8 > 4`, `Foil S96-A2a`), exact curl annihilation `d_1(I d_0 f) == 0`, and
   exact `81`-shift gradient reproduction `C_1(I d_0 f) == d_0 f` across all `16` `(Z/2Z)^4` Walsh-Hadamard modes,
   proving via exact integer Bareiss bordered Schur complements on the full `833`-variable (`K = 2`) `4D` `81`-shift
   hierarchy entry-by-entry coarse Schur equivalence `A_{49,tree} == A_{49,res}`, exact `833 x 833` triangular
   determinant equality `det(H_res) == det(H_tree) > 0`, and a `> 4.33x` (`13/3`) spectral conditioning upgrade
   `lambda_min(H_res) > 39/512` vs `lambda_min(H_tree) < 9/512` (`Foil S96-A2b`), and certifying over `SU(2)(Q)` exact
   prescribed-tree `81`-shift nonlinear coarse-average invariance `M_e(Y) == M_e(U)` together with `su(2)` color
   contraction cancellation `(eps : I_3) == 0` vs factor-`D` scalar repeated-channel trace blowup `||T : I_D||_2^2 ==
   D * ||T||_{HS}^2` (`Foil S96-A2c`).
86. **`su2-cell3-connected-polymer-radial-cube-stability-and-maxwell-moderate-deviations`**:
   Zero-assert rational and `Q(sqrt(2))` certificate for `Cell 3` verifying radial compression Jacobian bounds paired
   with the full-turn `2*pi` free-edge zero-action coercivity foil (`exp(2*pi*i) == +I`, `S == 0` at `||z||_2^2 > 39`,
   `Foil S96-A3a`), proving on a `24`-cell cyclic ring that unaveraged partial selection `min(f_x, q_x)` becomes
   strictly negative (`< 0`, `Foil S96-A3b`) whereas forward-cube averaging `w_{a,x}` restores uniform coercivity `Q +
   sum_a t_a U_a >= (1/16)*||y||^2` across all `27` mixing states `t in {0, 1/2, 1}^3`, certifying stationary-point
   normal-ordered cubic variance `2*D` vs unsubtracted `D^2 + 2*D` (`1,103.5x` reduction at `K = 2, D = 2,205`, `Foil
   S96-A3c`) and Sherman-Morrison-Woodbury rank-`2` marked covariance updates, and certifying symbolically over
   `Q(sqrt(2))` on periodic `(Z/8Z)^4` exact Galois cancellation to pure rational `4D` Maxwell closed-field projection
   norms `M_1^{(8)} == 4095/8192` and `M_2^{(8)} == 6372993947/66726395904 < (3/5)*||phi_m||_2^2` (`Foil S96-A3d`),
   exact match of `||d^* phi_n||_2^2` to the degree-`12` polynomial `v(n)` (`v(1) == 4, v(2) == 225/1024`) across `n in
   {1, 2, 4, 8}`, exact `h`-copy common-input variational rate `1/(2*(M_m + N_K'/h))`, and the rare-event weighted
   gradient rate-gap obstruction `lambda/8 - 1/(2*(M_m + 4/lambda)) == lambda^2*M_m / (8*(4 + lambda*M_m)) > 0` (`Foil
   S96-A3e`).
87. **`su2-cell2-superquadratic-window-planar-transport-and-nested-block-flux`**:
   Zero-assert rational certificate for `Cell 2` verifying all `78` dyadic nested square-subdivision identities
   `d_j = m^{1 - 2^{-j}}` (`d_0 = 1, d_1^2 = m, d_j^2 = m*d_{j-1}, M_j = (d_{j+1}/d_j)^2, H = m*d_{J+1}, H^2 = m^3*d_J`,
   area exponent `4 - 2^{-J-1} -> 4` and open Fisher-zero sector half-angle `-> pi/8` across `J = 1..12` vs premature
   `H = m^2` factor-`m/d_J` loss `Foil S97-A1a`), certifying across `100` rational exponent schedules `nu = 1/i`
   row-to-square planar unit-transport extension of homogeneous periodic superquadratic non-entry through `L <=
   b^{7/3 - nu}` and all-volume electric flux `q_L(b) >= c_nu * exp(-C_nu * L^2 / b^{13/3 - nu})` (shrinking open
   Fisher-zero half-angles to `3*pi/26 < pi/8 < 2*pi/15 < pi/7` vs zero-margin `nu = 0` endpoint `Foil S97-A1b`),
   verifying exact two-sided `SU(2)(Q)` gauge covariance and full-block (`h = d_j`) conjugation reversal vs unequal
   partial-block (`h = 3 = 2 + 1 < d_2 = 4`) reversal failure (`Foil S97-A1c`) and two-stage polar non-associativity
   (`1/2 != 6/17`, `Foil S97-A1d`), and certifying matched-product isolated-singleton run sums `<= 4*n/m^2` (`Foil
   S97-A1e`) and the conditional unit-quaternion second-moment floor `Tr(S^2) >= 1/4` (`Foil S97-A1f`).
88. **`su2-cell2-cell3-running-precision-extra-magnetic-log-and-ward-lift`**:
   Zero-assert rational certificate jointly for `Cell 2` and `Cell 3` certifying the Schwinger heat-kernel magnetic
   susceptibility tuple `(s_orb, v_vec, gauge_1loop, massive_half) = (1/3, -20/3, -11/3, 7/2)` (vs full-ghost `11/3` and
   zero-ghost `10/3` misidentification `Foil S97-A2a`), proving that vanishing observation precision ratios `lambda_j =
   kappa_j / B -> 0` add the extra one-loop constant-flux logarithm `-(7/(4*pi^2))*ln(1 + a_+)` whose ratio `(7/4)/(11/3)
   = 21/44` exceeds the two-loop schedule exponent `51/121` by `-27/484` (`B + b_K^{(1)}(lambda) = -(9/(44*pi^2))*ln B +
   O(1) -> -inf`), verifying metric and one-sided noncommuting gauge determinant completions `(d d^T)(Z B) == 0 != (Z B)(d
   d^T)` (vs mismatched gauge-factor `Foil S97-A2b` and omitted-`1/rho` Schur convolution `Foil S97-A2c`), certifying in
   the `4D` Laurent ring `Q[z_1^{+-1},..,z_4^{+-1}]` exact Hermitian two-sided Ward restoration `B h == H h, B_{ij}^* ==
   B_{ji}, B_{ij}(1) == H_{ij}(1)` across all `16` matrix entries (vs naive one-sided constant-jet lift `Foil S97-A2d`),
   and verifying spin-`1` Abelian pinned-history instability at `2*a_+*|F| == 1` vs spinless positivity (`Foil S97-A2e`)
   and growing-stride `-(m^2)/12` tree-subtraction cancellation (`Foil S97-A2f`).
89. **`su2-cell3-flat-toron-locality-obstruction-and-all-loop-quartic-cumulants`**:
   Zero-assert rational certificate for `Cell 3` proving on flat noncentral periodic `SU(2)(Q)` torons `V = (u, 1, 1, 1)`
   exact plaquette flatness in all `6` planes together with the `6` zero-momentum transverse adjoint eigenvalues
   `4*u_1^2 > 0` driving the `-3*ln B` bare-saddle + full-Gaussian excess over the `O_L(1)` terminal density (vs central
   holonomy `u = -1` where `Ad(-1) == I_3` vanishes identically, `Foil S97-A3a`), solving the exact `45 x 45` rational
   hard-curl normal equations on the periodic `2^4` block (`64` links, `96` plaquettes, `15` tree links, `49` free links,
   `45` zero-average hard modes) to certify entry-by-entry `A_red[r, p] == (1/4)*delta_{(r mod 6), p}` and the cubic
   hard-curl exchange subtraction `288 - 216 == 72` (vs unadjusted `288` `Foil S97-A3b`), and computing via exact
   `Wishart(4, 3)` Vandermonde spacing integration all positive integer connected quartic harmonic cumulants `cum_n(P)`
   through `n = 16` (`M_1 = 72, M_2 = 9504, M_3 = 2004480, cum_2 = 4320`, `D_1 = -72*v^2/N, D_2 = +2160*v^4/N^2`, with
   initial normalized-moment dip `rho_2 = 66 < 72 = rho_1` `Foil S97-A3c`) together with the Lagrange rational
   divided-difference lower bound refuting single-point `kappa_{K-1}` tuning (`Foil S97-A3d`).
90. **`su2-cell2-square-log-ordinary-exclusion-planar-metric-and-mirror-words`**:
   Zero-assert rational certificate for `Cell 2` verifying the `2D` three-path planar subdivision curvature metric `E_X(v)
   = ||v||_2^2 + (4/3)*Phi_X(v)` (`1 + (4/3)*(1/4 - 1) == 0`), exact `8`-offset flat scalar pullback majorants through `9`
   dyadic levels (`315/315` displaced cross-scale inner products `<= 2^{j-i}*4^{i+j}` and exact `1/8` discrete gradient
   dissipation, including over non-Abelian pure-gauge `SU(2)(Q)` lattices), logarithmic-depth `h = ceil(log_2(m+1))`
   square-budget recurrence closure vs unrestricted full-depth `m` divergence (`Foil S98-A1a`) and `m^{-1/4}` weak
   averaging (`Foil S98-A1b`), `91`-level palindromic midpoint mirror word refinement (`<= 6` splits/level, `< 90`
   connector tally, `< 150` half-period winding tally vs `[0, 201]^{201}` threshold-crossing explosion `Foil S98-A1c`),
   exact `SU(2)(Q)` reflected loop and rectangle identities (vs wrong-reference and omitted-segment `Foil S98-A1d`), and
   the `7`-vector `R^3` rank-`3` Gram trace floor `Tr(G^2) >= 49/3 > 3241/200` excluding ordinary entry below `exp(c *
   sqrt(b))` (vs `6`-vector `+-e_i` sharpness `Tr(G^2) = 12` `Foil S98-A1e` and odd-separation parity `Foil S98-A1f`).
91. **`su2-cell3-signed-bulk-cubic-expansion-and-fourier-skew-moment`**:
   Zero-assert integer-cleared rational and `4`-variable symbolic Laurent-Chebyshev certificate for `Cell 3` verifying on
   periodic `(Z/4Z)^4` (`256` sites) exact rational Hodge splitting `phi == r + psi` (`d_1^* G psi == 0`), the exact
   `4D` order-`g` `3`-cube Bianchi identity `d_2 T(A, A) + cube_term(A, d_1 A) == 0` (vs dropped-curl `d(v x A)` `Foil
   S98-A2c`), moving-frame factor-`3` gauge cancellation `(1/3)*D(u + Gamma*lambda, lambda) == <psi, T(u, u)> + <phi,
   [lambda, r]>` (vs constant-frame `Foil S98-A2a` and omitted-action `-r` `Foil S98-A2b`), and coordinate-run root-path
   telescoping `P(Gamma*lambda)_x == lambda_0 - lambda_x`, together with pure-stdlib symbolic `4D` Laurent-to-Chebyshev
   `S_4` symmetrization (`4*s^3` numerator `-2*s^2 - (4/3)*s*e_2 + (1/12)*s*e_3 + (1/3)*e_2^2 + 2*e_3 + (2/3)*e_4`,
   sign-changing Brillouin corners `(4,4,4,4) > 0` vs `(4,0,0,0) = -32 < 0` `Foil S98-A2d`), all `4` torus
   integration-by-parts polynomial identities reducing `M_{12}` to `M = 1/8 - Z_0 - (1/2)*Z_1`, the integration-free
   Jensen proof `M < -1/20 < 0` (`E[s]=8, Var(s)=8, E[e_2]=24, E[e_2*s]=240`), and composite `Q - g*M*E` power-mixing
   cancellation plus finite-torus harmonic zero-divergence non-zero-mean currents (`Foil S98-A2e`).
92. **`su2-cell3-nonlinear-81shift-signed-cubic-transport-and-harmonic-crossover`**:
   Zero-assert rational certificate for `Cell 3` implementing the exact `81`-shift ordered-product second-order Taylor
   engine on `(Z/4Z)^4 -> (Z/2Z)^4` to verify `face_map` adjointness, linear face-mask factorization `L(u, e) == P*r +
   N*e`, cubic rearrangement `<psi, T(u, u)> + <theta, D(u, e)> == <theta, R(u, e)> - <r, T(u, u)>` (vs bare-only
   projected contact `Foil S98-A3a`), the nonlinear moving-frame equivariance vector identity `D(u + Gamma*lambda, e) -
   D(u, e) == [lambda_rt, P*r + N*e] - P*[lambda, r] - N*[lambda_in, e]`, exact annihilation `<theta, N*[lambda_in, e]>
   == 0` for color-scalar innovation response `e = W*N^* theta` (despite `||N*[lambda_in, e]||_2 > 0`, vs unmatched test
   `Foil S98-A3b`), and connector-gradient temporal component generation `v_4 != 0` from purely spatial-magnetic `s_4 ==
   0`, while certifying via exact integer Bareiss the `(Z/2Z)^4` rooted spanning-tree determinant `det(D_r^T D_r) ==
   det'(Delta_2)/16 == 1391569403904`, `SU(2)(Q)` non-root invisible gauge `||U - 1||^2 == 2` vs `M_hat(U) == 1` (`Foil
   S98-A3c`), and the resummed terminal harmonic crossover susceptibility `24/a^2 - 1440/a^4` and universal large-angle
   `+15/t^2 - 6/t^2 = +9/t^2` correction refuting the `G_a(t) + ln Z_a` lower bracket (`Foil S98-A3d`).
93. **`su2-cell2-exponential-exclusion-overlap-transfer-and-horizontal-zeros`**:
   Zero-assert rational certificate for `Cell 2` certifying the `ExponentialExclusion` (`(1/2)*ln(25/17) > 0.1928 > 0.01981`)
   and `CommonRoots` (`(1/2)*ln(2) > 0.3465`) ordinary periodic defect floors forcing `L >= exp(c*b)`, the `NeutralHeat` /
   `ShiftBudget.lean` quarter-gap double-angle slack `4*r*s*(1 - c)^2 >= 0` (`n`-cycle `1/4+` sharpness), outward-rounded
   signed-minimum Rayleigh margins (`[0.09]^3`, `[0.06]^4`, `[0.075,0.075,0.11]` vs `[0.10]^3`, `[0.07]^4` `Foil S99-A1a`),
   `2197` proper-subset charge orderings, and coupled three-shift overlap budget `max(A, B) < 0.236 < 1/4 - 0.014` (vs
   uncoupled `> 1/4` `Foil S99-A1b`), together with `RecurrentSlabs` even-arc polynomial positivity `(x - 1)^2*p_h(x) =
   x^h - h*x + h - 1 >= 0` (vs odd `h = 3, x = -3` negativity `Foil S99-A1c`) and `SU(2)(Q)` slab reversal (vs unrotated
   mark `Foil S99-A1d`), coincident `{1,2,3}`-spacing `3`-grid `27`-shift mixed root connectors (vs misplaced root `3`-cell
   `Foil S99-A1e`) and constructive sum-of-squares proof of the `7`-coordinate unit-triple inequality `sum a_i^2 + 2*sum
   b_{ij}^2 + T_*^2 >= 1` (vs independent-frame `Foil S99-A1f`), `OverlapTransfer` / `OverlapBudget.lean` sector occupation
   `q >= Q(z)` with sharp `M = 194` (`4/201 > 0.01981 > (1 - e^{-0.040426})/2 > 4/202` vs omitted triple-twist `Foil
   S99-A1g` and untruncated product `Foil S99-A1h`) and parity-grid Lagrange `<= 64^J`, plus `HorizontalZeros` `4`-coordinate
   iterated chord convexity `s^4 < s` (`Foil S99-A1i`).
94. **`su2-cell3-collinear-connector-turn-foil-and-valley-covariance-zero`**:
   Zero-assert rational and algebraic-number-field certificate for `Cell 3` verifying across `3` exact `SO(4)(Q)` frames
   (identity, Pythagorean `3:4:5`, and quaternion-isoclinic) the separated `3`-point magnetic Householder-reflection wedge
   contraction identity, certifying via Machin's rational `pi` bracket the axial connector-turn factor `1 - h*pi^2/24` and
   its `h = 3` sign reversal `1 - pi^2/8 < 0` (`Foil S99-A2a`, refuting insertion-meeting paths of bounded uniform shape),
   proving via exact integer Bareiss the `9 x 9` cofactor-tilt Jacobian `|det(d(2*cof Z)/dZ)| = 1024*|det Z|^3` and `4`-minor
   orientation identity `Q_bar = det(W)/4`, computing in pure-stdlib `Q[t]/(t^4 - 4*t^2 + 2)` (`t = 2*cos(pi/8)`) the exact
   rational `1`-step `81`-shift nearest-neighbor mixed coefficient `A_8 in Q` (`0.14081 < A_8 < 0.14082`) and its tunable
   covariance zero `gamma_* = 3/A_8 in (21.304, 21.305) subset (8, 32)` where `Cov(Q_bar(0), E(e_4)) == 0` (`Foil S99-A2b`),
   and certifying on the `20`-node `S^3` spherical `4`-design (`E[A_v] = (1/2)*I_3`, `E[cof A_v] = (5/24)*I_3`) the exact
   `C_{QQ}` and `C_{EE}` harmonic-projected Wick polynomials (vs zero-mode-deleted `Foil S99-A2c`).
95. **`su2-cell3-three-quarters-gap-ward-transverse-bands-and-open-box`**:
   Zero-assert dual-quaternion and complex-rational certificate for `Cell 3` verifying on `2 x 3 x 2 x 2` (`24` sites) with
   zero finite-difference error both noncommuting ordered left-generator Ward identities `H(z, Gamma*v) == D([z, Ad_U v_y])
   != H(Gamma*v, z) == D([z, v_x])` (`Foil S99-A3a`), the exact rational period-`3` oscillating Ward subtraction (20),
   cyclotomic `Q[zeta_6]` midpoint Dirichlet reconstruction vs out-of-band `(1 + cos(3*q))/2` invisibility (`Foil S99-A3b`),
   and `6 x 6` Schur-complement free-link lift invariance, together with the `1`-site-short cone wrap degradation `7/8 != 1`
   (`Foil S99-A3c`), exact conditional score residual `B + Z - E[Z|y]` vs marginal-only `B` (`Foil S99-A3d`), `4D` multilinear
   tree-interpolation Hilbert-Schmidt bounds on `h in {2, 4}`, complex-rational transverse symbol inversion `(A(q) +
   l*l^*)^{-1} A(q) == Pi(q)` vs inversion-breaking Hall negativity `< -8` (`Foil S99-A3e`), the `bands.md` dyadic gauge
   halving schedule reaching all neutral gap exponents `sigma < 3/4` vs `sigma = 3/4` endpoint degeneracy and long-potential
   mixed commutator dominance `> 4000*|v|^2`, and `open_box.md` odd-period `n = 7` localized `81`-shift interior nonroot
   gauge invariance vs short-wrap `n = 4` corruption (`Foil S99-A3f`) plus the period-`4` triangle `3D` radial divergence
   bound.
96. **`su2-cell2-finite-clusters-heat-reference-and-dyadic-five-thirteenths`**:
   Zero-assert rational certificate for `Cell 2` verifying `AllCharges` / `FiniteClusters` iterated correlated
   reflected-half `4D` Gram moment floors `(1/4, 1/64, 1/16384)` (vs false linear `(E X)/4` `1/10000 < 1/400` `Foil
   S100-A1a`), `2`-adic odd half-shift character orders `>= P_2(L)` (vs odd half-period `r = n` order-`2` exception `Foil
   S100-A1b`), geometric mean-tail sum `<= 8*(m + 1)` (vs two-irregular-axis `> m^3/2` `Foil S100-A1c`) and single-part
   `R = 6` vanishing-pair witness `(3, 1, 0, 0)` (`Foil S100-A1d`), together with `HeatReference` closed-form `k`-well
   reversible Markov chain thermal-vs-shifted divergence at `L = k * odd` (`> 15/100` ordinary vs `< 2/n^2` shifted `Foil
   S100-A1e`), `ThermalClusters` arc and `alpha^2/(12*L)` two-energy spectral cuts, and `ThermalWindings` `81`-pattern
   commuting `4`-axis bound `13*A <= 36 + 3*(v - 12*u - 3*w)` proving `liminf q >= 5/13` with an explicit tight `5`-state
   rational witness.
97. **`su2-cell2-diagonal-array-spatial-stop-and-thermal-shape-alternative`**:
   Zero-assert rational certificate for `Cell 2` verifying `DiagonalArray` quarter-period diagonal half-chart `(n, n),
   (L, -L)` boundary identifications and exact rational `L = 4` (`e^b = 5/4`) transfer-matrix partition hierarchy `Z_sq <=
   Z_+ <= Z_R <= Z(n, L)^2` and `L^2` half-chart ratio `(Z_+/Z_sq)^2` (vs negative ordinary far-boundary reflection `Foil
   S100-A2a` and two-amplitude orbit normalization `Foil S100-A2b`), `DirectedRuns` nonreversing (`Foil S100-A2c`),
   rare-well linear-in-`rho` (`Foil S100-A2d`), and negative spare-time (`Foil S100-A2e`) sharpness checks, `SpatialStop`
   abstract window template bound `<= 135` (vs unaligned `> s` `Foil S100-A2f`), variable-depth stopped convolution
   row/column sums `<= 4`, and two-sided reversing local stopping gate `<= 1 + 4*p` (vs one-sided `Foil S100-A2g`), and
   `ThermalShape` exhaustive `81`-pattern `25*N + sum w_i*(4*a_i^2 - 1) <= 144` (`15`-pattern tight witness attaining `q =
   13/50`), `6561` integer quaternion `4`-tuples (`max A = 6, hist[7] = 0` vs decoupled-section `7 > 6` `Foil S100-A2h`),
   and unconditional `(1/2)*ln 8 > 1.0397 > 0.01981`.
98. **`su2-cell2-cell3-renyi2-twobox-bilateral-purity-and-marginal-cone-fp`**:
   Zero-assert outward-rounded rational interval and symbolic certificate jointly for `Cell 2` and `Cell 3` bracketing the
   closed two-box all-sector Renyi-`2` step-scaling fixed point `alpha^* in (0.0231257, 0.0231258)` (`Theta(0.0231257) <
   0.0231257` vs `Theta(0.0231258) > 0.0231258`) and two-box isotropic fixed point `u_tilde_** in (0.00097835, 0.00097836)`
   (`> 2.64x` above `3.7e-4`), proving the `4D` `16`-spin hypercube reflection-positive Ising `F_2` cycle-kernel lower
   bound `Delta_0(L; K_L) > 0.13*L^3` (`Foil S100-A3a`), certifying the bilateral `8`-sector flux-purity threshold
   `Phi(0.01981) in (0.070381, 0.070382)` (`95.1x` bulk relaxation, provable two-box `u_tilde_L <= 0.037536`, plane-RP
   `z_3 < 0` blind-spot `Foil S100-A3b`, and strict dyadic crossing step `(48033307/240000000000)*L^{-4}`), and verifying
   exact two-loop zero-mode Faddeev-Popov `(-2 - 4 + 1/2 = -11/2)` + differentiated rank-`1` marginal-cone `[3*(T + B_in) -
   1]` cutoff cancellation absorbing both `(3/2)*ln beta` and `ln(ln beta + B_m)` (vs omitted `-1` `Foil S100-A3c`, bare
   `1`-loop `(9/2)*ln beta_N` divergence `Foil S100-A3d`, and `(UV)` bulk `E_N` `2:1` cancellation).
99. **`su2-cell2-symmetric-bridge-all-even-five-thirteenths-helical-strip-and-flux-shift`**:
   Zero-assert rational certificate for `Cell 2` verifying `SymmetricBridge` single-stretch symmetric residual embeddings
   (including odd `L/2` half-periods, template cap `<= 68` vs one-sided detour reversal failure `Foil S101-A1a`, central-sign
   pure-imaginary commutator blind spot `Foil S101-A1b`, exact quaternion mark reversal vs untransported boundary `Foil
   S101-A1c`, and noncommutative holonomy telescoping) together with `NineMarks` rank-`4` Gram obstruction (`9` equal-length
   all-nonpositive-dot vectors in `R^4` vanish vs `8`-vector signed orthonormal basis `Foil S101-A1d` and unweighted
   signed-mean cancellation `Foil S101-A1e`), removing the bounded-odd-part restriction so `liminf q >= 5/13` holds at every
   even `L` along `(1 + ln L + A)/b -> 0`; `HelicalHeat` `3D` `F_2` binary gauge quotient polynomials across unimodular
   period changes (vs odd-`q` twist mixing `Foil S101-A1f`) and `StripFloor` `2*h_*` channel exponent gap `1/2 - 51/121 =
   19/242 > 0` (vs omitted imaginary compensator `Foil S101-A1g`); and `FluxShift` `4D` `F_2` two-spectator unimodular gauge
   polynomials across all `8` twist sectors (vs unreoriented bit labels `Foil S101-A1h`, integer-multiplicity surviving-atom
   short-time blowup `Foil S101-A1i`, and strictly ordered positive spectator trace doubling explosion `Foil S101-A1j`).
100. **`su2-cell2-sharpened-renyi2-005849-rp-twist-counterexamples-and-winding-order`**:
   Zero-assert integer-scaled outward-rounded rational interval certificate for `Cell 2` certifying the universal
   nonintegral-Renyi / intermediate-box two-stage dyadic fixed point `alpha^* in (0.04412075, 0.04412077)` (`> 1.907x`
   above `0.0231257`) and the `M = 2047..2` + infinite-tail intermediate-box contraction thresholds `alpha_L < 0.04908` (`L
   >= 1`), `0.05849` (`L >= 2`), and `0.06252` (`L >= 3`), together with exact rational `SU(2)` Bessel character
   negative-correlation tests at `beta = 0.653` supporting the unconditional all-sector transfer-matrix mass gap `m(beta) >
   0.020` on `0 <= beta <= 0.653`, the centerless `SO(3)` disconnected flat-moduli counterexample (`[R_x, R_y] = I_3` vs
   `SU(2)` lift `[i, j] = -1`, `w_2 != 0`, `Foil S101-A2a`), the `Theorem A` homogeneous `1`-plaquette RP pure-gauge
   no-exponent jump (`D_1 < 0.01981` to `D_2 > 0.49`, `Foil S101-A2b`), and the exact finite-box winding order `d =
   L*min(L, 4)` closed `4`-face counts `(24, 24, 0)` on `(2^4, 4 x 2^3, 3^4)` + isotropic step coefficient `900` + `4`-step
   rational contraction `x_4 < x_0^17`.
101. **`su2-cell3-multiscale-16path-rg-toron-finite-part-and-positive-energy-window`**:
   Zero-assert rational certificate for `Cell 3` verifying `16`-path `2:1` block-average exact gauge covariance `M(U^g) =
   M(U)^G` and twisted `(0, 1)` flat-connection preservation `M(F^-) = V^-`, exact `-72*n` Gaussian power per coarse site
   (vs Migdal-Kadanoff bond-moving `81/32` loss per fine site `Foil S101-A3a`), exact `1`-loop background-field angular mean
   `-176/3` (`shift = -B_1*ln 2`), corrected `2`-loop discrete recursion `c = B_1*B_2*ln 2` (vs naive `c = B_2*ln 2` drift
   `Foil S101-A3b` and `(UV)` seam non-cancellation `Foil S101-A3c`), and exact Polya `2`-chain coboundary spreading
   `d_1^T(psi - 1_Sigma) = 0` with `||psi||_2^2 = (5/2, 68/9)` at `R = (1, 2)`; `toron_finite_part` `S^11` Vandermonde
   singular-value primitives `(-4, 3/2, ln 8)` (vs missed Weyl factor-`2` cut dependence `Foil S101-A3d`),
   `continuum_ratios` fine-end telescoping contraction `< 3/20` (vs harmonic non-uniqueness `Foil S101-A3e`), and
   `offset_response` half-disk harmonic barrier + order-`10` formal power-series Euler derivative tower; and
   `spectral_window` `W`-exponent hierarchy `31/30`, `10`-node spatial transfer Lagrange remainder, positive-transfer
   endpoint bound (vs folded `M = 4` alias `Foil S101-A3f`), polarized `Gamma(8)` cone law `1/7!`, and `16`-character
   stride-`4` Fejer unfolded collision lower bound.
102. **`su2-cell2-shape-ranks-chained-renyi2-00539-ln2-ceiling-and-toron-480`**:
   Zero-assert integer-scaled outward-rounded rational interval certificate for `Cell 2` verifying `ShapeRanks`
   non-small-defect box normalization `B_A = A^4*[2 + 30*(A - 1)^4]` (`b_4 = 30`), Newton antisymmetrizer exterior traces
   `F(t) in [0, 1]`, Holder log-convexity `F(t+1)^t <= F(t)^{t+1}`, doubling `F(L)^3 <= F(2L)`, top-rank sandwich,
   rounded-time progression & Lagrange `l_1 <= (4*j)^j / j!` bounds (vs fractional spectral weight `f = 1/100 > f^2` `Foil
   S102-A1a` and isolated spectator zero `f(s) = ((s-2)/(s+1))^2` `Foil S102-A1b`); together with the independent elementary
   `2 -> 3 -> 4` map `Theta_imp` fixed point `alpha^*_imp in (0.0432383, 0.0432384)`, shortest-path integer-box (`<= 16`)
   chained thresholds `alpha_L <= 0.0468` (`L >= 1`) and `alpha_L <= 0.0539` (even `L >= 2`), the universal reflection-positive
   `ln 2` ceiling (`Foil S102-A1c`), exact minimal temporal-winding toron counts `(N_2, N_3, N_4) = (480, 1296, 3072)` +
   slab mass-gap lower bounds `(>= 1.655, >= 0.836, >= 0.2501 > 0.2214)` on `beta <= (0.40, 0.45, 0.50)`, and exact `F_2`
   hypercube rank `prod_{mu=1}^4 (a_mu - 1)`.
103. **`su2-cell3-heatbath-running-action-bare-wilson-nogo-and-variational-quadratic-bounds`**:
   Zero-assert rational and integer-interval certificate for `Cell 3` verifying two-loop discrete RG flow boundedness iff
   `c = B_1*B_2 = 17/(3*pi^4)` (`in (0.0581738, 0.0581740)` vs naive `B_2` `Foil S102-A2a` and smooth coupling-redefinition
   invariance), exact `633`-path centered `81`-shift `W(B_4)` heat-bath block gauge & `Z_2`-twist sign covariance, pushed
   `(12)`-cocycle odd parity (`1` odd coarse plaquette per `(12)`-plane), and `Lemma D` swept-plaquette action domination
   `max a = 7/24 -> m_a = 8 -> C_1 = 480`; `Prop 3` bare-Wilson + small-`R_1` RG class No-Go at transverse Brillouin corners
   `((pi,0,0), (pi,pi,0), (pi,pi,pi))` (`K_f = (16, 64, 192)` vs `K_W = (4, 8, 12)`, giving non-constant `K_1/K_W = (4/3,
   8/9, 16/25)` at `kappa = 8` and strict inequality across all `kappa > 0`, `Foil S102-A2b`); and `Prop 3'` all-`k`
   running variational quadratic equivalence `[3/16, (pi/2)^20]` with `O(4^{-k})` geometric convergence.
104. **`su2-cell3-bulk-transfer-boundary-96d3-and-three-window-hausdorff-moments`**:
   Zero-assert exact rational certificate for `Cell 3` verifying the `4D` open-`d^4`-cube-in-torus boundary plaquette counts
   `broken = 6*(2*d^3 - d^2)` and `extra = 12*d^3` (`4*(broken + extra) = 96*d^3 - 24*d^2 <= 96*d^3`) across `d = 2..6` and
   both even/odd ambient horizons `2*d, 2*d + 1` (vs fixed-`p` surface-to-volume cut-cost failure `Foil S102-A3a`), finite
   cylinder trace inequalities for `T >= 2*n` (vs short-time `T = n` `Foil S102-A3b` and missing-trace vacuum probability
   `Foil S102-A3c`), exact `SU(n)` adjoint trace normalization `C_A = 2*n^2 -> c = 11*n^2/(12*pi^2)` across `n = 2..23`, and
   exact rational Hausdorff polynomial moment certificates `Q(t) = t^a*(1 - t)^b*(t - l)*(r - t)` (`Q(0) = Q(1) = 0`,
   `S_Q = sum_u q_u/(u + 1)^8 > 0`, exact `L^1` error budget `S_Q / (2*sum |q_u|)`, vs broad halved-exponent `S_Q < 0` `Foil
   S102-A3d`) across three strictly disjoint open energy windows in `1 < m*E < 2`.
105. **`su2-cell3-all-parity-schatten-peierls-and-twisted-reflection-repair`**:
   Zero-assert pure-stdlib rational and integer-interval certificate for `Cell 3` (`SL-A`) verifying constructive `5`-plane
   non-Abelian Haar Bianchi co-forest leaf-peeling sequences of exact size `3*|Lambda| - L_0*L_1 - 2` (`(42, 232, 750, 186)`
   on `2^4, 3^4, 4^4, 2x2x4x4`), all-parity Schatten-von Neumann Holder transfer-trace domination removing dyadic/even period
   restrictions across both odd and even temporal lengths `L_0 in {2, 3, 4, 5}`, zero-float `SU(2)` Bessel Peierls sign-change
   brackets `(16003/1000, 16005/1000)` (`delta = 1/2`, `> 13.49x` below `216`), `(7934/1000, 7936/1000)` (`delta = 1`,
   `> 13.60x` below `108`), and `(3127/1000, 3129/1000)` (`delta = 2`, `> 17.25x` below `54`), together with the twisted
   reflection-squaring counterexample (`> 16.36x` single-plaquette violation on `2x2` `Z_2` and `> 7.8x..3780x` sub-slice
   violations, `Foil S103-A1a`) + exact `Z^+/Z^-` Schatten-Holder repair, the twisted flat-`6*beta` `delta = 2` threshold
   split `(3885/1000, 3886/1000)` vs `3129/1000` (`Foil S103-A1b`), and `Pf(tau) = 1` flat-vacua impossibility.
106. **`su2-cell3-slb-nonlinear-zeromode-coercivity-and-local-domination`**:
   Zero-assert exact rational certificate for `Cell 3` (`SL-B`) verifying the `96`-class `633`-path `81`-shift `k_gamma*w_gamma`
   distribution `{1/4, 3/8, 1}` proving single-coarse-plaquette local domination `s_P <= 8*sum_{p c P} s_p + 32*sum w_gamma*k_gamma*s_p + 16*sum pen_c`
   (including at `M_c = 0` where `pen_c = 0`) and global `(200, 96)` domination (`2.4x` tighter than `480`), maximum single-fine-link
   hit weight `p_max = 27/128 < 1/4` across `378` touched fine links, exact `SU(2)` quaternion commutator plaquette law
   `s_p = 2*sin^2(a)*sin^2(b)*|a_hat x b_hat|^2`, `Foil S103-A2a` untwisted quartic toron `dist^2(U, F^+)/S^+(U) > 512` blowup,
   `Foil S103-A2b` unreduced `(-I_2)^{1/2} = i` flat-breaking, and northern-hemisphere geodesic halving resolving `Foil S103-A2a`
   across all `k >= 0` with coherent `pi/2`-rotation overlaps `(1/4, 1/8)` above the universal Rodrigues PSD floor `37/576 > 0`
   and telescopic lower coercivity `> 3/4` on the quartic commutator cone.
107. **`su2-cell2-cell3-br-handover-perturbation-and-vmf-bessel-contraction`**:
   Zero-assert rational and integer-interval certificate for `Cell 2 + Cell 3` (`BR` + `SL-A`) verifying exact bulk `2*|B_1| - |B_2| == 0`
   and non-winding local-polymer cancellation in two-box Renyi-2 `alpha_{L_0}[rho_k]` on `B_1 = (L_0, (2*L_0)^3), B_2 = (2*L_0)^4`
   (volume-independent winding shift `<= 3*eps_wind` vs unsubtracted `512*eps_rem` `Foil S103-A3a` at `L_0 = 2`), explicit `L_0 = 2`
   handover winding budgets `eps_wind < 173/30000` (`beta_b = 0.50 -> 0.05849`), `< 1271/300000` (`beta_b = 0.50 -> 0.0539`), and
   `< 1/1250` (`beta_b = 0.653 -> 0.05849`), twisted handover tolerance into `0.01981`, and exact `S^3` heat-bath vMF uniform
   Poincare constant `1/3` (attained at `t = 0`) paired with high-concentration Bessel variance decay `E[V_i^2] = u_1(t)/t < 1/t`
   and `Var(V_0) < 1/(3*t)` across `t in {1, 4, 10, 40}`.
108. **`su2-cell3-slb-symbolic-quartic-cancellation-and-all-k-transverse-capacity`**:
   Zero-assert pure-stdlib rational and algebraic `Q(sqrt(2))` certificate for `Cell 3` (`SL-B`) verifying exact
   `12,288`-entry (`1,024` fine links `x 12` `(mu, m)` pairs) global cross-gradient orthogonality on `4^4 -> 2^4` (telescoping
   `1,872` single-cell nonzero entries to `0`), exact symbolic `H[eps]/(eps^7)` Taylor expansion across the `79` distinct
   transverse `81`-shift words per axis proving coarse Wilson `S_W(e^{2*eps*A}) = (120482/625)*eps^4 - (27242852/46875)*eps^6`,
   unsubtracted penalty quartic ratio `(60241/1250)/(120482/625) = 1/4` forcing linear-in-`k` divergence `1 + (kappa/4)*k`
   (`[3, 5, 7, 9, 11, 13]` at `kappa = 8`, `Foil S104-A1a`), and saddle-subtracted `|M_mu^{(81)}| - Re(e^{-2*eps*A_mu}*M_mu^{(81)})`
   vanishing through `O(eps^5)` with exact `eps^6` double-commutator `8555257/125000` (`O(4^{-r})` sum `1/48`); exact Galois
   `Q(sqrt(2)) -> Q` `3D` transverse capacities `(3840/1517, 3840/701, 1024/83, 768/23)` on `M_1 = 4` and
   `(132213760/118783817, 3110912/764089, 46792704/3400091, 1671168/29365)` on `M_2 = 8` (`d_avg <= 1` drop `Foil S104-A1b` vs
   `d_avg >= 2` growth) with analytic Jordan-sine all-`k` lower bounds `> 2` (`L_0 = 2`) and `> 19/10` (`L_0 = 4`); and
   quasilocal Yukawa Brillouin analyticity `K_1(p) = K_f(p)/(1 + K_f(p)/kappa)` (`1 + K_f/kappa >= 1` vs uninverted Coulomb
   pole `Foil S104-A1c`).
109. **`su2-cell3-sla-stokes-schur-and-all-volume-uv-fluctuation-gap`**:
   Zero-assert exact rational and fraction-free Bareiss inertia certificate for `Cell 3` (`SL-A`) proving the exact `Z^4`
   linearized Stokes operator decomposition `C_1^{(81)} = C_1^{(straight)} + S_{swept}*d_1` across all `4` axes (`C_1^{(81)}*d_{0,pinned} = 0`),
   exact Schur row/column `L^1` norms `max_c ||S_{c,.}||_1 = 3` and `max_p ||S_{.,p}||_1 = 7/24` giving `||S_{swept}||_{op}^2 <= 7/8 < 1`,
   exact straight-averaging co-isometry `C_1^{(straight)}*(C_1^{(straight)})^* = 2*I_4`, Young dominance at `theta = 14/15`
   (`H_{UV}(8) >= (1/2)*d_1^* d_1 + (8/15)*(C_1^{(straight)})^* C_1^{(straight)}`), and the analytic `3`-subspace Brillouin proof
   that every `q in [-pi, pi]^4` on every periodic `4D` torus `Lambda_0 = 2*Lambda_1` (both even and odd coarse sides `L_mu >= 1`,
   plus `Z^4`) satisfies `lambda_{min}(H_{UV}(8)|_{(im d_{0,pinned})^perp}) >= 1/79 > 1/255 > 0` (Brascamp-Lieb small-field
   variance `<= 255/beta`), paired with exact `64 x 64` rational Bloch eigenvalues `(2, 2, 4, 6, 8)` (nullities `(4, 3, 9, 21, 45)`)
   at the `5` symmetry points `q in {0, pi}^4` vs unconditioned `kappa = 0` zero-mode failure (`nullity = 4` at `q = 0`, `Foil S104-A2a`).
110. **`su2-cell2-cell3-br-danskin-lipschitz-escalation-and-spatial-gronwall`**:
   Zero-assert pure-rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) verifying the all-`k` volume-independent
   Danskin single-link Lipschitz envelope bound `|S_k^*(V_c, V_{!=c}) - S_k^*(V_c', V_{!=c})| <= kappa*|V_c - V_c'| <= 2*kappa = 16`,
   fine-pushforward partition escalation `alpha_{L_0}[rho_k] == alpha_{2^k*L_0}(beta_0)` raising the `L_0 = 2` critical threshold
   `0.05849 -> 0.06344 -> 0.06392` (`261/80 = 3.2625x` winding budget expansion at `beta_b = 0.653`) without invoking coarse `1`-slice
   reflection positivity (which fails on `Z/8Z -> Z/4Z` at `m^2 = 2, kappa = 8` via next-nearest-neighbor positive action coupling
   `K_1(t = 2) = +2/15 > 0`, `Foil S104-A3a`), pure-rational Weyl eigenvalue monotonicity spatial-slice Gronwall trace sandwiches
   on non-commuting `4 x 4` PSD transfer matrices across `L_0 in {2, 3, 4}` (`> 34.3x` spatial-slice remainder budget gain at
   `beta_b = 0.40`), and the strictly positive-definite temporal off-diagonal violation `T_{tm} = [[1, 1/4], [1/4, 1/8]]`
   (`det = 1/16 > 0`, `e^{alpha_2(T_{tm})} - 1 = 32/5297 > 0`, `Foil S104-A3b`) establishing the combined multiplicative-spatial
   plus additive-temporal `BR` handover bound.
111. **`su2-cell3-slb-coupled-shift-348-backward-cone-and-running-regulator`**:
   Zero-assert pure-stdlib rational certificate for `Cell 3` (`SL-B`) proving exact `Z^4` cohomological intertwining
   `d_{Lambda_1} * C_1^{(81)} == Q^{(81)} * d_{Lambda_0}` across all `6` coordinate planes where `Q^{(81)}_{P, p} = sum_y w(y)*1_{p c P+y} > 0`
   has uniform row sum `4`, column sum `1/4` across all `96` `(plane, mod-2)` classes, zero-boundary backward-cone `[a, b] -> [2*a - 1, 2*b + 1]`
   support (uniform overlap multiplicity `<= 216 < 486`), `||Q^{(81)}||_{2->2} <= 1`, and Riesz-Thorin `||(Q^{(81)})^*||_{4->4} <= 1/2`;
   exact `SU(2)(Q)` unitary-variance decomposition `sum_gamma w_gamma*(1/2)*|V_c - W_c^{(gamma)}|^2 == (1 - |M_c^{(81)}|) + pen_c(U, V)`
   (including degenerate `M_c = 0`) yielding coupled-shift global domination `S^{tau'}(V) <= (174/5)*S^tau(U) + (144/5)*sum_c pen_c(U, V)`
   (`(34.8, 28.8)` at `theta = 1/6`, `5.747x` tighter than `(200, 96)` and `13.793x` tighter than `480`); and localized running-regulator
   stability `(1 - c)*S_k^*(U) + kappa*sum pen >= (1 - c)*S_{k+1}^*(V)` for all `kappa > 0` vs bare-Wilson large-field regulator blowup
   `4*kappa^2/(kappa + 16)^2 > 1` for `kappa > 16` (`36/25 > 1` at `kappa = 24`, `Foil S105-A1a`).
112. **`su2-cell3-sla-prime-combes-thomas-selfdual-f3-and-transient-4k`**:
   Zero-assert pure-stdlib rational and Bareiss inertia certificate for `Cell 3` (`SL-A'`) certifying the `q`-independent `15 x 15`
   internal `4`-cube pinned Dirichlet Laplacian floor `D_0(q)^* D_0(q) >= L_{cube} >= (3/14)*I_{15}` (`16*D_0^* D_0 >= (24/7)*I_{15} > (1/79)*I_{15}`)
   so the gauge-completed `64 x 64` degree-`<= 5` trigonometric polynomial operator `H_tilde_{UV}(8)(q) = H_{UV}(8)(q) + 16*D_0(q)*D_0(q)^*`
   satisfies `H_tilde_{UV}(8)(q) >= (1/79)*I_{64}` across all of `C^{64}` (`>= (3/1264)*I_{64}` across all RG steps `k >= 0`) with zero
   projector singularity anywhere in `C^4`, exact rational `64 x 64` Schur complements `K_1^*(q)` at all `4` nonzero `4D` Brillouin corners
   (`(4/3), (16/17, 8/9), (32/49, 16/25), (64/129)`), and explicit rational Combes-Thomas complex-strip width `a_*^{(1)} = 3072/1026991547 > 0`
   (`Re H_tilde_{UV}(8)(q) >= (1/158)*I_{64}`); the self-dual `'t Hooft` `su(2)` instanton curvature zero-current foil (`*F = F`, `J_nu(0) = 0`
   while `O_6(F) = -72 != 0` at `(1, 2, 3)`, `Foil S105-A2a`) resolved by `2:1` dimension-`6` `16*(1/64) = 1/4` step contraction (geometric sum `4/3`);
   and exact rational `81`-shift multi-step corner convergence `(4/3, 32/23, 512/365, 8192/5829 -> 45/32)` with step contraction `< 1/4` proving
   `O(4^{-k})` summability of `1`-loop transients `sum |d_k| < inf` (vs bare-Wilson reset `O(N)` linear drift `Foil S105-A2b`).
113. **`su2-cell2-cell3-br-spectral-floor-polyakov-nogo-and-kp-wrapping`**:
   Zero-assert pure-stdlib rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) proving the universal polynomial inequality
   `2*(1 + 3*u^2) - (1 + 3*u) = 6*(u - 1/4)^2 + 5/8 >= 5/8 > 0` implying `(1 + 3*e^{-m_{el}*L_0})^2 / (1 + 3*e^{-2*m_{el}*L_0}) <= e^{alpha_{L_0}}`
   across every non-negative transfer spectrum in `[0, 1]` and certifying `3`-fold electric-flux gap floors `m_{el}*L_0 > 46108/10000` (`0.05849`)
   and `> 45190/10000` (`0.06392`); the equatorial flat-connection conjugacy zero `U_{eq}^j == Gamma_1(U_{eq})` (`W_1 = i`, `Foil S105-A3a`)
   forcing `f(U_{eq}) = 0` for every center-odd gauge-invariant trial observable `f` (exposing the `E[P(0)^2] >= 1/4` hypothesis required by
   Polyakov trial-state bounds, contrasted with unmodified `Q_8` flat `E[P(0)^2] = 5/11 > 1/4` and exact `(9/2)*|Lambda|*ln(beta)` cancellation
   between `3*|Lambda| - 3` co-forest peeling and `3*|Lambda| + 1` spanning-tree ball bounds); variance-free secant `beta`-continuation expanding
   the `beta = 0.653` collar `13/4 = 3.25x` via `0.06392` alongside Landau-Kolmogorov square-root continuation; and Kotecky-Preiss coarse wrapping
   cancellation `alpha_{L_0}[rho_k] <= 128*a*L_0^4*e^{-m_{KP}*L_0} < 0.06392` (`L_0 = 2, a = 1/10, m_{KP}*L_0 >= 81/10`).
114. **`su2-cell3-slb-quantitative-cone-coercivity-freegroup-split-and-so3-cutlocus`**:
   Zero-assert pure-stdlib symbolic free-group and rational certificate for `Cell 3` (`SL-B`) proving exact free-group van Kampen
   factorization of `W_c^{(gamma)}(U_{split}(V)) * V_c^{-1}` across all `4 * 633 = 2,532` directed `81`-shift paths into `0 <= m_gamma <= 3`
   conjugated coarse plaquettes (`456` identity, `1,044` single-plaquette, `816` two-plaquette, `216` three-plaquette) with exact
   fine-action identity `S_G^sigma(U_{split}(V)) == 4 * S_G^sigma(V)` and uniform plane penalty load `3/4` across all `6` coordinate
   planes (`S_1^{*,G,sigma}(V) <= (4 + (3/4)*kappa)*S_G^sigma(V) = 10*S_G^sigma(V)` at `kappa = 8`, valid for all compact Lie groups `G`
   without `pi_1(G) = 0`); certifying the non-simply-connected `SO(3)` Klein-`4` flat-bundle (`w_2 != 0`, `S^{SO(3)}(V^{(0)}) = 0`)
   cut-locus geodesic-halving blowup where all `2^4 = 16` link-wise square-root choices `R_mu^2 = V_mu^{(0)}` force `s_p^{SO(3)} = 1 > 0`
   (`Foil S106-A1a`), repaired by `k`-fold Cech odd-link pullback `(U_{split})^k(V^{(0)})` (`S_k^{*,SO(3)}(V^{(0)}) == 0`) and locally
   constant `Ad(h_{XX'})`-covariant cellwise dyadic `1/4` penalty contraction; and proving exact parallel-line intertwining
   `Q^{(81)} * d_0 == d_1 * q^{(81)}` (`row = 2, col = 1/8` across all `64` `(axis, mod-2)` link classes, `||q^*||_{2->2} <= 1/2`),
   single-cone backward geometric telescoping `(2, 32/3)` (`c_0^{cone}(8) = 1/864` global overlap-`216` floor), and `81`-shift path-length
   moments `(E[L], E[L^2]) = (6, 40)`.
115. **`su2-cell3-sla-prime-offcorner-32thirds-threshold-selfdual-norm-and-twoloop-beta`**:
   Zero-assert pure-stdlib rational certificate for `Cell 3` (`SL-A'`) proving the exact `1D` Bloch polynomial identity
   `(4*kappa + (16 - 3*kappa)*s)^2 - 4*kappa^2*(4 - 3*s) == s*[4*kappa*(32 - 3*kappa) + (16 - 3*kappa)^2*s]` across `s = sin^2(q_0/2) in (0, 1]`
   and lowering the sharp critical bare-Wilson fine-curvature non-expansiveness threshold from the corner value `16` to `kappa_{crit} = 32/3`:
   at `kappa = 16` (corner ratio `1`), finite-torus mode `q_0 = 2*pi/3` (`s = 3/4` on `6 x 2^3 -> 3 x 1^3`) amplifies fine Wilson energy
   to `28/25 > 1` (`s = 2/3` peak `9/8 > 1`), and at `kappa = 12 < 16`, `q_0 = pi/3` (`s = 1/4`) amplifies to `1872/1849 > 1` (`Foil S106-A2a`),
   whereas canonical `kappa = 8 < 32/3` satisfies `1 - ratio = s*(4 + s)/(4 - s)^2 > 0` and strict `4D` Brillouin corner contractions
   `(4/9, 16/289, 8/81, 32/2401, 16/625, 64/16641) < 1`; repairing the `J_k = 0` self-dual polymer blind spot (`Foil SLA-SD-F3`, `I_3(F) = 24 != 0`)
   via two-channel `(|J_k|^2, |phi_k|^3)` Riesz-Thorin `4^{2-p} = (1, 1/4, 1/16)` and `2^4` cell `16*(1/64) = 1/4` cubic curvature contraction;
   certifying the volume- and `k`-uniform curved-background UV Hessian Schur stability radius `rho_* = 1/1051648` (`Lipschitz <= 1248`,
   `H_tilde_{UV,k}(U) >= (3/2528)*I`); and bracketing the exact `1`-loop asymptotic-freedom RG step shift
   `delta_inf = -(11/(3*pi^2))*ln(2) in (-25751181/10^8, -25751180/10^8)`.
116. **`su2-cell2-cell3-br-psd-trace-cancellation-zero-float-06544-and-ihara-pole`**:
   Zero-assert pure-stdlib zero-float rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) proving the arbitrary-dimension
   reflection-positive Rayleigh-Ritz PSD bound `lambda_0 >= <1|T|1> = a => Tr(T^4) >= a^4 => e^{alpha_2(T)} <= (1 + J)^2` without the
   false operator ordering `T >= <1|T|1>*|1><1|` (refuted on `T = [[1, 1/2], [1/2, 1/3]] > 0` where `det(T - E_{11}) = -1/4 < 0`,
   `Foil S106-A3a`), while contrasting rank-`1` excited-block `4*beta_1` cancellation `e^{alpha_2} <= (1 + J)^2/(1 + J^2)` against the
   exact `3 x 3` rank-`2` counterexample `T_3 = diag(1, 1/2, 1/2)` (`e^{alpha_2(T_3)} = 2 > 9/5 = (1 + J)^2/(1 + J^2)`); delivering the
   standalone zero-float, zero-`Decimal` repository certificate of the `L = 2` (`2 x 4^3` vs `4^4`) `192`-plaquette, `2,560`-six-cycle
   (`11` verified edge-stabilizer orbits, exact independence histogram `80..22572`), `64`-mode Hashimoto-Ihara pair-walk bound with
   optimized Hermite parameters `(t, l) = (8/5, 47/100)`, tightening `beta = 0.653` to `alpha_2 < 0.05584` and extending the standalone
   arbitrary-rank certified all-sector `0++` mass-gap baseline strictly upward to `beta <= 327/500 = 0.6540` (`alpha_2 < 0.05849`) and
   `beta <= 6561/10000 = 0.6561` (`alpha_2 < 0.06392`); and bracketing the exact Hashimoto-Ihara zero-momentum pole `5*r(beta_*) = 1`
   inside `beta_* in (758/1000, 759/1000) < 77/100` (`Foil S106-A3b`; note `J` denotes the squared ratio `J^{sq} = Tr(T^2)/a^2 - 1 = (J^{norm})^2`, disambiguated in Claim 128).
117. **`su2-cell3-slb-localized-hole-filling-twist-untwisting-and-sharp-monopole-kkt`**:
   Zero-assert pure-stdlib zero-float rational certificate for `Cell 3` (`SL-B` & `(LR)`) computing exact `F_2` coboundary ranks
   `(rank d_0, rank d_1, rank d_2) = (15, 17, 7)` on the contractible coarse `4`-cube `[0, 1]^4` (`16` vertices, `32` edges, `24` faces,
   `8` `3`-cubes) to prove `H^2([0, 1]^4; Z_2) = 0` (`dim Z^2 = dim B^2 = 17`) and local `1`-cochain untwisting `tau|_X = d eta_X`
   mapping `'t Hooft`-twisted flat `V^{flat,-} = (i, j)` from untwisted face holonomy `-I_2` (`Foil S107-A1a` / `Twist-Coons-Stokes`) to
   `+I_2` with `S^+ == S^- == 0`; certifying the rational `SO(3)` `w_2(dC^3) = 1` `3`-cube monopole witness (`S_{SO(3)} = 4451584/1171875`)
   and proving the sharp `6`-angle KKT monopole action floor `S_* = (23 - 5*sqrt(5))/6 in (1969943/10^6, 1969944/10^6)` (`> 277/125 = 2.216x`
   sharper than Jordan's `8/9`, while refuting naive Jensen convexity `S = 2` on `[0, pi/2]^6` via `(23 - 12)^2 = 121 < 125`, `Foil S107-A1b`);
   and contrasting the nonlocal global-`SL-B` functional `S_tilde = S + (1/2)*S^2/(S + |Lambda|)` (`3/8` local first-variation shift as
   `|Lambda| -> inf`, `Foil S107-A1c`) against step-`1` cell-disjoint `15`-tree Caccioppoli Hole-Filling contraction
   `theta_1(8) = 3002/3003 < 1` inside a buffered small-field collar domain (see Claim 127 for the `48`-cell connector support and `28` strictly cell-internal zero modes outside buffered collars).
118. **`su2-cell3-sla-prime-wb4-3op-dim6-regulator-c020-and-holonomy-wrapping`**:
   Zero-assert pure-stdlib zero-float rational certificate for `Cell 3` (`SL-A'`) proving in exact symbolic polynomial arithmetic over
   `[-1, 1]^3` on compactly supported non-Abelian `su(2)` fields the Bianchi-Weitzenbock identity
   `int sum ||D_lambda F_{mu,nu}||^2 == 2*int sum ||D^mu F_{mu,nu}||^2 - 2*int sum <F_{mu,nu}, [F_{nu,rho}, F_{rho,mu}]>`
   (`3042873801785344/11509459436475`), establishing the complete `3`-operator `W(B_4)` dimension-`6` basis
   `(O_{EOM}, O_{cubic}, O_{hyp})` with `3 x 3` witness matrix `[[4, 0, 4], [0, 24, 0], [0, 0, 8]]` (`det = 768 != 0`, repairing the
   `J_nu == 0` and `tr F^3 == 0` Abelian harmonic quadrupole blind spot `O_{6,hyp} = 8 != 0`, `Foil S107-A2a` / `SLA-WB4-Hyp-Dim6`) and
   exact `16*(1/4)^3 = 1/4` step contraction; constructing the exact `24 x 24` rational `1`-step conditional covariance `P_X` of internal
   `[0, 1]^4` fine plaquettes on `4^4 -> 2^4` at `kappa = 8` (`rank = 17`, `Tr(P_X) = 254863559/21491400`) and bracketing both the
   single-step `(1/4)*det(I - c*P_X)^{-3/2} < 1` threshold `c_{crit}^{(4)} in (3/40, 2/25)` (`Foil S107-A2b`: `c = 1/10` fails `1`-step
   contraction) and the `3`-step `2^{-6}*det(I - c*P_X)^{-3/2} < 1` threshold `c_{crit}^{(64)} in (1/5, 11/50)`; and certifying non-flat
   Combes-Thomas strip persistence `a_*^{curved} = 2784/1026991547 > 0` across `|U_e - I| <= 1/1051648` alongside exact rational
   flat-holonomy `49 x 49` `1`-loop determinant wrapping `det H_{49}(0,0,0,pi)/det H_{49}(0,0,0,0) = 1281979248046875/2^{50} > 1` at
   `S^+ = S_1^{*,+} = 0` (`Foil S107-A2c`), necessitating the `O(1)` local `1`-loop exponent `E_k^sigma(V)` (internal-`24` `P_X` model; upgraded to full-`96`-plaquette `P_{96}` with `Tr(P_{96}) = 4*Tr(P_X)` in Claim 127).
119. **`su2-cell2-cell3-br-shifted-bessel-collar-landau-kolmogorov-and-6cubed-foil`**:
   Zero-assert pure-stdlib zero-float rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) applying the zero-Haar-mean shifted
   `6`-staple `S^3` Bessel + Tomboulis reflection-positive continuation collar (`slope < 439` vs `> 1536`, `> 7/2 = 3.50x` sharper and
   `> 113/10 = 11.30x` wider under `261/80` escalation) to both `beta = 653/1000` and the new zero-float anchor `beta = 327/500 = 0.6540`
   (continuously extending `< 0.05849` to `16350011/25000000`); certifying bipartite temporal sign-flip evenness `Z_L(-beta) == Z_L(beta)`
   and the Landau-Kolmogorov vs shifted-Bessel crossover threshold `alpha_{cross} = S_{sh}^2/(4*M) < 17/100` (`Foil S107-A3a`); and
   proving the general-`L` arbitrary-rank Rayleigh-Ritz PSD bound `e^{alpha_L(T)} <= (1 + J^{L/2})^2` together with a standalone zero-float
   `6^3` (`L = 3`, `3 x 6^3` vs `6^4`) `648`-plaquette (`100%` `4`-cycles, `6 x 108` edge-disjoint coloring), `4,860`-six-cycle (`45`
   pinned in `6` edge-stabilizer orbits `[16, 8, 8, 4, 8, 1]`), integer-Bloch `[-6..6]` certificate (`alpha_3(3/5) < 0.0042`,
   `alpha_3(161/250 = 0.644) < 0.06252`) contrasted against extensive spatial-volume `2`-copy Hilbert-Schmidt blowup at `beta = 653/1000`
   (`alpha_3^{HS}(0.653) > 11/100 > 0.06252`, `Foil S107-A3b`).
120. **`su2-cell3-slb-true-group-saddle-allk-ct-strip-and-monopole-worldline`**:
   Zero-assert pure-stdlib zero-float rational and cyclotomic certificate for `Cell 3` (`SL-B` & all-`k` `(LR)_k`) proving in exact
   algebraic arithmetic (`Z[zeta_6]` and `Q(sqrt(3))`) that ambient `U(d_rho)` SVD polar penalties strictly overstate the true Lie-group
   Matrix-vMF saddle `pen_G^{true}(V_c, M_c)` at `M_c = -(1/d_rho)*I` (`sigma_min = 1/d_rho > 0`: `2/3` vs `1/2` on `SU(3)`, and `14/49`
   vs `9/49` on centerless `G_2` via `Tr_7(W) + 2 = (1 + c_1 + c_2)^2 + (s_1 - s_2)^2 >= 0`, `RT-677` / `Foil PASS40-SVD-vs-TrueGroupSaddle`),
   while establishing the inhomogeneous SVD-free tree-holonomy competitor inequality
   `||H_c - V_c||_F^2 <= 4*d_rho*pen_G^{true}(V_c, M_c) + 4*||M_c - H_c||_F^2` across all `G subset U(d_rho)` (`8 <= 50/3` at the `SU(3)`
   involution cusp; `16 <= 228/7` at the `G_2` involution cusp); proving via dyadic coarse-Bloch phase attenuation
   `sum_{j=0}^{k-1} 2^{-(k-1-j)} = 2 - 2^{1-k} < 2` (`||d_P H|| <= 12999893/6144`) and all-`k` curved-collar UV gap `3/1264` a
   `k`-uniform coarse-unit Combes-Thomas analyticity strip width `a_*^{(all-k)} = 288/1026991547 > 0` for multi-step `(LR)_k`; and
   certifying in `Z[zeta_{18}]/(z^6 - z^3 + 1)` the symmetric `PSU(3)` `3`-cube monopole witness `h = diag(z, z, z - z^4)`
   (`det h = 1`, `|Tr_3(h)|^2 = 7`, `s_8(h) = 1/4`, `6`-face action `3/2 > (23 - 5*sqrt(5))/8`, `(d tau)(C^3) = omega*I_3 != I_3`)
   together with discrete Bianchi coboundary slice conservation on `2^k x 2^k x 2^k` subdivisions forcing `>= 2^k` fine monopole
   `3`-cubes per coarse dual worldline edge (`Theta(2^k)` vs `(U_{split})^k` `(3*4^k - 2) = [10, 46, 190, 766]` blowup, `RT-667`).
121. **`su2-cell3-sla-prime-discrete-quadrupole-allg-regulator-and-lf-gluing`**:
   Zero-assert pure-stdlib zero-float rational certificate for `Cell 3` (`SL-A'` `(LF)`) verifying on `[-2, 2]^4 subset Z^4` that the
   discrete lattice connection `A_0(x) = x_1^2 - x_2^2` (`A_{1,2,3} = 0`) satisfies exact discrete lattice divergence `(d_0^* F_0)(x) == 0`
   at all `2,500` site-direction pairs while `sum_{lambda, mu < nu} (partial_lambda^- F_{mu,nu}(0))^2 = 8 > 0` (`RT-668`, sending the
   `2`-channel quadratic-vs-cubic ratio `>= O(|eps|^{-1}) -> inf` as `eps -> 0`), repaired by `1/4` dyadic contraction of the `3`-channel
   local Sobolev-cubic norm `||J_k||_2^2 + ||nabla_k^- F_k||_2^2 + ||F_k||_3^3`; proving over `Q` on the exact `24 x 24` rank-`17`
   conditional covariance `P_X` (`Tr = 254863559/21491400`) that unscaled `c = 3/20` passes `3`-step `4096*det(I_{24} - c*P_X)^{dim G} > 1`
   on `SU(2)` (`dim = 3`) but fails across `SU(3)` (`dim = 8`), `G_2` (`14`), `F_4` (`52`), `E_6` (`78`), `E_7` (`133`), and `E_8` (`248`)
   (`RT-680`), and certifying over `Q` across all `15` simple Lie dimensions `3..248` up to `E_8` both `1`-step group-scaled
   `c_{safe}(G) = 1/(10*dim G)` (`4*det(I_{24} - c_{safe}*P_X)^{dim G} > 1`, single-step factor `< 1/2`) and `m = 4`-step blocking
   (`P_X/256` at fixed `c = 3/20`, `65536*det^{dim G} > 1`); and establishing hybrid small/large-field `(LF)` cellwise action retention
   `(1 - c_{safe}(G))*theta_1(8) >= 43529/45045 > 96/100` while preserving the flat-holonomy `1`-loop exponent `E_k^sigma(V)` (internal-`24` `P_X` calibration; upgraded to full-`96`-plaquette `c_{safe,96}(G) = 1/(40*dim G)` and `m = 6` blocking across all `15` simple Lie dimensions in Claim 127).
122. **`su2-cell2-cell3-br-dressed-rayleigh-slab-n2-and-zero-float-0800016`**:
   Zero-assert pure-stdlib zero-float rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) proving ground-shift stripping
   `J_0(K) = (B - (a_0 - 1)^2)/a_0^2 <= B` and the `1`-step dressed trial-vacuum Rayleigh-Ritz bound `a_1(K) = <1|K^3|1>/<1|K^2|1> >= a_0(K)`
   (`e^{alpha_L(K)} <= (1 + J_1(K)^{L/2})^2 <= (1 + J_0(K)^{L/2})^2`), reducing `RT-675`'s tilted rank-`1` wall `K = (203/200)*|v_0><v_0|`
   from `B = J_0 = 1209/40000` (failing `< 0.0584912`) to `J_1(K) == 0` (`alpha_2^{dressed} == 0`); proving exact non-self-adjoint
   `n = 2` block-trace and Schur-resolvent slab contraction `alpha_{L_0} <= ln((1 + q^n)/(1 - q^n))` without reflection positivity vs the
   `n = 1` Hilbert-Schmidt counterexample `T = 1 (+) (1/100)*I_{100}` (`400/101 > 11/9` at `q = 1/10`, `RT-676`) and exact spin-ring
   local-polymer non-cancellation `d_eta alpha_2|_{0} = 72/85 > 0` (`RT-678`); and delivering the standalone zero-float repository
   certificate of the `3D` `(Z/4Z)^3` transfer-kernel `beta_0 = 4/5 = 0.80` bound (`2*512 - 1024 == 0` `3`-cube cancellation, `240`
   wrapping `chi = 0` tori giving `480*u(beta)^8`, Ihara-Bloch counts `[0, 1920, 30720, 762240, 19415040]`, `n = 6, 8` orbit moments,
   `alpha_2(4/5) < 56239/10^6`, `3D` Ihara pole in `(8222/10000, 8223/10000)`), combined with the shifted `6`-staple Bessel + Tomboulis RP
   collar at `beta_0 = 4/5` (`slope < 469` vs `> 1536`, `> 16/5 = 3.20x` sharper) to extend the certified zero-float all-sector mass-gap
   baseline strictly past `0.80` to `beta <= 2000011/2500000 = 0.8000044` (`< 0.05849`) and `beta <= 50001/62500 = 0.800016` (`< 0.06392`; here `J_m` denotes `J_m^{sq} = Tr(K^2)/a_m^2 - 1 = (J_m^{norm})^2`, disambiguated and pushed past the `3D` Ihara `5*u_1 = 1` pole to `0.8418002 / 0.8442006` in Claim 128).
123. **`su2-cell3-slb-allrank-minuscule-monopole-table-and-2step-true-saddle`**:
   Zero-assert pure-stdlib zero-float rational and algebraic (`Q(sqrt(5))`) certificate for `Cell 3` (`SL-B` & multi-step `(LR)_k`)
   verifying the exact `12`-edge `3`-cube coboundary witness `n_sol = [2, -1, 0, 1, 0, 5, 0, 0, 1, 0, 0, 0]` (`B_mat @ n_sol == [1, 1, 1, 1, 1, -5]`,
   column sums `0`), the `Q(sqrt(5))` Golden-Ratio `1 + 5` `K`-monopole infimum `(23 - 5*sqrt(5))/8 in (1477457/10^6, 1477458/10^6) < 3/2` on
   `PSU(3)`, and the non-Abelian Frobenius-Voronoi wall floor `1 - ((N-2)^2 - 1)/(N^2 - 1) = 4/(N+1)` (`N = 2..8`); establishing the complete
   general-rank minuscule-coweight shift table across all non-simply-connected simple quotients (`B_r = SO(2r+1)` `m_min = 2r - 1` strictly below
   `C_r = PSp(r)` `r*(r+1)/2` for `r >= 3`, `5/21 < 2/7` on `SO(7)` vs `PSp(3)`; `D_r` vector shift `2*(r-1)` vs half-spin shift `r*(r-1)/2`
   exhibiting exact triality equality `6 == 6` at `r = 4` and reversal `8 < 10` on `PSO(10)` for `r >= 5`, resolving `RT-684` /
   `Foil PASS42-Br-Dr-Minuscule-Crossover`; plus `E_6^{ad}` `8/39` and `E_7^{ad}` `27/133`); and proving `2`-step `U(d_rho)` SVD polar
   overcounts at `kappa = 8` (`12` on `SU(3)`, `360/49` on `G_2`, `RT-685`) alongside `2`-step SVD-free true-group-saddle telescoping coercivity
   `||H_{0->2} - V_2||_F^2 <= 8*d_rho*pen_G^{true}(V_2, M_1) + 8*||M_1 - H_1||_F^2 + 2*||H_{0->2} - H_1||_F^2` (`8 <= 100/3`, `16 <= 456/7`).
124. **`su2-cell3-sla-prime-sobolev-kappacrit8-and-multistep-ek-recursion`**:
   Zero-assert pure-stdlib zero-float rational certificate for `Cell 3` (`SL-A'` `(LF)`) verifying on the `81`-site `{-1, 0, 1}^4` stencil both
   exact `J_0 == 0` with `||D_0^- F_0||_2^2 = 648` and curved UV gap `1/79 - 1248*(1/197184) = 1/158`, together with exact `81`-shift
   fine-parity path weights `{-1: 1/2, 0: 1, 1: 1/2}` and the `2 x 2` fine-parity Bloch closed form
   `R_{DF}(kappa, s) = 2*kappa^2*(2 - s)/(4*kappa + (16 - 3*kappa)*s)^2` satisfying the exact algebraic identity
   `(1/4)*(4*kappa + (16 - 3*kappa)*s)^2 - 2*kappa^2*(2 - s) == s*(4*kappa*(8 - kappa) + (1/4)*(16 - 3*kappa)^2*s)`, proving `1/4`-contraction
   of covariant Sobolev gradient `||D_k^- F_k||_2^2` fails for every `kappa in (8, 32/3]` (`286688/1142761 > 1/4` at `kappa = 17/2, s = 1/16`;
   `162/625 > 1/4` at `kappa = 9, s = 1`; `8/25 > 1/4` at `kappa = 32/3, s = 1`, `RT-685` / `Foil PASS43-Sobolev-KappaCrit8`) and holds across
   `s in [0, 1]` iff `kappa <= 8 = kappa_{crit}^{(DF)}` (`1/4 - R_{DF}(8, s) = s^2/(4*(4 - s)^2) > 0`); and certifying across all `15` simple Lie
   dimensions `3..248` at `kappa = 8, c_{safe}(G) = 1/(10*dim G)` both a `k`-uniform `O(1)` fixed-point ceiling for retained `E_k^G(V)`
   (`lambda_1(G)^2 < 1/4 => lambda_1(G) < 1/2`) and explicit rational `(LF)` Kotecky-Preiss thresholds achieving `eps_{KP} <= 10^{-5}`
   (`32*2^4*10^{-5} = 16/3125`; internal-`24` `P_X` `E_k^G` calibration, upgraded to full-`96`-plaquette `c_{safe,96}(G) = 1/(40*dim G)` with `lambda_1^{(96)}(G)^2 < 125/598 < 1/4` across all `15` simple Lie dimensions in Claim 130).
125. **`su2-cell2-cell3-br-twist-conflation-vmf-groundshift-and-zero-float-08020`**:
   Zero-assert pure-stdlib zero-float rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) verifying exact `F_2`-rank `45` of
   `partial_2 : F_2^{96} -> F_2^{64}` on `T^4 = (Z/2Z)^4` with `<= 2`-step orthogonal time-axis RP reduction across all `63` non-trivial twist
   classes (`1/9 <= R_{b_*}(e) <= sqrt(2) - 1`) and `Foil Twist0824-NeutralGap-Conflation` (`RT-683`: on gapless RP
   `T = diag(1, 1)_+ (+) (1/2)_-` with `m = 0`, `D_6^{twist} = 1/129 < 0.01981` while `e^{alpha_3(T)} = 289/129 > 2`); proving exact `12`-neighbor
   `1`-edge spatial plaquette incidence `[1]*12` on `(Z/4Z)^3`, yielding the `4`-link Matrix-vMF conditional plaquette expectation lower bound
   `m_{3D} > 1352/10000` and Peter-Weyl spin-network ground-shift lower bound `a_0(K) >= 1 + 768*u_1^4*m_{3D}^2 > 10203/10000`; and combining
   exhaustive `16,336`-multiset `(Z/4Z)^2` cut-ratio domination for `n = 10` with `10^6`-precision `n = 6, 8` orbit evaluation and interval-covered
   `J_0` ground-shift stripping across `[4/5, 801/1000]`, `[801/1000, 401/500]`, and `[401/500, 502/625]` to push the unconditional zero-float
   bare-Wilson all-sector mass-gap baseline from `0.8000` to `beta <= 401/500 = 0.8020` (`alpha_2 < 5813/100000 < 0.05849`, extended via shifted
   Bessel collar `< 470` to `beta <= 10025009/12500000 = 0.80200072`) and `beta <= 502/625 = 0.8032` (`alpha_2 < 6377/100000 < 0.06392`, extended
   via shifted Bessel collar `< 470` to `beta <= 8032003/10000000 = 0.8032003`).
126. **`su2-cell3-slb-action24-core-cusp-1loop-zeromodes-and-g2-geodesic-saddle`**:
   Zero-assert pure-stdlib zero-float rational and algebraic (`H(Q)`, `H(Q[eps]/(eps^2))`, `Q(sqrt(3))`) certificate for `Cell 3`
   (`SL-B` & buffered `(LR)_k`) verifying on `4^4 -> 2^4` and `8^4 -> 4^4` over `H(Q)` (for both center-valued `u_mu = 1` and
   non-commuting Pythagorean `u_mu in SU(2)(Q)`) that the antipodal star core `Q` (`U(0, e_mu) = u_mu`, `U(-e_mu, e_mu) = -u_mu^dag`)
   has `S(Q_f) = S(Q_c) = 24`, `M_c(Q_f) = (1/8)*Q_c` on all `8` core links, `M_c(Q_f) = 1` outside, and `pen(Q_c, M(Q_f)) == 0`
   across all depths `k` (refuting naive per-scale `e^{-c*beta}` `(LF)` while saturating the running-weight Peierls telescoping bound
   `beta_0*S(U_0) + kappa*sum beta_j*pen_j >= c_0*[beta_k*S(U_k) + sum (beta_{j-1} - beta_j)*S(U_j)]` with equality at `c_0 = 1` along the fixed replica chain `(Q_0, ..., Q_k)`, while unconstrained fine minimization satisfies `1/864 <= c_0(8) <= 95/96 < 1` in Claim 129);
   deriving via exact dual-number differentiation over `H(Q[eps]/(eps^2))` the closed-form `8 x 8` core tangent Jacobian
   `J_{core} = (15/16)*1_8*1_8^T + (3/4)*I_8 - (1/4)*(sigma_x x I_4)` (`Tr = 27/2`) with exact spectrum `{8^1, 1^4, (1/2)^3}`;
   resolving `RT-691` (`Foil PASS44-Newton-AntipodalOpenConeTrap`) on `G_2 subset SO(7)` by proving the continuous maximal-torus
   reciprocal-triangle global saddle `15081032/75746475` strictly exceeds all `7` Fano involution saddles `278/1435`; and certifying
   exact cut-locus `1`-loop zero-mode counts (`2` on `SO(3)` `RP^2` at `M_c = -(1/3)*I_3`, `H_{vMF} = diag(2/9, 0, 0)`, and `6` on
   `G_2` `S^6 = G_2/SU(3)` at `M_c = -(1/7)*I_7` via the exact rational idempotent `(49*G^{-1}*H)^2 == 49*G^{-1}*H` of trace `8`
   around `W_0 in G_2(Q(sqrt(3)))`, `RT-700`), restricting `1`-loop expansion to the buffered small-field collar `||M_c - W_*||_{op} <= 1/2`.
127. **`su2-cell3-sla-prime-48cell-28zeromodes-full96-regulator-all15g-and-qi-4d-hodge`**:
   Zero-assert pure-stdlib zero-float rational and `Q(i)` certificate for `Cell 3` (`SL-A'` `(LF)`) auditing and upgrading Claims
   `117, 118, 121` (`RT-693..702`): proving `(C_1(U)_{0,mu})_{mu=0}^3` touches `48` coarse cells in `{-1, 0, 1}^4` while strictly
   cell-internal `49 x 49` stiffness `H_{int,24} + 8*C_0^T*C_0` has exact rank `21` and `28` zero modes (enforcing buffered small-field
   hole domains); proving across the `5` `S_4` Bloch orbits `[1, 4, 6, 4, 1]` on `4^4 -> 2^4` that full-`96`-plaquette conditional
   covariance `P_{96}` satisfies `Tr(P_{96}) == 4*Tr(P_X) = 254863559/5372850 < 48`, shifting exact `49 x 49` integer-cleared Bareiss
   `SU(2)` thresholds to `1`-step `(19/1000, 1/50)` and `3`-step `(11/200, 29/500)` (`> 121,481x` blow-up at `c = 1/5`); proving by
   exact AM-GM that internal-`24` `c_{safe}(G) = 1/(10*dim G)` fails `4*det(I_{96} - c*P_{96})^{dim G} > 1` (`< 35/1000`) across all
   `15/15` simple Lie dimensions `3..248` (`m = 4` on `E_8` `< 27/100`), and certifying `c_{safe,96}(G) = 1/(40*dim G)` (`> 299/250 > 1`
   both by universal convex-chord bounds and exact `49 x 49` Bareiss determinants, `m = 6` `> 5/2 > 1`) with upgraded `(LF)` retention
   `(1 - 1/120)*(3002/3003) = 178619/180180 > 99/100`; and verifying over `Q(i)` the exact zero-error full-`4D` `64 x 64` discrete
   Hodge-connector factorization (`L_B == R_B` at `e^{i*q_0/4} = (4 + 3*i)/5, q_1 = q_2 = pi, q_3 = 0`) with positive Hermitian
   Sylvester minors certifying `R_{DF}^{4D}(8, q) <= 1/4`.
128. **`su2-cell2-cell3-br-cauchy-poincare-crossing-ihara-08418-08442-and-proportional-casimir`**:
   Zero-assert pure-stdlib zero-float rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) disambiguating and verifying
   `(1 + (J_m^{sq})^{L/2})^2 == (1 + (J_m^{norm})^L)^2` (`J_m^{sq} = Tr(K^2)/a_m^2 - 1 = (J_m^{norm})^2`) on the `43`-orbit
   integer-cleared Gram-positive RP transfer matrix of centerless `O ~= S_4 <= SO(3)` at `beta = 7/10` (`1 + J_1^{sq} < 102966/100000`
   passing `< 0.0584912` alongside Stieltjes Hankel `z_3^2 <= z_2*z_4` vs half-exponent `(1 + J_1^{norm})^2 > 289/225`, `RT-703`),
   together with `O <= SO(3)` `Theta(L^3*d_rho^2*u_rho^{10})` Hankel excess scaling (`4 < ratio < 21/5` on `1/20 -> 1/40`, `E_8`
   `61504/60500 > 1` at `u = 1/110`, `RT-704`), fixed-`L_0` gapped Casimir foil `T_6 = diag(1, 1/4)^{x 216}`
   (`alpha_3(T_6) >= 111504384/16785409 > 6 >> ln 2`, enforcing proportional-aspect `L = kappa_{asp}*L_0`, `RT-692`), and `(Z/4Z)^3`
   `240` `4`-cycles, `1,920` branched `7`-edge `Theta_{1,3,3}` surfaces, and `2,880` figure-`8` subgraphs (`RT-706`); and proving
   arbitrary-rank Cauchy-Poincare subspace centering `e^{alpha_2(K)} <= (1 + ||Q*K*Q||_{HS}^2)^2` (`Q = I - |1><1|`, `a_0 >= 1`,
   separated on `3 x 3` PSD `K_3` with `1/80` vs `13/400`), evaluated via the `218,912`-state `Q_6` Mehler cycle-profile topological
   DAG (`N <= 46`) and `N >= 48` tail to cross the `3D` Ihara `5*u_1(beta) = 1` pole (`(0.8222, 0.8223)`) across `(0, 21/25 = 0.8400]`
   (`sum = 166970797/10^9`, `alpha_2 < 5500/100000 < 0.05849`), `(0, 4209/5000 = 0.8418]` (`sum = 172085347/10^9`,
   `alpha_2 < 5837/100000 < 0.05849`, extended via shifted-Bessel RP collar `< 476` to `beta <= 4209001/5000000 = 0.8418002`), and
   `(0, 4221/5000 = 0.8442]` (`sum = 179769508/10^9`, `alpha_2 < 6362/100000 < 0.06392 < 0.06414`, extended via shifted-Bessel RP
   collar `< 476` to `beta <= 4221003/5000000 = 0.8442006`; `[37/50, b]` glued onto Claim 125's `(0, 401/500]`, upgraded via zero-GKS-II chained Matrix-vMF `a_0(K)` division to `0.8435026` and `0.8455012` in Claim 131).
129. **`su2-cell3-slb-running-c0-below1-center-covariant-81shift-and-core-8inv3-instability`**:
   Zero-assert pure-stdlib zero-float rational and algebraic (`H(Q)`, `Q(i)`) certificate for `Cell 3` (`SL-B`, `(LR)`, and `(UVS)` core
   instability) verifying across all `18` compact simple Lie families that every order-`2` involution `J in G \ {I}` forms a zero-penalty
   `633`-path core `Q_J` with weights `(9/16, 7/16)` (`S_G = 24, 16, 96/7` on `SU(2), SU(3), G_2`), while the `32`-link `Z_2 x (S_2 x S_2)`
   Pythagorean `U(1)_i` relaxation witness `U_{32}` (`d_{lk} = 283985`) proves `S(U_{32}) + 8*pen(Q_{cen}, M(U_{32})) < 47/2 < 24` on
   `4^4 -> 2^4` and `< 95/4 < 24` on `8^4 -> 4^4` (`1/864 <= c_0(8) <= 95/96 < 1` globally, `RT-708`); proving over `H(Q)` across `8`
   non-commuting Pythagorean unit quaternions the exact `633`-path affine star identity `M_{+-mu} = a_{+-mu}/8 - d_mu/32 + (15/128)*D`,
   `1`-step collapse of off-even cores (`k_{odd} = 1..4` non-trivial coarse links `[15, 28, 52, 96]` with `S(V_1) < 1/10 << 24`), and
   universal `24 x 24` core tangent Jacobian trace `81/2` (`8^3 = 512` top product driving `8^{-3} = 1/512` per-scale `L^1` core extinction);
   and certifying `Foil PASS48-StrictLocalMax-ZeroPenaltyTrap` on `SU(3)(Q(i))` (`M_c = ((11 + 192*i)/507)*I_3`, `-H(I_3) = (11/507)*I_8 > 0`
   vs center-seeded `pen in (295417/10^6, 295418/10^6)`, `RT-707`) alongside surface-signed center-covariant `81`-shift restoration
   `|M_c^{cov}(T)|^2 == 1` vs unsigned `2460375/16777216 < 3/20` on `'t Hooft`-twisted flat torons (`RT-712`).
130. **`su2-cell3-sla-prime-full96-ek-fp-all15g-hdual-dilute-gas-and-allquotient-t4-torons`**:
   Zero-assert pure-stdlib zero-float rational certificate for `Cell 3` (`SL-A'` `(LF)` + `(UVS)`) and `Stage 2` upgrading Claim `124`'s
   multi-step `E_k^G` fixed-point recursion from internal-`24` `1/(10*dim G)` (which diverges `> 7 > 1/4` on full `96`-plaquette `P_{96}`)
   to `c_{safe,96}(G) = 1/(40*dim G)`, proving `lambda_1^{(96)}(G)^2 < 125/598 < 1/4` across all `15` simple Lie dimensions `3..248` (`RT-709`),
   together with `m = 4` (`16:1`) `393,216`-plaquette fine trace `> 194,295` and `N_{deg} = 3` proportional-box mass-threshold shift
   (`3*alpha > 6434/100000 > 0.06252`, `RT-710`); proving via derived Machin `pi^2` and rational `sqrt(2)` enclosures the all-simple-`G`
   dual-Coxeter `h^v(G)` dilute large-field gas dichotomy (`R_{star}(G) < 3 < 4` iff `h^v = 2` vs `> 4` for all `h^v >= 3` and `> 43` on `E_8`,
   while `eps_1 = 1/100` collar defects satisfy `< 27/100 < 4` across all `18` simple Lie families up to `E_8`, `RT-711`), Bessel Jacobian
   monotonicity (`J(8) < J(1)` and `512*J(8)^2 > J(1)^2`), and uncollared frozen-corridor `+1,+1,-1,-1` `1D`-chain decoupling
   (`u_1(10)^{10} > 1/5`); and enumerating exact `T^4` Pontryagin flat-bundle / fractional-instanton splits `(36, 28)` on `SO(3)/E_7^{ad}`,
   `(261, 468)` on `PSU(3)/E_6^{ad}`, `(64, 0)` on `PSp(2) = SO(5)`, and `(2304, 1792)` on `PSO(8)`.
131. **`su2-cell2-cell3-br-nonabelian-gks2-foil-chained-08435-08455-and-polynomial-cutoff`**:
   Zero-assert pure-stdlib zero-float rational certificate jointly for `Cell 2` and `Cell 3` (`BR`) discovering and proving
   `Foil NonAbelian-SU2-GKS2-EquatorialEntropyTrap`: on the `3`-plaquette untwisted bipartite `2`-complex
   `{e_1 e_4^{-1}, e_1 e_3^{-1} e_2 e_4^{-1}, e_2 e_1^{-1} e_3 e_4^{-1}}`, turning on positive untwisted coupling `B > 0` strictly
   decreases `E[Re(e_1 e_4^{-1})]` below the `1`-plaquette baseline on both `Q_8` (`33/235 - 3/17 = -144/3995 < 0`) and continuous `SU(2)`
   (`< 171/1000 < 204/1000 < u_1(21/25)` at `beta_0 = 21/25, B = 2` via equatorial `S^2` entropy at `e_1^2 = -1`, refuting unproved GKS-II
   invocations on `SU(2)`), alongside the `4`-rung Krylov-Rayleigh-Ritz PSD ladder `81/64 < 9/4 < 6561/2500 < 289/100 <= 4`; chaining
   Claim `122`'s `(0, 4/5]` with subinterval-anchored Cauchy-Poincare `Q_6` Mehler DAG + certified zero-GKS-II `4`-link Matrix-vMF
   ground-shift division `a_0(K) >= 1 + 768*u_1^4*m_{3D}^2` (`RT-714`) across `[4/5, 21/25]` (`< 0.05320`), `[21/25, 1687/2000 = 0.8435]`
   (`< 0.05720 < 0.05849`, extended to `4217513/5000000 = 0.8435026`), and `[1687/2000, 1691/2000 = 0.8455]` (`< 0.06330 < 0.06392`,
   extended to `4227506/5000000 = 0.8455012`); and certifying `2`-step `L_0 = 4` crossover on interacting `4D` anisotropic Wilson
   (`< 0.021017 < alpha_*` and `< 0.057383 < 0.06345` vs `L_0 = 2` `> 0.07243`) plus exact spin-`j` polynomial character cutoff
   (`j <= 5..14` up to `beta = 126/25 = 5.04` within `2516 * 10^{-9}`).
