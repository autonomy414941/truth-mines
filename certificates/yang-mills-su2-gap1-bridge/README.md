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
