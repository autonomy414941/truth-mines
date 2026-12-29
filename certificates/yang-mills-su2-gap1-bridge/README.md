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
