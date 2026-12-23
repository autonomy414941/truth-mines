# Growth tests for the 3D defocusing wave equation `u_tt - Δu + u^7 = 0`

Research programs, uncertified double precision. They support the numerical section of the notes card
`defocusing-supercritical-nlw-3d`. Nothing here is a proof, and the problem itself is not resolved.

## Setting

`U = T-t-r`, `V = T-t+r`, `x = U/V`, `τ = -ln V`, `u = V^{-1/3} û(x,τ)`. For radial u and `m = 2 V^{1/3} ∂_U(r u) = ∂_x((1-x) û)`:

    m_τ + x m_x + m/3 = (1-x) û^7 / 4,    û(x) = -(mean of m over [x,1]).

Free waves decay like `e^{-τ/3}`. A blowup solution cannot let `sup|m|` fall below `(4/3)^{1/6}`, and on a discretely
self-similar (DSS) orbit no norm of `m` can decrease over every time interval of one fixed length T.

For large amplitude near the backward cone the radial equation becomes `w_XY = -w^7` on `0 <= X <= 1`, `w(0,Y) = 0`, `0 <= Y <= N`
(thin-shell limit). Blowup in d = 3 then needs `sup|w_X|` to grow like `N^{1/15}`, starting from one fixed smooth solution.

## Programs

| File | Purpose |
|---|---|
| `thin_shell_flow.hpp` | grid solver and adjoint for `w_XY = -w^p` |
| `thin_shell_growth.cpp` | largest growth over all bounded data |
| `thin_shell_smooth.cpp` | largest growth over data with a fixed number of Legendre modes |
| `radial_flow.hpp` | radial self-similar flow in dimension d (Legendre coefficients), tangents, Levenberg-Marquardt for antiperiodic orbits |
| `radial_growth.cpp`, `radial_recheck.cpp` | largest L^12 ratio over time T; re-evaluation with more modes and a finer step |
| `axisymmetric_flow.hpp`, `axisymmetric_test.cpp`, `axisymmetric_growth.cpp` | the same for axisymmetric data, with a test against an exact solution |
| `decay_criterion.cpp` | checks `d/dτ sup|m| <= -sup|m|/3 + sup|m|^7/4` along random solutions |

Build each program with

    g++ -O3 -march=native -ffast-math -fno-finite-math-only -o NAME NAME.cpp

Examples (times are for one core):

    ./thin_shell_growth 1e4 500 .1 15 1                 # 2.918, on a finer grid 2.931
    PWR=5 ./thin_shell_growth 1e4 700 .1 45 2           # p = 5: 3.714
    ./thin_shell_smooth 8 500 .12 10 1 1e2 1e4 1e6      # 1.89, 1.89, about 1.7
    ./radial_growth 3 3 2.6 44 10 40 1 best.txt         # d = 3, T = 3: about 0.635
    ./radial_recheck best.txt 20 .08 4                  # ratios divided by e^{-T/3}
    ./axisymmetric_test                                 # errors about 1e-9
    ./axisymmetric_growth 3 .1 24 7 8 4 40 1 axi.txt    # about 0.686

## Results (2026-12-23)

- All bounded data, p = 7: 2.67, 2.79, 2.79, 2.93, 3.82, 4.19, 4.55, 5.13, 5.93, 6.39 for N = 10, 10^2, ..., 10^10.
  Slope 0.045 from 10^5 on; blowup needs 1/15 = 0.067. The best data become rougher as N grows.
- Smooth data, p = 7: growth levels off or falls. 8 modes: 1.89 at 10^2, 1.42 at 10^10. 16 modes: 2.27 and 2.08, with a maximum of 2.54 at 10^6.
  32 modes: 2.4 at 10^4, 3.2 at 10^8, 3.3 at 10^10. The slope from 10^6 to 10^10 is about -0.021 for 8 and 16 modes.
- Radial flow, d = 3, 32 to 40 modes: largest L^12 ratios 1.16 (T = 2), 0.89 (T = 3), 0.60 (T = 4) at amplitude at most 6, and 0.43 (T = 5) at amplitude 5.5.
- Axisymmetric flow: 0.80 (T = 3), 0.41 (T = 4).

## Limits

- The optimisers are local. A reported maximum is a lower bound for the true one. Values of `thin_shell_growth` for p = 5 at N = 10^8 and for p = 7 at N = 10^11 are not converged.
- `radial_growth` can exploit time-step error at large amplitude. Always re-evaluate with `radial_recheck` (two runs fell from 2.23 to 1.82 and from 2.53 to 2.07).
- Random polynomial data badly underestimate the growth for general bounded data (2.55 instead of about 4.4 at N = 3e6).
- There is no positive control: in dimensions with known DSS profiles the linear flow already grows.
- The random-start orbit search built on `radial_flow.hpp` never found a known profile, so its failure at d = 3 is not evidence.
