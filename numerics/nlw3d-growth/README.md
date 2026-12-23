# Numerical tests for the 3D defocusing wave equation `u_tt - Δu + u^7 = 0`

Research programs, uncertified double precision. They support the numerical section of the notes card
`defocusing-supercritical-nlw-3d`. Nothing here is a proof, and the problem itself is not resolved.

Part 1 (growth tests) starts here. Part 2 (search for self-similar profiles, flows with many phases) is further down.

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

## Part 2: profiles of a model problem, and flows with many phases

Real radial DSS profiles satisfy, with `F = r u V^{α-1}`,

    (x ∂_x + κ + ∂_τ) F_x = g(x) F^p,   F smooth at x = 0,   F(1,τ) = 0,   F antiperiodic in τ.

In d = 3 the data are `κ = α = 2/(p-1)` and `g = 2^{p-3} (1-x)^{-(p-1)}`. The model problem replaces g by 1 and leaves κ free. It is easier, and it has exact
solutions for negative κ, so it serves as a positive control for the search.

| File | Purpose |
|---|---|
| `model_flow.hpp`, `model_search.cpp` | flow in x with exact gradient; minimises `<F^8>(1)/<F^8>(0)` over cone data and period |
| `two_sided_shooting.hpp`, `profile_continuation.cpp` | solver that shoots from the light cone and from the centre; continuation in κ or in the weight `(1 - s x)^{-(p-1)}` |
| `seed_kappa_*.txt` | exact profiles of the model problem at κ = -0.3, -1.5, -2 (cosine and sine coefficients of the odd harmonics, then log of the period) |
| `target_search.cpp`, `target_continuation.cpp` | the same search with the 3D weight, at any κ; follows a near-profile in κ (seed: `seed_control_near_profile.txt`) |
| `check_profile.py` | independent check of an exact profile |
| `two_sided_library.cpp`, `profile_arclength.py`, `refine_candidate.py` | the two-sided solver as a library, a more accurate continuation in κ, and refinement of near-profiles |
| `sonic_condition.py` | symbolic check of the sonic condition for averaged flows with any number of phases |
| `averaged_core.py` | averaged one-phase imploding core in d = 3 and the state behind a possible front |
| `parametric_instability.py` | unstable wave numbers, growth rates and group velocities of the oscillation `w'' + w^p = 0` |
| `breakup.cpp`, `breakup_spreading.cpp` | 1D simulations: how fast the oscillation breaks up into many phases, and how fast this spreads |
| `front_flux.py` | conserved flux of a resonant pair of waves ahead of a front |

Examples (one core, under a minute each):

    ./model_search seed_kappa_m0.3.txt 5 48 300 -0.3 -0.2 1 24 out 1 0.05    # log ratios -82.7 (κ = -0.3), -59.2 (κ = -0.2)
    ./target_search -2 3 32 240 80 1 3 20 1 3 out                            # control
    ./target_search 0.333333333 3 32 240 80 1 3 20 1 5 out                   # d = 3
    ./target_continuation seed_control_near_profile.txt 4 40 300 -2 -1.5 6 60 1 out .7
    python3 check_profile.py profile_weight3d_kappa_m2.txt
    g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC -o two_sided_library.so two_sided_library.cpp
    python3 profile_arclength.py profile_weight3d_kappa_m2.txt 12 22 66 .02 5 60 out.txt 1
    ./breakup 7 200 4000 1000 .02 1                                          # θ = 0.71 after 107 oscillations
    ./breakup_spreading 7 5000 50000 2000 0.3 20 2                           # θ on rays x/t, see below
    python3 sonic_condition.py

Results (2026-12-23):

- Model problem: the ratio `<F^8>(1)/<F^8>(0)` contains 8th powers, so e^-29 means that the amplitude at the centre is 3% of that on the cone. Smallest values found: e^-29 (κ = -0.1), e^-19 (-0.05), e^-11 (0.02 to 0.08),
  e^-8.5 (0.09). For κ >= 0.1 no value below 1 was confirmed on the finer grid. These are upper bounds for the true minimum.
- The branch of exact model profiles from κ = -0.3 folds back at κ = -0.1245 (ω = 5.1).
- Weight `(1 - s x)^{-6}`: at κ = -2 the model profile continues to s = 1. The result, `profile_weight3d_kappa_m2.txt`, is an exact real profile for the 3D weight at κ = -2 (ω = 7.4436, residual 6·10^-7). It does not belong to d = 3,
  which needs κ = 1/3. `check_profile.py` integrates its cone data with a different method: F vanishes linearly at x = 1. The profile was followed up to κ = -1.592 (ω = 9.07), where κ was still rising.
- Search with the 3D weight (`target_search`), near-profiles per number of random starts: κ = -2: 48 of 115 (3 harmonics), 17 of 142 (4), 26 of 66 (5), 25 of 100 (6); with 4 harmonics κ = -1.5: 10 of 76; -1: 8 of 206; -0.75: 7 of 314;
  -0.5: 1 of 489; -0.3 and 0: 0 of 1054. **κ = 1/3 (d = 3): 0 of 5660**, of which 1430 were usable.
- Following near-profiles in κ (`target_continuation`, x1 = 0.5): log ratios -17.5 (κ = -0.5), -15.6 (-0.37), -11.7 (-0.35), -7.7 (-0.33), -5.3 (-0.322), then lost at -0.321.
- Averaged flows: a smooth self-similar flow in d = 3 needs `x θ'/θ >= 0.333` at its sonic sphere (p = 7), so the number of phases cannot be constant. A break-up front would have to sit at `r/(T-t) >= 0.956` and move at
  0.60 to 0.667 relative to the gas inside.
- Break-up spreads faster than that: θ on the rays x/t in (0.67, 0.75), (0.75, 0.85), (0.85, 0.95) goes from 1.02, 0.98, 0.91 after 43 oscillations to 0.75, 0.84, 0.91 after 215. So such a front would run into the core.

Limits:

- The averaged equations describe the high-frequency limit only, and the statements about fronts are heuristic.
- The control of `target_search` finds near-profiles with ω between 4.1 and 4.8. Refining four of them left a residual of 0.01 to 0.02, so it is open whether they lead to an exact profile, and the exact profile with ω = 7.44 was not
  among the hits. The search does not cover high frequencies (ω > 60) or many harmonics. Its failure at κ = 1/3 is evidence, not proof.
- Taylor steps in x (an earlier version of the flow) amplify round-off in high harmonics. Use only the version published here.
- `breakup_spreading` is reliable up to about t = 2000. After that, round-off has grown to a visible size in the clean region (last column of the output). A run with amplitude 1 and seed 11 became unstable, because the time step is
  too large for its initial data.
