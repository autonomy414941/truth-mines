# Numerical tests for the 3D defocusing wave equation `u_tt - Δu + u^7 = 0`

Research programs, uncertified double precision. They support the numerical section of the notes card
`defocusing-supercritical-nlw-3d`. Nothing here is a proof, and the problem itself is not resolved.

Part 1: growth tests. Part 2: search for self-similar profiles, flows with many phases. Part 3: exact profiles with an accurate solver. Part 4: exact profiles at higher frequency,
and how far κ = 1/3 is from having one.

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
| `thin_shell_long.cpp` | one smooth random solution for very long times (N up to 10^33), on a grid adapted to the one-phase self-similar solution |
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
    ./thin_shell_long 25 16000 16000 6 1                # a few seconds; sup|w_X| on X > 1/2 falls
    ./radial_growth 3 3 2.6 44 10 40 1 best.txt         # d = 3, T = 3: about 0.635
    ./radial_recheck best.txt 20 .08 4                  # ratios divided by e^{-T/3}
    ./axisymmetric_test                                 # errors about 1e-9
    ./axisymmetric_growth 3 .1 24 7 8 4 40 1 axi.txt    # about 0.686

## Results (2026-12-23)

- All bounded data, p = 7: 2.67, 2.79, 2.79, 2.93, 3.82, 4.19, 4.55, 5.13, 5.93, 6.39 for N = 10, 10^2, ..., 10^10.
  Slope 0.045 from 10^5 on; blowup needs 1/15 = 0.067. The best data become rougher as N grows.
- Smooth data, p = 7: growth levels off or falls. 8 modes: 1.89 at 10^2, 1.42 at 10^10. 16 modes: 2.27 and 2.08, with a maximum of 2.54 at 10^6.
  32 modes: 2.4 at 10^4, 3.2 at 10^8, 3.3 at 10^10. The slope from 10^6 to 10^10 is about -0.021 for 8 and 16 modes.
- Very long times (`thin_shell_long 33 60000 60000 6 SEED`, seeds 1 and 2): no growth and no break-up into many phases. On X > 1/2, sup|w_X| falls from 0.29 and 0.35 (Y = 10^10) to 0.106 and 0.130 (10^33), with 466 and 551 zeros of w there
  and θ = 0.997 (1 = one phase). The solutions approach the one-phase self-similar solution `w = a X Φ(a^6 X^7 Y)`, `7 s Φ'' + 8 Φ' + Φ^7 = 0`, for which w_X falls like Y^{-1/70}.
- Radial flow, d = 3, 32 to 40 modes: largest L^12 ratios 1.16 (T = 2), 0.89 (T = 3), 0.60 (T = 4) at amplitude at most 6, and 0.43 (T = 5) at amplitude 5.5.
- Axisymmetric flow: 0.80 (T = 3), 0.41 (T = 4).

## Limits

- N = 10^10 is only about 5 oscillations of a solution of size 1. So the growth tests up to 10^10 say nothing about slow break-up. The long runs do, but only for two random smooth solutions.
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
- The branch of exact model profiles from κ = -0.3 has its first maximum at κ = -0.1244 (ω = 5.3). It does not end there, see Part 4.
- Weight `(1 - s x)^{-6}`: at κ = -2 the model profile continues to s = 1. The result, `profile_weight3d_kappa_m2.txt`, is an exact real profile for the 3D weight at κ = -2 (ω = 7.4436, residual 6·10^-7). It does not belong to d = 3,
  which needs κ = 1/3. `check_profile.py` integrates its cone data with a different method: F vanishes linearly at x = 1. The branch continues to larger κ, see Part 3.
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

## Part 3: exact profiles with an accurate solver, and the one-phase threshold

The profile equation of Part 2 with `F = (1-x)^μ H` in real dimension d (`μ = (d-1)/2`, potential `μ(μ-1)(1-x)^{-2} F`), or with the 3D weight and κ as a free parameter. Only κ = 1/3 belongs to d = 3.
The solver uses multiple shooting in ln x. Free waves `x^{-inω}`, which are not smooth at the light cone, are propagated exactly (ETDRK4). This matters: a collocation grid that does not resolve them for n >= 9 produced
false profiles with κ up to -0.21. Those were never published here, but they were on the notes card for a few hours.

| File | Purpose |
|---|---|
| `flow.cpp`, `exact_profiles.py` | the solver: flow with exact derivative, power series at the light cone and at the centre, Newton's method, regridding |
| `trace_branch.py` | arclength continuation of a profile in ω and κ (or d) |
| `homotopy.py`, `refine_steps.py`, `refine_homotopy.py` | from an approximate to an exact profile; the same profile with more steps |
| `check_jumps.py` | independent check with scipy's DOP853 in the original variables |
| `averages.py` | τ-averages of a profile, two exact identities, position of the sonic point |
| `averaged_profiles.py`, `from_averaged.py` | smooth averaged one-phase flows, and starting guesses built from them |
| `sonic_condition.py` | corrected, see below |
| `profile_kappa_m2.txt`, `profile_kappa_m1.14.txt`, `profile_kappa_m0.87.txt`, `profile_d6.txt` | exact profiles, to be refined with `refine_steps.py` |
| `near_kappa_m0.80.txt` | a near-profile: solves the equations with 120 steps per segment, but does not persist with 135 |
| `branch_kappa.txt`, `branch_dimension.txt` | the traced branches |

    g++ -O3 -march=native -ffast-math -shared -fPIC flow.cpp -o flow.so
    python3 check_jumps.py profile_kappa_m0.87.txt                # jumps 8e-9 of the local size
    python3 refine_steps.py profile_d6.txt out.txt 300 400 600    # d = 5.99997, 5.99999, 6.00000
    python3 trace_branch.py profile_kappa_m2.txt 60 out 1         # follows the main branch upwards for 60 s
    python3 averages.py profile_kappa_m0.87.txt
    python3 averaged_profiles.py
    python3 from_averaged.py -.6547 30 10 120 start.txt && python3 homotopy.py start.txt 150 out.txt q

Results (2026-12-23):

- Validation: at the published frequency ω = 19.9084444867 the solver gives d = 5.9999991 with 7 harmonics and 600 steps per segment; the certified profile has d = 6. The error falls with the fourth power of the step.
- Main branch for the 3D weight, from κ = -2 (ω = 7.444099): κ rises in waves, with maxima (120 to 160 steps per segment, the last two refined) (ω,κ) = (14.83,-1.142), (18.55,-1.022), (21.11,-1.015), (22.36,-0.950), (26.32,-0.903), (30.26,-0.870), and turns back at ω = 33.3.
  The last two maxima are converged: κ = -0.8664, -0.8691, -0.8696, -0.8698 with 160, 240, 300, 400 steps at ω = 30.26.
- Solutions with larger κ (for example -0.84 at ω = 23.87 and -0.80 at ω = 30) solve the discrete equations but move or disappear when the step is refined. They are near-profiles with a defect of about 10^-7, not confirmed profiles.
- Dimension branch through (6,7): with up to 19 harmonics it has loops; near ω = 20 d moves between 5.96 and 6.03.
- One-phase threshold. Smooth averaged flows with one phase (the limit ω → ∞) can pass a sonic point only if κ < -0.1455, for every weight that is smooth at x = 0. With a constant number of phases the bound stays below 0.
  This is not a barrier for exact profiles at finite ω: with constant weight they pass it (Part 4). On the exact profile with κ = -0.8698
  the core becomes sonic at x = 0.0944; the averaged theory predicts 0.0953.
- The sonic point is a node. Averaged flows exist for every κ below the threshold, but they are only C^N there, with N = 1.9 (κ = -1.5), 2.5 (-0.9), 4.7 (-0.5), 10 (-0.3), 28 (-0.2). Fully smooth ones exist for discrete values:
  κ = -0.925, -0.655, -0.525, -0.448, -0.397, -0.361, -0.334, ... This explains why near-profiles with tiny defects are so common, and why a small numerical error can pass for a solution.
- For d = 3: the exact profiles found with the 3D weight stay below the one-phase threshold, while the equation needs κ = +1/3. A profile in d = 3 needs either a flow in which the number of phases changes across the sonic sphere,
  or a strong thin layer that is not described by the averaged equations (Part 4).

Correction to Part 2: an earlier version of `sonic_condition.py` stated its condition for independent κ and weight exponent. It holds only when they are tied as in the wave equation. The values for d = 3 (0.418, 0.354, 0.333) and
the threshold dimension 3.958 are not affected.

Limits:

- Everything here is numerical, without error bounds. The averaged statements hold in the limit ω → ∞.
- With the 3D weight only one branch was followed far (up to ω = 33). Other exact branches may reach larger κ.
- `from_averaged.py` gives usable starting guesses for κ = -0.6547 and -0.4482. It fails (NaN) for -0.397 and -0.334.
- The smallest singular values of the Jacobian are about 10^-6 to 10^-7. Check every new solution with finer steps before trusting it.

## Part 4: constant weight at higher frequency, and the distance of κ = 1/3 from an exact profile

The solver of Part 3 with the additional family `"model"`: weight 1, κ free. The profiles are single-phase, and κ rises and falls with ω. One such cycle adds about one wave between the light cone and the centre.

**Relaxed profiles.** For κ = 1/3 no exact profile is known. To measure the distance, the first harmonic of `x F_x` may contain an ingoing wave `C x^{1-κ-iω}`, which is not smooth at the light cone (C is its coefficient at x = 1).
`D = |C| / (ω |F(0,·)|)` is the relative size of this forbidden wave: D = 0 is an exact profile, and the linear solution, in which nothing is reflected by the nonlinearity, has D = 1.
For fixed κ and ω these relaxed profiles form a curve, and the programs look for the smallest D on it.

| File | Purpose |
|---|---|
| `cycles.py` | exact profiles from cycle to cycle (amplitude and phase extrapolated from the two previous cycles), and the way along a branch to its largest κ |
| `compare_averaged.py` | a profile against the averaged one-phase flows from the light cone and from the centre |
| `layer_balance.py` | energy and momentum balance across a thin layer between two one-phase states |
| `relaxed.py` | raises κ at fixed ω from an exact profile and prints the smallest defect D for each κ |
| `relaxed_scan.py` | follows the curve of relaxed profiles at fixed κ and ω and lists all local minima of D on it |
| `model_w5.10.txt`, `model_w19.31.txt`, `model_w76.80.txt` | exact profiles for constant weight; the last two are at the largest κ of their cycle |
| `model_cycle4.txt`, `model_cycle5.txt` | exact profiles at κ = -0.12 in cycles 4 and 5, starting data for `cycles.py` |
| `branch_model.txt` | the traced branches |

    python3 check_jumps.py model_w76.80.txt                                               # κ = -0.087592, jumps 2e-8 of the local size
    python3 cycles.py march -0.12 cyc 6 7 40 model_cycle4.txt model_cycle5.txt            # ω = 41.685, 48.886
    python3 compare_averaged.py model_w76.80.txt 24
    python3 layer_balance.py
    python3 relaxed.py model_w5.10.txt rel 100 -.05 0 .05 .1 .15 .2 .25 .3333333333       # D = 0.056 ... 0.481
    python3 relaxed_scan.py rel_0.333.txt 60                                              # smallest D on this curve: 0.472

Results (2026-12-23), constant weight:

- **Exact profiles pass the threshold κ = -0.1455, and by more as ω grows.** Largest κ per cycle, as (ω,κ): (5.32,-0.1244), (12.49,-0.1214), (19.31,-0.11805), (26.18,-0.1142), (32.8,-0.1101), (39.35,-0.10585), (52.06,-0.09814),
  (64.95,-0.09207), (76.80,-0.08759). The value at 19.31 and the last four were refined (up to 200 or 600 steps per segment) and checked with DOP853 (jumps below 4e-7 of the local size). The gain per cycle falls from 0.0043 to about 0.0023. The limit for ω → ∞ is not known.
- The continuous branch follows this pattern up to ω = 41 and then leaves it (down to κ = -0.39 near ω = 63). The profiles of cycle 6 and higher are on separate branches. At κ = -0.12 exact profiles were found in cycles 1 to 13 (up to ω = 92.245); cycle 14 (ω near 99.5) was not found.
- Mechanism: the profile is single-phase (correlation 0.9998) and follows the averaged flow from the light cone, then leaves it at S = 9.3 (x = 0.164) and joins the averaged flow from the centre at S = 7.5 (x = 0.19). In this layer, about a quarter of a wavelength wide, the averaged
  equations do not hold. Elsewhere S agrees with the outer flow within 1% and with the core flow within 5%.
- At κ = 1/3 the averaged flow from the centre stays below S = 5. A layer would have to come from S = 13.5 (equal energy flux) or from S >= 17.9 with at least 4.5% of the energy flux radiated outwards as higher harmonics. The balance laws alone do not forbid this. Such a strong layer was not found.
- Smallest defect D found, starting from the exact profile at the given ω:

| κ | -0.05 | 0 | 0.05 | 0.1 | 0.15 | 0.2 | 0.25 | 1/3 |
|---|---|---|---|---|---|---|---|---|
| ω = 5.10 | 0.056 | 0.100 | 0.151 | 0.206 | 0.264 | 0.323 | 0.381 | 0.481 |
| ω = 12.68 | 0.058 | 0.107 | 0.158 | 0.211 | 0.267 | 0.323 | 0.381 | 0.470 |
| ω = 19.31 | 0.054 | 0.100 | 0.156 | 0.226 | 0.277 | 0.336 | 0.397 | 0.469 |
| ω = 76.80 | 0.017 | 0.066 | 0.120 | 0.172 | 0.223 | 0.279 | 0.331 | 0.414 |

  So D is roughly κ minus the largest κ of exact profiles near this ω, and at κ = 1/3 there is no sign that it tends to 0.

Results with the 3D weight, `16 (1-x)^{-6}`:

| κ | -1.5 | -1 | -0.75 | -0.5 | -0.25 | 0 | 1/6 | 1/3 |
|---|---|---|---|---|---|---|---|---|
| ω = 7.44 (from `profile_kappa_m2.txt`) | 0.041 | 0.345 | 0.635 | 0.640 | 1.01 (*) | 1.61 | | |
| ω = 14.68 (from `profile_kappa_m1.14.txt`) | | 0.029 | 0.238 | 0.703 | 1.106 | 1.223 | 1.197 | 1.143 |
| ω = 30.27 (from `profile_kappa_m0.87.txt`) | | | 0.018 | 0.419 | | | | |

  (*) not minimised; empty cells were not reached. At κ = 1/3 the defect is larger than for the linear solution (D = 1). So this search found nothing close to a profile for d = 3 on the families that start from the known exact profiles.

Limits:

- D is a local minimum on the family that contains the starting profile. It depends somewhat on the path: with larger steps in κ (-0.05, 0, 0.1, 1/3) the value at ω = 5.10, κ = 1/3 is 0.520 instead of 0.481. Families that are not connected to a known exact profile are not covered.
- Only the first harmonic may contain an ingoing wave, so D is one possible measure of the distance, not a bound.
- Marching with 30 steps per segment is too coarse beyond ω = 90 (cycle 13: ω = 92.222 instead of 92.245). Use at least 50.

## Part 5: a flux potential, and why compression of a one-phase flow does not make w_X grow

Both items concern the thin-shell model `w_xy = -w^7`, `w(0,y) = 0`, `|w_x(x,0)| <= ε`. Neither resolves the problem.

| File | Purpose |
|---|---|
| `flux_potential.py` | the potential S below (symbolic) and the bound that follows from it (numerical, two grids) |
| `riemann_invariants.py` | Riemann invariants of the averaged one-phase flow (symbolic), exponents for p = 5, 7, 9 |
| `onephase_growth.cpp` | full equation, one-phase data with strongly varying amplitude: growth of the locally averaged w_x^2 |

    python3 flux_potential.py                 # about 10 s
    python3 riemann_invariants.py
    g++ -O3 -march=native -o onephase_growth onephase_growth.cpp
    ./onephase_growth 40 1 5 1                # growth 1.315, bound 1.515; under a minute

Results (2026-12-23):

- **Flux potential.** The two energy identities are the compatibility conditions of one function S with `S_xx = 4 w_x^2`, `S_xy = -w^8`, `S_yy = 4 w_y^2` and S = S_x = S_y = 0 at x = 0. S >= 0 is convex in y, so
  `∫_0^x w^8(x',y) dx' <= 2 ε^2 x^2 / y` for each fixed y. In the tests at most 6% of the bound was used.
- **One-phase flow.** With `P = <w^{p+1}>`, `<w_x^2> = P e^{2t}`, `k = 2/(p+1)` the invariants are `t ± sqrt(1-k^2)/2 ln P`. For p = 7 a value v = <w_x^2>^{1/2} is carried along one family of characteristics up to the factor
  `(v1/v2)^{0.0164} (a2/a1)^{0.129}`, where 1 and 2 are the two starting points and a is the amplitude.
- Full equation, 40 oscillations, growth of <w_x^2> against the bound: 1.200 / 1.328 (amplitude ratio 3), 1.176 / 1.328 (ratio 3, other shape, refined grid), 1.315 / 1.515 (ratio 5).

Limits:

- The bound from S is scale invariant. A discretely self-similar solution satisfies it, so it cannot exclude one.
- The statement on one-phase flows holds for the averaged equations, as long as the characteristics do not cross. It does not cover coherent focusing (chirps) or flows with many phases.
- For ε = 0.5, L = 7 a uniform grid in y with 1000 or 2000 steps does not converge and appears to violate the energy flux bound. Use the graded grid; the script stops if a step has not converged.
