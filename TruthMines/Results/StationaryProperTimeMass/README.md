# StationaryProperTimeMass

Global proper-time mass formula and maximal-slice-free strict redshift bound (`-1 < g(T, T)`) on
smooth (`C^∞`, non-analytic) four-dimensional globally hyperbolic stationary domains of outer
communications satisfying the timelike convergence condition `Ric_g(u, u) ≥ 0` (including all
pure-vacuum `Ric(g) = 0` black hole exteriors of ADM mass `M > 0`).

## Claim (`Statement.lean`)

* **`Claim.stationary_proper_time_mass_formula`**:
  For every `S : SmoothStationaryMassDOC4` (`E = ℝ × Q`, `Q ⊆ ℝ³` arbitrary open spatial base,
  `Ric_g(u, u) ≥ 0` on timelike vectors, `T = ∂₀` Killing, `M > 0` stationary rest-frame `O₂` end
  asymptotics `g_{00} = -1 + 2 M / r + O₂(r⁻²)`, `g_{0i} = O₂(r⁻²)`, `g_{ij} = δ_{ij} + O₂(r⁻¹)`,
  compact causal diamonds, and two-way domain-of-outer-communications visibility):
  1. **Global Kepler Proper-Time Mass Formula**: for all `q₁, q₂ ∈ S.Q`, there exists `C ≥ 0` such
     that for all `s ≥ 1`,
     $$\left|\tau_E\big((0, q_1), (s, q_2)\big) -
         \left(s - \frac{3}{2}(2\pi M)^{2/3} s^{1/3}\right)\right| \le C,$$
     where `τ_E = lorentzDistance4` is the global Lorentzian time separation over all piecewise
     smooth future-directed causal curves in `E`.
  2. **Maximal-Slice-Free Sub-Asymptotic Redshift Bound**: `-1 < g_p(T, T)` (`f(p) = -g_p(T, T) < 1`)
     everywhere on `E = ℝ × Q`, without assuming a maximal Cauchy hypersurface or compact inner
     horizon bifurcation boundary.

## Proof Architecture

1. **Native `TruthMines.Core.Geometry.Lorentzian` Bridge**: identifies `lorentzDistance4` on
   `OpenSpacetime4 E hE` with `(GeodesicExponential.timeSeparation T p q).toReal` and extracts
   attained smooth unit-speed future-timelike maximizing geodesics between time-shifted spheres
   `S_R(0) × S_R(s)` via `avez_seifert_timeSeparation` and `globallyHyperbolic_realDistance_continuous`.
2. **Free-Sphere Second-Variation Index Exclusion of Deep Inward Starts**: for any maximizing
   unit-timelike geodesic starting inward from `S_R(0)` (`R ≫ R_end`), second variation with free
   initial endpoint on `S_R(0)`, parallel frame along `[0, ℓ]` (`ℓ = (8 / 15) R / v`), time-radial
   tidal curvature `-2 M / r³ + o(R⁻³)`, and `-∫_0^L Ric_g(K, K) dτ ≤ 0` enforce conserved Killing
   energy `E = -g(T, K) < 1 - M / (10 R)` at large proper length.
3. **Outward Aphelion Bootstrap, Kepler Round-Trip Integral, and Envelope Integration**: for
   outward-starting maximizers, radial turning-point convexity and angular-momentum bootstrap
   `|x × x'| = O(R^{-1/2})` give `E ≤ 1 - (π M)^{2/3} 2^{-1/3} s^{-2/3} + O_R(s^{-4/3})`; upper
   left Dini envelope integration `limsup_{h ↓ 0} (H_R(s) - H_R(s - h)) / h ≤ E` yields the upper
   bound, a radial Kepler trial path `|dr / dt| = √(2 M (1 / r - 1 / A))` supplies the matching
   lower bound, two-way DOC connectors transfer `H_R(s ± C)` to fixed orbits `(0, q₁), (s, q₂)`,
   and comparison with stationary Killing orbits `t ↦ (t, q)` forces `-1 < g_p(T, T)` globally.
4. **Satisfiability Witness**: explicit static Schwarzschild exterior (`M = 1`, `Q = {‖y‖ > 2}`)
   verifying non-vacuity of `SmoothStationaryMassDOC4`.
