# Smooth Local Killing-Collar Rigidity for All-Spin Extremal 5D `S³` Myers–Perry Horizon Data

Formal specification (`Statement.lean`) of smooth (`C^∞`, non-analytic) five-dimensional
pure-vacuum (`Ric(g) = 0`) local Killing-collar Hawking rigidity across the entire positive-spin
(`a > 0, b > 0`) extremal `S³` Myers–Perry horizon branch, including the rational `1 : 1` Hopf
resonance `Ω₁ = Ω₂ = 1 / (a + b)` of every regular asymptotically flat extremal 5D Myers–Perry
black hole and the arbitrarily supercritical spin regime `(a + b)² ≥ 36 a b`.

## Scope and Claim

`Claim.smoothCollarRigidity` asserts that for every `a > 0`, `b > 0`, and `Ω ≠ 0`, every smooth 5D
pure-vacuum Lorentzian metric `g : E → Matrix I I ℝ` on `collar r₀ = {x | 1 - r₀ < rho4 x < 1 + r₀}`
satisfying `ExtremalMPHorizonCollarVacuum a b Ω r₀ g`—allowing full `(v, x₁, x₂, x₃, x₄)`
traveling-wave dependence off `horizon` subject to `stationaryFlow Ω s` isometry (`T = ∂_v + Ω Z`
Killing, with no `∂_v g = 0` shortcut, no real analyticity, no off-horizon biaxiality, and no
higher-order radial jet hypothesis on `horizon`)—is invariant under the `2π`-periodic `U(1)` Hopf
isometry flow `hopfFlow` on a two-sided open subcollar `collar ε` (`0 < ε ≤ r₀`).

## Key Mathematical Ingredients

1. **Perpendicular twist Mach-ratio gap across all positive spins (`a, b > 0`):** On the calibrated
   near-horizon cylinder `r = Γ_{a,b} ρ` (`Γ_{a,b} = (a + b) u_{a,b} / 4`), the perpendicular twist
   invariant `d_MP² = |k_⊥|_γ² / Γ_{a,b}` satisfies `1 - d_MP²(y) ≥ 4 a b / (a + b)² > 0` for all
   `a > 0, b > 0` (even when `(a + b)² ≥ 36 a b`, e.g. `(a, b) = (49, 1)` where `d_MP² = 576 / 625 > 8 / 9`
   defeats fixed-rate `α = 2 / 9` radial-only Carleman weights, whereas off-family spherical Case-B
   near-horizon geometries reach `max_{S³} d² = 3 > 1` and extremal `S¹ × S²` black rings reach
   `d_ring² = 4 / 3 > 1`).
2. **Global pole-free Cartesian near-horizon calibration and quaternionic frame:** Normalized
   Cartesian coordinates `n = X / rho4` cancel the `1 / (y (1 - y))` Hopf-chart singularity
   identically in `reference a b`, and right-invariant quaternionic vector fields on `S³ ⊂ ℝ⁴`
   commute identically with left complex `hopfFlow` multiplication.
3. **All-order periodic Hopf jet vanishing, `|m|^{3/4}` frequency-Carleman estimate, and modulo-Hopf
   `H²` bootstrap:** Vacuum Gaussian-null radial transport determines `∂_r² g_{00}|_H = 2 F_{0,MP}`
   and forces `∂_r^j (1 - Π₀) g|_H = 0` for all `j ≥ 0` with zero small divisors (`s = Ω Z` is
   periodic). Exact Gaussian-null inverse cancellation `(A_*)^{0ν} = (A_*)^{μ0} = 0`, sublinear
   frequency-dependent Carleman weights `Φ_m(x)` (`Φ_{|∑ m_α|} ≤ Φ_n + (3 / 4) ∑_{ν ≠ i} Φ_{|m_ν|}`
   for all `j ≥ 2`), elliptic `H²` derivative recovery for `P^♯ = P_{Ā,no-W} + C_s s²`, and 4D
   Gagliardo–Nirenberg flatness interpolation close the nonlinear curvature–frame bootstrap on both
   sides of `horizon`.

## Closest Prior Art and Delta

- `TruthMines.Results.FiveDimDegenerateHawkingRigidity` (`#1868`): requires an irrational velocity
  ratio `Ω₂ / Ω₁ ∉ ℚ` and the uncalibrated subcritical lapse–twist bound `(a + b)² < 36 a b`. Every
  regular asymptotically flat extremal 5D Myers–Perry black hole with `a, b > 0` has `r_+² = a b`
  and `Ω₁ = Ω₂ = 1 / (a + b)` (`Ω₂ / Ω₁ = 1 ∈ ℚ`), and `(a + b)² ≥ 36 a b` holds across all high
  spin-ratio pairs.
- S. Hollands and A. Ishibashi (`https://arxiv.org/abs/0809.2659`, §2): prove all-order transverse
  Taylor jet vanishing in the periodic (`N = 1`) degenerate case, then assume real analyticity
  (`C^ω`) to extend `Z` off the horizon.
- O. L. Petersen (`https://arxiv.org/abs/1802.10057`, `https://arxiv.org/abs/1903.09135`): assumes
  non-zero surface gravity `κ ≠ 0`.
- Y. Zhou (`https://arxiv.org/abs/2611.11495`, Theorem 1.1): assumes at entry an already-Killing
  degenerate horizon generator and a spacelike-graph condition requiring `Λ > 0`.
- `TruthMines.Results.RotatingDegenerateHawkingRigidity` and T. Tanaka
  (`https://hexagonmath.org/2612.07325v1`): treat 4D `S²` horizons where `d_4D = 0` identically
  perpendicular to `s`, so no perpendicular-twist Mach threshold `d² < 1`, sublinear frequency
  Carleman weight, or Hopf-quotient `H²` derivative recovery arises.
