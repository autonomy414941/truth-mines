# Unconditional Prime Gaps (`BoundedPrimeGapAtMost 1 242`)

Status: open

## Summary
Formalizing an unconditional Lean 4 proof of `DHL 49 2` and `BoundedPrimeGapAtMost 1 242` ($H_1 \le 242 < 246$) via the 1-probe smooth-$H$ two-array sieve (`α = 132/125`, `β = 118/125`, `c_L = 96/125`, `c_H = 48/125`, `S = 54`).

## Verified Progress
- `[Lean]` Compiled and verified 36 Lean modules through `ChebyshevTubeAlgebra`, `BackgroundSimplexPeel`, `ActiveBackgroundTree`, and `Witness49BgCert` (0 `sorry`, 0 `native_decide`, standard 3 Lean axioms only).
- `[Lean]` In `Witness49BgCert` (1,835 lines, 16s build, 4.23 GB peak RSS), defined the exact `S = 54` dyadic `K = 49` witness `(F49, U49, pkt49)` and proved the `O(N)` integer Chebyshev antiderivative tube theorem (`inChebTube_polyIntZ`), rectangular 3-term Chebyshev matrix convolution (`inChebTube_buildRectMat`, `inChebTube_applyRectConv`), GMP `Nat`-packed matrix-vector multiplication (`linCombColsFast_eq`, `applyRectConvFast_eq`) with `optBind` elaborator-safe combinators, and certified 1-site background kernel tubes and AM-GM `L^1` bounds (`inChebTube_siteJ1_49`, `l1_siteJ1_49_bound`).
- `[computation]` Bit-exact Python verification confirms `49 * P_num >= 3957655 / 1000000` (`err = 2.62e-6`) from 48-mode `S_R = 88` background tubes (`radius < 1e-12`) and `Rayleigh_lo = 4.000363 > 4` on the `Ng_m = 132` (`hh = 1/250`, `k_sh = 14`) 12-moment biquadratic + 2-triangle quadratic `P_2` active-tree enclosure.

## Dead Ends & Kernel Rules
- `[Lean]` Multi-tuple wildcard `Option` pattern matches and unguarded `simp` over large `2^s` constants cause superlinear elaborator splitter/WHNF expansion; marking `fastPow2` and `ceilDivNat` `@[irreducible]` and chaining single-argument `optBind` reduces elaboration of `Witness49BgCert` to 16s and 4.23 GB RSS.
- `[argument]` Notice `forceNatOpt` matching `m + 1` allocates `Nat.succ (n - 1)` on 27,600-bit packed integers; use `Nat.beq n 0` (`if (n == 0) = true then some 0 else some n`) so kernel evaluation stays in pure GMP `nat_lit` representation without Peano `Nat.succ` wrapping.

## Next Concrete Steps
1. Add `Witness49BgPowers` / `Witness49Numerator` importing `Witness49BgCert` (0.8 GB base RSS), switch `forceNatOpt`/`forceIntOpt` to `beq`-based forcing (`n == 0` / `z == 0`), and certify `inChebTube_W43_49`, `inChebTube_bgDensity49`, and `twoArrayMarginalEnergy_49_ge` (`>= 3957655 / 1000000`).
2. Add `Probe2RealEnclosure` (real-space `probe1Density` and `probe2Density` half-cell 12-moment and `L^1` bounds on `N_sub = 264`, `hh = 1/250`).
3. Add `DyadicIntervalEnclosure` and `UnconditionalPrimeGap242` (Fubini swap + 12-moment `P_2` active-tree upper bound via 2D Kronecker `Nat.mul` correlations, proving `DHL 49 2` and `BoundedPrimeGapAtMost 1 242`), drop unused bundled weaker claims per review rules, and run full submission gates.
