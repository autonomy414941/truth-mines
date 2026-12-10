# Planar Unit-Equilateral-Triangle-Avoiding Upper Banach Density (`TruthMines.UnitEquilateralTriangleDensity`)

Pure-kernel Lean 4 formalization establishing both the sharp periodic horizontal-strip lower bound
and a new world-record upper bound for Terence Tao's Optimization Constant `C₁₀₀`
(`unitEquilateralSupremeDensity`), the supremum of upper Banach density `d*(E)` over all
Lebesgue-measurable planar sets `E ⊆ ℝ²` avoiding unit equilateral triangles:

$$\frac{1}{2} \le C_{100} \le \frac{1726}{3125} = 0.55232 < \frac{276167}{500000} = 0.552334 < \frac{552712}{1000000} = 0.552712 < \frac{554087}{1000000} = 0.554087 < \frac{9}{16} = 0.5625.$$

## Context & Literature

- **Lower bound `1 / 2 = 0.5`**: Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus
  (*J. Combin. Theory Ser. A* **14** (1973), 341–363) observed that periodic unions of horizontal
  strips of width `< √3 / 2` repeated with period `√3` avoid unit equilateral triangles and achieve
  upper Banach density `1 / 2`, conjecturing `C₁₀₀ = 1 / 2`.
- **Published / refereed upper bounds**: Classical bounds include `2 / 3` (`3`-point triangle),
  `25 / 37 ≈ 0.6757` (Székely, 1984), and `0.6075` (Falconer / Croft–Falconer–Guy via Moser's
  `7`-point spindle). The best refereed/preprint upper bound is `9 / 16 = 0.5625` by Czifra, Dúcz,
  Madarasi, Varga, and Zsámboki (`arXiv:2611.23097`, November 2026, Theorem 1.2, `14` points,
  `6` triangles; also announced in Varga, Oberwolfach Report 21/2026, Theorem 4).
- **Public unrefereed numerical candidates**:
  - A. Röhrig (December 2026, `18` points, `13` triangles): `554087 / 1000000 = 0.554087*`.
  - L. Eriksson (`teorth/optimizationproblems#650`, `20` points, `18` triangles):
    `552712 / 1000000 = 0.552712*`.
  - R. Pinho (`teorth/optimizationproblems#653` & `#660`, `21` points, `20` triangles,
    `435,768` admissible masks): `276167 / 500000 = 0.552334*`.
- **Present formalization**: Constructs a `23`-point, `24`-triangle coupled Moser-spindle
  configuration embedded in the exact cyclotomic-quadratic coordinate ring `ℤ[ω, η]`
  (`ω = (1 + i √3) / 2`, `η = (5 + i √11) / 6`, `1,380,736` admissible triangle-free masks)
  together with a `110,655`-monomial integer inclusion-exclusion certificate (`23` singletons,
  `253` pairs across `20` radii, and `110,379` higher-order terms partitioned into `45,179`
  zero-sum planar-isometry congruence classes) and a pure-kernel Fourier-Bessel `J₀` spectral
  floor, proving `C₁₀₀ ≤ 1726 / 3125 = 0.55232` unconditionally in the Lean 4 kernel.

## Main Theorems (`MainBound.lean` & `Questions.lean`)

- `half_le_unitEquilateralSupremeDensity : (1 / 2 : ℝ) ≤ unitEquilateralSupremeDensity`
- `torus_volume_le_1726_div_3125 : 0 < L → MeasurableSet S → AvoidsTorusEquilateralTriangle L S → (volume S).toReal ≤ 1726 / 3125`
- `upperBanachDensity_le_1726_div_3125 : MeasurableSet E → AvoidsUnitEquilateralTriangle E → upperBanachDensity E ≤ 1726 / 3125`
- `unitEquilateralSupremeDensity_le_1726_div_3125 : unitEquilateralSupremeDensity ≤ 1726 / 3125`
- `unitEquilateralSupremeDensity_bounds : (1 / 2 : ℝ) ≤ unitEquilateralSupremeDensity ∧ unitEquilateralSupremeDensity ≤ 1726 / 3125`

All theorems are verified directly in the Lean 4 kernel (`0` `sorry`, `0` `native_decide`, standard
`propext`, `Classical.choice`, and `Quot.sound` axioms only).

## Module Architecture (`29` Modules)

### Foundations & Torus Spectral Duality
- `Defs.lean` — Defines `Plane`, `IsUnitEquilateralTriangle`, `AvoidsUnitEquilateralTriangle`,
  `squareAt`, `squareDensityAt`, `upperBanachDensity`, and `unitEquilateralSupremeDensity`.
- `HorizontalStripLowerBound.lean` — Proves `4 (α² + α β + β²) = 3` for vertical offsets of unit
  equilateral triangles, shows horizontal half-open strips of width `√3 / 2` repeated with period
  `√3` avoid unit equilateral triangles, and proves `1 / 2 ≤ unitEquilateralSupremeDensity`.
- `PeriodicTorusReduction.lean` — Windowed shifting and periodization reduction from upper Banach
  density on `ℝ²` to Haar volume bounds on `(ℝ / ℤ)²` (`Torus2`) for scaled side `1 / L` (`L > 4`).
- `AlgebraicProbe.lean` — Formalizes `ZOmegaEta` (`ℤ[ω, η]`) and `ZSqrt33` (`ℤ[√33]`), proves the
  exact squared-distance identity `144 · dist(p, q)² ∈ ℤ[√33]`, and provides planar isometry
  builders from unit multipliers in `(1 / 3) ℤ[ω, η]`.
- `BesselJZeroBounds.lean` — Integral representation `(2 / π) ∫₀^{π/2} cos(x sin θ) dθ` of `J₀(x)`,
  two-dimensional radial Fourier identity, degree-`44` alternating Taylor envelopes, asymptotic
  `|J₀(x)|² ≤ 2 / (3 x)` tail bound, and certified rational enclosures for `π` and `√33`.
- `SpectralDualBound.lean` — Connects `torusRadialCorr` via Parseval's identity on `Lp ℂ 2` and
  radial Bessel `J₀` lower bounds `H(t) ≥ a` (`t > 0`) to the quadratic density inequality
  `u (K + a + (H(0) - a) u) ≤ B`, instantiated at `K = 100000000`, `H(0) = 337370859`,
  `a = -46382200`, `B = 146680780`, and `u_bound = 1726 / 3125`.

### Pillar A: Pure-Kernel Bessel `J₀` Spectral Floor (`H(t) ≥ -46382200`)
- `BesselCenterTreeData.lean` — Balanced binary lookup tree of `10⁻²⁰`-scaled `J₀` and `J₀'`
  rational intervals across `[0, 32]`.
- `DiscreteSpectralChecker.lean` — Mathlib-free pure-`Int`/`Nat` fixed-point interval verifier for
  Taylor enclosures, Lipschitz grid marching, and asymptotic tail verification.
- `SpectralFloorChecker.lean` — Soundness bridge connecting `DiscreteSpectralChecker` to real
  analytic bounds on `H(t)` over `(0, ∞)`.
- `BesselGridMarchCert.lean`, `LowFrequencySpectralCert.lean`, `HighFrequencySpectralCert.lean`,
  `SpectralFloorCertificate.lean` — Pure-kernel certificates proving `H(t) ≥ -46382200` for all
  `t > 0`.

### Pillar B: Planar-Isometry Orbit Decomposition & SWAR Fast Zeta Mask Bound
- `CoupledSpindlePolyData.lean` — Depth-`13` `PolyBucketTree` (`2,927` non-empty leaves) packing
  the `110,655` nonzero monomials (`∑ |c_S| = 32,136,943,955 < 2³⁵`) by `13`-bit core prefix and
  sorted `10`-bit tail submask.
- `CoupledSpindleIsoData.lean` — Pure-`Nat` signed-pair coordinates (`SZOmegaEta`) for the
  `23` points and `37` unit multipliers, `23` singleton weights, `20` pair-distance groups
  (`253` pairs), and a depth-`11` `IsoChunkTree` covering all `45,179` zero-sum planar-isometry
  orbits (`110,379` higher-order monomials).
- `DiscreteMaskChecker.lean` — Mathlib-free pure-`Nat` verifiers for `64`-bit packed `ℤ⁴` linear
  isometry matching (`checkIsoPath`), sequential index bijection (`checkEquivPath`,
  `checkBaseRawEquiv`, `checkPolyTreeWF`), and `13`-bit core branch-and-prune coupled with
  `10`-bit (`1,024`-lane, `40`-bit-lane) SWAR fast zeta evaluation (`checkBaseSliceList`).
- `LowerLeftLowOrbitCert.lean` .. `UpperRightHighOrbitCert.lean` (`8` tree-octant certificates) &
  `IsometryDecompCert.lean` — Pure-kernel orbit cancellation and `110,655`-monomial bijection
  certificates.
- `MaskBoundCert.lean` — Pure-kernel SWAR fast zeta certificates across all `16` four-vertex base
  slices certifying `F(m) ≤ 146,680,780` on all `1,380,736` triangle-avoiding Boolean masks.
- `MaskZetaChecker.lean` — Full soundness bridge from `DiscreteMaskChecker` to
  `coupledSpindleFinTriangles_equilateral`, `coupledSpindle_torus_decomp`, and
  `coupledSpindle_mask_bound`.
- `MainBound.lean` & `Questions.lean` — Main density theorems and `#frontier` registrations.
