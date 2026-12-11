# `TruthMines.YangMillsMassGapBarriers`

Pure-kernel Lean 4 formalization of renormalization-group scaling laws, non-weakening transfer-matrix
reductions, and structural obstructions governing four-dimensional lattice-to-continuum **Yang–Mills
Existence and Mass Gap** (`yang-mills-mass-gap`).

## Module Summary

- **`AsymptoticFreedomScalingLaw.lean`**: Uses Wilson's `SU(N)` coupling convention `β = 2 N / g₀²`
  and two-loop spacing `a(β) = Λ_L⁻¹ (2 N b₀ / β)^(-γ) exp(-β / (4 N b₀)) ∝ β^(+51/121) exp(-β / (4 N b₀))`
  (Berg and Clarke, Eq. (34)) consistently throughout. Proves universal cancellation
  `γ = b₁ / (2 b₀²) = 51 / 121`, unit physical mass `m_phys(β) = 1` when `Δ_lat = a`, the
  non-weakening equivalence `m_phys(β) = Δ_lat(β) / a(β) → m` iff
  `β^(-γ) exp(β / (4 N b₀)) Δ_lat(β) → m / (Λ_L (2 N b₀)^γ)`, divergence of the rescaled physical
  mass `m_phys(β) → +∞` under any sub-critical / polynomial / single-plaquette Bessel gap lower
  bound `Δ_lat(β) ≥ C β^(-k) exp(-α β)` (`α < 1 / (4 N b₀)`) together with vanishing `S₂ᶜ(β) → 0`
  whenever a separated correlator additionally obeys `|S₂ᶜ(β)| ≤ M exp(-m_phys(β) r)` at fixed
  `r > 0` with `β`-independent `M`, and gapless continuum collapse under super-critical exponential
  decay (`α > 1 / (4 N b₀)`).
- **`AxialGaugeBianchiObstruction.lean`**: Contrasts `d = 2` (`|P(Λ_L)| - β₁(Λ_L) = 0`, constructive
  `2 × 2` planar spanning-tree holonomy bijection) against `d = 4` (`|P(Λ_L)| - β₁(Λ_L) = 3 L⁴ + 4 L³`),
  proves the exact non-abelian 3-cube lattice Bianchi identity and codimension-1 hypersurface
  characterization `|Im(cubeFaceHolonomies)| = |G|⁵ < |G|⁶` (obstructing strictly positive
  single-plaquette product pushforwards), and shows that factorized periodic 4D torus cosine kernels
  `∏_{μ=0}^3 exp(2 β cos(x_μ - y_μ))` (`β ≠ 0`) violate both infinite-distance clustering and
  `SO(4)` rotational invariance.
- **`MayerPolymerPhaseBarrier.lean`**: Proves the scalar-interval minimax single-plaquette Mayer
  activity identity
  `min_{Z > 0} sup_{x ∈ [c₀, 1]} |exp(β x)/Z - 1| = (exp((1 - c₀) β) - 1) / (exp((1 - c₀) β) + 1)`,
  the exact scalar-interval equivalence `∃ Z > 0, M * sup_{x ∈ [c₀, 1]} |exp(β x)/Z - 1| < 1 ↔
  β < log((M + 1)/(M - 1)) / (1 - c₀)`, and the one-way `SU(N)` center-element obstruction (`N ≥ 2`)
  showing that for every `β ≥ log((M + 1)/(M - 1)) / (1 - cos(2π / N))` and every `Z > 0` there is an
  explicit `U ∈ SU(N)` violating the uniform (`L^∞`) single-plaquette bound
  `M |exp(β Re Tr(U)/N)/Z - 1| < 1`.
- **`OsterwalderSchraderContinuumReduction.lean`**: Proves the non-weakening equivalence between
  reflection-positive transfer-matrix contraction on `Ω⊥` and variance-normalized connected
  exponential clustering, scale-varying lattice-to-continuum persistence of separated non-triviality
  and physical mass gap `m₀ > 0`, 1D Ornstein–Uhlenbeck satisfaction of the two-time predicate
  `UVUncoupledContinuumPredicate`, and the exact equivalence
  `HasYangMillsUVScaling N Q ↔ IsNonTrivialSeparatedQFT Q` (`N ≥ 2`) for the cited 4D Wightman QFT
  specification in `ClayStatement.lean` (`10.5281/zenodo.24907764`).
- **`Questions.lean`**: Registers the four settled `@[open_question, search_keys ...]` theorem
  packages for `yang-mills-mass-gap`.
