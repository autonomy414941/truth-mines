# `TruthMines.YangMillsMassGapBarriers`

Pure-kernel Lean 4 formalization of renormalization-group scaling laws, non-weakening transfer-matrix
reductions, and structural obstructions governing four-dimensional lattice-to-continuum **Yang–Mills
Existence and Mass Gap** (`yang-mills-mass-gap`).

## Module Summary

- **`AsymptoticFreedomScalingLaw.lean`**: Proves universal cancellation of the dual Coxeter number in
  the two-loop pure Yang–Mills power-law exponent `γ = b₁ / (2 b₀²) = 51 / 121`, the non-weakening
  equivalence `m_phys(β) = Δ_lat(β) / a(β) → m` iff `β^γ exp(β / (2 b₀)) Δ_lat(β) → m / Λ_L`,
  divergence `m_phys(β) → +∞` with complete collapse of separated connected two-point correlators
  under any sub-critical / polynomial / single-plaquette Bessel gap lower bound
  `Δ_lat(β) ≥ C β^(-k) exp(-α β)` (`α < 1 / (2 b₀)`), and gapless continuum collapse under
  super-critical exponential decay (`α > 1 / (2 b₀)`).
- **`AxialGaugeBianchiObstruction.lean`**: Contrasts `d = 2` (`|P(Λ_L)| - β₁(Λ_L) = 0`, constructive
  `2 × 2` planar spanning-tree holonomy bijection) against `d = 4` (`|P(Λ_L)| - β₁(Λ_L) = 3 L⁴ + 4 L³`),
  proves the exact non-abelian 3-cube lattice Bianchi identity and codimension-1 hypersurface
  characterization `|Im(cubeFaceHolonomies)| = |G|⁵ < |G|⁶` (obstructing strictly positive
  single-plaquette product pushforwards), and shows that factorized periodic 4D torus cosine kernels
  `∏_{μ=0}^3 exp(2 β cos(x_μ - y_μ))` (`β ≠ 0`) violate both infinite-distance clustering and
  `SO(4)` rotational invariance.
- **`MayerPolymerPhaseBarrier.lean`**: Proves the universal minimax Mayer activity identity
  `min_{Z > 0} max_{x ∈ [c₀, 1]} |exp(β x)/Z - 1| = (exp((1 - c₀) β) - 1) / (exp((1 - c₀) β) + 1)`,
  the exact polymer contraction equivalence `β < log((M + 1)/(M - 1)) / (1 - c₀)`, and explicit
  `SU(N)` center-element breakdown (`N ≥ 2`) at finite coupling for unblocked high-temperature
  polymer and lattice-animal expansions.
- **`OsterwalderSchraderContinuumReduction.lean`**: Proves the non-weakening equivalence between
  reflection-positive transfer-matrix contraction on `Ω⊥` and variance-normalized connected
  exponential clustering, scale-varying lattice-to-continuum persistence of separated non-triviality
  and physical mass gap `m₀ > 0`, and gauge-group blindness of UV-uncoupled continuum existence
  predicates via the scalar Ornstein–Uhlenbeck positive-definite kernel.
- **`Questions.lean`**: Registers the four settled `@[open_question, search_keys ...]` theorem
  packages for `yang-mills-mass-gap`.
