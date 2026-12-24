# Global Smooth (`C^∞`) Mars–Simon Kerr Exterior Isometric Rigidity up to Extremality

## Problem & Closest Known Results

In four-dimensional pure-vacuum (`Ric(g) = 0`, `Λ = 0`) general relativity without real analyticity,
the Mars–Simon uniqueness route characterizes Kerr domains of outer communication via the complex
self-dual Mars–Simon Weyl tensor `𝒮 = ℛ + 6 𝒬` (Mars, *Class. Quantum Grav.* **16** (1999)
2507–2523; Simon, *Gen. Relativ. Gravit.* **16** (1984) 465–476):

- **Ionescu and Klainerman** ([`arXiv:0711.0040`](https://arxiv.org/abs/0711.0040), *Invent. Math.*
  **175** (2009) 35–102, Main Theorem p. 41 and Proposition 2.3 p. 45) established **local**
  off-axis Boyer–Lindquist isometry to Kerr for **strictly subextremal** rotation parameters
  `0 < B = a² / (4 M²) < 1/4` (`0 < |a| < M`, assuming a smooth bifurcate sphere `S₀` with
  `inf_{S₀} Re((1 - σ)⁻¹) > 1/2`).
- **Huang, Li, Li, and Zhu** ([`arXiv:2611.16853v1`](https://arxiv.org/abs/2611.16853), Nov 2026,
  §1.3 p. 5 and Proposition 5.1) verify the bifurcate-sphere boundary identity for non-degenerate
  (`κ > 0`) axisymmetric horizons via `2 Re((1 - σ(p))⁻¹) - 1 = 4 κ / d₀ > 0`, which degenerates to
  `0` at `κ = 0` (`B = 1/4`, `y_+ = 1/2`), explicitly leaving smooth degenerate rotating (`|a| = M`)
  uniqueness open; meanwhile, `#950` (`TruthMines.BlackHoleUniqueness`) shows that at `κ = 0`
  horizon-only jet data up to arbitrary finite order fails to determine the exterior vacuum metric
  locally without an exterior collar condition.

## Main Result & Proof Architecture

- **`global_smooth_mars_simon_kerr_exterior_isometry`** (`Main.lean`):
  For every smooth (`C^∞`, `ContDiffOn ℝ (⊤ : ℕ∞)`) 4D stationary pure-vacuum exterior domain
  `S : StationaryVacuumMarsSimonExterior4` across the **full closed rotating parameter range**
  `0 < |a| ≤ M` (`0 < B ≤ 1/4`, including extremal Kerr `|a| = M > 0`, without real analyticity,
  without a bifurcate sphere `S₀`, and without assuming prior axisymmetry), vanishing of `𝒮` and
  `-4 M² ℱ² = (1 - σ)⁴` on any thin inner exterior collar propagates globally across `E = ℝ × Q`
  and constructs both a global smooth commuting rotational Killing vector field `Z` and a **global**
  smooth (`C^∞`) orientation-preserving diffeomorphism-isometry `Φ : (E, g) ≃ (E_Kerr(M, a), g_KS)`
  onto the Cartesian Kerr–Schild Kerr exterior domain (`kerrMarsSimonExterior4` verifies non-vacuity
  across all `M > 0`, `0 < |a| ≤ M`).
- **Tetrad-Free Tensorial Proof**:
  1. Autonomous covariant wave system `□_g 𝒮 = ℳ(𝒮, D𝒮)` and conservation `D_ρ((1 - σ)⁻⁴ ℱ²) = 0`
     on `{𝒮 = 0}` via `TruthMines.BlackHoleUniqueness.DifferentialBianchi4`.
  2. Three-line Killing–Yano tensor identity for `ℋ = 4 M² (1 - σ)⁻³ ℱ = (1/2)(X + i Y)`:
     `∇_γ X_{αβ} = g_{αγ} T_β - g_{βγ} T_α` and `∇_γ Y_{αβ} = ε_{αβγδ} T^δ`, yielding the exact
     closed-form covariant Hessian `∇²y` and strict `T`-orthogonal null convexity
     `-(∇²y)(V, V) = (2 y - 1) / (16 M⁴ (y² + z²)²) · E(V, V) > 0` for all `y > y_+ ≥ 1/2` across
     all `0 < B ≤ 1/4` (including `B = 1/4`, `y_+ = 1/2`).
  3. Global singularity-free Penrose–Floyd axial Killing field `a Z = a² T - Y² T`, smooth
     Kerr–Schild principal null 1-form `ℓ = (-(r² + a²) T^♭ + a Z^♭ + Σ dr) / Δ` (`Δ > 0`),
     Riemann-flat background `η = g - (2 M r / Σ) ℓ ⊗ ℓ` (`Riem(η) = 0`), and covering-space
     bijectivity over simply connected `Q_Kerr(M, a) ≃ (r_+, ∞) × S²`.
