# Non-Quasianalytic Pure-Vacuum Killing Rigidity Across Trapped 5D Black-Ring Ergoregion Pockets

Formal specification (`Statement.lean`) of smooth (`C^∞`, non-analytic) five-dimensional stationary
pure-vacuum (`Ric(g) = 0`) local Killing-circle continuation across zero-energy-trapped black-ring
ergoregion pockets `P ≅ D² × 𝕋² ⊂ (ℝ² \ {0}) × (ℝ² \ {0}) ⊂ ℝ⁴`.

## Overview and Mathematical Delta

On subextremal doubly-spinning Pomeransky–Sen'kov black rings (`https://arxiv.org/abs/hep-th/0612005`,
`https://arxiv.org/abs/0812.0235`) near the lower extremal branch — exemplified by the certified
rational reference configuration `(ν, λ) = (1/25, 1001/2500)` (`referenceTrappedPS`, `trappedPSPocket`)
around `(ξ, η) = (-21/100, -351/100)` strictly outside the outer event horizon
`η_+ = (-1001 + √2001) / 200 ≈ -4.7813` — the outer ergoregion `{g₀(T, T) > 0}` encloses toroidal
pockets `D² × 𝕋²` whose core `pocketCore` permanently traps non-constant `T`-orthogonal
(`E = -g₀(T, γ') = 0`) null geodesics for all affine parameters `s ∈ ℝ`
(`IsTrappedErgoregionObstruction`). Because `d²/ds² f(γ(s)) ≤ 0` cannot hold strictly negatively
along a bounded trajectory complete in `s ∈ ℝ`, **no smooth strictly `T`-null-convex function exists
across the pocket** (and the inward `T`-null-convex sweep depth into the pocket is zero), defeating
pseudoconvex Carleman sweeps (`https://arxiv.org/abs/1108.3575`, `https://arxiv.org/abs/1501.01587`,
`https://arxiv.org/abs/2612.32747`, `https://arxiv.org/abs/2609.23872`).

`Claim.curvatureGrowthPocketRigidity` (depending only on the minimal continuation hypotheses
`IsPocketContinuationReference`) and `Claim.nonQuasianalyticLogFactorialRigidity` (certifying both
`IsPocketContinuationReference trappedPSPocket` and `IsTrappedErgoregionObstruction trappedPSPocket`)
establish that pure-vacuum Einstein gravity (`Ric(g) = 0`) forces smooth continuation of every
`C⁴`-nearby `T`-commuting `2π`-periodic collar Killing circle `F` across `pocketDomain` whenever the
Levi-Civita covariant Riemann curvature derivatives `∇^l Rm(g)` satisfy `CurvatureGrowthDivergence`:
`∑_{m ≥ 2} 1 / (m · B_m(g)^{2/3}) = ∞` with `|∇^l Rm(g)| ≤ l! · (B_l)^l`. In particular
(`LogFactorialCurvatureBound`), continuation holds whenever
`‖∇^m Rm(g)‖_{L^∞} ≤ C · A^m · m! · (log (e + m))^{p m}` for any `p ≤ 3 / 2`, including the
genuinely Denjoy–Carleman non-quasianalytic window `1 < p ≤ 3 / 2` where
`∑_{m ≥ 2} 1 / (m · (log (e + m))^p) < ∞` converges.

## Prior-Art Comparison

- **`TruthMines.Results.LogarithmicWaveContinuation`** (`https://hexagonmath.org/pdf/2612.08665v1`):
  Establishes unique continuation for abstract linear `𝕋²` periodic wave-transport systems at the
  logarithmic exponent `3/2`. The present module (1) handles a **3-dimensional** transverse torus
  `𝕋³` (`S¹_η × 𝕋²_{ϑ,z}`) with two positive-definite directions `(η, ϑ)` and indefinite `z`,
  (2) proves the geometric reduction from the quasilinear 5D stationary vacuum Einstein system and
  a gauge-perturbed collar circle action to a periodic slab without cutoff contamination of intrinsic
  covariant curvature bounds `|∇^l Rm| ≤ l! B_l^l` (including arbitrary monotone `B_l` with staircase
  jumps), and (3) certifies an explicit off-axis zero-energy-trapped Pomeransky–Sen'kov pocket.
- **L. Robbiano and C. Zuily** (*Commun. PDE* **23** (1998), 459–495), **D. Tataru** (*Commun. PDE*
  **20** (1995), 855–884), **C. Laurent and M. Léautaud** (`https://arxiv.org/abs/2307.02155`), and
  **C. Laurent and K. Loyola** (`https://arxiv.org/abs/2407.02866`): Require real-analyticity of the
  principal symbol in the partial/time variable, whereas here `g` is non-analytic (`C^∞` in `C_p`,
  `1 < p ≤ 3/2`) and solves a quasilinear system where **G. Métivier** (*Invent. Math.* **112**
  (1993), 217–222) disproved general nonlinear Holmgren uniqueness.
- **S. Hollands, A. Ishibashi, and R. M. Wald** (`https://arxiv.org/abs/gr-qc/0605106`): Assumes
  real-analyticity (`C^ω`).
- **A. D. Ionescu and S. Klainerman** (`https://arxiv.org/abs/1108.3575`,
  `https://arxiv.org/abs/1501.01587`), **S. Alexakis** (`https://arxiv.org/abs/2612.32747`), and
  **A. F. Radu** (`https://arxiv.org/abs/2609.23872`): Require strict `T`-null-convexity /
  nontrapping, ruled out on `trappedPSPocket` by `IsTrappedErgoregionObstruction`.

## Lean Formalization Blueprint (`Solution.lean`)

1. **Certified Rational Pomeransky–Sen'kov Witness (`TrappedPSWitness.lean`)**:
   - Prove `IsPocketContinuationReference trappedPSPocket` (`c₁ = -21/100, c₂ = -351/100`,
     `r₁ = 3/20 < r₂ = 17/100 < r₃ = 19/100`, `Z₀ = 2 ∂_ψ + ∂_φ`) via rational Bernstein positivity
     of `G(ξ) > 0`, `-G(η) > 0`, `H(ξ, η) > 0`, `-H(η, ξ) > 0`, and `4 B_p - 4 J_p - A_p > 0`
     (`lorentzian_span`), plus `Coordinate.ricci_eq_zero_of_dense_chart_pullback` (`vacuum_g₀`).
   - Prove `IsTrappedErgoregionObstruction trappedPSPocket` via Durkee's separated potential
     `W_q(ξ, η)` (`q = -5051/2000` or integer ratio `q = -48/19`) on the axis-aligned rectangle
     `[-26/100, -16/100] × [-363/100, -339/100]` (corner radius `√((1/20)² + (3/25)²) = 13/100 < 3/20`):
     `W_q(-21/100, -351/100) < 0` while 1D Bernstein certificates give `W_q > 0` on all 4 edges,
     yielding bounded momenta and affine completeness inside `pocketCore`.
2. **Ambient Straightening, Buffer Annulus & Periodic Flat-Slice Sweep (`PeriodicBoxSweep.lean`)**:
   - Straighten `F` in ambient Cartesian `ℝ⁵` without `𝕋²` branch cuts via
     `Φ(p) = (1 / 2π) ∫_0^{2π} F_{0,-θ}(F_θ(p)) dθ`, bootstrapping `flowGen F` to `C⁵`-closeness via
     `∇² Z = Rm · Z` (`TruthMines/Core/Geometry/Lorentzian/KillingTransport/`).
   - Separate the target pocket `B(ρ₂)` (`r₂ < ρ₂ < ρ'₂ < (r₂ + 2 r₃)/3`) from any outer periodic
     closure by an untouched pure-vacuum `∂_z`-invariant buffer annulus `ρ₂ < r < ρ'₂` and choose
     normal slab width `b_* ≪ ρ'₂ - ρ₂` so normal geodesics intersecting `B(ρ₂)` never leave pure
     `g`-vacuum (`CurvatureGrowthDivergence` is never contaminated by cutoffs).
   - Sweep across `B(ρ₂)` by `F`-invariant flat-coordinate slices `Σ_σ = {ξ̄ = σ} ≅ S¹_η × 𝕋²_{ϑ,z}`
     (uniformly nondegenerate everywhere including `r = 0`, avoiding `π₁(D² × 𝕋²)` Killing-transport
     monodromy), propagating `C⁴`-closeness and `lorentzian_span` via Gronwall stability.
3. **Homogeneous Parallel-Frame Cartan–Bianchi `𝕋³` Carleman Step (`ShortSlabCarleman.lean`)**:
   - Reuse `TruthMines/Core/Geometry/Lorentzian/CurvatureWaveAlgebra.lean` and `GaussianNormal/` on
     `[-b_*, b_*] × 𝕋³` to obtain the homogeneous parallel-frame system for
     `(u, v) = (∂_z(e, Γ), ∂_z ℛ)` with `a^{AB}` positive definite on `(η, ϑ)`.
   - Pair `e^{τ Φ} (∂_s² + ∂_i(a^{ij} ∂_j)) e^{-τ Φ} w` against both `(2 ω ∂_s - κ) w` and an
     `O(τ)` multiplier `-K τ w` so the indefinite `a^{zz}` term stays `O(τ) ‖∂_z w‖²`, splitting
     cleanly via `P_{N_j}` without `[P_{N_j}, a^{ij}]` commutators and recovering `‖∂_z v‖_{L²}` via
     `N_j ‖v‖_{L²} + ‖(1 - P_{N_j}) ∂_z v‖_{L²}` at capped step `h_j = min(b_* / 40, c_* (L_j / N_j)^{2/3})`.
4. **Good-Scale Filtering & Multivariate Cauchy Majorant Cascade (`CurvatureMajorantCascade.lean`)**:
   - Multivariate Cauchy majorant induction along the normal Jacobi and parallel-frame ODEs bounds
     `‖∂_z^m ℛ‖_{L^∞} ≤ m! (C₁ B_m)^m` inside the pure-vacuum buffer.
   - Filter dyadic scales `L_j = 2^j` into good scales `B_{m_j} ≤ e^{δ L_j}` (`δ = 1/1000`); bad
     scales contribute a convergent sum `∑_{bad} h_j < ∞`, so `∑_{good} h_j = ∞` persists and
     descending induction propagates `H¹` smallness across skipped scales (`L_{j₁} ≥ 2 L_{j₂}`),
     forcing `∂_z F ≡ 0` across `B(ρ₂)` and yielding `F_ext` on `W_pocket`.
