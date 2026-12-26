# Singularity Strength, Coriolis Cancellation, and Critical Precession Threshold for Twisted Self-Similar Four-Dimensional Einstein Vacuum Horizons

This package formalizes and proves `Claim.twisted_self_similar_singularity_classification`,
resolving and sharpening the unproved singularity-strength assertions of
**Yakov Shlapentokh-Rothman** along the past light cone / Cauchy-horizon generators of
four-dimensional pure Einstein vacuum (`Ric(g) = 0`, `LorentzianMetric.IsVacuum`) twisted
self-similar naked-singularity interiors:

* **Shlapentokh-Rothman**, *Naked Singularities for the Einstein Vacuum Equations: The Interior
  Solution* ([`arXiv:2204.09891`](https://arxiv.org/abs/2204.09891), Remark 1.3 & Footnote 4,
  p. 7);
* **Shlapentokh-Rothman**, *Twisted Self-Similarity and the Einstein Vacuum Equations*, *Commun.
  Math. Phys.* **401**(2) (2023), 2269–2325 ([`arXiv:2205.11715`](https://arxiv.org/abs/2205.11715),
  §1.2 & Definition 5.1 eq. `(111)`, p. 2299);
* **Shlapentokh-Rothman**, *Weak cosmic censorship, trapped surfaces, and naked singularities for
  the Einstein vacuum equations*, *C. R. Mécanique* **353** (2025), 379–410
  ([`10.5802/crmeca.284`](https://doi.org/10.5802/crmeca.284), §4.1 p. 398 & eq. `(4.3)` p. 400).

## Main Mathematical Results

1. **Native 4D Pure-Vacuum (`g.IsVacuum`) Twisted Self-Similar Spacetime Family and Sharp Critical
   Precession Trichotomy at `|Ω| = 2 |σ| √(1 - σ²)`:**
   For every normalized shear amplitude `σ ∈ (-1, 1) \ {0}` and twist precession rate `Ω ∈ ℝ`, we
   construct a globally smooth time-oriented 4D pure Einstein vacuum spacetime `(Vec4, g, T)` on
   `TruthMines.Core.Geometry.Lorentzian` (`g.IsVacuum`, `PseudoRiemannianMetric.lieMetric K = 2 g`,
   global eikonal irrotational contracting null geodesic congruence `L` ruling the smooth level-set
   null hypersurface `H₀ = {Φ = 0}` on which `K` is tangent and strictly spacelike off the central
   generator whenever `|Ω| ≠ 2 |σ|`) whose maximal future-incomplete central null generator `γ`
   (`geodesicTimeDomain = (-∞, 1)`) always exhibits parallel-screen tidal Riemann blow-up,
   divergent affine shear `∫₀¹ √shearSquared dt = ∞`, and Tipler-strong intrinsic screen area
   crushing `jacobiAreaSq → 0`, while its orthogonal native 4D `Jacobi.IsJacobiOn` fields split at
   `|Ω| = 2 |σ| √(1 - σ²)` into subcritical norm blow-up (`g(V, V) → +∞`), critical uniform
   boundedness with a strictly positive finite limit (`g(V, V) → L_lim > 0`), and supercritical
   universal Coriolis collapse (`g(V, V) → 0` for all orthogonal Jacobi fields).

2. **Global Round-`S²` Seed Dichotomy, Three-Circle Topological Obstruction, and Closed-Form
   Strictly `κ`-Self-Similar Realizations Across All Three Regimes:**
   On the canonical unit round two-sphere `S² ⊂ ℝ³`:
   - Smooth pure-azimuthal vector fields `B(x) = Ω₀(x₃) (e₃ × x)` never solve `eq. (111)` with
     `W₀ > 0`;
   - Every smooth solution `(B, W₀)` of `eq. (111)` with `2 + div_{S²} B > 0` and `W₀ > 0`
     (without any symmetry assumption) obeys the exact tangential Raychaudhuri identity, has
     uniformly finite generator affine duration, and by 3D spherical-shell Liouville–Pliss
     compactness admits at least one generator `θ̇_* = -B(θ_*)` with divergent affine shear
     integral `(1/2) ∫₀^∞ |S_B(θ_*(τ))|_{S²} dτ = +∞`;
   - Every smooth axisymmetric seed with strictly negative principal cone expansions
     (`|S_B|² < 2 (2 + D_B)²`) has polar attractors `D_B(±e₃) = 4 W₀(±e₃) > 0` with open polar
     basins of convergent affine shear, maps every invariant latitude circle `z₀ ∈ (-1, 1)`
     (`f(z₀) = 0`) onto Part I's parameters `(σ_eff, Ω_eff)` satisfying
     `Ω_eff² - 4 σ_eff² (1 - σ_eff²) = 32 W₀ (2 W₀ - D₀) / (2 + D₀)²` (`D₀ = -(1 - z₀²) f'(z₀)`),
     and whenever `f` has at most two zeros in `(-1, 1)`, forces every invariant latitude circle
     into the supercritical Coriolis Jacobi-collapse regime `|Ω_eff| > 2 |σ_eff| √(1 - σ_eff²)`;
   - Explicit smooth strictly `κ`-self-similar (`W₀ ≡ κ`) degree-`5` odd polynomial families on
     `S²` realize single-equator supercritical Coriolis collapse (`0 < κ ≤ 1/100`, where no
     generator anywhere on `S²` has blowing-up screen Jacobi fields), three-circle critical
     balance, and three-circle subcritical tidal blow-up.

## Module Layout

* `Statement.lean`: Formal specification of `TwistedSelfSimilarVacuumSpacetime4`, round-`S²`
  tangential vacuum constraint `IsTwistedSelfSimilarSphereSeed`, and
  `Claim.twisted_self_similar_singularity_classification`.
* `BrinkmannVacuum.lean`: Global smooth Brinkmann half-space chart on `Vec4`, explicit Lorentzian
  metric, inverse, time orientation, Levi-Civita connection symbols, and `g.IsVacuum` proof.
* `CentralGeodesicJacobi.lean`: Maximal future-incomplete central null generator, parallel
  orthonormal screen frame, tidal Frobenius blow-up, eikonal congruence expansion/shear, and
  reduction of native 4D `IsOrthogonalJacobiOn` and `jacobiAreaSq` to 2D screen Jacobi equations.
* `TwistedHomothetyThreshold.lean`: Twisted self-similar screen shape `B_aff`, intrinsic homothety
  `lieMetric K = 2 g`, spacelikeness on `H₀`, Darboux/rotating-frame factorization, universal
  Tipler crushing, and the sharp precession trichotomy at `|Ω| = 2 |σ| √(1 - σ²)`.
* `SphereSeedDynamics.lean`: Intrinsic round-`S²` calculus, tangential Raychaudhuri identity, and
  3D spherical-shell Liouville–Pliss existence of an infinite-shear generator.
* `AxisymmetricSphereWitnesses.lean`: Axisymmetric `S²` identities, pure-azimuthal no-go, polar
  sink basins, Penrose-limit threshold identity, three-circle obstruction, and closed-form strictly
  `κ`-self-similar realizations across all three precession regimes.
* `Solution.lean`: Assembly of `public theorem twisted_self_similar_singularity_classification`.
