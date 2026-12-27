/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.EinsteinTensor
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem

/-!
# Scale-Invariant Weyl Spectral Rigidity, Horizon-Stability Trichotomy, Almost-Kähler Twistor Equivalence, and Small-Hole Degeneration Rigidity for Static de Sitter Triples (`Λ > 0`)

Intrinsic formal specification of four unconditional results on compact connected oriented smooth
three-dimensional static cosmological-vacuum triples `(M, g, V, Λ)` (`Λ > 0`, modeling the static
4D Einstein spacetime `(M × ℝ_t, -V² dt² + g)` with `Ric = Λ G` and non-degenerate Killing horizons
`∂M = {V = 0}`), formulated directly on Mathlib half-space 3-manifolds (`EuclideanHalfSpace 3`,
`𝓡∂ 3`) via `TruthMines.Core.Geometry.Lorentzian`:

1. **Scale-Invariant LeBrun `W⁺` Spectral Rigidity & Strict Open Margin
   (`Claim.lebrunWeylSpectralRigidity`)**:
   On *any* compact connected oriented static `Λ`-vacuum triple with *arbitrary* horizon count and
   *arbitrary* (possibly unequal) horizon surface gravities, if the trace-free Ricci tensor
   `E = Ric_g - (2 Λ / 3) g` is nowhere zero and satisfies the scale-invariant eigenvalue-ratio
   pinching `lam₁(E) ≤ 4 lam₂(E)` everywhere, then `(M, g, V)` is globally `C^∞` isometric (up to a
   positive constant lapse rescaling `V ↦ c V`) to subextremal Schwarzschild–de Sitter, Static
   Nariai, or the orientable `ℤ₂` quotient `Nariai / ℤ₂`. Conversely, every member of those three
   families satisfies `E_p = μ(p) diag(-2, 1, 1)` with `μ(p) > 0` (`lam₁(E_p) < 4 lam₂(E_p)`
   strictly, uniformly down to `m → 0⁺`). This removes the non-scale-invariant norm bound
   `|E|_g² ≤ 2 Λ² / 3` of **L. Ambrozio** (*J. Differential Geom.* **107** (2017), Theorem B(ii),
   `arXiv:1503.03803`), which diverges as `|E|_g²|_{H_b} ~ (Λ² / 24) (Λ r_b² / 3)⁻² → +∞` on
   small-mass SdS, and extends closed-manifold `W⁺` rigidity (**A. Derdziński**, *Compositio Math.*
   **49** (1983); **C. LeBrun**, *Ann. Global Anal. Geom.* **48** (2015), *Ann. Math. Qué.* **45**
   (2021)) to unequal-gravity static triples without closed 4-manifold compactification.

2. **Universal Horizon-Stability & Topological Trichotomy `(N) / (U) / (S)`
   (`Claim.horizonStabilityAndTopologicalTrichotomy`)**:
   Via the static `T(u) = Hess_g u + (Λ / 3) u g - u E` divergence identity and rigidity of
   `ker T`, every compact connected oriented static `Λ`-vacuum triple bounded by `k ≥ 2` connected
   simply connected (spherical) horizons partitions into three mutually exclusive regimes governed
   by the horizon Jacobi quadratic form `J_H = -Δ_H + K_H - Λ`:
   - **`(N)` (Nariai)**: globally isometric (up to lapse scale) to Static Nariai (`k = 2`,
     principal Jacobi eigenvalue `0` on both horizons, `A(H_i) = 4 π / Λ`).
   - **`(U)` (Unique-Unstable-Horizon)**: not Static Nariai, *exact one* horizon is Jacobi
     non-strictly-stable (`μ₁(H_{i*}) ≤ 0`) while all other `k - 1` horizons satisfy `μ₁(H_i) > 0`;
     moreover `int(M)` contains *no* smooth closed embedded two-sided minimal surface, and `M` is
     automatically **simply connected (`SimplyConnectedSpace M`)** via finite universal-cover
     deck-lifting.
   - **`(S)` (Strictly-Stable-Horizons)**: *every* horizon satisfies `μ₁(H_i) > 0`, forcing
     `A(H_i) < 4 π / Λ` on every horizon (`A_b + A_c < 8 π / Λ` for `k = 2`), strictly separated
     from the entire subextremal Schwarzschild–de Sitter family (which lies in `(U)` and satisfies
     `A_b + A_c > 8 π / Λ`).

3. **Sharp Unequal-Gravity Almost-Kähler Twistor Equivalence & Conical-Symplectic Area Bound
   (`Claim.almostKahlerTwistorEquivalenceAndAreaBound`)**:
   On *any* compact connected oriented two-horizon static `Λ`-vacuum triple bounded by two
   connected simply connected horizons `∂M = H_b ⊔ H_c` (arbitrary `κ_b, κ_c > 0`, arbitrary
   `π₁(M)`):
   - There exists a **unique** canonical smooth `V⁻¹`-harmonic horizon twistor pair `(ψ, ξ)`
     (`ψ|_{H_b} = 0`, `ψ|_{H_c} = 1`, `∇_g ψ = V ξ`, `div_g ξ = 0` on all of `M`).
   - Whenever `ξ` is nowhere zero on `M`, `M` is smoothly diffeomorphic to the standard spherical
     shell `S² × [0, 1]` and satisfies the symmetry-free scale-invariant horizon-area upper bound
     `(κ_b A_b + κ_c A_c) / (κ_b + κ_c) ≤ 4 π / Λ` (improving Ambrozio's `≤ 12 π / Λ` positivity
     bound by a factor of `3`, with equality iff Static Nariai).
   - **Exact Necessary-and-Sufficient Twistor Criterion** (free of Cauchy–Schwarz deficit for all
     `κ_b ≠ κ_c` via pointwise cancellation of `E(n, n)²` in the almost-Kähler Weitzenböck
     contraction): `(M, g, V)` is globally isometric (up to lapse scale) to subextremal
     Schwarzschild–de Sitter or Static Nariai **if and only if** `ξ(p) ≠ 0` and
     `E_p(ξ(p), ξ(p)) ≤ 0` for every `p ∈ M`.

4. **Punctured-Hemisphere Small-Hole Degeneration Rigidity
   (`Claim.puncturedHemisphereSmallHoleRigidity`)**:
   On the stereographic round de Sitter hemisphere `(B³₁, g_{dS, Λ}, V_{dS})` punctured at any
   interior point `p_*` (`‖p_*‖ < 1`), every smooth symmetric trace-free divergence-free solution
   `E` of the linearized static weighted Codazzi-with-drift Weyl system with nonzero monopole
   strength `c ≠ 0` at `p_*` and `ℓ = 1` Kazdan–Warner horizon orthogonality on `∂B³₁ = S²` forces
   `p_* = 0` (hemisphere Killing force-balance `∇V_{dS}(p_*) = 0`) and `E = c E_{linSdS, Λ}`
   globally (round-`S⁴` Weyl Weitzenböck rigidity), ruling out non-symmetric infinitesimal one-hole
   degenerations near the `m → 0⁺` end of **A. J. Fang** (`arXiv:2509.05789v1`, Conjecture 1.3)
   and contrasting with multi-hole (`N ≥ 3`) constructions of **P. G. LeFloch & L. Rozoy**
   (`arXiv:2611.31019v1`) and **S. McCormick** (`arXiv:2612.13691v1`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StaticDeSitterSpectralAndTwistorRigidity

open Set MeasureTheory Bundle
open scoped BigOperators ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

/-- Ambient 3D Euclidean model space `ℝ³`. -/
abbrev Euc3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Half-space 3-manifold topological model `ℝ³₊`. -/
abbrev HalfSpace3 : Type := EuclideanHalfSpace (2 + 1)

/-- Smooth half-space 3-manifold model with corners `𝓡∂ 3` (definitionally `𝓡∂ (2 + 1)`). -/
abbrev I3 : ModelWithCorners ℝ Euc3 HalfSpace3 := modelWithCornersEuclideanHalfSpace (2 + 1)

/-! ## 1. Intrinsic Compact Oriented Static `Λ`-Vacuum Triples on Half-Space 3-Manifolds -/

/-- Intrinsic Riemannian gradient vector field `∇_g f` obtained via `g.musical`. -/
def riemannianGrad {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
    [IsManifold I3 ∞ M] (g : PseudoRiemannianMetric I3 M) (f : M → ℝ) :
    PseudoRiemannianMetric.TangentField I3 M :=
  fun p => (g.musical p).symm (mfderiv I3 𝓘(ℝ, ℝ) f p).toLinearMap

/-- A compact connected oriented smooth 3-dimensional static `Λ`-vacuum triple `(M, g, V, Λ)`
modeled on `EuclideanHalfSpace 3` (`𝓡∂ 3`), with positive cosmological constant `Λ > 0`, smooth
positive-definite metric `g`, smooth Levi-Civita connection `cov`, smooth non-vanishing alternating
orientation 3-form `volForm`, and static potential `V` (`V > 0` in `int(M)`, `V = 0` and `∇_g V ≠ 0`
on the nonempty horizon boundary `∂M`) solving `V Ric_g = Hess_g V + Λ V g` and `Δ_g V = -Λ V`
globally up to `∂M`. -/
structure CompactOrientedStaticDeSitterTriple (M : Type*)
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M] where
  Λ : ℝ
  hΛ : 0 < Λ
  g : PseudoRiemannianMetric I3 M
  riemannian : ManifoldDivergence.IsRiemannian (m := 2) g
  cov : CovariantDerivative I3 Euc3 (TangentSpace I3 : M → Type _)
  cov_smooth : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Euc3 ∞ cov.toFun U
  cov_compatible : g.Compatible cov
  cov_torsionFree : cov.torsion = 0
  volForm : (p : M) → TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ
  volForm_smooth :
    ∀ (U : Set M), IsOpen U →
      ∀ (X Y Z : PseudoRiemannianMetric.TangentField I3 M),
        ContMDiffOn I3 I3.tangent ∞ (T% X) U →
        ContMDiffOn I3 I3.tangent ∞ (T% Y) U →
        ContMDiffOn I3 I3.tangent ∞ (T% Z) U →
        ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ (fun p => volForm p (X p) (Y p) (Z p)) U
  volForm_alt₁₂ : ∀ (p : M) (u v : TangentSpace I3 p), volForm p u u v = 0
  volForm_alt₂₃ : ∀ (p : M) (u v : TangentSpace I3 p), volForm p u v v = 0
  volForm_nonvanishing : ∀ p : M, volForm p ≠ 0
  V : M → ℝ
  V_smooth : ContMDiff I3 𝓘(ℝ, ℝ) ∞ V
  gradV_smooth : ContMDiff I3 I3.tangent ∞ (T% (riemannianGrad g V))
  V_pos_interior : ∀ p ∈ I3.interior M, 0 < V p
  V_zero_boundary : ∀ p ∈ I3.boundary M, V p = 0
  boundary_nonempty : (I3.boundary M).Nonempty
  gradV_nonvanishing_boundary : ∀ p ∈ I3.boundary M, riemannianGrad g V p ≠ 0
  static_ricci :
    ∀ (p : M) (u v : TangentSpace I3 p),
      V p * CurvatureOperator.ricciTensor cov cov_smooth cov_torsionFree p u v =
        g.form p (cov (riemannianGrad g V) p u) v + Λ * V p * g.form p u v
  static_laplacian :
    ∀ p : M,
      LinearMap.trace ℝ (TangentSpace I3 p) (cov (riemannianGrad g V) p).toLinearMap = -Λ * V p

/-- Intrinsic Ricci tensor `Ric_g(p)` of a static de Sitter triple at `p`. -/
def CompactOrientedStaticDeSitterTriple.ricci {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
  CurvatureOperator.ricciTensor S.cov S.cov_smooth S.cov_torsionFree p

/-- Intrinsic trace-free Ricci tensor `E_p = Ric_g(p) - (2 Λ / 3) g_p` (matching `-W⁺` on the 4D
static Einstein product). -/
def CompactOrientedStaticDeSitterTriple.tracelessRicci {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
  S.ricci p - ((2 * S.Λ / 3 : ℝ) • S.g.form p)

/-- Intrinsic horizon area `|H|_g` of a subset `H ⊆ ∂M` with respect to `boundaryMeasure S.g`. -/
def CompactOrientedStaticDeSitterTriple.horizonArea {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (S : CompactOrientedStaticDeSitterTriple M) (H : Set M) : ℝ :=
  ∫ _ in H, (1 : ℝ) ∂(ManifoldDivergence.boundaryMeasure (m := 2) S.g)

/-- Pointwise surface gravity `κ(p) = ‖∇_g V(p)‖_g` along `∂M`. -/
def CompactOrientedStaticDeSitterTriple.surfaceGravityAt {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) (p : M) : ℝ :=
  Real.sqrt (S.g.form p (riemannianGrad S.g S.V p) (riemannianGrad S.g S.V p))

/-- Ordered `g_p`-orthonormal diagonalization `lam₁ ≤ lam₂ ≤ lam₃` of a covariant 2-tensor `B` at `p`. -/
def HasOrderedOrthonormalEigenvalues {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (g : PseudoRiemannianMetric I3 M) (p : M)
    (B : TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ)
    (lam₁ lam₂ lam₃ : ℝ) : Prop :=
  lam₁ ≤ lam₂ ∧ lam₂ ≤ lam₃ ∧
    ∃ e : Fin 3 → TangentSpace I3 p,
      (∀ i j : Fin 3, g.form p (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 3, B (e i) (e j) = if i = j then (![lam₁, lam₂, lam₃] i) else 0)

/-! ## 2. Singularity-Free Proper-Distance Reference Models (`SdS`, `Nariai`, `Nariai / ℤ₂`) -/

/-- Canonical compact spherical shell `{x ∈ ℝ³ | 1 ≤ ‖x‖ ≤ 1 + L}` (`L > 0`) representing
`S² × [0, L]` via proper radial distance `s = ‖x‖ - 1 ∈ [0, L]` and `ω = ‖x‖⁻¹ x ∈ S²`. -/
def ShellSet3 (L : ℝ) : Set Euc3 :=
  {x : Euc3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + L}

/-- Smooth ambient warped-product bilinear form `ds² + radSq(‖x‖ - 1) g_{S²}` on `ℝ³ \ {0}`. -/
def warpedShellAmbientForm (radSq : ℝ → ℝ) (x ξ η : Euc3) : ℝ :=
  let ρ2 := ‖x‖ ^ 2
  let xξ := inner ℝ x ξ
  let xη := inner ℝ x η
  (xξ * xη) / ρ2 + (radSq (‖x‖ - 1) / ρ2) * (inner ℝ ξ η - (xξ * xη) / ρ2)

/-- Smooth diffeomorphism from `(M, ∂M)` onto the standard spherical shell `S² × [0, 1]`
(`ShellSet3 1`), mapping `Hb` to `{‖x‖ = 1}` and `Hc` to `{‖x‖ = 2}`. -/
def IsSmoothSphericalShellPair {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (Hb Hc : Set M) : Prop :=
  ∃ Φ : M ≃ₜ ShellSet3 1,
    ContMDiff I3 𝓘(ℝ, Euc3) ∞ (Subtype.val ∘ Φ) ∧
    (∀ p : M, Function.Bijective (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p)) ∧
    (∀ p : M, p ∈ Hb ↔ ‖(Φ p).1‖ = 1) ∧
    (∀ p : M, p ∈ Hc ↔ ‖(Φ p).1‖ = 2)

/-- Singularity-free proper-distance radial profile `r(s)` (`s ∈ [0, L]`) of a subextremal
Schwarzschild–de Sitter static slice (`g = ds² + r(s)² g_{S²}`, `V(s) = r'(s)`): `r` solves the
regular autonomous 2nd-order ODE `r''(s) = m / r(s)² - (Λ / 3) r(s)` across `[0, L]` with
`0 < r_b < r_c`, `r(0) = r_b`, `r'(0) = 0`, `r(L) = r_c`, `r'(L) = 0`, and `r'(s) > 0` on `(0, L)`. -/
structure SubextremalSdSProfile (Λ : ℝ) where
  m : ℝ
  r_b : ℝ
  r_c : ℝ
  L : ℝ
  r : ℝ → ℝ
  hm : 0 < m
  hr_b : 0 < r_b
  hr_lt : r_b < r_c
  hL : 0 < L
  root_b : 1 - 2 * m / r_b - (Λ / 3) * r_b ^ 2 = 0
  root_c : 1 - 2 * m / r_c - (Λ / 3) * r_c ^ 2 = 0
  r_smooth : _root_.ContDiff ℝ (⊤ : ℕ∞) r
  r_zero : r 0 = r_b
  dr_zero : deriv r 0 = 0
  r_end : r L = r_c
  dr_end : deriv r L = 0
  dr_pos : ∀ s ∈ Ioo 0 L, 0 < deriv r s
  r_ode : ∀ s ∈ Icc 0 L, 0 < r s ∧ deriv (deriv r) s = m / (r s) ^ 2 - (Λ / 3) * r s

/-- Global `C^∞` isometry (up to positive constant lapse scale `c > 0`) to a subextremal
Schwarzschild–de Sitter static triple. -/
def IsIsometricUpToLapseScaleToSdS {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) : Prop :=
  ∃ (P : SubextremalSdSProfile S.Λ) (c : ℝ) (Φ : M ≃ₜ ShellSet3 P.L),
    0 < c ∧
    ContMDiff I3 𝓘(ℝ, Euc3) ∞ (Subtype.val ∘ Φ) ∧
    (∀ (p : M) (u v : TangentSpace I3 p),
      S.g.form p u v =
        warpedShellAmbientForm (fun s => (P.r s) ^ 2) (Φ p).1
          (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p u)
          (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p v)) ∧
    (∀ p : M, S.V p = c * deriv P.r (‖(Φ p).1‖ - 1))

/-- Global `C^∞` isometry (up to positive constant lapse scale `c > 0`) to Static Nariai
`([0, π / √Λ] × S², ds² + Λ⁻¹ g_{S²}, sin(√Λ s))`. -/
def IsIsometricUpToLapseScaleToStaticNariai {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) : Prop :=
  let L := Real.pi / Real.sqrt S.Λ
  ∃ (c : ℝ) (Φ : M ≃ₜ ShellSet3 L),
    0 < c ∧
    ContMDiff I3 𝓘(ℝ, Euc3) ∞ (Subtype.val ∘ Φ) ∧
    (∀ (p : M) (u v : TangentSpace I3 p),
      S.g.form p u v =
        warpedShellAmbientForm (fun _ => S.Λ⁻¹) (Φ p).1
          (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p u)
          (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p v)) ∧
    (∀ p : M, S.V p = c * Real.sin (Real.sqrt S.Λ * (‖(Φ p).1‖ - 1)))

/-- Symmetric logarithmic annulus `{x ∈ ℝ³ | e^{-ℓ} ≤ ‖x‖ ≤ e^{ℓ}}` (`s = log ‖x‖ ∈ [-ℓ, ℓ]`) for
the double cover of `Nariai / ℤ₂ ≅ ℝP³ \ B³`. -/
def NariaiCoverAnnulus3 (ℓ : ℝ) : Set Euc3 :=
  {x : Euc3 | Real.exp (-ℓ) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp ℓ}

/-- Free orientation-preserving antipodal-inversion `τ(x) = -‖x‖⁻² x` (`(s, ω) ↦ (-s, -ω)`). -/
def nariaiZ2Involution (x : Euc3) : Euc3 :=
  -(‖x‖ ^ 2)⁻¹ • x

/-- Quotient setoid on `NariaiCoverAnnulus3 ℓ` identifying `x` with `nariaiZ2Involution x`. -/
def nariaiZ2Setoid (ℓ : ℝ) : Setoid (NariaiCoverAnnulus3 ℓ) where
  r a b := a.1 = b.1 ∨ a.1 = nariaiZ2Involution b.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        have hinv : ∀ {z : Euc3}, ‖z‖ ≠ 0 → nariaiZ2Involution (nariaiZ2Involution z) = z := by
          intro z hz
          dsimp only [nariaiZ2Involution]
          rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_pow, sq_abs]
          have hnorm : (‖z‖ ^ 2)⁻¹ * ‖z‖ = ‖z‖⁻¹ := by field_simp [hz]
          rw [hnorm, inv_pow, inv_inv, smul_smul]
          have hmul : -(‖z‖ ^ 2) * -(‖z‖ ^ 2)⁻¹ = 1 := by
            rw [neg_mul_neg]
            exact mul_inv_cancel₀ (pow_ne_zero 2 hz)
          rw [hmul, one_smul]
        intro a b h
        rcases h with h | h
        · exact Or.inl h.symm
        · right
          have hb0 : ‖b.1‖ ≠ 0 :=
            ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) b.2.1)
          rw [h, hinv hb0]
      trans := by
        have hinv : ∀ {z : Euc3}, ‖z‖ ≠ 0 → nariaiZ2Involution (nariaiZ2Involution z) = z := by
          intro z hz
          dsimp only [nariaiZ2Involution]
          rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_pow, sq_abs]
          have hnorm : (‖z‖ ^ 2)⁻¹ * ‖z‖ = ‖z‖⁻¹ := by field_simp [hz]
          rw [hnorm, inv_pow, inv_inv, smul_smul]
          have hmul : -(‖z‖ ^ 2) * -(‖z‖ ^ 2)⁻¹ = 1 := by
            rw [neg_mul_neg]
            exact mul_inv_cancel₀ (pow_ne_zero 2 hz)
          rw [hmul, one_smul]
        intro a b c hab hbc
        rcases hab with hab | hab <;> rcases hbc with hbc | hbc
        · exact Or.inl (hab.trans hbc)
        · exact Or.inr (hab.trans hbc)
        · right; rw [hab, hbc]
        · left
          have hc0 : ‖c.1‖ ≠ 0 :=
            ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) c.2.1)
          rw [hab, hbc, hinv hc0] }

/-- Ambient Nariai metric `(d log ‖x‖)² + Λ⁻¹ g_{S²}` on `NariaiCoverAnnulus3 ℓ`. -/
def nariaiCoverAmbientForm (Λ : ℝ) (x ξ η : Euc3) : ℝ :=
  let ρ2 := ‖x‖ ^ 2
  let xξ := inner ℝ x ξ
  let xη := inner ℝ x η
  (xξ * xη) / (ρ2 ^ 2) + ((Λ * ρ2)⁻¹) * (inner ℝ ξ η - (xξ * xη) / ρ2)

/-- Global `C^∞` isometry (up to positive constant lapse scale `c > 0`) to the orientable `ℤ₂`
quotient `Nariai / ℤ₂ = ([-π / (2 √Λ), π / (2 √Λ)] × S²) / ((s, ω) ~ (-s, -ω)) ≅ ℝP³ \ B³`. -/
def IsIsometricUpToLapseScaleToOrientableNariaiZ2 {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) : Prop :=
  let ℓ := Real.pi / (2 * Real.sqrt S.Λ)
  ∃ (c : ℝ) (Φ : M ≃ₜ Quotient (nariaiZ2Setoid ℓ)),
    0 < c ∧
    ∀ p : M, ∃ (U : Set M) (F : M → Euc3),
      IsOpen U ∧ p ∈ U ∧ ContMDiffOn I3 𝓘(ℝ, Euc3) ∞ F U ∧
      (∀ q ∈ U, ∃ hq : F q ∈ NariaiCoverAnnulus3 ℓ,
        Quotient.mk (nariaiZ2Setoid ℓ) ⟨F q, hq⟩ = Φ q) ∧
      (∀ q ∈ U, ∀ u v : TangentSpace I3 q,
        S.g.form q u v =
          nariaiCoverAmbientForm S.Λ (F q)
            (mfderiv I3 𝓘(ℝ, Euc3) F q u) (mfderiv I3 𝓘(ℝ, Euc3) F q v)) ∧
      (∀ q ∈ U, S.V q = c * Real.cos (Real.sqrt S.Λ * Real.log ‖F q‖))

/-! ## 3. Horizon Jacobi Stability, Interior Minimal Cuts, Twistor Potentials & Hemisphere Weyl -/

/-- Partition of `∂M` into `k` pairwise-disjoint closed connected simply connected (spherical)
horizon boundary components `H 0, ..., H (k - 1)`. -/
structure FiniteSphericalHorizonPartition {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (k : ℕ) where
  H : Fin k → Set M
  isClosed : ∀ i : Fin k, IsClosed (H i)
  nonempty : ∀ i : Fin k, (H i).Nonempty
  isConnected : ∀ i : Fin k, IsConnected (H i)
  simplyConnected : ∀ i : Fin k, SimplyConnectedSpace (H i)
  pairwise_disjoint : ∀ i j : Fin k, i ≠ j → Disjoint (H i) (H j)
  iUnion_eq_boundary : (⋃ i : Fin k, H i) = I3.boundary M

/-- Two-horizon spherical boundary data `∂M = Hb ⊔ Hc` with surface gravities `κ_b, κ_c > 0`. -/
structure TwoSphericalHorizonData {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) where
  Hb : Set M
  Hc : Set M
  κ_b : ℝ
  κ_c : ℝ
  isClosed_Hb : IsClosed Hb
  isClosed_Hc : IsClosed Hc
  nonempty_Hb : Hb.Nonempty
  nonempty_Hc : Hc.Nonempty
  isConnected_Hb : IsConnected Hb
  isConnected_Hc : IsConnected Hc
  simplyConnected_Hb : SimplyConnectedSpace Hb
  simplyConnected_Hc : SimplyConnectedSpace Hc
  disjoint : Disjoint Hb Hc
  union_eq_boundary : Hb ∪ Hc = I3.boundary M
  hκ_b : 0 < κ_b
  hκ_c : 0 < κ_c
  gravity_Hb : ∀ p ∈ Hb, S.surfaceGravityAt p = κ_b
  gravity_Hc : ∀ p ∈ Hc, S.surfaceGravityAt p = κ_c

/-- Intrinsic horizon Jacobi quadratic form
`J_H(u) = ∫_H (|∇_H u|_g² + (K_H - Λ) u²) dσ_g`
on a totally geodesic horizon component `H ⊆ ∂M`, using the tangential gradient norm
`|∇_g u|_g² - ⟨∇_g u, ν⟩_g²` and the 3D Gauss identity `K_H - Λ = -Ric_g(ν, ν)` (`R_g = 2 Λ`). -/
def horizonJacobiForm {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (S : CompactOrientedStaticDeSitterTriple M) (H : Set M) (u : M → ℝ) : ℝ :=
  ∫ p in H,
    (let gu := riemannianGrad S.g u p
     let ν := ManifoldDivergence.outwardUnitNormal (m := 2) S.g p
     S.g.form p gu gu - (S.g.form p gu ν) ^ 2 - S.ricci p ν ν * (u p) ^ 2)
    ∂(ManifoldDivergence.boundaryMeasure (m := 2) S.g)

/-- Strict horizon Jacobi stability `μ₁(H) > 0`: uniform spectral gap `μ > 0` for `horizonJacobiForm`
over all smooth functions `u ∈ C^∞(M)`. -/
def IsStrictlyJacobiStableHorizon {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (S : CompactOrientedStaticDeSitterTriple M) (H : Set M) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧
    ∀ u : M → ℝ, ContMDiff I3 𝓘(ℝ, ℝ) ∞ u →
      μ * (∫ p in H, (u p) ^ 2 ∂(ManifoldDivergence.boundaryMeasure (m := 2) S.g)) ≤
        horizonJacobiForm S H u

/-- Existence of a nonempty compact smooth embedded two-sided minimal surface `Sstar ⊂ int(M)`,
given as a regular zero-level set `{p ∈ U | ρ p = 0}` on an open collar `U ⊆ int(M)` whose smooth
unit normal field `N` (`g(N, N) = 1` on `U`, `N = |∇_g ρ|⁻¹ ∇_g ρ`) has vanishing mean curvature
`tr(∇ N) = 0` along `Sstar`. -/
def HasInteriorClosedTwoSidedMinimalSurface {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) : Prop :=
  ∃ (Sstar U : Set M) (ρ : M → ℝ) (N : PseudoRiemannianMetric.TangentField I3 M),
    Sstar.Nonempty ∧ IsCompact Sstar ∧ IsOpen U ∧ Sstar ⊆ U ∧ U ⊆ I3.interior M ∧
    ContMDiff I3 𝓘(ℝ, ℝ) ∞ ρ ∧
    ContMDiffOn I3 I3.tangent ∞ (T% N) U ∧
    Sstar = {p ∈ U | ρ p = 0} ∧
    (∀ q ∈ U, riemannianGrad S.g ρ q ≠ 0 ∧
      S.g.form q (N q) (N q) = 1 ∧
      ∃ α : ℝ, 0 < α ∧ riemannianGrad S.g ρ q = α • N q) ∧
    (∀ p ∈ Sstar, LinearMap.trace ℝ (TangentSpace I3 p) (S.cov N p).toLinearMap = 0)

/-- Canonical smooth `V⁻¹`-harmonic horizon twistor pair `(ψ, ξ)` across `∂M = Hb ⊔ Hc`:
`ψ|_{Hb} = 0`, `ψ|_{Hc} = 1`, `∇_g ψ = V ξ`, and `div_g ξ = 0` globally on `M`. -/
def IsCanonicalHorizonTwistorPair {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) (B : TwoSphericalHorizonData S)
    (ψ : M → ℝ) (ξ : PseudoRiemannianMetric.TangentField I3 M) : Prop :=
  ContMDiff I3 𝓘(ℝ, ℝ) ∞ ψ ∧
  ContMDiff I3 I3.tangent ∞ (T% ξ) ∧
  (∀ p ∈ B.Hb, ψ p = 0) ∧
  (∀ p ∈ B.Hc, ψ p = 1) ∧
  (∀ p : M, riemannianGrad S.g ψ p = S.V p • ξ p) ∧
  (∀ p : M, ManifoldDivergence.metricDivergence S.g ξ p = 0)

/-- Punctured closed unit 3-ball `B³₁ \ {p_*} = {x ∈ ℝ³ | ‖x‖ ≤ 1 ∧ x ≠ p_*}` for the
stereographic round de Sitter hemisphere `(g_{dS, Λ} = (12 / (Λ (1 + ‖x‖²)²)) δ,
V_{dS} = (1 - ‖x‖²) / (1 + ‖x‖²))`. -/
def puncturedHemisphereBall (pStar : Euc3) : Set Euc3 :=
  {x : Euc3 | ‖x‖ ≤ 1 ∧ x ≠ pStar}

/-- Conformal factor `Ω_{dS}(Λ, x) = 12 / (Λ (1 + ‖x‖²)²)` of the stereographic de Sitter 3-ball. -/
def deSitterBallConformalFactor (Λ : ℝ) (x : Euc3) : ℝ :=
  12 / (Λ * (1 + ‖x‖ ^ 2) ^ 2)

/-- Static potential `V_{dS}(x) = (1 - ‖x‖²) / (1 + ‖x‖²)` on the stereographic de Sitter 3-ball. -/
def deSitterBallPotential (x : Euc3) : ℝ :=
  (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)

/-- Exact closed-form linearized Schwarzschild–de Sitter trace-free Ricci monopole tensor
`E_{linSdS, Λ}(x)_{ij} = r_{area}(x)⁻³ (g_{dS, Λ}(x)_{ij} - 3 Ω_{dS}(Λ, x) x_i x_j / ‖x‖²)`
on `B³₁ \ {0}`, where `r_{area}(x) = √(3 / Λ) · 2 ‖x‖ / (1 + ‖x‖²)`. -/
def linearizedSdSHemisphereTensor (Λ : ℝ) (x : Euc3) (i j : Fin 3) : ℝ :=
  let om := deSitterBallConformalFactor Λ x
  let rArea := Real.sqrt (3 / Λ) * (2 * ‖x‖) / (1 + ‖x‖ ^ 2)
  (rArea ^ 3)⁻¹ * (om * (if i = j then 1 else 0) - 3 * om * (x i * x j) / (‖x‖ ^ 2))

/-- Standard unit sphere parameterization `ω(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ) ∈ S²`. -/
def unitSphereParam (θ φ : ℝ) : Euc3 :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Levi-Civita covariant derivative `(∇^{dS}_k E)_{ij}(x)` of a 2-tensor `E` on
`(puncturedHemisphereBall pStar, g_{dS, Λ})`. -/
def deSitterBallCovDeriv (Λ : ℝ) (pStar : Euc3) (E : Euc3 → Fin 3 → Fin 3 → ℝ)
    (x : Euc3) (k i j : Fin 3) : ℝ :=
  let om := deSitterBallConformalFactor Λ x
  let dom : Fin 3 → ℝ := fun m => -48 * x m / (Λ * (1 + ‖x‖ ^ 2) ^ 3)
  let gamma : Fin 3 → Fin 3 → Fin 3 → ℝ := fun m a b =>
    (dom a * (if m = b then 1 else 0) + dom b * (if m = a then 1 else 0) -
      dom m * (if a = b then 1 else 0)) / (2 * om)
  let dE := fderivWithin ℝ (fun y : Euc3 => E y i j) (puncturedHemisphereBall pStar) x
    (EuclideanSpace.single k 1)
  dE - ∑ m : Fin 3, (gamma m k i * E x m j + gamma m k j * E x i m)

/-- Punctured-hemisphere linearized static Weyl solution (`C^∞` symmetric trace-free divergence-free
2-tensor solving the weighted Codazzi-with-drift equation `(C)` on `B³₁ \ {p_*}` with `ℓ = 1`
Kazdan–Warner horizon orthogonality on `∂B³₁ = S²` and monopole singularity of strength `c` at
`p_*`). -/
def IsPuncturedHemisphereLinearizedStaticWeyl (Λ : ℝ) (pStar : Euc3) (c : ℝ)
    (E : Euc3 → Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j : Fin 3, _root_.ContDiffOn ℝ (⊤ : ℕ∞) (fun x => E x i j) (puncturedHemisphereBall pStar)) ∧
  (∀ x ∈ puncturedHemisphereBall pStar, ∀ i j : Fin 3, E x i j = E x j i) ∧
  (∀ x ∈ puncturedHemisphereBall pStar, ∑ i : Fin 3, E x i i = 0) ∧
  (∀ x ∈ puncturedHemisphereBall pStar, ∀ j : Fin 3,
    ∑ k : Fin 3, deSitterBallCovDeriv Λ pStar E x k k j = 0) ∧
  (∀ x ∈ puncturedHemisphereBall pStar, ∀ k i j : Fin 3,
    let om := deSitterBallConformalFactor Λ x
    let V := deSitterBallPotential x
    let dV : Fin 3 → ℝ := fun m => -4 * x m / ((1 + ‖x‖ ^ 2) ^ 2)
    let EgradV : Fin 3 → ℝ := fun a => ∑ m : Fin 3, E x a m * dV m / om
    V * (deSitterBallCovDeriv Λ pStar E x k i j - deSitterBallCovDeriv Λ pStar E x i k j) =
      -2 * dV k * E x i j + 2 * dV i * E x k j -
        EgradV k * om * (if i = j then 1 else 0) + EgradV i * om * (if k = j then 1 else 0)) ∧
  (∀ m : Fin 3,
    ∫ θ in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        let u := unitSphereParam θ φ
        u m * (∑ i : Fin 3, ∑ j : Fin 3, E u i j * u i * u j) * Real.sin θ) = 0) ∧
  Filter.Tendsto
    (fun x : Euc3 =>
      let r := ‖x - pStar‖
      let om0 := deSitterBallConformalFactor Λ pStar
      let rAreaScale := Real.sqrt om0 * r
      ∑ i : Fin 3, ∑ j : Fin 3,
        |rAreaScale ^ 3 * E x i j -
          c * (om0 * (if i = j then 1 else 0) -
            3 * om0 * ((x i - pStar i) * (x j - pStar j)) / (r ^ 2))|)
    (nhdsWithin pStar ({pStar}ᶜ)) (nhds 0)

/-! ## 4. Main Unconditional Claims -/

namespace Claim

/-- **Claim 1 (Scale-Invariant LeBrun `W⁺` Spectral Rigidity & Strict Open Margin)**:
1. *(Scale-Invariant Rigidity)* For every compact connected oriented smooth static `Λ`-vacuum triple
   `(M, S)` (arbitrary horizon count and arbitrary unequal surface gravities), if `E = Ric_g -
   (2 Λ / 3) g` is nowhere zero and satisfies `lam₁(E_p) ≤ 4 lam₂(E_p)` at every point `p ∈ M`, then
   `(M, S)` is globally `C^∞` isometric (up to positive constant lapse scale) to subextremal
   Schwarzschild–de Sitter, Static Nariai, or orientable `Nariai / ℤ₂`.
2. *(Converse & Strict Open Margin)* Every compact connected oriented static triple isometric (up to
   positive constant lapse scale) to subextremal Schwarzschild–de Sitter, Static Nariai, or
   orientable `Nariai / ℤ₂` satisfies `E_p = diag(-2 μ, μ, μ)` with `μ > 0` (`E_p ≠ 0` and
   `lam₁(E_p) < 4 lam₂(E_p)` strictly) at every point `p ∈ M`, and all three model families are
   constructively realized for every `Λ > 0`. -/
def lebrunWeylSpectralRigidity : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
      [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      (S : CompactOrientedStaticDeSitterTriple M),
    (∀ p : M, S.tracelessRicci p ≠ 0 ∧
      ∀ lam₁ lam₂ lam₃ : ℝ,
        HasOrderedOrthonormalEigenvalues S.g p (S.tracelessRicci p) lam₁ lam₂ lam₃ →
          lam₁ ≤ 4 * lam₂) →
    (IsIsometricUpToLapseScaleToSdS S ∨
      IsIsometricUpToLapseScaleToStaticNariai S ∨
      IsIsometricUpToLapseScaleToOrientableNariaiZ2 S)) ∧
  (∀ (M : Type) [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
      [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      (S : CompactOrientedStaticDeSitterTriple M),
    (IsIsometricUpToLapseScaleToSdS S ∨
      IsIsometricUpToLapseScaleToStaticNariai S ∨
      IsIsometricUpToLapseScaleToOrientableNariaiZ2 S) →
    ∀ p : M, ∃ μ : ℝ, 0 < μ ∧
      HasOrderedOrthonormalEigenvalues S.g p (S.tracelessRicci p) (-2 * μ) μ μ) ∧
  (∀ Λ : ℝ, 0 < Λ →
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace HalfSpace3 M)
        (_ : IsManifold I3 ∞ M) (_ : CompactSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
        (_ : MeasurableSpace M) (_ : BorelSpace M)
        (S : CompactOrientedStaticDeSitterTriple M),
      S.Λ = Λ ∧ IsIsometricUpToLapseScaleToSdS S) ∧
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace HalfSpace3 M)
        (_ : IsManifold I3 ∞ M) (_ : CompactSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
        (_ : MeasurableSpace M) (_ : BorelSpace M)
        (S : CompactOrientedStaticDeSitterTriple M),
      S.Λ = Λ ∧ IsIsometricUpToLapseScaleToStaticNariai S) ∧
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace HalfSpace3 M)
        (_ : IsManifold I3 ∞ M) (_ : CompactSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
        (_ : MeasurableSpace M) (_ : BorelSpace M)
        (S : CompactOrientedStaticDeSitterTriple M),
      S.Λ = Λ ∧ IsIsometricUpToLapseScaleToOrientableNariaiZ2 S))

/-- **Claim 2 (Universal Horizon-Stability & Topological Trichotomy `(N) / (U) / (S)`)**:
1. For every compact connected oriented smooth static `Λ`-vacuum triple `(M, S)` whose boundary is
   partitioned into `k ≥ 2` connected simply connected (spherical) horizons `P.H 0, ..., P.H (k-1)`,
   exact one of the following three mutually exclusive cases holds:
   - **`(N)`**: `IsIsometricUpToLapseScaleToStaticNariai S` (with `k = 2` and `A(H_i) = 4 π / S.Λ`);
   - **`(U)`**: `¬ IsIsometricUpToLapseScaleToStaticNariai S`, there exists a *unique* `i* : Fin k`
     with `¬ IsStrictlyJacobiStableHorizon S (P.H i*)` while `IsStrictlyJacobiStableHorizon S (P.H i)`
     for all `i ≠ i*`, `¬ HasInteriorClosedTwoSidedMinimalSurface S`, and `SimplyConnectedSpace M`;
   - **`(S)`**: `¬ IsIsometricUpToLapseScaleToStaticNariai S`, every `i : Fin k` satisfies
     `IsStrictlyJacobiStableHorizon S (P.H i)`, and every horizon area satisfies
     `S.horizonArea (P.H i) < 4 * Real.pi / S.Λ`.
2. *(Subextremal SdS Separation from `(S)`)* Every subextremal Schwarzschild–de Sitter two-horizon
   triple (`k = 2`) belongs to regime `(U)` and satisfies the strict opposite total-area lower bound
   `8 * Real.pi / S.Λ < S.horizonArea (P.H 0) + S.horizonArea (P.H 1)`. -/
def horizonStabilityAndTopologicalTrichotomy : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
      [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      (S : CompactOrientedStaticDeSitterTriple M) (k : ℕ) (_ : 2 ≤ k)
      (P : FiniteSphericalHorizonPartition (M := M) k),
    let caseN : Prop :=
      IsIsometricUpToLapseScaleToStaticNariai S ∧ k = 2 ∧
        ∀ i : Fin k, S.horizonArea (P.H i) = 4 * Real.pi / S.Λ
    let caseU : Prop :=
      ¬ IsIsometricUpToLapseScaleToStaticNariai S ∧
      (∃! iStar : Fin k, ¬ IsStrictlyJacobiStableHorizon S (P.H iStar)) ∧
      ¬ HasInteriorClosedTwoSidedMinimalSurface S ∧
      SimplyConnectedSpace M
    let caseS : Prop :=
      ¬ IsIsometricUpToLapseScaleToStaticNariai S ∧
      (∀ i : Fin k, IsStrictlyJacobiStableHorizon S (P.H i)) ∧
      (∀ i : Fin k, S.horizonArea (P.H i) < 4 * Real.pi / S.Λ)
    (caseN ∨ caseU ∨ caseS) ∧
    ¬ (caseN ∧ caseU) ∧ ¬ (caseN ∧ caseS) ∧ ¬ (caseU ∧ caseS)) ∧
  (∀ (M : Type) [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
      [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      (S : CompactOrientedStaticDeSitterTriple M)
      (P : FiniteSphericalHorizonPartition (M := M) 2),
    IsIsometricUpToLapseScaleToSdS S →
      (∃! iStar : Fin 2, ¬ IsStrictlyJacobiStableHorizon S (P.H iStar)) ∧
      8 * Real.pi / S.Λ < S.horizonArea (P.H 0) + S.horizonArea (P.H 1))

/-- **Claim 3 (Sharp Unequal-Gravity Almost-Kähler Twistor Equivalence & Area Bound)**:
For every compact connected oriented smooth two-horizon static `Λ`-vacuum triple `(M, S)` with two
connected simply connected horizons `B : TwoSphericalHorizonData S` (arbitrary `κ_b, κ_c > 0` and
arbitrary `π₁(M)`):
1. *(Unique Smooth `V⁻¹`-Harmonic Twistor Pair)* There exist `ψ` and `ξ` satisfying
   `IsCanonicalHorizonTwistorPair S B ψ ξ`, unique among all pairs satisfying that predicate.
2. *(Topological Shell & `3×` Sharpened Conical-Symplectic Area Bound)* For every `(ψ, ξ)`
   satisfying `IsCanonicalHorizonTwistorPair S B ψ ξ`, if `∀ p : M, ξ p ≠ 0`, then
   `IsSmoothSphericalShellPair B.Hb B.Hc` holds and
   `(B.κ_b * S.horizonArea B.Hb + B.κ_c * S.horizonArea B.Hc) / (B.κ_b + B.κ_c) ≤
     4 * Real.pi / S.Λ`,
   with equality if and only if `IsIsometricUpToLapseScaleToStaticNariai S`.
3. *(Exact Necessary-and-Sufficient Twistor Criterion Across All `κ_b, κ_c`)* For every `(ψ, ξ)`
   satisfying `IsCanonicalHorizonTwistorPair S B ψ ξ`:
   `(IsIsometricUpToLapseScaleToSdS S ∨ IsIsometricUpToLapseScaleToStaticNariai S) ↔
     (∀ p : M, ξ p ≠ 0 ∧ S.tracelessRicci p (ξ p) (ξ p) ≤ 0)`. -/
def almostKahlerTwistorEquivalenceAndAreaBound : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
      [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      (S : CompactOrientedStaticDeSitterTriple M) (B : TwoSphericalHorizonData S),
    (∃ ψ : M → ℝ, ∃ ξ : PseudoRiemannianMetric.TangentField I3 M,
      IsCanonicalHorizonTwistorPair S B ψ ξ ∧
      ∀ (ψ' : M → ℝ) (ξ' : PseudoRiemannianMetric.TangentField I3 M),
        IsCanonicalHorizonTwistorPair S B ψ' ξ' → ψ' = ψ ∧ ξ' = ξ) ∧
    (∀ (ψ : M → ℝ) (ξ : PseudoRiemannianMetric.TangentField I3 M),
      IsCanonicalHorizonTwistorPair S B ψ ξ →
      ((∀ p : M, ξ p ≠ 0) →
        IsSmoothSphericalShellPair B.Hb B.Hc ∧
        (B.κ_b * S.horizonArea B.Hb + B.κ_c * S.horizonArea B.Hc) / (B.κ_b + B.κ_c) ≤
          4 * Real.pi / S.Λ ∧
        (((B.κ_b * S.horizonArea B.Hb + B.κ_c * S.horizonArea B.Hc) / (B.κ_b + B.κ_c) =
            4 * Real.pi / S.Λ) ↔
          IsIsometricUpToLapseScaleToStaticNariai S)) ∧
      ((IsIsometricUpToLapseScaleToSdS S ∨ IsIsometricUpToLapseScaleToStaticNariai S) ↔
        (∀ p : M, ξ p ≠ 0 ∧ S.tracelessRicci p (ξ p) (ξ p) ≤ 0)))

/-- **Claim 4 (Punctured-Hemisphere Small-Hole Degeneration Rigidity)**:
1. *(Force-Balance Centering & Round-`S⁴` Weyl Uniqueness)* For every `Λ > 0`, every interior
   puncture `pStar ∈ ℝ³` with `‖pStar‖ < 1`, every nonzero monopole strength `c ≠ 0`, and every
   `E : Euc3 → Fin 3 → Fin 3 → ℝ` satisfying
   `IsPuncturedHemisphereLinearizedStaticWeyl Λ pStar c E`, one has `pStar = 0` and
   `E x i j = c * linearizedSdSHemisphereTensor Λ x i j` for all `x ∈ puncturedHemisphereBall 0`
   and `i, j ∈ Fin 3`.
2. *(Constructive Non-Vacuity)* Conversely, for every `Λ > 0` and `c ≠ 0`, `pStar = 0` and
   `E x i j := c * linearizedSdSHemisphereTensor Λ x i j` satisfy
   `IsPuncturedHemisphereLinearizedStaticWeyl Λ 0 c E`. -/
def puncturedHemisphereSmallHoleRigidity : Prop :=
  (∀ (Λ : ℝ) (pStar : Euc3) (c : ℝ) (E : Euc3 → Fin 3 → Fin 3 → ℝ),
    0 < Λ → ‖pStar‖ < 1 → c ≠ 0 →
    IsPuncturedHemisphereLinearizedStaticWeyl Λ pStar c E →
      pStar = 0 ∧
      ∀ x ∈ puncturedHemisphereBall 0, ∀ i j : Fin 3,
        E x i j = c * linearizedSdSHemisphereTensor Λ x i j) ∧
  (∀ (Λ c : ℝ), 0 < Λ → c ≠ 0 →
    IsPuncturedHemisphereLinearizedStaticWeyl Λ 0 c
      (fun x i j => c * linearizedSdSHemisphereTensor Λ x i j))

end Claim

end TruthMines.Results.StaticDeSitterSpectralAndTwistorRigidity
