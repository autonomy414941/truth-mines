/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.EinsteinTensor
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem

/-!
# Two-horizon static de Sitter rigidity with simple least Ricci eigenvalue

The intrinsic static vacuum equations are imposed on a smooth compact connected oriented
three-manifold with boundary. There are exactly two connected horizon components. The
least Ricci eigenvalue is simple at every point, including on both horizons.
No axial symmetry, spherical topology, simple connectivity, equality of surface gravities,
or bound on the norm of the trace-free Ricci tensor is assumed.

The conclusion is a global smooth metric isometry, up to a positive constant rescaling of
the lapse, with a subextremal Schwarzschild–de Sitter slice or a static Nariai slice.
The additional existence clause is only a non-vacuity witness for the precise intrinsic
hypotheses, at cosmological constant one.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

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

/-- The least eigenvalue of the actual Ricci tensor is simple on the entire closed
manifold. The existence of an orthonormal eigensystem is explicit. -/
def HasSimpleLeastRicciSpectrum {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) : Prop :=
  ∀ p : M, ∃ r₁ r₂ r₃ : ℝ,
    r₁ < r₂ ∧ HasOrderedOrthonormalEigenvalues S.g p (S.ricci p) r₁ r₂ r₃

/-- Exactly two connected horizon components; their topology is not prescribed. -/
structure TwoConnectedHorizonData {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M] where
  Hb : Set M
  Hc : Set M
  isClosed_Hb : IsClosed Hb
  isClosed_Hc : IsClosed Hc
  nonempty_Hb : Hb.Nonempty
  nonempty_Hc : Hc.Nonempty
  isConnected_Hb : IsConnected Hb
  isConnected_Hc : IsConnected Hc
  disjoint : Disjoint Hb Hc
  union_eq_boundary : Hb ∪ Hc = I3.boundary M

/-! ## Reference models in proper distance -/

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
  energy : ∀ s ∈ Icc 0 L,
    (deriv r s) ^ 2 = 1 - 2 * m / r s - (Λ / 3) * (r s) ^ 2
  r_ode : ∀ s ∈ Icc 0 L, 0 < r s ∧ deriv (deriv r) s = m / (r s) ^ 2 - (Λ / 3) * r s

/-- Global `C^∞` isometry (up to positive constant lapse scale `c > 0`) to a subextremal
Schwarzschild–de Sitter static triple. -/
def IsIsometricUpToLapseScaleToSdS {M : Type*}
    [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
    (S : CompactOrientedStaticDeSitterTriple M) : Prop :=
  ∃ (P : SubextremalSdSProfile S.Λ) (c : ℝ) (Φ : M ≃ₜ ShellSet3 P.L),
    0 < c ∧
    ContMDiff I3 𝓘(ℝ, Euc3) ∞ (Subtype.val ∘ Φ) ∧
    (∀ p : M, Function.Bijective (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p)) ∧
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
    (∀ p : M, Function.Bijective (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p)) ∧
    (∀ (p : M) (u v : TangentSpace I3 p),
      S.g.form p u v =
        warpedShellAmbientForm (fun _ => S.Λ⁻¹) (Φ p).1
          (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p u)
          (mfderiv I3 𝓘(ℝ, Euc3) (Subtype.val ∘ Φ) p v)) ∧
    (∀ p : M, S.V p = c * Real.sin (Real.sqrt S.Λ * (‖(Φ p).1‖ - 1)))

namespace Claim

/-- A compact oriented static vacuum triple with positive cosmological constant,
exactly two connected horizon components, and a simple least Ricci eigenvalue at
every point is globally isometric, with its lapse up to a constant positive scale,
to a subextremal Schwarzschild–de Sitter or static Nariai triple. The second
conjunct realizes the hypotheses by a genuine Nariai triple at `Λ = 1`. -/
def staticTwoHorizonRigidityOfSimpleLowestRicci : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
      [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      (S : CompactOrientedStaticDeSitterTriple M) (_H : TwoConnectedHorizonData (M := M)),
    HasSimpleLeastRicciSpectrum S →
      IsIsometricUpToLapseScaleToSdS S ∨ IsIsometricUpToLapseScaleToStaticNariai S) ∧
  (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace HalfSpace3 M)
      (_ : IsManifold I3 ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (_ : ConnectedSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (S : CompactOrientedStaticDeSitterTriple M) (_H : TwoConnectedHorizonData (M := M)),
    S.Λ = 1 ∧ HasSimpleLeastRicciSpectrum S ∧ IsIsometricUpToLapseScaleToStaticNariai S)

end Claim

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
