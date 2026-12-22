module

public import TruthMines.BlackHoleUniqueness.IntrinsicVacuumRealization
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Low-Regularity `C⁰ ∩ W^{1,p}_{loc}` Lorentzian Extensions and Non-PP-Wave Curvature Obstructions

Core geometric definitions for four-dimensional low-regularity Sobolev inextendibility (`2 ≤ p < ∞`)
from intrinsic curvature blow-up beyond special holonomy:

* Intrinsic continuous index-one Lorentzian metrics (`ContinuousLorentzianMetric4`) on arbitrary
  smooth four-manifolds `M_ext`, chart component matrices (`cMetricInChart4`), and distributional
  `W^{1,p}_{loc}` weak partial derivatives (`HasWeakChartDerivativesInLpLoc4`).
* Proper `C⁰` and `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extensions (`IsProperC0Extension4`,
  `IsProperC0W1pLocExtension4`) into arbitrary connected Hausdorff smooth four-manifolds with no
  symmetry and no field equation assumed on the extension, future timelike boundaries
  (`futureBoundary4`), future Sobolev extendibility (`IsFutureC0W1pLocExtendible4`), and the future
  Sobolev extension spectrum (`futureSobolevSpectrum4`).
* Lowered coordinate Riemann curvature (`loweredRiemann4`, matching the exact slot order
  `g(R(∂_a, ∂_b) ∂_c, ∂_d)` of `CurvatureOperator.loweredRiemann`), Euclidean Frobenius norms on
  Christoffel arrays and `4 × 4` bivectors (`christoffelFrobSq4`, `bivectorFrobSq4`), and
  shifted Lipschitz-graph curvature integrals (`shiftedCurvatureIntegral4`, explicitly defined as a
  chart-coordinate Euclidean component sum).
* General four-dimensional double-null coordinate metrics (`doubleNullMetric4`) and symmetric
  bifurcate colliding-wave pure-vacuum domains and metrics (`bifurcateSquareDomain4`,
  `collidingWaveMetric4`) possessing full generic Lorentz holonomy.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldVacuum

local notation "I₄" => 𝓘(ℝ, Vec4)

/-- A continuous symmetric nondegenerate covariant `(0, 2)` metric of Lorentzian index one
`(-, +, +, +)` on a smooth four-manifold `M_ext`. This is the exact `C⁰` counterpart of
`TruthMines.Core.Geometry.Lorentzian.LorentzianMetric I₄ M_ext`. -/
structure ContinuousLorentzianMetric4 (M_ext : Type*) [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] where
  form : (x : M_ext) → TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x →L[ℝ] ℝ
  continuous_form :
    Continuous (fun x ↦ TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) x (form x))
  symmetric : ∀ (x : M_ext) (u v : TangentSpace I₄ x), form x u v = form x v u
  nondegenerate : ∀ x : M_ext, Function.Injective (form x)
  index_one : ∀ x : M_ext, ∃ t : TangentSpace I₄ x, form x t t = -1 ∧
    ∀ u : TangentSpace I₄ x, form x t u = 0 → u ≠ 0 → 0 < form x u u

/-- Coordinate matrix components `g̃_{μν}(y)` of a continuous Lorentzian metric in a smooth chart
`c`, matching `ManifoldConnection.metricInChart4` on `c.target`. -/
def cMetricInChart4 {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) : Sym2Field4 := fun y i j =>
  let x := c.symm y
  g_ext.form x (AtlasChart.field c (basisVec4 i) x) (AtlasChart.field c (basisVec4 j) x)

/-- Distributional `W^{1,p}_{loc}` regularity of a continuous Lorentzian metric `g_ext` across
the maximal smooth atlas of `M_ext`: in every smooth chart `c`, `cMetricInChart4 g_ext c` admits
weak partial derivatives `D σ μ ν ∈ L^p(K)` on every compact `K ⊆ c.target`. -/
def HasWeakChartDerivativesInLpLoc4 {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (p : ℝ) : Prop :=
  ∀ c : OpenPartialHomeomorph M_ext Vec4,
    c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext →
    ∃ D : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ,
      (∀ K : Set Vec4, IsCompact K → K ⊆ c.target →
        ∀ σ μ ν : Fin 4,
          MemLp (D σ μ ν) (ENNReal.ofReal p) (volume.restrict K)) ∧
      (∀ φ : Vec4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ c.target →
        ∀ σ μ ν : Fin 4,
          (∫ y : Vec4, cMetricInChart4 g_ext c y μ ν * pderiv4 σ φ y) =
            -(∫ y : Vec4, D σ μ ν y * φ y))

/-- Continuous global time-orientation vector field `T` (`g(T, T) < 0`) on `(M, g)`. -/
structure TimeOrientation4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) where
  vec : (x : M) → TangentSpace I₄ x
  continuous_vec : Continuous (fun x ↦ TotalSpace.mk' Vec4 x (vec x))
  timelike : ∀ x : M, g.form x (vec x) (vec x) < 0

/-- Proper `C⁰` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` into a connected Hausdorff
smooth four-manifold `M_ext` (imposing no symmetry and no field equation on `(M_ext, g_ext)`). -/
structure IsProperC0Extension4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Prop where
  smooth_emb : ContMDiff I₄ I₄ ∞ ι
  injective : Function.Injective ι
  isOpenMap : IsOpenMap ι
  proper_range : Set.range ι ≠ Set.univ
  isometry : ∀ (x : M) (u v : TangentSpace I₄ x),
    g_ext.form (ι x) (mfderiv I₄ I₄ ι x u) (mfderiv I₄ I₄ ι x v) = g.form x u v

/-- Proper `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)`. -/
structure IsProperC0W1pLocExtension4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : ℝ)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Prop where
  one_le_p : 1 ≤ p
  toC0 : IsProperC0Extension4 g g_ext ι
  weak_w1p : HasWeakChartDerivativesInLpLoc4 g_ext p

/-- Tangent velocity vector `γ'(s) ∈ T_{γ(s)} X` of a curve `γ : ℝ → X`. -/
def curveVelocity4 {X : Type*} [TopologicalSpace X]
    [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    (γ : ℝ → X) (s : ℝ) : TangentSpace I₄ (γ s) :=
  mfderiv 𝓘(ℝ, ℝ) I₄ γ s (1 : ℝ)

/-- Sbierski's future timelike boundary `∂⁺ ι(M) ⊆ M_ext` of a `C⁰` extension: points
`p_ext ∉ range ι` reached at `s = 1` by a smooth `g_ext`-timelike curve `γ : ℝ → M_ext` whose
restriction to `[0, 1]` is everywhere `g_ext`-timelike and whose interior `γ([0, 1))` lies in
`range ι` and is future-directed with respect to `T`. Using a globally defined smooth curve
`γ : ℝ → M_ext` ensures `curveVelocity4` is an unambiguous interior derivative at `s = 0, 1`
(any smooth curve on an open neighborhood of `[0, 1]` reparametrizes to a globally smooth one). -/
def futureBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ γ : ℝ → M_ext,
      ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ ∧
      γ 1 = p_ext ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity4 γ s) (curveVelocity4 γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x)) (curveVelocity4 γ s) < 0)}

/-- Future `C⁰ ∩ W^{1,p}_{loc}` extendibility of `(M, g, T)`: existence of a proper
`C⁰ ∩ W^{1,p}_{loc}` extension into a connected Hausdorff smooth four-manifold with nonempty
future timelike boundary `∂⁺ ι(M)`. -/
def IsFutureC0W1pLocExtendible4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) (p : ℝ) : Prop :=
  ∃ (M_ext : Type) (ts : TopologicalSpace M_ext),
    letI : TopologicalSpace M_ext := ts
    ∃ (_ : T2Space M_ext) (cs : ChartedSpace Vec4 M_ext),
      letI : ChartedSpace Vec4 M_ext := cs
      ∃ (_ : IsManifold I₄ ∞ M_ext) (_ : ConnectedSpace M_ext)
        (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
        IsProperC0W1pLocExtension4 g p g_ext ι ∧
          (futureBoundary4 g T g_ext ι).Nonempty

/-- The future continuous Sobolev extension spectrum
`S₊(M, g, T) = {p ∈ [1, ∞) | (M, g, T) admits a future C⁰ ∩ W^{1,p}_{loc} extension}`. -/
def futureSobolevSpectrum4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) : Set ℝ :=
  {p : ℝ | 1 ≤ p ∧ IsFutureC0W1pLocExtendible4 g T p}

/-- Spatial three-space `ℝ³` and insertion `(y₀, y') ↦ (y₀, y'₀, y'₁, y'₂) ∈ ℝ⁴`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

def joinTimeSpatial4 (y₀ : ℝ) (y' : Vec3) : Vec4 :=
  mkVec4 y₀ (y' 0) (y' 1) (y' 2)

/-- Lowered coordinate Riemann curvature tensor
`R_{abcd}(y) = ∑_λ g_{dλ}(y) R^λ_{cab}(y) = g(R(∂_a, ∂_b) ∂_c, ∂_d)`, matching the exact slot
convention of `TruthMines.Core.Geometry.Lorentzian.CurvatureOperator.loweredRiemann`. -/
def loweredRiemann4 (g : Sym2Field4) (y : Vec4) (a b c d : Fin 4) : ℝ :=
  ∑ lam : Fin 4, g y d lam * riemann4 g y lam c a b

/-- Squared Euclidean Frobenius norm `∑_{σ,μ,ν} (Γ^σ_{μν}(y))²` of `christoffel4 g y`. -/
def christoffelFrobSq4 (g : Sym2Field4) (y : Vec4) : ℝ :=
  ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (christoffel4 g y σ μ ν) ^ 2

/-- Squared Euclidean Frobenius norm `∑_{μ,ν} (W_{μν})²` of a `4 × 4` matrix / bivector `W`. -/
def bivectorFrobSq4 (W : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (W μ ν) ^ 2

/-- Shifted-graph Riemann curvature integral below a Lipschitz boundary graph `y₀ = f(y')`:
`ℐ_{T,χ}(τ) = ∫_{y' ∈ ℝ³} χ(y') (∫_{s ∈ (τ, τ₀)} ∑_{a,b,c,d} T(f(y')-s, y')_{abcd} R̃_{abcd}(f(y')-s, y') ds) dy'`.
Note that the inner sum over `a, b, c, d : Fin 4` is an explicit chart-coordinate Euclidean
component sum against an arbitrary `4`-index test array `T_test`, not a `g_chart`-raised metric
contraction. -/
def shiftedCurvatureIntegral4
    (g_chart : Sym2Field4)
    (T_test : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (f : Vec3 → ℝ) (χ : Vec3 → ℝ) (τ₀ τ : ℝ) : ℝ :=
  ∫ y' : Vec3, χ y' *
    (∫ s in Set.Ioo τ τ₀,
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        T_test (joinTimeSpatial4 (f y' - s) y') a b c d *
          loweredRiemann4 g_chart (joinTimeSpatial4 (f y' - s) y') a b c d)

/-- General four-dimensional double-null coordinate metric
`g = -4 Ω(x)² du dv + ∑_{A,B ∈ {0,1}} γ_{AB}(x) (dx^{A+2} - b^A(x) dv)(dx^{B+2} - b^B(x) dv)`
in coordinates `(u, v, θ⁰, θ¹) = (x₀, x₁, x₂, x₃)`. -/
def doubleNullMetric4 (Ω : Vec4 → ℝ) (b : Fin 2 → Vec4 → ℝ)
    (γ : Vec4 → Matrix (Fin 2) (Fin 2) ℝ) : Sym2Field4 := fun x =>
  !![(0 : ℝ), -2 * (Ω x) ^ 2, 0, 0;
     -2 * (Ω x) ^ 2, ∑ A : Fin 2, ∑ B : Fin 2, γ x A B * b A x * b B x,
       -(∑ A : Fin 2, γ x A 0 * b A x), -(∑ A : Fin 2, γ x A 1 * b A x);
     0, -(∑ B : Fin 2, γ x 0 B * b B x), γ x 0 0, γ x 0 1;
     0, -(∑ B : Fin 2, γ x 1 B * b B x), γ x 1 0, γ x 1 1]

/-- Symmetric bifurcate open double-null domain
`(-1, 0)_u × (-1, 0)_v × ℝ² = {x ∈ ℝ⁴ | -1 < x₀ < 0 ∧ -1 < x₁ < 0}`, whose entire future boundary
approaches `{u = 0} ∪ {v = 0}`. -/
def bifurcateSquareDomain4 : TopologicalSpace.Opens Vec4 :=
  ⟨{x : Vec4 | -1 < x 0 ∧ x 0 < 0 ∧ -1 < x 1 ∧ x 1 < 0}, by
    have c0 : Continuous fun x : Vec4 => x 0 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
    have c1 : Continuous fun x : Vec4 => x 1 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    exact (isOpen_lt continuous_const c0).inter
      ((isOpen_lt c0 continuous_const).inter
        ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))⟩

/-- Symmetric four-dimensional colliding-wave coordinate metric
`g_{η,ψ} = -2 e^{2 η(u, v)} du dv + (3 + u + v)(e^{2 ψ(u, v)} dx² + e^{-2 ψ(u, v)} dy²)`
in coordinates `(u, v, x, y) = (x₀, x₁, x₂, x₃)`. Whenever `ψ` solves the symmetric
Euler–Poisson–Darboux wave equation `2(3 + u + v) ψ_{uv} + ψ_u + ψ_v = 0` and `η` satisfies
`η_u = -1/(4(3 + u + v)) + (3 + u + v) ψ_u²`, `η_v = -1/(4(3 + u + v)) + (3 + u + v) ψ_v²`,
`collidingWaveMetric4 η ψ` is an exact four-dimensional pure Einstein vacuum metric with full
generic `SO⁺(1, 3)` Lorentz holonomy (`det M₆ ≠ 0`, zero parallel bivectors). -/
def collidingWaveMetric4 (η ψ : ℝ → ℝ → ℝ) : Sym2Field4 := fun x =>
  let u := x 0
  let v := x 1
  let U := 3 + u + v
  !![(0 : ℝ), -Real.exp (2 * η u v), 0, 0;
     -Real.exp (2 * η u v), 0, 0, 0;
     0, 0, U * Real.exp (2 * ψ u v), 0;
     0, 0, 0, U * Real.exp (-2 * ψ u v)]

end TruthMines.StrongCosmicCensorship
