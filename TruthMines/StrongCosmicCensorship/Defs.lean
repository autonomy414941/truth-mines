module

public import TruthMines.BlackHoleUniqueness.IntrinsicVacuumRealization
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Low-Regularity `C⁰ ∩ W^{1,p}_{loc}` Lorentzian Extensions, Parallel Bivectors, and Curvature Obstructions

Core geometric definitions for four-dimensional low-regularity Strong Cosmic Censorship and
curvature-blow-up Sobolev inextendibility (`2 ≤ p < ∞`, including Christodoulou's critical
`C⁰ ∩ W^{1,2}_{loc}` weak-solution regularity):

* Intrinsic continuous index-one Lorentzian metrics (`ContinuousLorentzianMetric4`) on arbitrary
  smooth four-manifolds `M_ext`, matching `TruthMines.Core.Geometry.Lorentzian.LorentzianMetric`
  at `C⁰` regularity, together with chart component matrices (`cMetricInChart4`) and standard
  distributional `W^{1,p}_{loc}` weak partial derivatives (`HasWeakChartDerivativesInLpLoc4`).
* Proper `C⁰` and `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extensions (`IsProperC0Extension4`,
  `IsProperC0W1pLocExtension4`) into arbitrary connected Hausdorff smooth four-manifolds with
  no symmetry and no field equation assumed on the extension, together with future and past
  timelike boundaries (`futureBoundary4`, `pastBoundary4`).
* Lowered coordinate Riemann curvature (`loweredRiemann4`), Frobenius norms on Christoffel arrays
  and `(0, 2)` bivectors (`christoffelFrobSq4`, `bivectorFrobSq4`), shifted Lipschitz-graph
  curvature integrals (`shiftedCurvatureIntegral4`), and spatially inhomogeneous four-dimensional
  pure-vacuum Brinkmann spacetimes (`brinkmannMetric4`, `brinkmannHalfSpace4`).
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

/-- Every smooth intrinsic `LorentzianMetric` induces a `ContinuousLorentzianMetric4`. -/
def toContinuousLorentzianMetric4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) : ContinuousLorentzianMetric4 M where
  form := g.form
  continuous_form := g.smooth_form.continuous
  symmetric := g.symmetric
  nondegenerate := g.nondegenerate
  index_one := g.index_one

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
weak partial derivatives `D σ μ ν ∈ L^p(K)` on every compact `K ⊆ c.target`. By continuity and
nondegeneracy of `g_ext`, `(cMetricInChart4 g_ext c)⁻¹` is bounded on every compact `K ⊆ c.target`,
so `D σ μ ν ∈ L^p_{loc}` is equivalent to local `L^p`-integrability of the weak Levi-Civita
Christoffel symbols (`p = 2` being Christodoulou's `C⁰ ∩ W^{1,2}_{loc}` regularity class). -/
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

/-- Weak Levi-Civita Christoffel array associated to weak metric partial derivatives `D` in a
chart `c`. On any smooth open subset of `c.target`, `D σ μ ν = pderiv4 σ (g̃ · μ ν)` a.e. and
`weakChristoffel4` agrees a.e. with `christoffel4`. -/
def weakChristoffel4 (g_mat : Sym2Field4) (D : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ)
    (y : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g_mat y)⁻¹ σ ρ *
    (D μ ν ρ y + D ν μ ρ y - D ρ μ ν y)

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

/-- Proper `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)`. For `p = 2`,
this is Christodoulou's weak-solution Strong Cosmic Censorship extension class (continuous
nondegenerate metric with locally square-integrable weak connection). -/
structure IsProperC0W1pLocExtension4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : ℝ)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Prop where
  one_le_p : 1 ≤ p
  toC0 : IsProperC0Extension4 g g_ext ι
  weak_w1p : HasWeakChartDerivativesInLpLoc4 g_ext p

/-- Tangent velocity vector `γ'(s) ∈ T_{γ(s)} X` of a differentiable curve `γ : ℝ → X`. -/
def curveVelocity4 {X : Type*} [TopologicalSpace X]
    [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    (γ : ℝ → X) (s : ℝ) : TangentSpace I₄ (γ s) :=
  mfderiv 𝓘(ℝ, ℝ) I₄ γ s (1 : ℝ)

/-- Sbierski's future timelike boundary `∂⁺ ι(M) ⊆ M_ext` of a `C⁰` extension: points
`p_ext ∉ range ι` reached at `s = 1` by a smooth `g_ext`-timelike curve `γ : ℝ → M_ext` on
`[0, 1]` whose interior `γ([0, 1))` lies in `range ι` and is future-directed with respect to `T`. -/
def futureBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ γ : ℝ → M_ext,
      ContMDiffOn 𝓘(ℝ, ℝ) I₄ ∞ γ (Set.Icc 0 1) ∧
      γ 1 = p_ext ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity4 γ s) (curveVelocity4 γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x)) (curveVelocity4 γ s) < 0)}

/-- Sbierski's past timelike boundary `∂⁻ ι(M) ⊆ M_ext` of a `C⁰` extension. -/
def pastBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ γ : ℝ → M_ext,
      ContMDiffOn 𝓘(ℝ, ℝ) I₄ ∞ γ (Set.Icc 0 1) ∧
      γ 1 = p_ext ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity4 γ s) (curveVelocity4 γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          0 < g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x)) (curveVelocity4 γ s))}

/-- Spatial projection `y' = (y₁, y₂, y₃) ∈ ℝ³` of `y ∈ ℝ⁴` together with insertion `(y₀, y')`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

def splitSpatial4 (y : Vec4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 1, y 2, y 3]

def joinTimeSpatial4 (y₀ : ℝ) (y' : Vec3) : Vec4 :=
  mkVec4 y₀ (y' 0) (y' 1) (y' 2)

/-- Lowered coordinate Riemann curvature tensor `R_{μνρσ}(y) = ∑_λ g_{μλ}(y) R^λ_{νρσ}(y)`. -/
def loweredRiemann4 (g : Sym2Field4) (y : Vec4) (μ ν ρ σ : Fin 4) : ℝ :=
  ∑ lam : Fin 4, g y μ lam * riemann4 g y lam ν ρ σ

/-- Squared Euclidean Frobenius norm `∑_{σ,μ,ν} (Γ^σ_{μν}(y))²` of `christoffel4 g y`. -/
def christoffelFrobSq4 (g : Sym2Field4) (y : Vec4) : ℝ :=
  ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (christoffel4 g y σ μ ν) ^ 2

/-- Squared Euclidean Frobenius norm `∑_{μ,ν} (W_{μν})²` of a `4 × 4` matrix / bivector `W`. -/
def bivectorFrobSq4 (W : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (W μ ν) ^ 2

/-- Shifted-graph Riemann curvature integral
`ℐ_{T,χ}(τ) = ∫_{y' ∈ ℝ³} χ(y') (∫_{y₀ ∈ (f(y') - τ₀, f(y') - τ)} ∑_{μ,ν,ρ,σ} T^{μνρσ}(y₀, y') R̃_{μνρσ}(y₀, y') dy₀) dy'`
below a Lipschitz boundary graph `y₀ = f(y')`. -/
def shiftedCurvatureIntegral4
    (g_chart : Sym2Field4)
    (T_test : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (f : Vec3 → ℝ) (χ : Vec3 → ℝ) (τ₀ τ : ℝ) : ℝ :=
  ∫ y' : Vec3, χ y' *
    (∫ s in Set.Ioo τ τ₀,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        T_test (joinTimeSpatial4 (f y' - s) y') μ ν ρ σ *
          loweredRiemann4 g_chart (joinTimeSpatial4 (f y' - s) y') μ ν ρ σ)

/-- Open past half-space `{x ∈ ℝ⁴ | x₁ < 0}` (`v = x₁ < 0`, `u = x₀ ∈ ℝ`, `(X, Y) = (x₂, x₃) ∈ ℝ²`)
for four-dimensional Brinkmann pure-vacuum spacetimes approaching a singular null horizon `{v = 0}`. -/
def brinkmannHalfSpace4 : TopologicalSpace.Opens Vec4 :=
  ⟨{x : Vec4 | x 1 < 0}, isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1) continuous_const⟩

/-- Four-dimensional spatially inhomogeneous Brinkmann metric
`g_H = -2 du dv + H(v, X, Y) dv² + dX² + dY²` in coordinates `(u, v, X, Y) = (x₀, x₁, x₂, x₃)`.
Whenever `∂²_X H + ∂²_Y H = 0` on `brinkmannHalfSpace4`, `g_H` is an exact four-dimensional pure
Einstein vacuum metric (`SatisfiesEinsteinVacuum4` / `LorentzianMetric.IsVacuum`). -/
def brinkmannMetric4 (H : ℝ → ℝ → ℝ → ℝ) : Sym2Field4 := fun x =>
  !![(0 : ℝ), -1, 0, 0;
     -1, H (x 1) (x 2) (x 3), 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Cubic transverse harmonic polynomial `P₃(X, Y) = X³ - 3 X Y²` (`∂²_X P₃ + ∂²_Y P₃ = 0`),
whose Brinkmann pure-vacuum wave `H(v, X, Y) = h(v) P₃(X, Y)` has spatially varying Weyl curvature
`R_{v X v X} = -3 h(v) X` and breaks all transverse spatial translation and rotation symmetries. -/
def cubicHarmonic2D (X Y : ℝ) : ℝ :=
  X ^ 3 - 3 * X * Y ^ 2

end TruthMines.StrongCosmicCensorship
