module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TruthMines.Results.BlackHoleUniqueness.Statement.Geometry
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Contracting
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann

/-!
# Shared vocabulary for `TruthMines.Results.StrongCosmicCensorship`

Verbatim definitions extracted from `Defs`, `BoundaryChart`, `DoubleNullCurvatureObstruction`,
`DoubleNullDomain`, `UnpolarizedTidalPropagation`, `CauchyHorizonScreenCurrentBase`,
`PolarizedSzekeresKernel`, and `PolarizedSzekeresVacuum`.
Uses `PseudoRiemannianMetric.compatible_torsionFree_smooth` from
`TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection` for proof-irrelevant connection
smoothness arguments in place of `PseudoRiemannianMetric.compatible_torsionFree_smooth`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel

local notation "I₄" => 𝓘(ℝ, Vec4)

-- From Defs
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


/-- Lowered coordinate Riemann curvature tensor
`R_{abcd}(y) = ∑_λ g_{dλ}(y) R^λ_{cab}(y) = g(R(∂_a, ∂_b) ∂_c, ∂_d)`, matching the exact slot
convention of `TruthMines.Core.Geometry.Lorentzian.CurvatureOperator.loweredRiemann`. -/
def loweredRiemann4 (g : Sym2Field4) (y : Vec4) (a b c d : Fin 4) : ℝ :=
  ∑ lam : Fin 4, g y d lam * riemann4 g y lam c a b


/-- Four-dimensional expanding polarized `G₂`-symmetric coordinate metric in local Szekeres
double-null form
`g_{η,ψ} = -2 e^{2 η(u, v)} du dv + (3 + u + v)(e^{2 ψ(u, v)} dx² + e^{-2 ψ(u, v)} dy²)`
in coordinates `(u, v, x, y) = (x₀, x₁, x₂, x₃)`. Because the transverse area factor `3 + u + v`
increases strictly to the future along both null directions `∂_u` and `∂_v` on
`(-1, +∞)_u × (-1, 0)_v × ℝ²`, this represents an expanding polarized `G₂`-symmetric vacuum
region (polarized Gowdy-type, with timelike area gradient) rather than a focusing colliding-plane-wave interaction region.
Whenever `ψ` solves the Euler–Poisson–Darboux wave equation
`2(3 + u + v) ψ_{uv} + ψ_u + ψ_v = 0` and `η` satisfies
`η_u = -1/(4(3 + u + v)) + (3 + u + v) ψ_u²`, `η_v = -1/(4(3 + u + v)) + (3 + u + v) ψ_v²`,
`polarizedSzekeresMetric4 η ψ` satisfies the Einstein vacuum equations; for the
Euler–Poisson–Darboux kernel family `polarizedSzekeresVacuumMetric4` in
`PolarizedSzekeresVacuum.lean`, its lowered Riemann bivector operator has trivial kernel
(`polarizedSzekeresVacuum_riemannBivector_ker_trivial`). -/
def polarizedSzekeresMetric4 (η ψ : ℝ → ℝ → ℝ) : Sym2Field4 := fun x =>
  let u := x 0
  let v := x 1
  let U := 3 + u + v
  !![(0 : ℝ), -Real.exp (2 * η u v), 0, 0;
     -Real.exp (2 * η u v), 0, 0, 0;
     0, 0, U * Real.exp (2 * ψ u v), 0;
     0, 0, 0, U * Real.exp (-2 * ψ u v)]


-- From BoundaryChart
/-- A time-oriented Lorentzian manifold `(M, g, T)` has compact smooth causal diamonds if for
every pair of points `x₀, x₁ ∈ M`, the set of points lying on smooth future-directed `g`-timelike
curves `β : ℝ → M` from `β(0) = x₀` to `β(1) = x₁` has compact closure in `M`. -/
def HasCompactCausalDiamonds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) : Prop :=
  ∀ x₀ x₁ : M,
    IsCompact (closure {z : M | ∃ β : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β ∧
      β 0 = x₀ ∧ β 1 = x₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        g.form (β t) (curveVelocity4 β t) (curveVelocity4 β t) < 0 ∧
        g.form (β t) (T.vec (β t)) (curveVelocity4 β t) < 0) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, β t = z})


-- From DoubleNullDomain
/-- Future outgoing-complete double-null open horizon domain
`(-1, +∞)_u × (-1, 0)_v × ℝ² = {z ∈ ℝ⁴ | -1 < z₀ ∧ -1 < z₁ ∧ z₁ < 0}`. -/
def futureHorizonDomain4 : TopologicalSpace.Opens Vec4 :=
  ⟨{z : Vec4 | -1 < z 0 ∧ -1 < z 1 ∧ z 1 < 0}, by
    have c0 : Continuous fun z : Vec4 => z 0 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
    have c1 : Continuous fun z : Vec4 => z 1 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    exact (isOpen_lt continuous_const c0).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const))⟩


/-- `4 × 4` diagonal double-null metric matrix
`g = -4 a du dv + f₁ dx² + f₂ dy²` (`g₀₁ = g₁₀ = -2 a, g₂₂ = f₁, g₃₃ = f₂`). -/
def diagDoubleNullMat4 (a f₁ f₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(0 : ℝ), -2 * a, 0, 0;
     -2 * a, 0, 0, 0;
     0, 0, f₁, 0;
     0, 0, 0, f₂]


/-- Coordinate matrix field `z ↦ diagDoubleNullMat4 (A z₀ z₁) (F₁ z₀ z₁) (F₂ z₀ z₁)`. -/
def diagDoubleNullField4 (A F₁ F₂ : ℝ → ℝ → ℝ) : Sym2Field4 := fun z =>
  diagDoubleNullMat4 (A (z 0) (z 1)) (F₁ (z 0) (z 1)) (F₂ (z 0) (z 1))


/-- A constant tangent vector `v₀ : Vec4` on a nonempty open Euclidean domain `U : Opens Vec4`
defines a continuous tangent bundle section. -/
lemma open_continuous_const_vec4 (U : TopologicalSpace.Opens Vec4) (v₀ : Vec4) :
    Continuous (fun x : U => (TotalSpace.mk' Vec4 x v₀ :
      Bundle.TotalSpace Vec4 (TangentSpace I₄ : U → Type _))) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hsm := AtlasChart.field_smooth (chartAt Vec4 x)
    (IsManifold.chart_mem_maximalAtlas x) v₀ (mem_chart_source Vec4 x)
  have heq : (fun y : U => (TotalSpace.mk' Vec4 y
      (AtlasChart.field (chartAt Vec4 x) v₀ y) :
      Bundle.TotalSpace Vec4 (TangentSpace I₄ : U → Type _))) =
      (fun y : U => TotalSpace.mk' Vec4 y v₀) := by
    funext y
    have h_frame : AtlasChart.field (chartAt Vec4 x) v₀ y = v₀ := by
      change (mfderiv I₄ I₄ (fun z : U => (z : Vec4)) y).inverse v₀ = v₀
      have id_map : mfderiv I₄ I₄ (fun z : U => (z : Vec4)) y = ContinuousLinearMap.id ℝ Vec4 :=
        mfderiv_extChartAt_self (I := I₄) (x := y)
      rw [id_map]
      change (ContinuousLinearMap.id ℝ Vec4).inverse v₀ = v₀
      rw [ContinuousLinearMap.inverse_id]
      rfl
    exact congrArg (TotalSpace.mk' Vec4 y) h_frame
  rw [← heq]
  exact hsm.continuousAt

lemma diagDoubleNullMat4_isSymm (a f₁ f₂ : ℝ) :
    (diagDoubleNullMat4 a f₁ f₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagDoubleNullMat4]


lemma diagDoubleNullMat4_det (a f₁ f₂ : ℝ) :
    (diagDoubleNullMat4 a f₁ f₂).det = -4 * a ^ 2 * f₁ * f₂ := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [diagDoubleNullMat4, Matrix.det_fin_three, Fin.succAbove]
  ring


lemma bilinForm4_diagDoubleNullMat4 (a f₁ f₂ : ℝ) (u v : Vec4) :
    bilinForm4 (diagDoubleNullMat4 a f₁ f₂) u v =
      -2 * a * (u 0 * v 1 + u 1 * v 0) + f₁ * (u 2 * v 2) + f₂ * (u 3 * v 3) := by
  unfold bilinForm4
  simp [Fin.sum_univ_four, diagDoubleNullMat4]
  ring


lemma matrixPair4_diagDoubleNullMat4 (a f₁ f₂ : ℝ) (u v : Vec4) :
    matrixPair4 (diagDoubleNullMat4 a f₁ f₂) u v =
      -2 * a * (u 0 * v 1 + u 1 * v 0) + f₁ * (u 2 * v 2) + f₂ * (u 3 * v 3) := by
  rw [show matrixPair4 (diagDoubleNullMat4 a f₁ f₂) u v = bilinForm4 (diagDoubleNullMat4 a f₁ f₂) u v from by
    change (Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (diagDoubleNullMat4 a f₁ f₂)) u v = _
    rw [Matrix.toBilin_apply]; unfold bilinForm4
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    change u i * diagDoubleNullMat4 a f₁ f₂ i j * v j = diagDoubleNullMat4 a f₁ f₂ i j * u i * v j; ring,
    bilinForm4_diagDoubleNullMat4]


/-- Pointwise Lorentzian index-one certificate `(-, +, +, +)` for `diagDoubleNullMat4 a f₁ f₂`
whenever `a > 0, f₁ > 0, f₂ > 0`. -/
lemma isLorentzianMatrix4_diagDoubleNull {a f₁ f₂ : ℝ}
    (ha : 0 < a) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    IsLorentzianMatrix4 (diagDoubleNullMat4 a f₁ f₂) where
  isSymm := diagDoubleNullMat4_isSymm a f₁ f₂
  det_neg := by
    rw [diagDoubleNullMat4_det]
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    nlinarith [mul_pos (mul_pos ha2 hf₁) hf₂]
  timelike_exists := by
    refine ⟨mkVec4 1 1 0 0, ?_⟩
    unfold quadForm4
    rw [bilinForm4_diagDoubleNullMat4]
    simp [mkVec4]
    linarith
  spacelike3_exists := by
    refine ⟨mkVec4 1 (-1) 0 0, mkVec4 0 0 1 0, mkVec4 0 0 0 1, ?_⟩
    intro c₁ c₂ c₃ hne
    unfold quadForm4
    rw [bilinForm4_diagDoubleNullMat4]
    have h0 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 0 = c₁ := by
      simp [mkVec4]
    have h1 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 1 = -c₁ := by
      simp [mkVec4]
    have h2 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 2 = c₂ := by
      simp [mkVec4]
    have h3 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 3 = c₃ := by
      simp [mkVec4]
    rw [h0, h1, h2, h3]
    have hval : -2 * a * (c₁ * -c₁ + -c₁ * c₁) + f₁ * (c₂ * c₂) + f₂ * (c₃ * c₃) =
        4 * a * c₁ ^ 2 + f₁ * c₂ ^ 2 + f₂ * c₃ ^ 2 := by ring
    rw [hval]
    have h1_nn : 0 ≤ 4 * a * c₁ ^ 2 := by positivity
    have h2_nn : 0 ≤ f₁ * c₂ ^ 2 := by positivity
    have h3_nn : 0 ≤ f₂ * c₃ ^ 2 := by positivity
    rcases hne with hc₁ | hc₂ | hc₃
    · have : 0 < 4 * a * c₁ ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hc₁)
      linarith
    · have : 0 < f₁ * c₂ ^ 2 := mul_pos hf₁ (sq_pos_of_ne_zero hc₂)
      linarith
    · have : 0 < f₂ * c₃ ^ 2 := mul_pos hf₂ (sq_pos_of_ne_zero hc₃)
      linarith


lemma uvProj_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 0, z 1)) :=
  ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff).prodMk
    ((EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff)


lemma mapsTo_uvProj :
    Set.MapsTo (fun z : Vec4 => (z 0, z 1)) (futureHorizonDomain4 : Set Vec4)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2⟩


/-- Smooth positive diagonal double-null metric data on `futureHorizonDomain4 = (-1, +∞) × (-1, 0) × ℝ²`. -/
structure DiagDoubleNullData4 where
  A : ℝ → ℝ → ℝ
  F₁ : ℝ → ℝ → ℝ
  F₂ : ℝ → ℝ → ℝ
  hA_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => A p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hF₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F₁ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hF₂_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F₂ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hA_pos : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < A u v
  hF₁_pos : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < F₁ u v
  hF₂_pos : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < F₂ u v


lemma smooth_A_vec4 (D : DiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.A (z 0) (z 1)) (futureHorizonDomain4 : Set Vec4) :=
  D.hA_smooth.comp uvProj_contDiff.contDiffOn mapsTo_uvProj


lemma smooth_F₁_vec4 (D : DiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.F₁ (z 0) (z 1)) (futureHorizonDomain4 : Set Vec4) :=
  D.hF₁_smooth.comp uvProj_contDiff.contDiffOn mapsTo_uvProj


lemma smooth_F₂_vec4 (D : DiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.F₂ (z 0) (z 1)) (futureHorizonDomain4 : Set Vec4) :=
  D.hF₂_smooth.comp uvProj_contDiff.contDiffOn mapsTo_uvProj


namespace DiagDoubleNullData4
/-- Associated `Sym2Field4` on `Vec4`. -/
def field (D : DiagDoubleNullData4) : Sym2Field4 :=
  diagDoubleNullField4 D.A D.F₁ D.F₂


lemma smooth_field (D : DiagDoubleNullData4) :
    ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.field z i j)
      (futureHorizonDomain4 : Set Vec4) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [field, diagDoubleNullField4, diagDoubleNullMat4, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact contDiffOn_const
  · exact contDiffOn_const.mul (smooth_A_vec4 D)
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.mul (smooth_A_vec4 D)
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact smooth_F₁_vec4 D
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact smooth_F₂_vec4 D


lemma isLorentzian (D : DiagDoubleNullData4) :
    IsLorentzianMetric4 D.field (futureHorizonDomain4 : Set Vec4) := by
  intro z hz
  exact isLorentzianMatrix4_diagDoubleNull
    (D.hA_pos (z 0) hz.1 (z 1) ⟨hz.2.1, hz.2.2⟩)
    (D.hF₁_pos (z 0) hz.1 (z 1) ⟨hz.2.1, hz.2.2⟩)
    (D.hF₂_pos (z 0) hz.1 (z 1) ⟨hz.2.1, hz.2.2⟩)


/-- Smooth intrinsic Lorentzian metric on `futureHorizonDomain4` realized by `D`. -/
def metric (D : DiagDoubleNullData4) : LorentzianMetric I₄ futureHorizonDomain4 :=
  lorentzianOfComponents futureHorizonDomain4 D.field D.smooth_field D.isLorentzian


/-- Global time orientation `T = ∂_u + ∂_v = mkVec4 1 1 0 0` on `(futureHorizonDomain4, D.metric)`. -/
def timeOrient (D : DiagDoubleNullData4) : TimeOrientation4 D.metric where
  vec _ := mkVec4 1 1 0 0
  continuous_vec := open_continuous_const_vec4 futureHorizonDomain4 (mkVec4 1 1 0 0)
  timelike x := by
    change matrixPair4 (D.field x) (mkVec4 1 1 0 0) (mkVec4 1 1 0 0) < 0
    unfold field diagDoubleNullField4
    rw [matrixPair4_diagDoubleNullMat4]
    have hA := D.hA_pos ((x : Vec4) 0) x.2.1 ((x : Vec4) 1) ⟨x.2.2.1, x.2.2.2⟩
    simp [mkVec4]
    linarith

end DiagDoubleNullData4

/-- Smooth diagonal double-null data in exponential log-metric form:
`g = -4 e^{2 η(u, v)} du dv + e^{2 f₁(u, v)} dx² + e^{2 f₂(u, v)} dy²` on `futureHorizonDomain4`. -/
structure ExpDiagDoubleNullData4 where
  η : ℝ → ℝ → ℝ
  f₁ : ℝ → ℝ → ℝ
  f₂ : ℝ → ℝ → ℝ
  hη_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => η p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hf₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f₁ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hf₂_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f₂ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)


namespace ExpDiagDoubleNullData4
/-- Associated positive `DiagDoubleNullData4` with `A = e^{2η}, F₁ = e^{2f₁}, F₂ = e^{2f₂}`. -/
def toDiag (E : ExpDiagDoubleNullData4) : DiagDoubleNullData4 where
  A u v := Real.exp (2 * E.η u v)
  F₁ u v := Real.exp (2 * E.f₁ u v)
  F₂ u v := Real.exp (2 * E.f₂ u v)
  hA_smooth := (contDiffOn_const.mul E.hη_smooth).exp
  hF₁_smooth := (contDiffOn_const.mul E.hf₁_smooth).exp
  hF₂_smooth := (contDiffOn_const.mul E.hf₂_smooth).exp
  hA_pos _ _ _ _ := Real.exp_pos _
  hF₁_pos _ _ _ _ := Real.exp_pos _
  hF₂_pos _ _ _ _ := Real.exp_pos _

end ExpDiagDoubleNullData4

-- From DoubleNullCurvatureObstruction
/-- Intrinsic evaluation `(∇_X α)(Y)(p) = X(α(Y))(p) - α_p(D_X Y)` of the covariant derivative
of a `1`-form `α` along tangent fields `X, Y` on `(M, g)`. -/
def covDeriv1FormEval4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (α : (q : M) → TangentSpace I₄ q →L[ℝ] ℝ)
    (X Y : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  mvfderiv I₄ (fun q => α q (Y q)) p (X p) - α p (D Y p (X p))


/-- Intrinsic wedge product `(α ∧ β)_p(u, v) = α_p(u) β_p(v) - α_p(v) β_p(u)` of two `1`-forms on `M`. -/
def intrinsicWedge2Form4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (α β : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ) (p : M)
    (u v : TangentSpace I₄ p) : ℝ :=
  α p u * β p v - α p v * β p u


/-- A `1`-form `α` on `M` is smooth (`C^∞`) when pairing `α` with any vector field that is `C^∞` at
`p` yields a scalar function that is `C^∞` at `p`. -/
def IsSmooth1Form4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (α : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ) : Prop :=
  ∀ (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
    ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent ∞ (fun q => Bundle.TotalSpace.mk' Vec4 q (X q)) p →
    ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q => α q (X q)) p


/-- Intrinsic double-null semi-orthonormal coframe and tidal curvature structure on a smooth
four-dimensional time-oriented Lorentzian manifold `(M, g, T)`. No coordinate system of `M`, no
Killing symmetry, and no parallel bivector are assumed. -/
structure IntrinsicDoubleNullTidalStructure4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) (q_conn : ℝ) where
  V_max : ℝ
  hV_max_pos : 0 < V_max
  V_opt : M → ℝ
  U_aff : M → ℝ
  hV_smooth : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ V_opt
  hU_smooth : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ U_aff
  hV_range : ∀ p : M, V_opt p ∈ Set.Ioo (-V_max) 0
  hU_pos : ∀ p : M, 0 < U_aff p
  w₀ : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ
  e₁ : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ
  e₂ : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ
  hw₀_smooth : IsSmooth1Form4 w₀
  he₁_smooth : IsSmooth1Form4 e₁
  he₂_smooth : IsSmooth1Form4 e₂
  hmetric_decomp : ∀ (p : M) (u v : TangentSpace I₄ p),
    g.form p u v =
      w₀ p u * (mvfderiv I₄ V_opt p v) +
      (mvfderiv I₄ V_opt p u) * w₀ p v +
      e₁ p u * e₁ p v + e₂ p u * e₂ p v
  lam_lapse : M → ℝ
  Φ_lapse : ℝ → ℝ
  hlam_pos : ∀ p : M, 0 < lam_lapse p
  hΦ_cont : Continuous Φ_lapse
  hlam_le : ∀ p : M, lam_lapse p ≤ Φ_lapse (U_aff p)
  hw₀_collinear : ∀ (p : M) (u : TangentSpace I₄ p),
    w₀ p u = -lam_lapse p * (mvfderiv I₄ U_aff p u)
  hdV_pos_on_future : ∀ (p : M) (u : TangentSpace I₄ p),
    g.form p u u < 0 → g.form p (T.vec p) u < 0 →
      0 < mvfderiv I₄ V_opt p u
  hfuture_complete :
    ∀ (τ₀ C_spd δ : ℝ), 0 < τ₀ → 0 < δ →
      ∀ σ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 σ (Set.Ioc 0 τ₀) →
        (∀ s ∈ Set.Ioc 0 τ₀, V_opt (σ τ₀) ≤ V_opt (σ s) ∧ V_opt (σ s) ≤ -δ) →
        (∀ s ∈ Set.Ioc 0 τ₀, U_aff (σ τ₀) ≤ U_aff (σ s) ∧ U_aff (σ s) ≤ U_aff (σ τ₀) + C_spd * τ₀) →
        (∀ s ∈ Set.Ioc 0 τ₀,
          |mvfderiv I₄ V_opt (σ s) (curveVelocity4 σ s)| +
          |mvfderiv I₄ U_aff (σ s) (curveVelocity4 σ s)| +
          |e₁ (σ s) (curveVelocity4 σ s)| +
          |e₂ (σ s) (curveVelocity4 σ s)| ≤ C_spd) →
        ∃ x_lim : M, Filter.Tendsto σ (𝓝[>] (0 : ℝ)) (𝓝 x_lim)
  H_opt : ℝ → ℝ
  C_opt : ℝ
  hH_opt_meas : Measurable H_opt
  hH_opt_nn : ∀ v : ℝ, 0 ≤ H_opt v
  hH_opt_int : Integrable H_opt (volume.restrict (Set.Ioo (-V_max) 0))
  hC_opt_nn : 0 ≤ C_opt
  hray_ode_U :
    ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)),
      g.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
      ∀ (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
        MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
          (fun q => Bundle.TotalSpace.mk' Vec4 q (X q)) p →
        g.form p (X p) (X p) < 0 → g.form p (T.vec p) (X p) < 0 →
        |covDeriv1FormEval4 D (mvfderiv I₄ U_aff) X X p| ≤
          (mvfderiv I₄ U_aff p (X p)) *
            (H_opt (V_opt p) * (mvfderiv I₄ V_opt p (X p)) +
             (C_opt / (U_aff p) ^ 2) * (mvfderiv I₄ U_aff p (X p)))
  hray_ode_V :
    ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)),
      g.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
      ∀ (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
        MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
          (fun q => Bundle.TotalSpace.mk' Vec4 q (X q)) p →
        g.form p (X p) (X p) < 0 → g.form p (T.vec p) (X p) < 0 →
        |covDeriv1FormEval4 D (mvfderiv I₄ V_opt) X X p| ≤
          (mvfderiv I₄ V_opt p (X p)) *
            (H_opt (V_opt p) * (mvfderiv I₄ V_opt p (X p)) +
             C_opt * (mvfderiv I₄ U_aff p (X p)))
  H_conn : ℝ → ℝ
  hH_conn_meas : Measurable H_conn
  hH_conn_nn : ∀ v : ℝ, 0 ≤ H_conn v
  hH_conn_lq : MemLp H_conn (ENNReal.ofReal q_conn) (volume.restrict (Set.Ioo (-V_max) 0))
  hconn_band :
    ∀ (U₁ U₂ : ℝ), 0 < U₁ → U₁ ≤ U₂ →
      ∃ C_band : ℝ, 0 ≤ C_band ∧
        ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)),
          g.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
          ∀ (X Y : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
            MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
              (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p →
            U_aff p ∈ Set.Icc U₁ U₂ →
            let N_frame := fun v : TangentSpace I₄ p =>
              |mvfderiv I₄ V_opt p v| + |mvfderiv I₄ U_aff p v| +
              |e₁ p v| + |e₂ p v|
            |covDeriv1FormEval4 D (mvfderiv I₄ V_opt) X Y p| +
            |covDeriv1FormEval4 D (mvfderiv I₄ U_aff) X Y p| +
            |covDeriv1FormEval4 D e₁ X Y p| +
            |covDeriv1FormEval4 D e₂ X Y p| ≤
              C_band * (1 + H_conn (V_opt p)) * N_frame (X p) * N_frame (Y p)
  R_low : ℝ → ℝ
  hR_low_cont : ContinuousOn R_low (Set.Ioo (-V_max) 0)
  hR_low_nn : ∀ v : ℝ, 0 ≤ R_low v
  H_rem : ℝ → ℝ
  hH_rem_meas : Measurable H_rem
  hH_rem_nn : ∀ v : ℝ, 0 ≤ H_rem v
  hH_rem_int : Integrable H_rem (volume.restrict (Set.Ioo (-V_max) 0))
  hR_decomp :
    ∀ (U₁ U₂ : ℝ), 0 < U₁ → U₁ ≤ U₂ →
      ∃ c_low_band C_rem_band : ℝ, 0 < c_low_band ∧ 0 ≤ C_rem_band ∧
        ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
          (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (p : M),
          U_aff p ∈ Set.Icc U₁ U₂ →
          ∃ R₀₁₀₁ R₀₂₀₂ R₀₃₀₃ R₁₃₁₃ R₂₃₂₃ R₀₂₁₂ R₀₃₁₃ : ℝ,
            c_low_band * R_low (V_opt p) ≤ R₁₃₁₃ ∧
            |R₀₁₀₁| + |R₀₂₀₂| + |R₀₃₀₃| + |R₂₃₂₃| + |R₀₂₁₂| + |R₀₃₁₃| ≤
              C_rem_band * H_rem (V_opt p) ∧
            ∀ u₁ u₂ u₃ u₄ : TangentSpace I₄ p,
              let dV := mvfderiv I₄ V_opt
              (loweredRiemann g.toPseudoRiemannianMetric D
                  (PseudoRiemannianMetric.compatible_torsionFree_smooth g.toPseudoRiemannianMetric D hg ht) ht p).eval
                  u₁ u₂ u₃ u₄ =
                R₀₁₀₁ * (intrinsicWedge2Form4 w₀ dV p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ dV p u₃ u₄) +
                R₀₂₀₂ * (intrinsicWedge2Form4 w₀ e₁ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₁ p u₃ u₄) +
                R₀₃₀₃ * (intrinsicWedge2Form4 w₀ e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₂ p u₃ u₄) +
                (-R₁₃₁₃) * (intrinsicWedge2Form4 dV e₁ p u₁ u₂ *
                            intrinsicWedge2Form4 dV e₁ p u₃ u₄) +
                R₁₃₁₃ * (intrinsicWedge2Form4 dV e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 dV e₂ p u₃ u₄) +
                R₂₃₂₃ * (intrinsicWedge2Form4 e₁ e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 e₁ e₂ p u₃ u₄) +
                R₀₂₁₂ * (intrinsicWedge2Form4 w₀ e₁ p u₁ u₂ *
                         intrinsicWedge2Form4 dV e₁ p u₃ u₄ +
                         intrinsicWedge2Form4 dV e₁ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₁ p u₃ u₄) +
                R₀₃₁₃ * (intrinsicWedge2Form4 w₀ e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 dV e₂ p u₃ u₄ +
                         intrinsicWedge2Form4 dV e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₂ p u₃ u₄)


-- From UnpolarizedTidalPropagation
section UnpolarizedTidalPart
/-- Two-element screen frame selector `0 ↦ E₁`, `1 ↦ E₂`. -/
def screenField4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) :
    Fin 2 → PseudoRiemannianMetric.TangentField I₄ M
  | 0 => E₁
  | 1 => E₂

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]


/-- Smoothness on `U ⊆ M` of a tangent vector field `X` on a 4-manifold `M`. -/
abbrev SmoothTangentFieldOn4
    (U : Set M) (X : PseudoRiemannianMetric.TangentField I₄ M) : Prop :=
  ContMDiffOn (𝓘(ℝ, Vec4)) (𝓘(ℝ, Vec4)).tangent ∞
    (fun q => TotalSpace.mk' Vec4 (E := TangentSpace (𝓘(ℝ, Vec4))) q (X q)) U


/-- Screen spin connection coefficient `ω_spin(p) = g(∇_{e₄} E₁, E₂)(p)` along `e₄`. -/
def omegaSpin4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  g.form p (along D e₄ E₁ p) (E₂ p)


/-- Null tidal curvature matrix `α_{AB}(p) = g(R(e₄, E_A) e₄, E_B)(p)` built from the intrinsic
fibrewise `curvatureTensor` in `TruthMines.Core.Geometry.Lorentzian.CurvatureTensor`. -/
def alphaTidal4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (A B : Fin 2) (p : M) : ℝ :=
  g.form p (curvatureTensor D hs ht p (e₄ p) (screenField4 E₁ E₂ A p) (e₄ p))
    (screenField4 E₁ E₂ B p)


/-- Complex trace-free tidal curvature scalar
`Ψ_α^{tf}(p) = (1/2)(α₁₁ - α₂₂) + i · (1/2)(α₁₂ + α₂₁)`. In 4D Einstein vacuum (`Ric(e₄, e₄) = 0`),
`α` is already symmetric and trace-free so `Ψ_α^{tf} = α₁₁ + i α₁₂`. -/
def psiAlphaTf4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℂ :=
  ⟨(1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 0 p - alphaTidal4 g D hs ht e₄ E₁ E₂ 1 1 p),
   (1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 1 p + alphaTidal4 g D hs ht e₄ E₁ E₂ 1 0 p)⟩

end UnpolarizedTidalPart

-- From CauchyHorizonScreenCurrentBase
/-- Coordinate `4 × 4` symmetric matrix of the standard unpolarized double-null metric
`g = -4 Ω² du dV + ∑_{A,B=0}^1 γ_{AB} (dθ^A - s^A du)(dθ^B - s^B du)` in `(u, V, θ¹, θ²)`
coordinates (`0 ↦ u`, `1 ↦ V`, `2 ↦ θ¹`, `3 ↦ θ²`). -/
def oneSidedDoubleNullMetricMat4
    (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let du : Fin 4 → ℝ := ![1, 0, 0, 0]
  let dV : Fin 4 → ℝ := ![0, 1, 0, 0]
  let θ_cov0 : Fin 4 → ℝ := ![-s 0, 0, 1, 0]
  let θ_cov1 : Fin 4 → ℝ := ![-s 1, 0, 0, 1]
  let θ_cov : Fin 2 → Fin 4 → ℝ := fun A => if A = 0 then θ_cov0 else θ_cov1
  Matrix.of (fun i j =>
    -2 * Ω ^ 2 * (du i * dV j + dV i * du j) +
      ∑ A : Fin 2, ∑ B : Fin 2, γ A B * θ_cov A i * θ_cov B j)


/-- Euclidean Frobenius-style `L¹` norm of a `2 × 2` screen matrix `A`:
`∑_{a,b : Fin 2} |A a b|`. -/
def screenMatAbsSum2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, |A a b|


/-- Componentwise coordinate partial derivative `∂_μ A` of a `2 × 2` matrix field on `Vec4`. -/
def pderivScreenMat4 (μ : Fin 4) (A : Vec4 → Matrix (Fin 2) (Fin 2) ℝ) (z : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun a b => pderiv4 μ (fun w => A w a b) z)


/-- Intrinsic one-sided unpolarized double-null Cauchy-horizon collar on a smooth four-dimensional
time-oriented Lorentzian manifold `(M, g, T)`. No symmetry, polarization, or field equation is
assumed; on compact `(u, θ)` strips, uniform `L^∞` bounded torsion (`|∂_V b_shift| ≤ C_K`) and
tangential derivative bounds hold, while the singular transverse derivatives `∂_V Ω_ch`, `∂_V γ_ch`,
and `∂_θ ∂_V γ_ch` are controlled by `M_V ∈ C⁰ ∩ L¹` with `∫ (-V) M_V² < ∞` and
`sup (-V) M_V < ∞` (requiring no `L^q`, `q > 1`, bound on `M_V`). -/
structure OneSidedCauchyHorizonCollar4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) where
  c_ch : OpenPartialHomeomorph M Vec4
  hc_ch_atlas : c_ch ∈ IsManifold.maximalAtlas I₄ ∞ M
  I_u : Set ℝ
  V_0 : ℝ
  W_ang : Set (ℝ × ℝ)
  hI_u_open : IsOpen I_u
  hV_0_pos : 0 < V_0
  hW_ang_open : IsOpen W_ang
  htarget_eq : c_ch.target =
    {z : Vec4 | z 0 ∈ I_u ∧ z 1 ∈ Set.Ioo (-V_0) 0 ∧ (z 2, z 3) ∈ W_ang}
  Ω_ch : Vec4 → ℝ
  γ_ch : Vec4 → Matrix (Fin 2) (Fin 2) ℝ
  b_shift : Vec4 → Fin 2 → ℝ
  hΩ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ω_ch c_ch.target
  hγ_smooth : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => γ_ch z a b) c_ch.target
  hb_smooth : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b_shift z a) c_ch.target
  hγ_symm : ∀ z ∈ c_ch.target, (γ_ch z).IsSymm
  hmetric_eq : ∀ z ∈ c_ch.target, ∀ i j : Fin 4,
    metricInChart4 g.toPseudoRiemannianMetric c_ch z i j =
      oneSidedDoubleNullMetricMat4 (Ω_ch z) (γ_ch z) (b_shift z) i j
  hfuture_null : ∀ x ∈ c_ch.source, ∀ v : TangentSpace I₄ x,
    g.form x v v < 0 → g.form x (T.vec x) v < 0 →
      0 < (mvfderiv I₄ c_ch x v) 0 ∧ 0 < (mvfderiv I₄ c_ch x v) 1
  M_V : ℝ → ℝ
  hM_V_cont : ContinuousOn M_V (Set.Ioo (-V_0) 0)
  hM_V_ge_one : ∀ V ∈ Set.Ioo (-V_0) 0, 1 ≤ M_V V
  hM_V_l1 : IntegrableOn M_V (Set.Ioo (-V_0) 0)
  hM_V_moment : IntegrableOn (fun V : ℝ => (-V) * (M_V V) ^ 2) (Set.Ioo (-V_0) 0)
  hM_V_sup : ∃ C_sup : ℝ, ∀ V ∈ Set.Ioo (-V_0) 0, (-V) * M_V V ≤ C_sup
  hstrip_bounds :
    ∀ (K_u : Set ℝ) (K_ang : Set (ℝ × ℝ)),
      IsCompact K_u → K_u ⊆ I_u → IsCompact K_ang → K_ang ⊆ W_ang →
      ∃ Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ,
        0 < Ω_lo ∧ Ω_lo ≤ Ω_hi ∧ 0 < γ_lo ∧ γ_lo ≤ γ_hi ∧ 0 ≤ C_K ∧
        ∀ z : Vec4, z 0 ∈ K_u → z 1 ∈ Set.Ioo (-V_0) 0 → (z 2, z 3) ∈ K_ang →
          Ω_lo ≤ Ω_ch z ∧ Ω_ch z ≤ Ω_hi ∧
          (∀ v : Fin 2 → ℝ,
            γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, γ_ch z a b * v a * v b ∧
            ∑ a : Fin 2, ∑ b : Fin 2, γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
          (|b_shift z 0| + |b_shift z 1| ≤ C_K) ∧
          (|pderiv4 0 Ω_ch z| + |pderiv4 2 Ω_ch z| + |pderiv4 3 Ω_ch z| ≤ C_K) ∧
          (screenMatAbsSum2 (pderivScreenMat4 0 γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 2 γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 3 γ_ch z) ≤ C_K) ∧
          ((∑ a : Fin 2, (|pderiv4 1 (fun w => b_shift w a) z| +
              |pderiv4 2 (fun w => b_shift w a) z| +
              |pderiv4 3 (fun w => b_shift w a) z|)) ≤ C_K) ∧
          (|pderiv4 1 Ω_ch z| +
            screenMatAbsSum2 (pderivScreenMat4 1 γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 γ_ch) z) +
            screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 γ_ch) z) ≤
              C_K * M_V (z 1)) ∧
          (screenMatAbsSum2
              (pderivScreenMat4 0 (pderivScreenMat4 1 γ_ch) z +
                b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 γ_ch) z +
                b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 γ_ch) z) ≤
              C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 γ_ch z)))
  E₁ : PseudoRiemannianMetric.TangentField I₄ M
  E₂ : PseudoRiemannianMetric.TangentField I₄ M
  hE₁_smooth : SmoothTangentFieldOn4 c_ch.source E₁
  hE₂_smooth : SmoothTangentFieldOn4 c_ch.source E₂
  hE_in_screen : ∀ x ∈ c_ch.source,
    (mvfderiv I₄ c_ch x (E₁ x)) 0 = 0 ∧ (mvfderiv I₄ c_ch x (E₁ x)) 1 = 0 ∧
    (mvfderiv I₄ c_ch x (E₂ x)) 0 = 0 ∧ (mvfderiv I₄ c_ch x (E₂ x)) 1 = 0
  hE_orthonormal : ∀ x ∈ c_ch.source,
    g.form x (E₁ x) (E₁ x) = 1 ∧ g.form x (E₂ x) (E₂ x) = 1 ∧ g.form x (E₁ x) (E₂ x) = 0


/-- Canonical affine incoming null geodesic vector field `e₄_aff = Ω_ch⁻² ∂_V` on `H.c_ch.source`
crossing the one-sided Cauchy horizon `{V = 0}`. -/
def OneSidedCauchyHorizonCollar4.e₄_aff
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) : PseudoRiemannianMetric.TangentField I₄ M :=
  fun x => (H.Ω_ch (H.c_ch x))⁻¹ ^ 2 • AtlasChart.field H.c_ch (basisVec4 1) x


/-- Exponential redshift map `V(u̲) = -(2 κ_-)⁻¹ exp(-2 κ_- u̲)` relating Eddington–Finkelstein
coordinate `u̲ ∈ [u̲₀, ∞)` to the regular horizon-crossing coordinate `V ∈ (-V_0, 0)`. -/
def redshiftCoordV (κ_minus u_bar : ℝ) : ℝ :=
  -(2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar)


/-- Eddington–Finkelstein renormalized complex trace-free tidal curvature
`f_LS(u₀, u̲, θ) = Ω_ch(z)² e^{-4 κ_- u̲} Ψ_α^{tf}(e₄_aff)(c_ch⁻¹ z)` along the incoming
Cauchy-horizon generator `(u₀, θ)` at `z = (u₀, V(u̲), θ.1, θ.2)`. -/
def OneSidedCauchyHorizonCollar4.fLS
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (κ_minus u₀ u_bar : ℝ) (θ : ℝ × ℝ) : ℂ :=
  let z := mkVec4 u₀ (redshiftCoordV κ_minus u_bar) θ.1 θ.2
  (((H.Ω_ch z) ^ 2 * Real.exp (-4 * κ_minus * u_bar) : ℝ) : ℂ) *
    psiAlphaTf4 g D hs ht H.e₄_aff H.E₁ H.E₂ (H.c_ch.symm z)


/-- Future timelike boundary points `p_ext ∈ futureBoundary4 g T g_ext ι` of a `C⁰` extension that
admit an open ambient neighborhood `U_ext` whose pullback `ι ⁻¹' U_ext` lies in a compact interior
`(u, θ)` sub-strip `K_u × (-V_0, 0) × K_ang` of the one-sided Cauchy-horizon collar `H`. -/
def cauchyHorizonFutureBoundary4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g)
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∈ futureBoundary4 g T g_ext ι ∧
    ∃ (U_ext : Set M_ext) (K_u : Set ℝ) (K_ang : Set (ℝ × ℝ)),
      IsOpen U_ext ∧ p_ext ∈ U_ext ∧
      IsCompact K_u ∧ K_u ⊆ H.I_u ∧
      IsCompact K_ang ∧ K_ang ⊆ H.W_ang ∧
      ∀ x : M, ι x ∈ U_ext →
        x ∈ H.c_ch.source ∧ (H.c_ch x) 0 ∈ K_u ∧ ((H.c_ch x) 2, (H.c_ch x) 3) ∈ K_ang}


/-- Exponentially redshifted polynomial-tail tidal curvature blow-up along the incoming generators
of `H : OneSidedCauchyHorizonCollar4 g T`: at surface gravity `κ_minus > 0` and threshold
`u_bar0 ≥ 1` (`-redshiftCoordV κ_minus u_bar0 < H.V_0`), for every `u₀ ∈ H.I_u` and
Lebesgue-almost every `θ ∈ H.W_ang`, `f_LS(u₀, ·, θ)` is `C¹`-bounded on `[u_bar0, ∞)` with
bounded Eddington–Finkelstein spin rotation `ω_spin` and satisfies
`∫_{u_bar0}^∞ u̲^q ‖f_LS(u₀, u̲, θ)‖² du̲ = ∞`. -/
structure HasRedshiftCurvatureTailBlowUp4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) where
  κ_minus : ℝ
  u_bar0 : ℝ
  q_pow : ℝ
  hκ_pos : 0 < κ_minus
  hu_bar0_ge1 : 1 ≤ u_bar0
  hq_nn : 0 ≤ q_pow
  hV_in_collar : (2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar0) < H.V_0
  D_lc : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)
  hD_compat : g.toPseudoRiemannianMetric.Compatible D_lc
  hD_torsion : D_lc.torsion = 0
  hgenerator_blowup :
    ∀ u₀ ∈ H.I_u, ∀ᵐ θ ∂(volume.restrict H.W_ang),
      ∃ C_ω C_f C_df : ℝ,
        (∀ u_bar ≥ u_bar0,
          let z := mkVec4 u₀ (redshiftCoordV κ_minus u_bar) θ.1 θ.2
          |(H.Ω_ch z) ^ 2 * Real.exp (-2 * κ_minus * u_bar) *
              omegaSpin4 g D_lc H.e₄_aff H.E₁ H.E₂ (H.c_ch.symm z)| ≤ C_ω) ∧
        (∀ u_bar ≥ u_bar0,
          ‖H.fLS D_lc
            (PseudoRiemannianMetric.compatible_torsionFree_smooth g.toPseudoRiemannianMetric D_lc hD_compat hD_torsion)
            hD_torsion κ_minus u₀ u_bar θ‖ ≤ C_f) ∧
        (∀ u_bar ≥ u_bar0,
          ‖deriv (fun s => H.fLS D_lc
            (PseudoRiemannianMetric.compatible_torsionFree_smooth g.toPseudoRiemannianMetric D_lc hD_compat hD_torsion)
            hD_torsion κ_minus u₀ s θ) u_bar‖ ≤ C_df) ∧
        ¬ IntegrableOn (fun u_bar : ℝ =>
            u_bar ^ q_pow *
              ‖H.fLS D_lc
                (PseudoRiemannianMetric.compatible_torsionFree_smooth g.toPseudoRiemannianMetric D_lc hD_compat hD_torsion)
                hD_torsion κ_minus u₀ u_bar θ‖ ^ 2)
          (Set.Ici u_bar0)


/-- Single-chart planar-screen global outgoing-confinement data on `H : OneSidedCauchyHorizonCollar4 g T`
(`H.c_ch.source = Set.univ`, `H.I_u = Set.Ioi u_min`, `H.W_ang = Set.univ`, excluding compact `S²`
sections) with a `C²` outgoing optical profile `U_aff : (u_min, ∞) → (0, ∞)` (`U_aff' > 0`,
`U_aff(u) → ∞`) and uniform global ray, shift, lapse, and screen bounds (`hglobal_ray`). In a
first-exit graph chart around any `p_ext ∈ futureBoundary4 g T g_ext ι`, these bounds confine a
positive-measure subfamily of extension-chart vertical observer rays with finite weak
metric-derivative integral to a compact `(u, θ)` sub-strip `K_u × K_ang` as they approach the
boundary graph. -/
structure IsGlobalOneSidedCauchyHorizon4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) where
  u_min : ℝ
  hsource_univ : H.c_ch.source = Set.univ
  hI_u_eq : H.I_u = Set.Ioi u_min
  hW_ang_eq : H.W_ang = Set.univ
  U_aff : ℝ → ℝ
  C_global : ℝ
  hU_smooth : ContDiffOn ℝ 2 U_aff (Set.Ioi u_min)
  hU_pos : ∀ u > u_min, 0 < U_aff u
  hdU_pos : ∀ u > u_min, 0 < deriv U_aff u
  hU_tendsto : Filter.Tendsto U_aff Filter.atTop Filter.atTop
  hC_global_nn : 0 ≤ C_global
  hglobal_ray : ∀ z ∈ H.c_ch.target,
    |deriv (deriv U_aff) (z 0) -
        2 * ((pderiv4 0 H.Ω_ch z +
          H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
          H.b_shift z 1 * pderiv4 3 H.Ω_ch z) / H.Ω_ch z) * deriv U_aff (z 0)| /
      (deriv U_aff (z 0)) ^ 2 ≤ C_global / (U_aff (z 0)) ^ 2 ∧
    deriv U_aff (z 0) ≤ C_global ∧
    ((|pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z|) * H.Ω_ch z +
      (∑ a : Fin 2, ∑ b : Fin 2, |H.γ_ch z a b|) *
        (∑ a : Fin 2, |pderiv4 1 (fun w => H.b_shift w a) z|) ≤
      C_global * (H.Ω_ch z) ^ 2 * deriv U_aff (z 0) / U_aff (z 0)) ∧
    (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_global) ∧
    (∀ v : Fin 2 → ℝ,
      (v 0 ^ 2 + v 1 ^ 2) ≤
        C_global * (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b)) ∧
    (H.Ω_ch z ≤ C_global) ∧
    (|pderiv4 1 H.Ω_ch z| / H.Ω_ch z ≤ C_global * H.M_V (z 1)) ∧
    (∀ v : Fin 2 → ℝ,
      |∑ a : Fin 2, ∑ b : Fin 2, pderivScreenMat4 1 H.γ_ch z a b * v a * v b| ≤
        C_global * H.M_V (z 1) * (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b))


-- From PolarizedSzekeresKernel
/-- Admissible `(p_*, α)` exponent pairs for the unified Euler–Poisson–Darboux polarized Szekeres
family:
* `2 < p_* ∧ α = 0` realizes the half-open future Sobolev spectrum `[1, p_*)`;
* `2 ≤ p_* ∧ α = 2 / p_*` realizes the closed future Sobolev spectrum `[1, p_*]` (including
  critical `[1, 2]`). -/
def ValidEpdParams (p_star α : ℝ) : Prop :=
  (2 < p_star ∧ α = 0) ∨ (2 ≤ p_star ∧ α = 2 / p_star)


/-- Spectral weight `w(c) = c^{1/2 - 1/p_*} (4 - log c)^{-α}` on `c ∈ (0, 1)`. -/
def epdWeight (p_star α c : ℝ) : ℝ :=
  if c ∈ Set.Ioo (0 : ℝ) 1 then
    c ^ (1 / 2 - 1 / p_star) * (4 - Real.log c) ^ (-α)
  else 0


/-- Parametric Euler–Poisson–Darboux integral family
`J_{a,b}(u, v) = ∫_{c ∈ (0, 1)} w(c) (3 + u + c)^a (c - v)^b dc`. -/
def epdInt (w : ℝ → ℝ) (a b u v : ℝ) : ℝ :=
  ∫ c in Set.Ioo (0 : ℝ) 1, w c * (3 + u + c) ^ a * (c - v) ^ b


/-- Small explicit shear amplitude `a_0(p_*) = min(1/1000, 1/(8(1 + 2 p_*)²)) > 0`. -/
def aEpd (p_star : ℝ) : ℝ :=
  min (1 / 1000 : ℝ) (1 / (8 * (1 + 2 * p_star) ^ 2))


/-- Shear wave profile `ψ(u, v) = a_0(p_*) J_{-1/2, -1/2}(u, v)` and its exact first and second
partial derivatives on `epdDomain2`. -/
def psiEpd (p_star α u v : ℝ) : ℝ :=
  aEpd p_star * epdInt (epdWeight p_star α) (-1 / 2) (-1 / 2) u v


def dpsiEpd_u (p_star α u v : ℝ) : ℝ :=
  -(aEpd p_star / 2) * epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) u v


def dpsiEpd_v (p_star α u v : ℝ) : ℝ :=
  (aEpd p_star / 2) * epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v


/-- Quadratic energy densities `P_epd(u, v) = (3 + u + v) (∂_u ψ)²` and
`Q_epd(u, v) = (3 + u + v) (∂_v ψ)²` for the lapse exponent `etaEpd`. -/
def P_epd (p_star α u v : ℝ) : ℝ :=
  (3 + u + v) * (dpsiEpd_u p_star α u v) ^ 2


def Q_epd (p_star α u v : ℝ) : ℝ :=
  (3 + u + v) * (dpsiEpd_v p_star α u v) ^ 2


/-- Path-2 lapse exponent
`η(u, v) = -(1/4) log(3 + u + v) + ∫_{-1/2}^v Q(0, s) ds + ∫_0^u P(t, v) dt`.
Separating the `v`-singular integral at `u = 0` ensures the `u`-dependent part is continuous and
`C^∞` in `u` all the way up to `v = 0`. -/
def etaEpd (p_star α u v : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.log (3 + u + v) +
    (∫ s in (-1 / 2 : ℝ)..v, Q_epd p_star α 0 s) +
    (∫ t in (0 : ℝ)..u, P_epd p_star α t v)



lemma Ioc_ae_eq_Ioo_local (a b : ℝ) :
    (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton b)
    exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (not_lt.mp fun hlt => hx.2 ⟨hx.1.1, hlt⟩))
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    exact False.elim (hx.2 ⟨hx.1.1, hx.1.2.le⟩)


lemma rpow_anti_of_nonpos {x y b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hb : b ≤ 0) :
    y ^ b ≤ x ^ b := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hx_eq : x ^ b = (x ^ (-b))⁻¹ := by rw [← Real.rpow_neg hx.le, neg_neg]
  have hy_eq : y ^ b = (y ^ (-b))⁻¹ := by rw [← Real.rpow_neg hy.le, neg_neg]
  rw [hx_eq, hy_eq]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_le_rpow hx.le hxy (by linarith))




lemma intervalIntegral_zero_eq_setIntegral_Ioo01 (g : ℝ → ℝ) (u : ℝ) :
    (∫ t in (0 : ℝ)..u, g t) = ∫ τ in Set.Ioo (0 : ℝ) 1, u * g (τ * u) := by
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  by_cases hu : u = 0
  · simp [hu]
  · rw [intervalIntegral.integral_comp_mul_right (f := g) hu, zero_mul, one_mul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]


namespace ValidEpdParams
lemma hp_ge2 {p_star α : ℝ} (h : ValidEpdParams p_star α) : 2 ≤ p_star := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith




lemma hα_nn {p_star α : ℝ} (h : ValidEpdParams p_star α) : 0 ≤ α := by
  rcases h with ⟨_, rfl⟩ | ⟨hp, rfl⟩
  · exact le_rfl
  · exact div_nonneg (by norm_num) (by linarith)






lemma hγ_nn {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    0 ≤ 1 / 2 - 1 / p_star := by
  have : 1 / p_star ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h.hp_ge2
  linarith



end ValidEpdParams

lemma measurable_epdWeight (p_star α : ℝ) : Measurable (epdWeight p_star α) :=
  Measurable.ite isOpen_Ioo.measurableSet
    ((measurable_id.pow_const _).mul ((measurable_const.sub Real.measurable_log).pow_const _))
    measurable_const


lemma epdWeight_nonneg (p_star α c : ℝ) : 0 ≤ epdWeight p_star α c := by
  unfold epdWeight
  split_ifs with hc
  · have hlog : Real.log c ≤ 0 := Real.log_nonpos hc.1.le hc.2.le
    exact mul_nonneg (Real.rpow_nonneg hc.1.le _) (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl


lemma epdWeight_le_one {p_star α : ℝ} (h : ValidEpdParams p_star α) (c : ℝ) :
    epdWeight p_star α c ≤ 1 := by
  unfold epdWeight
  split_ifs with hc
  · have h1 : c ^ (1 / 2 - 1 / p_star) ≤ 1 :=
      Real.rpow_le_one hc.1.le hc.2.le h.hγ_nn
    have hlog : Real.log c ≤ 0 := Real.log_nonpos hc.1.le hc.2.le
    have h2 : (4 - Real.log c) ^ (-α) ≤ 1 := by
      simpa using rpow_anti_of_nonpos zero_lt_one (by linarith) (neg_nonpos.mpr h.hα_nn)
    nlinarith [Real.rpow_nonneg hc.1.le (1 / 2 - 1 / p_star),
      Real.rpow_nonneg (by linarith : 0 ≤ 4 - Real.log c) (-α)]
  · norm_num


lemma epdWeight_abs_le_one {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ∀ c ∈ Set.Ioo (0 : ℝ) 1, |epdWeight p_star α c| ≤ 1 := fun c _hc => by
  rw [abs_of_nonneg (epdWeight_nonneg p_star α c)]
  exact epdWeight_le_one h c


/-- Open domain `(-1, +∞)_u × (-3/2, 0)_v` on which the EPD integral family is `C^∞` (extending
smoothly across the past boundary `v = -1`). -/
def epdDomain2 : Set (ℝ × ℝ) :=
  Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-3 / 2 : ℝ) 0


lemma isOpen_epdDomain2 : IsOpen epdDomain2 :=
  isOpen_Ioi.prod isOpen_Ioo


lemma isFiniteMeasure_Ioo01 :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨lt_of_le_of_lt
    ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).measure_lt_top⟩


lemma rpow_le_const_on_Icc (a : ℝ) {m M x : ℝ} (hm : 0 < m)
    (hx : x ∈ Set.Icc m M) :
    |x ^ a| ≤ max (m ^ a) (M ^ a) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hm hx.1
  rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos a)]
  by_cases ha : 0 ≤ a
  · exact (Real.rpow_le_rpow hx_pos.le hx.2 ha).trans (le_max_right _ _)
  · push Not at ha
    exact (rpow_anti_of_nonpos hm hx.1 ha.le).trans (le_max_left _ _)


/-- Fréchet differentiability of `epdInt w a b` on `epdDomain2` whenever `w` is measurable and
bounded by `1` on `(0, 1)`. -/
lemma hasFDerivAt_epdInt {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ epdDomain2) :
    HasFDerivAt (fun p : ℝ × ℝ => epdInt w a b p.1 p.2)
      ((a * epdInt w (a - 1) b p₀.1 p₀.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-b * epdInt w a (b - 1) p₀.1 p₀.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 at hv₀
  let δ : ℝ := min ((u₀ - (-1)) / 2) (min ((v₀ - (-3 / 2)) / 2) ((-v₀) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [hv₀.1]) (by linarith [hv₀.2]))
  let S : Set (ℝ × ℝ) := Set.Icc (u₀ - δ) (u₀ + δ) ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hS_nhds : S ∈ 𝓝 (u₀, v₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  have hU_bds : ∀ p ∈ S, ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      3 + p.1 + c ∈ Set.Icc (2 : ℝ) (4 + u₀ + δ) := by
    intro p hp c hc
    have h1 : u₀ - (-1) ≥ 2 * δ := by
      have : δ ≤ (u₀ - (-1)) / 2 := min_le_left _ _; linarith
    exact ⟨by linarith [hp.1.1, hc.1], by linarith [hp.1.2, hc.2]⟩
  have hV_bds : ∀ p ∈ S, ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      c - p.2 ∈ Set.Icc δ (3 + δ) := by
    intro p hp c hc
    have h1 : -v₀ ≥ 2 * δ := by
      have : δ ≤ (-v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
    have h2 : v₀ - (-3 / 2) ≥ 2 * δ := by
      have : δ ≤ (v₀ - (-3 / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
    exact ⟨by linarith [hp.2.2, hc.1], by linarith [hp.2.1, hc.2, hδ_pos]⟩
  let C_U0 : ℝ := max ((2 : ℝ) ^ a) ((4 + u₀ + δ) ^ a)
  let C_U1 : ℝ := max ((2 : ℝ) ^ (a - 1)) ((4 + u₀ + δ) ^ (a - 1))
  let C_V0 : ℝ := max (δ ^ b) ((3 + δ) ^ b)
  let C_V1 : ℝ := max (δ ^ (b - 1)) ((3 + δ) ^ (b - 1))
  let F : ℝ × ℝ → ℝ → ℝ := fun p c => w c * (3 + p.1 + c) ^ a * (c - p.2) ^ b
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p c =>
    (a * (w c * (3 + p.1 + c) ^ (a - 1) * (c - p.2) ^ b)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-b * (w c * (3 + p.1 + c) ^ a * (c - p.2) ^ (b - 1))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let M_bnd : ℝ := |a| * C_U1 * C_V0 * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    |b| * C_U0 * C_V1 * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hp₀_S : (u₀, v₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (x₀ := (u₀, v₀)) (s := S) (bound := fun _ => M_bnd)
    hS_nhds
    (Filter.Eventually.of_forall fun _ =>
      ((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable)
    ?_ ?_ ?_ (integrable_const M_bnd) ?_
  · have hint1 : IntegrableOn (fun c => w c * (3 + u₀ + c) ^ (a - 1) * (c - v₀) ^ b)
        (Set.Ioo 0 1) volume := by
      refine (integrable_const (C_U1 * C_V0)).mono'
        (((hw_meas.mul ((measurable_const.add measurable_id).pow_const (a - 1))).mul
          ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hw_le c hc
      have h2 := rpow_le_const_on_Icc (a - 1) (by norm_num) (hU_bds (u₀, v₀) hp₀_S c hc)
      have h3 := rpow_le_const_on_Icc b hδ_pos (hV_bds (u₀, v₀) hp₀_S c hc)
      calc |w c| * |(3 + u₀ + c) ^ (a - 1)| * |(c - v₀) ^ b|
          ≤ 1 * C_U1 * C_V0 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
            h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
        _ = C_U1 * C_V0 := by ring
    have hint2 : IntegrableOn (fun c => w c * (3 + u₀ + c) ^ a * (c - v₀) ^ (b - 1))
        (Set.Ioo 0 1) volume := by
      refine (integrable_const (C_U0 * C_V1)).mono'
        (((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
          ((measurable_id.sub measurable_const).pow_const (b - 1))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hw_le c hc
      have h2 := rpow_le_const_on_Icc a (by norm_num) (hU_bds (u₀, v₀) hp₀_S c hc)
      have h3 := rpow_le_const_on_Icc (b - 1) hδ_pos (hV_bds (u₀, v₀) hp₀_S c hc)
      calc |w c| * |(3 + u₀ + c) ^ a| * |(c - v₀) ^ (b - 1)|
          ≤ 1 * C_U0 * C_V1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
            h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
        _ = C_U0 * C_V1 := by ring
    have heval : (∫ c in Set.Ioo (0 : ℝ) 1, F' (u₀, v₀) c) =
        (a * epdInt w (a - 1) b u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-b * epdInt w a (b - 1) u₀ v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      dsimp only [F', epdInt]
      rw [integral_add ((hint1.const_mul a).smul_const _) ((hint2.const_mul (-b)).smul_const _),
        integral_smul_const, integral_smul_const,
        integral_const_mul, integral_const_mul]
    rwa [heval] at hmain
  · refine (integrable_const (C_U0 * C_V0)).mono'
      (((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hw_le c hc
    have h2 := rpow_le_const_on_Icc a (by norm_num) (hU_bds (u₀, v₀) hp₀_S c hc)
    have h3 := rpow_le_const_on_Icc b hδ_pos (hV_bds (u₀, v₀) hp₀_S c hc)
    calc |w c| * |(3 + u₀ + c) ^ a| * |(c - v₀) ^ b|
        ≤ 1 * C_U0 * C_V0 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
          h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
      _ = C_U0 * C_V0 := by ring
  · exact ((((hw_meas.mul ((measurable_const.add measurable_id).pow_const (a - 1))).mul
        ((measurable_id.sub measurable_const).pow_const b)).const_mul a).smul_const _
      |>.add
      ((((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const (b - 1))).const_mul (-b)).smul_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc p hp
    dsimp only [F', M_bnd]
    have h1 := hw_le c hc
    have hU0 := rpow_le_const_on_Icc a (by norm_num) (hU_bds p hp c hc)
    have hU1 := rpow_le_const_on_Icc (a - 1) (by norm_num) (hU_bds p hp c hc)
    have hV0 := rpow_le_const_on_Icc b hδ_pos (hV_bds p hp c hc)
    have hV1 := rpow_le_const_on_Icc (b - 1) hδ_pos (hV_bds p hp c hc)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hprod : |a| * (|w c| * |(3 + p.1 + c) ^ (a - 1)| * |(c - p.2) ^ b|) ≤ |a| * C_U1 * C_V0 := by
        calc |a| * (|w c| * |(3 + p.1 + c) ^ (a - 1)| * |(c - p.2) ^ b|)
            ≤ |a| * (1 * C_U1 * C_V0) := mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul h1 hU1 (abs_nonneg _) zero_le_one) hV0 (abs_nonneg _)
                (mul_nonneg zero_le_one (le_trans (abs_nonneg _) hU1))) (abs_nonneg a)
          _ = |a| * C_U1 * C_V0 := by ring
      exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul]
      have hprod : |b| * (|w c| * |(3 + p.1 + c) ^ a| * |(c - p.2) ^ (b - 1)|) ≤ |b| * C_U0 * C_V1 := by
        calc |b| * (|w c| * |(3 + p.1 + c) ^ a| * |(c - p.2) ^ (b - 1)|)
            ≤ |b| * (1 * C_U0 * C_V1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul h1 hU0 (abs_nonneg _) zero_le_one) hV1 (abs_nonneg _)
                (mul_nonneg zero_le_one (le_trans (abs_nonneg _) hU0))) (abs_nonneg b)
          _ = |b| * C_U0 * C_V1 := by ring
      exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc p hp
    dsimp only [F, F']
    have hU_pos : 0 < 3 + p.1 + c := lt_of_lt_of_le (by norm_num) (hU_bds p hp c hc).1
    have hV_pos : 0 < c - p.2 := lt_of_lt_of_le hδ_pos (hV_bds p hp c hc).1
    have hd_u : HasFDerivAt (fun q : ℝ × ℝ => (3 + q.1 + c) ^ a)
        ((a * (3 + p.1 + c) ^ (a - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hlin0 := (((hasFDerivAt_const (3 : ℝ) p).add
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p))).add (hasFDerivAt_const c p))
      change HasFDerivAt (fun q : ℝ × ℝ => 3 + q.1 + c) _ p at hlin0
      have hlin : HasFDerivAt (fun q : ℝ × ℝ => 3 + q.1 + c)
          (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hlin0.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp)
      have hcomp := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hU_pos.ne')).comp_hasFDerivAt p hlin
      change HasFDerivAt (fun q : ℝ × ℝ => (3 + q.1 + c) ^ a) _ p at hcomp
      exact hcomp
    have hd_v : HasFDerivAt (fun q : ℝ × ℝ => (c - q.2) ^ b)
        ((-b * (c - p.2) ^ (b - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hlin0 := (hasFDerivAt_const c p).sub ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
      change HasFDerivAt (fun q : ℝ × ℝ => c - q.2) _ p at hlin0
      have hlin : HasFDerivAt (fun q : ℝ × ℝ => c - q.2)
          (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hlin0.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp)
      have hcomp := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hV_pos.ne')).comp_hasFDerivAt p hlin
      change HasFDerivAt (fun q : ℝ × ℝ => (c - q.2) ^ b) _ p at hcomp
      refine hcomp.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨du, dv⟩
      simp
    have hprod := (hd_u.const_mul (w c)).mul hd_v
    change HasFDerivAt (fun q : ℝ × ℝ => w c * (3 + q.1 + c) ^ a * (c - q.2) ^ b) _ p at hprod
    refine hprod.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp; ring


/-- Joint `C^∞` smoothness of `epdInt w a b` on `epdDomain2` for all `a, b : ℝ`. -/
lemma contDiffOn_epdInt {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => epdInt w a b p.1 p.2) epdDomain2 := by
  have hnat : ∀ (n : ℕ) (a' b' : ℝ),
      ContDiffOn ℝ n (fun p : ℝ × ℝ => epdInt w a' b' p.1 p.2) epdDomain2 := by
    intro n
    induction n with
    | zero =>
      intro a' b'
      simp only [CharP.cast_eq_zero, contDiffOn_zero]
      exact fun p hp =>
        (hasFDerivAt_epdInt hw_meas hw_le a' b' hp).continuousAt.continuousWithinAt
    | succ k ih =>
      intro a' b'
      push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_epdDomain2]
      refine ⟨fun p hp =>
        (hasFDerivAt_epdInt hw_meas hw_le a' b' hp).differentiableAt.differentiableWithinAt,
        ⟨fun hω => by simp at hω, ?_⟩⟩
      let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
        (a' * epdInt w (a' - 1) b' p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-b' * epdInt w a' (b' - 1) p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hL_sm : ContDiffOn ℝ k L epdDomain2 :=
        ((contDiffOn_const.mul (ih (a' - 1) b')).smul contDiffOn_const).add
          ((contDiffOn_const.mul (ih a' (b' - 1))).smul contDiffOn_const)
      refine hL_sm.congr fun p hp => ?_
      exact (hasFDerivAt_epdInt hw_meas hw_le a' b' hp).fderiv
  exact contDiffOn_infty.mpr fun n => hnat n a b


lemma hasDerivAt_epdInt_u {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t : ℝ => epdInt w a b t v) (a * epdInt w (a - 1) b u v) u := by
  have hf := hasFDerivAt_epdInt hw_meas hw_le a b (p₀ := (u, v)) ⟨hu, hv⟩
  have hemb : HasDerivAt (fun t : ℝ => (t, v)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  have hcomp := hf.comp_hasDerivAt u hemb
  change HasDerivAt (fun t : ℝ => epdInt w a b t v) _ u at hcomp
  refine hcomp.congr_deriv ?_
  simp


lemma hasDerivAt_epdInt_v {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun s : ℝ => epdInt w a b u s) (-b * epdInt w a (b - 1) u v) v := by
  have hf := hasFDerivAt_epdInt hw_meas hw_le a b (p₀ := (u, v)) ⟨hu, hv⟩
  have hemb : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  have hcomp := hf.comp_hasDerivAt v hemb
  change HasDerivAt (fun s : ℝ => epdInt w a b u s) _ v at hcomp
  refine hcomp.congr_deriv ?_
  simp


/-- Exact Euler–Poisson–Darboux wave identity for `epdInt w (-1/2) (-1/2)` on
`(-1, +∞)_u × (-3/2, 0)_v`. -/
lemma epdInt_wave_eq {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    2 * (3 + u + v) * (-(1 / 4 : ℝ) * epdInt w (-3 / 2) (-3 / 2) u v) +
      (-(1 / 2 : ℝ) * epdInt w (-3 / 2) (-1 / 2) u v) +
      ((1 / 2 : ℝ) * epdInt w (-1 / 2) (-3 / 2) u v) = 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  have hint_bnd : ∀ (a' b' : ℝ),
      IntegrableOn (fun c => w c * (3 + u + c) ^ a' * (c - v) ^ b') (Set.Ioo 0 1) volume := by
    intro a' b'
    let CU := max ((2 : ℝ) ^ a') ((4 + u) ^ a')
    let CV := max ((-v) ^ b') ((3 : ℝ) ^ b')
    refine (integrable_const (CU * CV)).mono'
      (((hw_meas.mul ((measurable_const.add measurable_id).pow_const a')).mul
        ((measurable_id.sub measurable_const).pow_const b')).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hw_le c hc
    have h2 := rpow_le_const_on_Icc a' (by norm_num : (0 : ℝ) < 2)
      (show 3 + u + c ∈ Set.Icc (2 : ℝ) (4 + u) from ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    have h3 := rpow_le_const_on_Icc b' (show 0 < -v by linarith [hv.2])
      (show c - v ∈ Set.Icc (-v) 3 from ⟨by linarith [hc.1], by linarith [hc.2, hv.1]⟩)
    calc |w c| * |(3 + u + c) ^ a'| * |(c - v) ^ b'|
        ≤ 1 * CU * CV := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
          h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
      _ = CU * CV := by ring
  let g1 : ℝ → ℝ := fun c => (-(1 / 2 : ℝ) * (3 + u + v)) *
      (w c * (3 + u + c) ^ (-3 / 2 : ℝ) * (c - v) ^ (-3 / 2 : ℝ))
  let g2 : ℝ → ℝ := fun c => (-(1 / 2 : ℝ)) *
      (w c * (3 + u + c) ^ (-3 / 2 : ℝ) * (c - v) ^ (-1 / 2 : ℝ))
  let g3 : ℝ → ℝ := fun c => (1 / 2 : ℝ) *
      (w c * (3 + u + c) ^ (-1 / 2 : ℝ) * (c - v) ^ (-3 / 2 : ℝ))
  have hg1 : IntegrableOn g1 (Set.Ioo 0 1) volume := (hint_bnd (-3 / 2) (-3 / 2)).const_mul _
  have hg2 : IntegrableOn g2 (Set.Ioo 0 1) volume := (hint_bnd (-3 / 2) (-1 / 2)).const_mul _
  have hg3 : IntegrableOn g3 (Set.Ioo 0 1) volume := (hint_bnd (-1 / 2) (-3 / 2)).const_mul _
  have hzero : (∫ c in Set.Ioo (0 : ℝ) 1, (g1 c + g2 c) + g3 c) = 0 := by
    have hpt : ∀ c ∈ Set.Ioo (0 : ℝ) 1, (g1 c + g2 c) + g3 c = 0 := by
      intro c hc
      dsimp only [g1, g2, g3]
      have hU_pos : 0 < 3 + u + c := by linarith [hc.1]
      have hV_pos : 0 < c - v := by linarith [hc.1, hv.2]
      have hU_split : (3 + u + c) ^ (-1 / 2 : ℝ) = (3 + u + c) * (3 + u + c) ^ (-3 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2) by norm_num, Real.rpow_add hU_pos, Real.rpow_one]
      have hV_split : (c - v) ^ (-1 / 2 : ℝ) = (c - v) * (c - v) ^ (-3 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2) by norm_num, Real.rpow_add hV_pos, Real.rpow_one]
      rw [hU_split, hV_split]
      ring
    rw [setIntegral_congr_fun isOpen_Ioo.measurableSet hpt, integral_zero]
  rw [integral_add (f := fun c => g1 c + g2 c) (g := g3) (hg1.add hg2) hg3,
    integral_add hg1 hg2] at hzero
  dsimp only [g1, g2, g3] at hzero
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hzero
  dsimp only [epdInt]
  linarith [hzero]


def d2psiEpd_uu (p_star α u v : ℝ) : ℝ :=
  (3 * aEpd p_star / 4) * epdInt (epdWeight p_star α) (-5 / 2) (-1 / 2) u v


def d2psiEpd_uv (p_star α u v : ℝ) : ℝ :=
  -(aEpd p_star / 4) * epdInt (epdWeight p_star α) (-3 / 2) (-3 / 2) u v


def d2psiEpd_vv (p_star α u v : ℝ) : ℝ :=
  (3 * aEpd p_star / 4) * epdInt (epdWeight p_star α) (-1 / 2) (-5 / 2) u v


lemma contDiffOn_psiEpd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => psiEpd p_star α p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-1 / 2) (-1 / 2))


lemma contDiffOn_dpsiEpd_u {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dpsiEpd_u p_star α p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-3 / 2) (-1 / 2))


lemma contDiffOn_dpsiEpd_v {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dpsiEpd_v p_star α p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-1 / 2) (-3 / 2))






lemma hasDerivAt_dpsiEpd_uu {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => dpsiEpd_u p_star α t v) (d2psiEpd_uu p_star α u v) u := by
  have hd := (hasDerivAt_epdInt_u (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-3 / 2) (-1 / 2) hu hv).const_mul (-(aEpd p_star / 2))
  change HasDerivAt (fun t => dpsiEpd_u p_star α t v) _ u at hd
  refine hd.congr_deriv ?_
  unfold d2psiEpd_uu
  have : (-3 / 2 - 1 : ℝ) = -5 / 2 := by norm_num
  rw [this]; ring


lemma hasDerivAt_dpsiEpd_uv {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (dpsiEpd_u p_star α u) (d2psiEpd_uv p_star α u v) v := by
  have hd := (hasDerivAt_epdInt_v (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-3 / 2) (-1 / 2) hu hv).const_mul (-(aEpd p_star / 2))
  change HasDerivAt (dpsiEpd_u p_star α u) _ v at hd
  refine hd.congr_deriv ?_
  unfold d2psiEpd_uv
  have : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
  rw [this]; ring


lemma hasDerivAt_dpsiEpd_vu {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => dpsiEpd_v p_star α t v) (d2psiEpd_uv p_star α u v) u := by
  have hd := (hasDerivAt_epdInt_u (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-1 / 2) (-3 / 2) hu hv).const_mul (aEpd p_star / 2)
  change HasDerivAt (fun t => dpsiEpd_v p_star α t v) _ u at hd
  refine hd.congr_deriv ?_
  unfold d2psiEpd_uv
  have : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
  rw [this]; ring




/-- Exact Euler–Poisson–Darboux wave equation for `psiEpd`:
`2 * (3 + u + v) * ∂_u ∂_v ψ + ∂_u ψ + ∂_v ψ = 0`. -/
lemma psiEpd_wave_eq {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    2 * (3 + u + v) * d2psiEpd_uv p_star α u v +
      dpsiEpd_u p_star α u v + dpsiEpd_v p_star α u v = 0 := by
  have hw := epdInt_wave_eq (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) hu hv
  unfold d2psiEpd_uv dpsiEpd_u dpsiEpd_v
  have : 2 * (3 + u + v) * (-(aEpd p_star / 4) * epdInt (epdWeight p_star α) (-3 / 2) (-3 / 2) u v) +
      -(aEpd p_star / 2) * epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) u v +
      aEpd p_star / 2 * epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v =
      aEpd p_star * (2 * (3 + u + v) * (-(1 / 4 : ℝ) * epdInt (epdWeight p_star α) (-3 / 2) (-3 / 2) u v) +
        (-(1 / 2 : ℝ) * epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) u v) +
        ((1 / 2 : ℝ) * epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v)) := by ring
  rw [this, hw, mul_zero]


lemma contDiffOn_P_epd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P_epd p_star α p.1 p.2) epdDomain2 :=
  ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd).mul
    ((contDiffOn_dpsiEpd_u h).pow 2)


lemma contDiffOn_Q_epd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Q_epd p_star α p.1 p.2) epdDomain2 :=
  ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd).mul
    ((contDiffOn_dpsiEpd_v h).pow 2)


/-- Exact mixed-partial compatibility `∂_v P_epd = -∂_u ψ * ∂_v ψ` and
`∂_u Q_epd = -∂_u ψ * ∂_v ψ` on `epdDomain2`. -/
lemma hasDerivAt_P_epd_v {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (P_epd p_star α u)
      (-dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v) v := by
  unfold P_epd
  have h1 : HasDerivAt (fun s => 3 + u + s) 1 v :=
    ((hasDerivAt_const v (3 + u)).add (hasDerivAt_id v)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => (dpsiEpd_u p_star α u s) ^ 2)
      (2 * dpsiEpd_u p_star α u v * d2psiEpd_uv p_star α u v) v := by
    have hp := (hasDerivAt_dpsiEpd_uv h hu hv).pow 2
    change HasDerivAt (fun s => (dpsiEpd_u p_star α u s) ^ 2) _ v at hp
    exact hp.congr_deriv (by push_cast; ring)
  have hm := h1.mul h2
  change HasDerivAt (fun s => (3 + u + s) * (dpsiEpd_u p_star α u s) ^ 2) _ v at hm
  refine hm.congr_deriv ?_
  have hw := congrArg (fun x => dpsiEpd_u p_star α u v * x) (psiEpd_wave_eq h hu hv)
  rw [mul_zero] at hw
  linarith [hw]


lemma hasDerivAt_Q_epd_u {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => Q_epd p_star α t v)
      (-dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v) u := by
  unfold Q_epd
  have h1 : HasDerivAt (fun t => 3 + t + v) 1 u :=
    (((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).add
      (hasDerivAt_const u v)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => (dpsiEpd_v p_star α t v) ^ 2)
      (2 * dpsiEpd_v p_star α u v * d2psiEpd_uv p_star α u v) u := by
    have hp := (hasDerivAt_dpsiEpd_vu h hu hv).pow 2
    change HasDerivAt (fun t => (dpsiEpd_v p_star α t v) ^ 2) _ u at hp
    exact hp.congr_deriv (by push_cast; ring)
  have hm := h1.mul h2
  change HasDerivAt (fun t => (3 + t + v) * (dpsiEpd_v p_star α t v) ^ 2) _ u at hm
  refine hm.congr_deriv ?_
  have hw := congrArg (fun x => dpsiEpd_v p_star α u v * x) (psiEpd_wave_eq h hu hv)
  rw [mul_zero] at hw
  linarith [hw]


/-- Joint Fréchet derivative of `etaEpd p_star α` on `epdDomain2`. -/
lemma hasFDerivAt_etaEpd {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ epdDomain2) :
    HasFDerivAt (fun p : ℝ × ℝ => etaEpd p_star α p.1 p.2)
      ((-1 / (4 * (3 + p₀.1 + p₀.2)) + P_epd p_star α p₀.1 p₀.2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-1 / (4 * (3 + p₀.1 + p₀.2)) + Q_epd p_star α p₀.1 p₀.2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 at hv₀
  have hU_pos : 0 < 3 + u₀ + v₀ := by linarith [hv₀.1]
  -- Term 1: -(1/4) * log(3 + u + v)
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * Real.log (3 + p.1 + p.2))
      ((-1 / (4 * (3 + u₀ + v₀))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-1 / (4 * (3 + u₀ + v₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    have hlin0 := ((hasFDerivAt_const (3 : ℝ) (u₀, v₀)).add
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))
    change HasFDerivAt (fun p : ℝ × ℝ => 3 + p.1 + p.2) _ (u₀, v₀) at hlin0
    have hlog := ((Real.hasDerivAt_log hU_pos.ne').comp_hasFDerivAt (u₀, v₀) hlin0).const_mul
      (-(1 / 4 : ℝ))
    change HasFDerivAt (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * Real.log (3 + p.1 + p.2)) _ (u₀, v₀) at hlog
    refine hlog.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [smul_eq_mul]
    field_simp [hU_pos.ne']
  -- Term 2: ∫ s in (-1/2)..p.2, Q_epd p_star α 0 s
  have hQ0_cont : ContinuousOn (Q_epd p_star α 0) (Set.Ioo (-3 / 2) 0) :=
    (contDiffOn_Q_epd h).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨by norm_num, hs⟩)
  have hvIcc_sub : Set.uIcc (-1 / 2 : ℝ) v₀ ⊆ Set.Ioo (-3 / 2) 0 := by
    intro s hs
    rcases le_total (-1 / 2 : ℝ) v₀ with hle | hge
    · rw [Set.uIcc_of_le hle] at hs; exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hv₀.2⟩
    · rw [Set.uIcc_of_ge hge] at hs; exact ⟨lt_of_lt_of_le hv₀.1 hs.1, by linarith [hs.2]⟩
  have hd2_1d : HasDerivAt (fun v => ∫ s in (-1 / 2 : ℝ)..v, Q_epd p_star α 0 s)
      (Q_epd p_star α 0 v₀) v₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hQ0_cont.mono hvIcc_sub).intervalIntegrable)
      (hQ0_cont.stronglyMeasurableAtFilter isOpen_Ioo _ hv₀)
      (hQ0_cont.continuousAt (isOpen_Ioo.mem_nhds hv₀))
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ => ∫ s in (-1 / 2 : ℝ)..p.2, Q_epd p_star α 0 s)
      ((Q_epd p_star α 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    have hc := hd2_1d.comp_hasFDerivAt (u₀, v₀)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))
    change HasFDerivAt (fun p : ℝ × ℝ => ∫ s in (-1 / 2 : ℝ)..p.2, Q_epd p_star α 0 s) _ (u₀, v₀) at hc
    exact hc
  -- Term 3: ∫ t in 0..p.1, P_epd p_star α t p.2 = ∫ τ in Ioo 0 1, p.1 * P_epd p_star α (τ * p.1) p.2
  let δ : ℝ := min ((u₀ - (-1)) / 2) (min ((v₀ - (-3 / 2)) / 2) ((-v₀) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [hv₀.1]) (by linarith [hv₀.2]))
  let S : Set (ℝ × ℝ) := Set.Icc (u₀ - δ) (u₀ + δ) ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hS_nhds : S ∈ 𝓝 (u₀, v₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  let u₁ : ℝ := min 0 (u₀ - δ)
  let u₂ : ℝ := max 0 (u₀ + δ)
  have hu₁ : -1 < u₁ := by
    have : δ ≤ (u₀ - (-1)) / 2 := min_le_left _ _
    exact lt_min (by norm_num) (by linarith)
  have hv₁ : -3 / 2 < v₀ - δ := by
    have : δ ≤ (v₀ - (-3 / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hv₂ : v₀ + δ < 0 := by
    have : δ ≤ (-v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let K : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ epdDomain2 := fun q hq =>
    ⟨lt_of_lt_of_le hu₁ hq.1.1, lt_of_lt_of_le hv₁ hq.2.1, lt_of_le_of_lt hq.2.2 hv₂⟩
  have htau_K : ∀ p ∈ S, ∀ τ ∈ Set.Icc (0 : ℝ) 1, (τ * p.1, p.2) ∈ K := by
    intro p hp τ hτ
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · rcases le_total 0 p.1 with hp_nn | hp_np
      · exact le_trans (min_le_left _ _) (mul_nonneg hτ.1 hp_nn)
      · have : u₁ ≤ p.1 := le_trans (min_le_right _ _) hp.1.1
        nlinarith [hτ.1, hτ.2, hp_np]
    · rcases le_total 0 p.1 with hp_nn | hp_np
      · exact (mul_le_of_le_one_left hp_nn hτ.2).trans (le_trans hp.1.2 (le_max_right _ _))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hτ.1 hp_np) (le_max_left _ _)
  let dP_u : ℝ → ℝ → ℝ := fun u v =>
    (dpsiEpd_u p_star α u v) ^ 2 +
      2 * (3 + u + v) * dpsiEpd_u p_star α u v * d2psiEpd_uu p_star α u v
  let dP_v : ℝ → ℝ → ℝ := fun u v =>
    -dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v
  have hdP_fderiv : ∀ q ∈ epdDomain2,
      HasFDerivAt (fun r : ℝ × ℝ => P_epd p_star α r.1 r.2)
        ((dP_u q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (dP_v q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro q hq
    have hP_diff : DifferentiableAt ℝ (fun r : ℝ × ℝ => P_epd p_star α r.1 r.2) q :=
      ((contDiffOn_P_epd h).contDiffAt (isOpen_epdDomain2.mem_nhds hq)).differentiableAt (by simp)
    have hdu_q : HasDerivAt (fun t => P_epd p_star α t q.2) (dP_u q.1 q.2) q.1 := by
      unfold P_epd dP_u
      have h1 : HasDerivAt (fun t => 3 + t + q.2) 1 q.1 :=
        (((hasDerivAt_const q.1 (3 : ℝ)).add (hasDerivAt_id q.1)).add
          (hasDerivAt_const q.1 q.2)).congr_deriv (by ring)
      have h2 := (hasDerivAt_dpsiEpd_uu h hq.1 hq.2).pow 2
      have hm := h1.mul h2
      change HasDerivAt (fun t => (3 + t + q.2) * (dpsiEpd_u p_star α t q.2) ^ 2) _ q.1 at hm
      exact hm.congr_deriv (by dsimp; ring)
    have hdv_q : HasDerivAt (P_epd p_star α q.1) (dP_v q.1 q.2) q.2 :=
      hasDerivAt_P_epd_v h hq.1 hq.2
    let L := fderiv ℝ (fun r : ℝ × ℝ => P_epd p_star α r.1 r.2) q
    have hL10 : L (1, 0) = dP_u q.1 q.2 := by
      have hc := hP_diff.hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
      change HasDerivAt (fun t => P_epd p_star α t q.2) (L (1, 0)) q.1 at hc
      exact hc.unique hdu_q
    have hL01 : L (0, 1) = dP_v q.1 q.2 := by
      have hc := hP_diff.hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
      change HasDerivAt (P_epd p_star α q.1) (L (0, 1)) q.2 at hc
      exact hc.unique hdv_q
    refine hP_diff.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    have hd : ((du, dv) : ℝ × ℝ) = du • ((1 : ℝ), (0 : ℝ)) + dv • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul, hL10, hL01]
    simp [smul_eq_mul]; ring
  have hP_cont_K : ContinuousOn (fun q : ℝ × ℝ => P_epd p_star α q.1 q.2) K :=
    (contDiffOn_P_epd h).continuousOn.mono hK_sub
  have hdPu_cont_K : ContinuousOn (fun q : ℝ × ℝ => dP_u q.1 q.2) K := by
    have hsm : ContinuousOn (fun q : ℝ × ℝ => dP_u q.1 q.2) epdDomain2 :=
      ((contDiffOn_dpsiEpd_u h).continuousOn.pow 2).add
        ((((continuousOn_const.mul ((continuousOn_const.add continuousOn_fst).add continuousOn_snd)).mul
          (contDiffOn_dpsiEpd_u h).continuousOn)).mul
          ((contDiffOn_const.mul
            (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-5 / 2) (-1 / 2))).continuousOn))
    exact hsm.mono hK_sub
  have hdPv_cont_K : ContinuousOn (fun q : ℝ × ℝ => dP_v q.1 q.2) K := by
    have hsm : ContinuousOn (fun q : ℝ × ℝ => dP_v q.1 q.2) epdDomain2 :=
      ((contDiffOn_dpsiEpd_u h).continuousOn.neg).mul (contDiffOn_dpsiEpd_v h).continuousOn
    exact hsm.mono hK_sub
  obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hP_cont_K
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hdPu_cont_K
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hdPv_cont_K
  let U_abs : ℝ := max |u₁| |u₂|
  let F : ℝ × ℝ → ℝ → ℝ := fun p τ => p.1 * P_epd p_star α (τ * p.1) p.2
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p τ =>
    (P_epd p_star α (τ * p.1) p.2 + p.1 * τ * dP_u (τ * p.1) p.2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (p.1 * dP_v (τ * p.1) p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let M_F' : ℝ := (|M0| + U_abs * |M1|) * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    (U_abs * |M2|) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hp₀_S : (u₀, v₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hu_abs_S : ∀ p ∈ S, |p.1| ≤ U_abs := by
    intro p hp
    rw [abs_le]
    have h1 : u₁ ≤ p.1 := le_trans (min_le_right _ _) hp.1.1
    have h2 : p.1 ≤ u₂ := le_trans hp.1.2 (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le u₁, le_max_left |u₁| |u₂|]
    · linarith [le_abs_self u₂, le_max_right |u₁| |u₂|]
  have hd3_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (x₀ := (u₀, v₀)) (s := S) (bound := fun _ => M_F')
    hS_nhds
    (Filter.eventually_of_mem hS_nhds fun p hp => by
      have hc : ContinuousOn (F p) (Set.Ioo 0 1) :=
        continuousOn_const.mul (ContinuousOn.comp (f := fun τ : ℝ => (τ * p.1, p.2)) hP_cont_K
          ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩))
      exact hc.aestronglyMeasurable isOpen_Ioo.measurableSet)
    ?_ ?_ ?_ (integrable_const M_F') ?_
  · -- Evaluate ∫ τ in Ioo 0 1, F' (u₀, v₀) τ = P_epd u₀ v₀ • fst + (Q_epd u₀ v₀ - Q_epd 0 v₀) • snd
    have hg_u_cont : ContinuousOn
        (fun τ : ℝ => P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)
        (Set.Icc 0 1) :=
      (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hP_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)).add
        ((continuousOn_const.mul continuousOn_id).mul
          (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPu_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)))
    have hg_v_cont : ContinuousOn
        (fun τ : ℝ => u₀ * dP_v (τ * u₀) v₀) (Set.Icc 0 1) :=
      continuousOn_const.mul
        (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPv_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))
    have hint_u : IntegrableOn
        (fun τ : ℝ => P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)
        (Set.Ioo 0 1) volume :=
      hg_u_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_v : IntegrableOn (fun τ : ℝ => u₀ * dP_v (τ * u₀) v₀) (Set.Ioo 0 1) volume :=
      hg_v_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have heval_u : (∫ τ in Set.Ioo (0 : ℝ) 1,
        (P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)) =
        P_epd p_star α u₀ v₀ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
        ← intervalIntegral.integral_of_le zero_le_one]
      let H_u : ℝ → ℝ := fun τ => τ * P_epd p_star α (τ * u₀) v₀
      have hftc : (∫ τ in (0 : ℝ)..1,
          (P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)) = H_u 1 - H_u 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H_u)
          (f' := fun τ => P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)
          (fun τ hτ => ?_) (hg_u_cont.intervalIntegrable_of_Icc zero_le_one)
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hq_in : (τ * u₀, v₀) ∈ epdDomain2 := hK_sub (htau_K (u₀, v₀) hp₀_S τ hτ)
        have hd_comp := (hdP_fderiv (τ * u₀, v₀) hq_in).comp_hasDerivAt τ
          (((hasDerivAt_id τ).mul_const u₀).prodMk (hasDerivAt_const τ v₀))
        change HasDerivAt (fun s => P_epd p_star α (s * u₀) v₀) _ τ at hd_comp
        have hm := (hasDerivAt_id τ).mul hd_comp
        change HasDerivAt H_u _ τ at hm
        refine hm.congr_deriv ?_
        simp [smul_eq_mul]; ring
      rw [hftc]; dsimp [H_u]; rw [one_mul, one_mul, zero_mul, sub_zero]
    have heval_v : (∫ τ in Set.Ioo (0 : ℝ) 1, u₀ * dP_v (τ * u₀) v₀) =
        Q_epd p_star α u₀ v₀ - Q_epd p_star α 0 v₀ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
        ← intervalIntegral.integral_of_le zero_le_one]
      let H_v : ℝ → ℝ := fun τ => Q_epd p_star α (τ * u₀) v₀
      have hftc : (∫ τ in (0 : ℝ)..1, u₀ * dP_v (τ * u₀) v₀) = H_v 1 - H_v 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H_v)
          (f' := fun τ => u₀ * dP_v (τ * u₀) v₀)
          (fun τ hτ => ?_) (hg_v_cont.intervalIntegrable_of_Icc zero_le_one)
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hq_in : (τ * u₀, v₀) ∈ epdDomain2 := hK_sub (htau_K (u₀, v₀) hp₀_S τ hτ)
        have hdQ := (hasDerivAt_Q_epd_u h hq_in.1 hq_in.2).comp τ
          ((hasDerivAt_id τ).mul_const u₀)
        change HasDerivAt H_v _ τ at hdQ
        refine hdQ.congr_deriv ?_
        dsimp [dP_v]; ring
      rw [hftc]; dsimp [H_v]; rw [one_mul, zero_mul]
    have heval_F' : (∫ τ in Set.Ioo (0 : ℝ) 1, F' (u₀, v₀) τ) =
        (P_epd p_star α u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Q_epd p_star α u₀ v₀ - Q_epd p_star α 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      dsimp only [F']
      rw [integral_add (hint_u.smul_const _) (hint_v.smul_const _),
        integral_smul_const, integral_smul_const, heval_u, heval_v]
    rw [heval_F'] at hd3_int
    have hd3 : HasFDerivAt (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_epd p_star α t p.2)
        ((P_epd p_star α u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (Q_epd p_star α u₀ v₀ - Q_epd p_star α 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (u₀, v₀) := by
      have heq : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_epd p_star α t p.2) =
          (fun p : ℝ × ℝ => ∫ τ in Set.Ioo (0 : ℝ) 1, F p τ) := by
        ext p; exact intervalIntegral_zero_eq_setIntegral_Ioo01 _ p.1
      rwa [heq]
    have htot := (hd1.add hd2).add hd3
    change HasFDerivAt (fun p : ℝ × ℝ => etaEpd p_star α p.1 p.2) _ (u₀, v₀) at htot
    refine htot.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [smul_eq_mul]; ring
  · have hc : ContinuousOn (F (u₀, v₀)) (Set.Icc 0 1) :=
      continuousOn_const.mul (hP_cont_K.comp
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · have hc : ContinuousOn (F' (u₀, v₀)) (Set.Icc 0 1) :=
      (((ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hP_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)).add
        ((continuousOn_const.mul continuousOn_id).mul
          (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPu_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)))).smul continuousOn_const).add
      ((continuousOn_const.mul
        (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPv_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))).smul continuousOn_const)
    exact (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ p hp
    dsimp only [F', M_F']
    have hqK := htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩
    have h0_le : |P_epd p_star α (τ * p.1) p.2| ≤ |M0| :=
      (Real.norm_eq_abs _ ▸ hM0 _ hqK).trans (le_abs_self _)
    have h1_le : |dP_u (τ * p.1) p.2| ≤ |M1| :=
      (Real.norm_eq_abs _ ▸ hM1 _ hqK).trans (le_abs_self _)
    have h2_le : |dP_v (τ * p.1) p.2| ≤ |M2| :=
      (Real.norm_eq_abs _ ▸ hM2 _ hqK).trans (le_abs_self _)
    have hu_le := hu_abs_S p hp
    have hτ1 : |τ| ≤ 1 := by rw [abs_of_pos hτ.1]; exact hτ.2.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add h0_le ?_)
      rw [abs_mul, abs_mul]
      have hpτ : |p.1| * |τ| ≤ U_abs := by
        calc |p.1| * |τ| ≤ U_abs * 1 :=
              mul_le_mul hu_le hτ1 (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
          _ = U_abs := mul_one _
      exact mul_le_mul hpτ h1_le (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul hu_le h2_le (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ p hp
    dsimp only [F, F']
    have hq_in : (τ * p.1, p.2) ∈ epdDomain2 := hK_sub (htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩)
    have hmap : HasFDerivAt (fun q : ℝ × ℝ => (τ * q.1, q.2))
        ((τ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul τ).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
    have hcomp := (hdP_fderiv (τ * p.1, p.2) hq_in).comp p hmap
    change HasFDerivAt (fun q : ℝ × ℝ => P_epd p_star α (τ * q.1) q.2) _ p at hcomp
    have hm := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).mul hcomp
    change HasFDerivAt (fun q : ℝ × ℝ => q.1 * P_epd p_star α (τ * q.1) q.2) _ p at hm
    refine hm.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [smul_eq_mul]; ring


/-- Joint `C^∞` smoothness of `etaEpd p_star α` on `epdDomain2`. -/
lemma contDiffOn_etaEpd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => etaEpd p_star α p.1 p.2) epdDomain2 := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_epdDomain2]
  refine ⟨fun p hp => (hasFDerivAt_etaEpd h hp).differentiableAt.differentiableWithinAt, ?_⟩
  have hinv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => -1 / (4 * (3 + p.1 + p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd))
      (fun p hp => by have hp1 : -1 < p.1 := hp.1; have hp2 : -3 / 2 < p.2 := hp.2.1; linarith)
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    ((-1 / (4 * (3 + p.1 + p.2)) + P_epd p_star α p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((-1 / (4 * (3 + p.1 + p.2)) + Q_epd p_star α p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_sm : ContDiffOn ℝ (⊤ : ℕ∞) L epdDomain2 :=
    ((hinv_sm.add (contDiffOn_P_epd h)).smul contDiffOn_const).add
      ((hinv_sm.add (contDiffOn_Q_epd h)).smul contDiffOn_const)
  exact hL_sm.congr fun p hp => (hasFDerivAt_etaEpd h hp).fderiv


-- From PolarizedSzekeresVacuum
/-- Logarithmic transverse area half-exponent `σ_coll(u, v) = (1/2) log(3 + u + v)`. -/
def sigmaSzek (u v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (3 + u + v)


/-- Exponential diagonal double-null data for the unified pure-vacuum expanding polarized `G₂`-symmetric Szekeres family
`g = -4 e^{2 η(u, v)} du dv + (3 + u + v)(e^{-2 ψ(u, v)} dx² + e^{2 ψ(u, v)} dy²)`
on `futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²`. -/
lemma contDiffOn_sigmaSzek :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => sigmaSzek p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd).log
      fun p hp => by dsimp; have h1 : -1 < p.1 := hp.1; have h2 : -3 / 2 < p.2 := hp.2.1; linarith)


lemma horizonProd_subset_epdDomain2 :
    Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ epdDomain2 :=
  fun _ hp => ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩


/-- Exponential diagonal double-null data for the unified pure-vacuum expanding polarized `G₂`-symmetric Szekeres family
`g = -4 e^{2 η(u, v)} du dv + (3 + u + v)(e^{-2 ψ(u, v)} dx² + e^{2 ψ(u, v)} dy²)`
on `futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²`. -/
def polarizedSzekeresVacuumExpData4 (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    ExpDiagDoubleNullData4 where
  η := etaEpd p_star α
  f₁ u v := sigmaSzek u v - psiEpd p_star α u v
  f₂ u v := sigmaSzek u v + psiEpd p_star α u v
  hη_smooth := (contDiffOn_etaEpd h).mono horizonProd_subset_epdDomain2
  hf₁_smooth := (contDiffOn_sigmaSzek.sub (contDiffOn_psiEpd h)).mono horizonProd_subset_epdDomain2
  hf₂_smooth := (contDiffOn_sigmaSzek.add (contDiffOn_psiEpd h)).mono horizonProd_subset_epdDomain2


/-- Intrinsic smooth pure-vacuum Lorentzian metric `g_{p_*, α}` on `futureHorizonDomain4`. -/
def polarizedSzekeresVacuumMetric4 (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    LorentzianMetric I₄ futureHorizonDomain4 :=
  (polarizedSzekeresVacuumExpData4 p_star α h).toDiag.metric


/-- Global time orientation `T = ∂_u + ∂_v` on `(futureHorizonDomain4, polarizedSzekeresVacuumMetric4)`. -/
def polarizedSzekeresVacuumTimeOrient4 (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    TimeOrientation4 (polarizedSzekeresVacuumMetric4 p_star α h) :=
  (polarizedSzekeresVacuumExpData4 p_star α h).toDiag.timeOrient


/-- Reference interior point `z₀ = (0, -1/2, 0, 0) ∈ futureHorizonDomain4` where the `6 × 6`
Riemann bivector operator is proved to have full rank `6` (`ker ℛ_{z₀} = {0}`). -/
def szekeresRefPoint4 : Vec4 :=
  mkVec4 0 (-1 / 2) 0 0




lemma szekeresRefPoint4_mem : szekeresRefPoint4 ∈ (futureHorizonDomain4 : Set Vec4) := by
  change -1 < szekeresRefPoint4 0 ∧ -1 < szekeresRefPoint4 1 ∧ szekeresRefPoint4 1 < 0
  simp [szekeresRefPoint4, mkVec4]
  norm_num


end TruthMines.StrongCosmicCensorship
