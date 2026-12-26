module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Raychaudhuri
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Physical-Spacetime Visibility Area and Exterior Retardation-Width Bounds for Weakly Future Trapped Surfaces

This module specifies `Claim.trappedSurfaceVisibility`, establishing conformal-completion-free
visibility and causal-shadow bounds for compact boundaryless weakly future trapped `2`-surfaces `S`
in smooth four-dimensional globally hyperbolic Lorentzian spacetimes `(M, g)` satisfying the null
convergence condition `Ric(v, v) ≥ 0` for all null `v` (in particular, all four-dimensional pure
Einstein vacuum developments `Ric(g) = 0`):

1. **Universal Incoming-Sheet Causal-Shadow Area Bound (`≤ 2 Area(S)`):**
   For every compact boundaryless smooth embedded spacelike `2`-surface `S ⊂ M` with nonpositive
   future null expansions (`θ_±(S) ≤ 0`, covering both strictly future trapped surfaces and
   two-sided marginal surfaces) and every smooth embedded achronal future-directed null
   hypersurface sheet `N ⊂ M \ S` swept from an initial spacelike cut `Σ_start ⊂ M \ J^+(S)` to an
   ending spacelike cut `Σ_end` by affine null geodesic generators of nonpositive initial expansion
   (`θ_N|_{Σ_start} ≤ 0`), the induced `2`-dimensional area of the entire causal-future shadow
   `Σ_end ∩ J^+(S)` satisfies
   `Area(Σ_end ∩ J^+(S)) ≤ 2 Area(S)`,
   allowing arbitrary focal points, caustics, cut points, and creases on `∂J^+(S)` and requiring
   neither affine completeness of the generators of `∂J^+(S)` nor a conformal completion.
2. **Quantitative Double-Null Exterior Retardation-Width Deficit and Conformal-Completion-Free
   Exterior Invisibility:**
   On any physical double-null exterior strip `[u_-, u_+] × [R, 2R] × B₂(0, r_ang) ⊂ M` with
   `Ω ≥ c_lapse > 0`, `c_met R² I₂ ≤ γ ≤ C_met R² I₂`, `‖b‖ ≤ C_shift / R`, whose outer incoming
   cuts `{u = u_cut, v = 2R}` lie on achronal incoming null sheets starting outside `J^+(S)` with
   nonpositive initial expansion, every causally visible point `χ(u_p, R, 0) ∈ J^+(S)` satisfies
   `R * min (u_+ - u_p) (c₀ R) ≤ C₀ Area(S)` with explicit closed-form constants `c₀, C₀ > 0`
   depending only on `(r_ang, c_lapse, c_met, C_met, C_shift)`. Consequently, whenever the exterior
   double-null region extends past `u_p` with margin `u_+ - u_p > 0` at sufficiently large radius
   `R` (in particular whenever future null infinity is complete in retarded time `u_+ → +∞` on the
   exterior Cauchy development, as in Christodoulou 1999 A26/A34 and Shen–Wan `arXiv:2506.16117`
   Proposition 6.4), `χ(u_p, R, 0) ∉ J^+(S)` without assuming a conformal completion `M ∪ ℐ^+` or
   global hyperbolicity of `I^-(ℐ^+) ∪ ℐ^+` (contrast Hawking & Ellis Proposition 9.2.1, Claudel
   `arXiv:gr-qc/0005031` Theorem 3.2 & Figure 4, and Chruściel–Delay–Galloway–Howard
   `arXiv:gr-qc/0001003` Theorem 6.1).
3. **Exact Attainment of the Universal Factor `2` in 4D Pure Einstein Vacuum (`Ric(g) = 0`):**
   There exists a smooth globally hyperbolic four-dimensional pure Einstein vacuum spacetime
   `(M, g)` (`Ric(g) = 0`), a connected compact smooth weakly future trapped `2`-surface `S` of
   strictly positive finite area, and an achronal incoming null sheet `N` satisfying all hypotheses
   with exact equality `Area(Σ_end ∩ J^+(S)) = 2 Area(S) > 0`.
4. **Curved 4D Pure Einstein Vacuum (`Ric(g) = 0`, `Riem(g) ≠ 0`) Strictly Future-Trapped Witness:**
   There exists a genuinely curved (`curvatureTensor ≠ 0`) smooth globally hyperbolic
   four-dimensional pure Einstein vacuum spacetime `(M, g)` (`Ric(g) = 0`), a connected compact
   smooth **strictly** future trapped `2`-surface `S` (`θ(x, ν) < 0` for every future null normal
   `ν`), and a strictly contracting (`θ_N < 0`) achronal incoming null sheet `N` satisfying all
   hypotheses with strictly positive shadow area `0 < Area(Σ_end ∩ J^+(S))`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace TruthMines.Results.TrappedSurfaceVisibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

/-- Four-dimensional spacetime model space `ℝ⁴`. -/
abbrev V₄ := EuclideanSpace ℝ (Fin 4)

/-- Two-dimensional surface model space `ℝ²`. -/
abbrev V₂ := EuclideanSpace ℝ (Fin 2)

local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₂" => 𝓘(ℝ, V₂)

/-- Standard orthonormal coordinate basis of `ℝ²`. -/
def axes2 : Module.Basis (Fin 2) ℝ V₂ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-! ### 1. Causal Future, Global Hyperbolicity, Null Convergence, and Induced `2`-Area -/

/-- The causal future `J^+(A)` of a subset `A ⊆ M` in the native piecewise smooth causal relation. -/
def causalFuture {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (A : Set M) : Set M :=
  {q : M | ∃ p ∈ A, T.Causal p q}

/-- Global hyperbolicity in the established strong-causality and compact-diamond formulation of
`TruthMines.Core.Geometry.Lorentzian.GlobalMaximization`. -/
def IsGloballyHyperbolic {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) : Prop :=
  T.StronglyCausal ∧ ∀ p q : M, IsCompact (T.causalDiamond p q)

/-- The four-dimensional null convergence condition `Ric(v, v) ≥ 0` for every null tangent vector
`v`, satisfied automatically by every Einstein vacuum spacetime (`ricciTensor = 0`). -/
def SatisfiesNullConvergence {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (ht : D.torsion = 0) : Prop :=
  ∀ (p : M) (v : TangentSpace I₄ p),
    g.form p v v = 0 → 0 ≤ ricciTensor D hs ht p v v

/-- Pullback `2 × 2` coordinate Gram matrix of a map `ι : Σ → M` in a chart `e` of `Σ`. -/
def inducedChartGram {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {Σ : Type*} [TopologicalSpace Σ] [ChartedSpace V₂ Σ]
    (ι : Σ → M) (e : OpenPartialHomeomorph Σ V₂) (y : V₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b =>
    let p := e.symm y
    let va := mfderiv I₂ I₄ ι p (AtlasChart.field e (axes2 a) p)
    let vb := mfderiv I₂ I₄ ι p (AtlasChart.field e (axes2 b) p)
    g.form (ι p) va vb

/-- Local coordinate `2`-area density `√|det(ι^* g)|` in a chart `e` of `Σ`. -/
def inducedChartAreaDensity {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) {Σ : Type*} [TopologicalSpace Σ]
    [ChartedSpace V₂ Σ] (ι : Σ → M) (e : OpenPartialHomeomorph Σ V₂) (y : V₂) : ℝ :=
  Real.sqrt |(inducedChartGram g ι e y).det|

/-- Local induced `2`-area measure pushed forward from `e.target ⊆ ℝ²`. -/
def inducedChartMeasure {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {Σ : Type*} [TopologicalSpace Σ] [ChartedSpace V₂ Σ]
    [MeasurableSpace Σ] (ι : Σ → M) (e : OpenPartialHomeomorph Σ V₂) : Measure Σ :=
  Measure.map e.symm
    ((volume.restrict e.target).withDensity
      (fun y => ENNReal.ofReal (inducedChartAreaDensity g ι e y)))

/-- Intrinsic induced `2`-dimensional Riemannian area measure on any `σ`-compact Hausdorff smooth
`2`-manifold `Σ` mapped into `(M, g)` by `ι : Σ → M`, assembled via a smooth partition of unity
subordinate to the manifold atlas (agreeing identically with `ManifoldDivergence.metricVolumeMeasure`
of the pullback Riemannian metric whenever `Σ` is compact and `ι` is a spacelike immersion). -/
def inducedAreaMeasure {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {Σ : Type*} [TopologicalSpace Σ] [T2Space Σ]
    [SigmaCompactSpace Σ] [MeasurableSpace Σ] [ChartedSpace V₂ Σ] [IsManifold I₂ ∞ Σ]
    (ι : Σ → M) : Measure Σ :=
  let ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I₂ Σ).choose
  Measure.sum fun x : Σ =>
    (inducedChartMeasure g ι (chartAt V₂ x)).withDensity (fun z => ENNReal.ofReal (ρ x z))

/-! ### 2. Weakly and Strictly Future Trapped Closed `2`-Surfaces -/

/-- A nonzero future-directed null tangent vector at `ι x` orthogonal to `dι_x(T_x S)`. -/
def IsFutureNullNormal {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S]
    (ι : S → M) (x : S) (ν : TangentSpace I₄ (ι x)) : Prop :=
  ν ≠ 0 ∧
  g.FutureCausalAt (T.field (ι x)) ν ∧
  g.form (ι x) ν ν = 0 ∧
  ∀ w : TangentSpace I₂ x, g.form (ι x) (mfderiv I₂ I₄ ι x w) ν = 0

/-- Two smooth curves through `x ∈ S` at `t = 0` whose pushed-forward velocities form an
orthonormal frame of `(dι_x(T_x S), g_{ι x})`. -/
def IsInducedOrthonormalCurvePair {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S]
    (ι : S → M) (x : S) (γ₁ γ₂ : ℝ → S) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ₁ 0 ∧
  ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ₂ 0 ∧
  γ₁ 0 = x ∧ γ₂ 0 = x ∧
  let e₁ := curveVelocity (I := I₄) (ι ∘ γ₁) 0
  let e₂ := curveVelocity (I := I₄) (ι ∘ γ₂) 0
  g.form (ι x) e₁ e₁ = 1 ∧ g.form (ι x) e₂ e₂ = 1 ∧ g.form (ι x) e₁ e₂ = 0

/-- The null expansion `θ_S(x, ν) = -⟨ν, H_S(x)⟩ = -∑_{a=1}^2 ⟨ν, D_t(ι ∘ γ_a)'(0)⟩` in the
future null normal direction `ν ⊥ dι_x(T_x S)`, evaluated along an orthonormal surface curve pair.
Because `ν` is orthogonal to `dι_x(T_x S)`, tangential accelerations drop out and this trace
depends only on `(x, ν)`. -/
def nullExpansionAlongCurves {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S]
    (ι : S → M) (x : S) (ν : TangentSpace I₄ (ι x)) (γ₁ γ₂ : ℝ → S) : ℝ :=
  -(g.form (ι x) ν (Jacobi.alongRate D (ι ∘ γ₁) (curveVelocity (I := I₄) (ι ∘ γ₁)) 0) +
    g.form (ι x) ν (Jacobi.alongRate D (ι ∘ γ₂) (curveVelocity (I := I₄) (ι ∘ γ₂)) 0))

/-- A compact boundaryless smooth embedded spacelike `2`-surface `S ⊂ M` whose future null
expansions in both future null normal sheets are everywhere nonpositive (`θ_± ≤ 0`). -/
structure WeaklyFutureTrappedSurface {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S] where
  ι : S → M
  smooth_ι : ContMDiff I₂ I₄ ∞ ι
  injective_ι : Function.Injective ι
  spacelike : ∀ (x : S) (u : TangentSpace I₂ x), u ≠ 0 →
    0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u)
  nonpos_expansion : ∀ (x : S) (ν : TangentSpace I₄ (ι x)),
    IsFutureNullNormal g T ι x ν →
    ∀ γ₁ γ₂ : ℝ → S, IsInducedOrthonormalCurvePair g ι x γ₁ γ₂ →
      nullExpansionAlongCurves g D ι x ν γ₁ γ₂ ≤ 0

/-- Strict future trapping (`θ(x, ν) < 0` for every nonzero future-directed null normal `ν`). -/
def WeaklyFutureTrappedSurface.IsStrictlyFutureTrapped
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S) : Prop :=
  ∀ (x : S) (ν : TangentSpace I₄ (W.ι x)),
    IsFutureNullNormal g T W.ι x ν →
    ∀ γ₁ γ₂ : ℝ → S, IsInducedOrthonormalCurvePair g W.ι x γ₁ γ₂ →
      nullExpansionAlongCurves g D W.ι x ν γ₁ γ₂ < 0

/-! ### 3. Embedded Achronal Incoming Null Hypersurface Sheets and Exterior Double-Null Strips -/

/-- Parameter domain `{(y, τ) : 0 ≤ τ ≤ τ_end(y)}` of a null hypersurface sheet. -/
def sheetDomain {Σ₀ : Type*} (τ_end : Σ₀ → ℝ) : Set (Σ₀ × ℝ) :=
  {q : Σ₀ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ τ_end q.1}

/-- A smooth embedded achronal future-directed null hypersurface sheet `N ⊂ M \ S` swept from an
initial spacelike `2`-surface cut `Σ_start = {τ = 0}` outside `J^+(S)` to an ending spacelike cut
`Σ_end = {τ = τ_end(y)}` by affine null geodesic generators of nonpositive initial expansion. The
generator base `Σ₀` may be any smooth Hausdorff second-countable `2`-manifold without boundary
(e.g., a closed `2`-sphere or `2`-torus, or an open angular disk). -/
structure AchronalIncomingNullSheet {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (S_set : Set M) (Σ₀ : Type*) [TopologicalSpace Σ₀] [T2Space Σ₀]
    [SecondCountableTopology Σ₀] [SigmaCompactSpace Σ₀] [MeasurableSpace Σ₀] [BorelSpace Σ₀]
    [ChartedSpace V₂ Σ₀] [IsManifold I₂ ∞ Σ₀] where
  U_sheet : Set (Σ₀ × ℝ)
  isOpen_U : IsOpen U_sheet
  τ_end : Σ₀ → ℝ
  smooth_τ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ τ_end
  nonneg_τ : ∀ y : Σ₀, 0 ≤ τ_end y
  domain_sub : sheetDomain τ_end ⊆ U_sheet
  Φ : Σ₀ × ℝ → M
  smooth_Φ : ContMDiffOn (I₂.prod 𝓘(ℝ, ℝ)) I₄ ∞ Φ U_sheet
  isEmbedding_Φ : Topology.IsEmbedding (U_sheet.restrict Φ)
  spacelike_cuts : ∀ q ∈ U_sheet, ∀ w : TangentSpace I₂ q.1, w ≠ 0 →
    0 < g.form (Φ q) (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
      (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
  null_geodesic : ∀ y : Σ₀,
    Jacobi.IsGeodesicOn D (fun τ => Φ (y, τ)) {τ : ℝ | (y, τ) ∈ U_sheet}
  future_null_vel : ∀ q ∈ U_sheet,
    let K := curveVelocity (I := I₄) (fun τ => Φ (q.1, τ)) q.2
    K ≠ 0 ∧ g.FutureCausalAt (T.field (Φ q)) K ∧ g.form (Φ q) K K = 0
  orthogonal_cuts : ∀ q ∈ U_sheet, ∀ w : TangentSpace I₂ q.1,
    g.form (Φ q) (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
      (curveVelocity (I := I₄) (fun τ => Φ (q.1, τ)) q.2) = 0
  achronal : ∀ p ∈ Φ '' sheetDomain τ_end, ∀ r ∈ Φ '' sheetDomain τ_end,
    ¬ T.Chronological p r
  disjoint_surface : Disjoint S_set (Φ '' sheetDomain τ_end)
  start_outside : ∀ y : Σ₀, Φ (y, 0) ∉ causalFuture T S_set
  nonpos_initial_expansion : ∀ (y : Σ₀) (u₁ u₂ : TangentSpace I₂ y),
    let V₁ := fun τ => mfderiv I₂ I₄ (fun y' => Φ (y', τ)) y u₁
    let V₂ := fun τ => mfderiv I₂ I₄ (fun y' => Φ (y', τ)) y u₂
    g.form (Φ (y, 0)) (V₁ 0) (V₁ 0) = 1 →
    g.form (Φ (y, 0)) (V₂ 0) (V₂ 0) = 1 →
    g.form (Φ (y, 0)) (V₁ 0) (V₂ 0) = 0 →
      g.form (Φ (y, 0)) (V₁ 0) (Jacobi.alongRate D (fun τ => Φ (y, τ)) V₁ 0) +
        g.form (Φ (y, 0)) (V₂ 0) (Jacobi.alongRate D (fun τ => Φ (y, τ)) V₂ 0) ≤ 0

/-- The ending spacelike `2`-surface cut `y ↦ Φ(y, τ_end(y))` of an incoming null sheet. -/
def AchronalIncomingNullSheet.endCut
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S_set : Set M} {Σ₀ : Type*} [TopologicalSpace Σ₀] [T2Space Σ₀]
    [SecondCountableTopology Σ₀] [SigmaCompactSpace Σ₀] [MeasurableSpace Σ₀] [BorelSpace Σ₀]
    [ChartedSpace V₂ Σ₀] [IsManifold I₂ ∞ Σ₀]
    (N : AchronalIncomingNullSheet g T D S_set Σ₀) (y : Σ₀) : M :=
  N.Φ (y, N.τ_end y)

/-- Strict initial contraction (`θ_N|_{Σ_start} < 0`) of an incoming null sheet. -/
def AchronalIncomingNullSheet.HasStrictInitialContraction
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S_set : Set M} {Σ₀ : Type*} [TopologicalSpace Σ₀] [T2Space Σ₀]
    [SecondCountableTopology Σ₀] [SigmaCompactSpace Σ₀] [MeasurableSpace Σ₀] [BorelSpace Σ₀]
    [ChartedSpace V₂ Σ₀] [IsManifold I₂ ∞ Σ₀]
    (N : AchronalIncomingNullSheet g T D S_set Σ₀) : Prop :=
  ∀ (y : Σ₀) (u₁ u₂ : TangentSpace I₂ y),
    let V₁ := fun τ => mfderiv I₂ I₄ (fun y' => N.Φ (y', τ)) y u₁
    let V₂ := fun τ => mfderiv I₂ I₄ (fun y' => N.Φ (y', τ)) y u₂
    g.form (N.Φ (y, 0)) (V₁ 0) (V₁ 0) = 1 →
    g.form (N.Φ (y, 0)) (V₂ 0) (V₂ 0) = 1 →
    g.form (N.Φ (y, 0)) (V₁ 0) (V₂ 0) = 0 →
      g.form (N.Φ (y, 0)) (V₁ 0) (Jacobi.alongRate D (fun τ => N.Φ (y, τ)) V₁ 0) +
        g.form (N.Φ (y, 0)) (V₂ 0) (Jacobi.alongRate D (fun τ => N.Φ (y, τ)) V₂ 0) < 0

/-- Coordinate box `[u_-, u_+] × [R, 2R] × closedBall(0, r_ang)` of an exterior double-null strip. -/
def exteriorStripBox (u_minus u_plus R r_ang : ℝ) : Set (ℝ × ℝ × V₂) :=
  Icc u_minus u_plus ×ˢ Icc R (2 * R) ×ˢ Metric.closedBall (0 : V₂) r_ang

/-- Explicit angular-spread aperture `κ > 0` for timelike fans across `[R, 2R]`. -/
def stripAperture (r_ang c_lapse C_met : ℝ) : ℝ :=
  min (r_ang / 2) (c_lapse / (2 * Real.sqrt C_met))

/-- Explicit dimensionless retarded-time scale `c₀ ∈ (0, 1]` in `R * min(u_+ - u_p, c₀ R) ≤ C₀ A`. -/
def stripTimeScale (c_lapse C_met C_shift : ℝ) : ℝ :=
  min 1 ((c_lapse / (2 * (C_shift + 1) * Real.sqrt C_met)) ^ 2)

/-- Explicit dimensionless area coefficient `C₀ = 2 / (π c_met κ²) > 0`. -/
def stripAreaConst (r_ang c_lapse c_met C_met : ℝ) : ℝ :=
  2 / (Real.pi * c_met * (stripAperture r_ang c_lapse C_met) ^ 2)

/-- A physical exterior double-null strip `[u_-, u_+] × [R, 2R] × closedBall(0, r_ang)` in `(M, g)`
with metric `-2 Ω² (du dv + dv du) + γ_{AB} (dϑ^A - b^A du)(dϑ^B - b^B du)`, uniform asymptotically
flat regularity bounds `Ω ≥ c_lapse > 0`, `c_met R² I₂ ≤ γ ≤ C_met R² I₂`, `‖b‖ ≤ C_shift / R`, and
outer incoming cuts `{u = u_cut, v = 2R}` covered by achronal incoming null sheets on `Σ₀`. -/
structure ExteriorDoubleNullStrip {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (S_set : Set M) (Σ₀ : Type*) [TopologicalSpace Σ₀] [T2Space Σ₀]
    [SecondCountableTopology Σ₀] [SigmaCompactSpace Σ₀] [MeasurableSpace Σ₀] [BorelSpace Σ₀]
    [ChartedSpace V₂ Σ₀] [IsManifold I₂ ∞ Σ₀] where
  u_minus : ℝ
  u_plus : ℝ
  R : ℝ
  r_ang : ℝ
  c_lapse : ℝ
  c_met : ℝ
  C_met : ℝ
  C_shift : ℝ
  hu : u_minus ≤ u_plus
  hR : 0 < R
  hr_ang : 0 < r_ang
  hc_lapse : 0 < c_lapse
  hc_met : 0 < c_met
  hC_met : c_met ≤ C_met
  hC_shift : 0 ≤ C_shift
  U_strip : Set (ℝ × ℝ × V₂)
  isOpen_U_strip : IsOpen U_strip
  box_sub : exteriorStripBox u_minus u_plus R r_ang ⊆ U_strip
  χ : ℝ × ℝ × V₂ → M
  smooth_χ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ ∞ χ U_strip
  Ω : ℝ × ℝ × V₂ → ℝ
  b : ℝ × ℝ × V₂ → V₂
  γ : ℝ × ℝ × V₂ → Matrix (Fin 2) (Fin 2) ℝ
  pullback_metric : ∀ z ∈ exteriorStripBox u_minus u_plus R r_ang,
    ∀ w₁ w₂ : ℝ × ℝ × V₂,
      let X₁ := mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ χ z w₁
      let X₂ := mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ χ z w₂
      g.form (χ z) X₁ X₂ =
        -2 * (Ω z) ^ 2 * (w₁.1 * w₂.2.1 + w₁.2.1 * w₂.1) +
          ∑ a : Fin 2, ∑ c : Fin 2,
            γ z a c * (w₁.2.2 a - b z a * w₁.1) * (w₂.2.2 c - b z c * w₂.1)
  future_dv : ∀ z ∈ exteriorStripBox u_minus u_plus R r_ang,
    let Xv := mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ χ z (0, 1, 0)
    Xv ≠ 0 ∧ g.FutureCausalAt (T.field (χ z)) Xv
  lapse_lower : ∀ z ∈ exteriorStripBox u_minus u_plus R r_ang, c_lapse ≤ Ω z
  gamma_symm : ∀ z ∈ exteriorStripBox u_minus u_plus R r_ang, (γ z).IsSymm
  gamma_bounds : ∀ z ∈ exteriorStripBox u_minus u_plus R r_ang, ∀ ξ : V₂,
    c_met * R ^ 2 * ‖ξ‖ ^ 2 ≤ ∑ a : Fin 2, ∑ c : Fin 2, γ z a c * ξ a * ξ c ∧
    (∑ a : Fin 2, ∑ c : Fin 2, γ z a c * ξ a * ξ c) ≤ C_met * R ^ 2 * ‖ξ‖ ^ 2
  shift_bound : ∀ z ∈ exteriorStripBox u_minus u_plus R r_ang, ‖b z‖ ≤ C_shift / R
  inj_outer_cut : ∀ u_cut ∈ Icc u_minus u_plus,
    Set.InjOn (fun ϑ : V₂ => χ (u_cut, 2 * R, ϑ)) (Metric.ball (0 : V₂) r_ang)
  incoming_sheet : ∀ u_cut ∈ Icc u_minus u_plus,
    ∃ N : AchronalIncomingNullSheet g T D S_set Σ₀,
      (fun ϑ : V₂ => χ (u_cut, 2 * R, ϑ)) '' Metric.ball (0 : V₂) r_ang ⊆ Set.range N.endCut

/-! ### 4. Main Claim -/

/-- **Physical-spacetime trapped-surface visibility area bound, exterior retardation-width deficit,
conformal-completion-free exterior invisibility, and 4D pure-vacuum sharpness & strict-trapping
witnesses.** -/
def Claim.trappedSurfaceVisibility.{u, v, w} : Prop :=
  -- (1) Universal incoming-sheet causal-shadow area bound `Area(Σ_end ∩ J^+(S)) ≤ 2 Area(S)`
  (∀ {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U),
      IsGloballyHyperbolic T →
      SatisfiesNullConvergence g D hs ht →
      ∀ {S : Type v} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
        [SecondCountableTopology S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
        [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
        (W : WeaklyFutureTrappedSurface g T D S)
        {Σ₀ : Type w} [TopologicalSpace Σ₀] [T2Space Σ₀] [SecondCountableTopology Σ₀]
        [SigmaCompactSpace Σ₀] [MeasurableSpace Σ₀] [BorelSpace Σ₀]
        [ChartedSpace V₂ Σ₀] [IsManifold I₂ ∞ Σ₀]
        (N : AchronalIncomingNullSheet g T D (Set.range W.ι) Σ₀),
        inducedAreaMeasure g W.ι Set.univ < ⊤ ∧
        inducedAreaMeasure g N.endCut {y : Σ₀ | N.endCut y ∈ causalFuture T (Set.range W.ι)} ≤
          2 * inducedAreaMeasure g W.ι Set.univ) ∧
  -- (2) Quantitative double-null exterior retardation-width deficit & physical exterior censorship
  (∀ {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U),
      IsGloballyHyperbolic T →
      SatisfiesNullConvergence g D hs ht →
      ∀ {S : Type v} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
        [SecondCountableTopology S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
        [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
        (W : WeaklyFutureTrappedSurface g T D S)
        {Σ₀ : Type w} [TopologicalSpace Σ₀] [T2Space Σ₀] [SecondCountableTopology Σ₀]
        [SigmaCompactSpace Σ₀] [MeasurableSpace Σ₀] [BorelSpace Σ₀]
        [ChartedSpace V₂ Σ₀] [IsManifold I₂ ∞ Σ₀]
        (E : ExteriorDoubleNullStrip g T D (Set.range W.ι) Σ₀),
        let c₀ := stripTimeScale E.c_lapse E.C_met E.C_shift
        let C₀ := stripAreaConst E.r_ang E.c_lapse E.c_met E.C_met
        let A_S := (inducedAreaMeasure g W.ι Set.univ).toReal
        0 < c₀ ∧ 0 < C₀ ∧
        (∀ u_p ∈ Icc E.u_minus E.u_plus,
          E.χ (u_p, E.R, 0) ∈ causalFuture T (Set.range W.ι) →
            E.R * min (E.u_plus - u_p) (c₀ * E.R) ≤ C₀ * A_S) ∧
        (∀ u_p ∈ Icc E.u_minus E.u_plus,
          0 < E.u_plus - u_p →
          max (Real.sqrt (C₀ * A_S / c₀)) (C₀ * A_S / (E.u_plus - u_p)) < E.R →
            E.χ (u_p, E.R, 0) ∉ causalFuture T (Set.range W.ι))) ∧
  -- (3) Exact attainment of the universal factor `2` in 4D pure Einstein vacuum (`Ric(g) = 0`)
  (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : ChartedSpace V₄ M) (_ : IsManifold I₄ ∞ M)
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
      (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : Nonempty S) (_ : SecondCountableTopology S)
      (_ : SigmaCompactSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : ChartedSpace V₂ S) (_ : IsManifold I₂ ∞ S)
      (W : WeaklyFutureTrappedSurface g T D S)
      (Σ₀ : Type) (_ : TopologicalSpace Σ₀) (_ : T2Space Σ₀) (_ : SecondCountableTopology Σ₀)
      (_ : SigmaCompactSpace Σ₀) (_ : MeasurableSpace Σ₀) (_ : BorelSpace Σ₀)
      (_ : ChartedSpace V₂ Σ₀) (_ : IsManifold I₂ ∞ Σ₀)
      (N : AchronalIncomingNullSheet g T D (Set.range W.ι) Σ₀),
      IsGloballyHyperbolic T ∧
      (∀ p : M, ricciTensor D hs ht p = 0) ∧
      0 < inducedAreaMeasure g W.ι Set.univ ∧
      inducedAreaMeasure g W.ι Set.univ < ⊤ ∧
      inducedAreaMeasure g N.endCut {y : Σ₀ | N.endCut y ∈ causalFuture T (Set.range W.ι)} =
        2 * inducedAreaMeasure g W.ι Set.univ) ∧
  -- (4) Curved (`Riem ≠ 0`) 4D pure Einstein vacuum (`Ric(g) = 0`) strictly future-trapped witness
  (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : ChartedSpace V₄ M) (_ : IsManifold I₄ ∞ M)
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
      (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : Nonempty S) (_ : SecondCountableTopology S)
      (_ : SigmaCompactSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : ChartedSpace V₂ S) (_ : IsManifold I₂ ∞ S)
      (W : WeaklyFutureTrappedSurface g T D S)
      (Σ₀ : Type) (_ : TopologicalSpace Σ₀) (_ : T2Space Σ₀) (_ : SecondCountableTopology Σ₀)
      (_ : SigmaCompactSpace Σ₀) (_ : MeasurableSpace Σ₀) (_ : BorelSpace Σ₀)
      (_ : ChartedSpace V₂ Σ₀) (_ : IsManifold I₂ ∞ Σ₀)
      (N : AchronalIncomingNullSheet g T D (Set.range W.ι) Σ₀),
      IsGloballyHyperbolic T ∧
      (∀ p : M, ricciTensor D hs ht p = 0) ∧
      (∃ p : M, curvatureTensor D hs ht p ≠ 0) ∧
      W.IsStrictlyFutureTrapped ∧
      N.HasStrictInitialContraction ∧
      0 < inducedAreaMeasure g N.endCut {y : Σ₀ | N.endCut y ∈ causalFuture T (Set.range W.ι)})

end TruthMines.Results.TrappedSurfaceVisibility
