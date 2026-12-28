module

public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.CauchySections
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Raychaudhuri
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sharp Causal-Shadow Area Bound and Cauchy-Anchored Asymptotic Exterior Invisibility for Weakly Future Trapped Surfaces

This module specifies `Claim.trappedSurfaceVisibility`, establishing conformal-completion-free
causal-shadow area bounds and Cauchy-anchored asymptotic exterior invisibility for compact
boundaryless weakly future trapped `2`-surfaces `S` in smooth four-dimensional globally hyperbolic
Lorentzian spacetimes `(M, g)` satisfying the null convergence condition `Ric(v, v) ≥ 0` for all
null `v` (in particular, all four-dimensional pure Einstein vacuum developments `g.IsVacuum`,
`Ric(g) = 0`):

1. **Universal Incoming-Sheet Causal-Shadow Area Bound (`≤ 2 Area(S)`):**
   For every compact boundaryless smooth embedded spacelike `2`-surface `S ⊂ M` with nonpositive
   future null expansions (`θ_±(S) ≤ 0`, covering both strictly future trapped surfaces and
   two-sided marginal surfaces) and every smooth embedded achronal future-directed null
   hypersurface sheet `N ⊂ M \ S` swept from an initial spacelike cut `B_start ⊂ M \ J^+(S)` to an
   ending spacelike cut `B_end` by affine null geodesic generators of nonpositive initial expansion
   (`θ_N|_{B_start} ≤ 0`), the induced `2`-dimensional area of the **entire bulk causal-future
   shadow** `B_end ∩ J^+(S)` (not merely the boundary intersection `B_end ∩ ∂J^+(S)`) satisfies
   `Area(B_end ∩ J^+(S)) ≤ 2 Area(S)`,
   allowing arbitrary focal points, caustics, cut points, and creases on `∂J^+(S)` and requiring
   neither affine completeness of the generators of `∂J^+(S)` nor a conformal completion.
   The first-leg focusing and boundary-generator structure are related to Wall
   (arXiv:1211.3494, Theorem 3) and Akers–Bousso–Halpern–Remmen (arXiv:1711.06689,
   Theorem 1), and the single-horizon comparison of Chruściel–Delay–Galloway–Howard
   (arXiv:gr-qc/0001003, Theorem 6.1). The second forward leg bounds the entire shadow on
   the separately prescribed sheet, rather than only a representative on the source null congruence.
2. **Cauchy-Anchored Quantitative Retardation-Width Deficit and Uniform-Margin Asymptotic Exterior
   Invisibility (`S`-Independent Exterior Family):**
   Given an achronal Cauchy surface `A_cauchy ⊂ M` (`Achronal T A_cauchy ∧ T.IsCauchyOn A_cauchy univ`)
   and an `S`-independent asymptotic sequence of physical exterior double-null strips
   `[u_{-,n}, u_{+,n}] × [R_n, 2 R_n] × B₂(0, r_ang) ⊂ M` (`R_n → +∞`) with **uniform** bounds
   `Ω_n ≥ c_lapse > 0`, `c_met R_n² I₂ ≤ γ_n ≤ C_met R_n² I₂`, `‖b_n‖ ≤ C_shift / R_n`, whose
   outer incoming cuts `{u = u_cut, v = 2 R_n}` lie on achronal incoming null sheets starting on
   `A_cauchy` (`θ_N|_{τ = 0} ≤ 0`) with initial footprints on `A_cauchy` escaping compact subsets of
   `M` as `n → ∞`, both `start_outside` and disjointness from `S` follow automatically from global
   hyperbolicity (`(J^-(S) ∪ J^+(S)) ∩ A_cauchy` is compact), and for **every** compact weakly future
   trapped `2`-surface `S ⊂ M`:
   - Eventually in `n`, every causally visible point `χ_n(u_p, R_n, 0) ∈ J^+(S)` satisfies
     `R_n * min (u_{+,n} - u_p) (c₀ R_n) ≤ C₀ Area(S)` with explicit constants
     `c₀, C₀ > 0` depending only on `(r_ang, c_lapse, c_met, C_met, C_shift)` (localizing any signal
     to within `O(Area(S) / R_n)` of `u_{+,n}` even on incomplete finite-`u_+` exteriors);
   - For every fixed positive retarded-time margin `Δu > 0`, eventually for all sufficiently large
     `n`, every `u_p ∈ [u_{-,n}, u_{+,n}]` with `Δu ≤ u_{+,n} - u_p` satisfies
     `χ_n(u_p, R_n, 0) ∉ J^+(S)` — establishing physical-spacetime asymptotic non-visibility on
     local angular patches under the stated uniform metric bounds and escaping Cauchy footprints.
     The hypotheses differ from the qualitative conformal/full-exterior non-visibility theorems
     (Hawking & Ellis Proposition 9.2.1, Claudel arXiv:gr-qc/0005031 Theorem 3.2,
     Chruściel–Galloway–Solis arXiv:0808.3233 Theorems 6.1 & 6.4). Global hyperbolicity
     of the physical spacetime is assumed; strictly weaker hypotheses are not asserted.
     The strip parameters and margins are chart-relative; there is no prescribed common
     null-infinity normalization, and no theorem that radiating vacuum developments satisfy
     these exterior-family hypotheses.
3. **Connected-Sheet Exact Attainment of the Factor `2` in 4D Pure Einstein Vacuum (`g.IsVacuum`):**
   There exists a connected smooth globally hyperbolic four-dimensional pure Einstein vacuum
   spacetime `(M, g)` (`g.IsVacuum`), a **connected** compact smooth weakly future trapped
   `2`-surface `S` (`0 < Area(S) < ∞`), and a **connected** compact incoming null sheet generator
   base `B₀` carrying an achronal incoming null sheet `N` achieving exact equality
   `Area(B_end ∩ J^+(S)) = 2 Area(S) > 0`.
4. **Joint Curved 4D Pure Einstein Vacuum (`g.IsVacuum`, `Riem|_S ≠ 0`) Strictly Trapped Surface &
   Cauchy-Anchored Asymptotic Exterior Strip Family Witness:**
   There exists a **single connected** smooth globally hyperbolic four-dimensional pure Einstein
   vacuum spacetime `(M, g)` (`g.IsVacuum`) with a global achronal Cauchy surface `A_cauchy` that
   simultaneously admits (i) a Cauchy-anchored asymptotic exterior double-null strip family
   `F` covering arbitrarily negative to arbitrarily positive retarded times (`u_{-,n} → -∞`,
   `u_{+,n} → +∞`, `R_n → +∞`) and (ii) in `I^+(A_cauchy)`, a connected compact smooth **strictly**
   future trapped `2`-surface `S` (`0 < Area(S) < ∞`) on which the Riemann curvature tensor is
   everywhere nonvanishing (`∀ x : S, curvatureTensor (W.ι x) ≠ 0`).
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

/-! ### 1. Global Hyperbolicity, Null Convergence, and Induced `2`-Area -/

/-- Global hyperbolicity in the established strong-causality and compact-diamond formulation of
`TruthMines.Core.Geometry.Lorentzian.GlobalMaximization`. -/
def IsGloballyHyperbolic {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) : Prop :=
  T.StronglyCausal ∧ ∀ p q : M, IsCompact (T.causalDiamond p q)

/-- The four-dimensional null convergence condition `Ric(v, v) ≥ 0` for every null tangent vector
`v`, satisfied automatically by every Einstein vacuum spacetime (`g.IsVacuum`). -/
def SatisfiesNullConvergence {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (ht : D.torsion = 0) : Prop :=
  ∀ (p : M) (v : TangentSpace I₄ p),
    g.form p v v = 0 → 0 ≤ ricciTensor D hs ht p v v

/-- Pullback `2 × 2` coordinate Gram matrix of a map `ι : B → M` in a chart `e` of `B`. -/
def inducedChartGram {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B]
    (ι : B → M) (e : OpenPartialHomeomorph B V₂) (y : V₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b =>
    let p := e.symm y
    let va := mfderiv I₂ I₄ ι p (AtlasChart.field e (axes2 a) p)
    let vb := mfderiv I₂ I₄ ι p (AtlasChart.field e (axes2 b) p)
    g.form (ι p) va vb

/-- Local coordinate `2`-area density `√|det(ι^* g)|` in a chart `e` of `B`. -/
def inducedChartAreaDensity {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) {B : Type*} [TopologicalSpace B]
    [ChartedSpace V₂ B] (ι : B → M) (e : OpenPartialHomeomorph B V₂) (y : V₂) : ℝ :=
  Real.sqrt |(inducedChartGram g ι e y).det|

/-- Local induced `2`-area measure pushed forward from `e.target ⊆ ℝ²`. -/
def inducedChartMeasure {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B]
    [MeasurableSpace B] (ι : B → M) (e : OpenPartialHomeomorph B V₂) : Measure B :=
  Measure.map e.symm
    ((volume.restrict e.target).withDensity
      (fun y => ENNReal.ofReal (inducedChartAreaDensity g ι e y)))

/-- Intrinsic induced `2`-dimensional Riemannian area measure on any `σ`-compact Hausdorff smooth
`2`-manifold `B` mapped into `(M, g)` by `ι : B → M`, assembled via a smooth partition of unity
subordinate to the manifold atlas (agreeing identically with `ManifoldDivergence.metricVolumeMeasure`
of the pullback Riemannian metric whenever `B` is compact and `ι` is a spacelike immersion). -/
def inducedAreaMeasure {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {B : Type*} [TopologicalSpace B] [T2Space B]
    [SigmaCompactSpace B] [MeasurableSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) : Measure B :=
  let ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I₂ B).choose
  Measure.sum fun x : B =>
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

/-! ### 3. Incoming Null Hypersurface Sheets and `S`-Independent Cauchy-Anchored Exterior Strips -/

/-- Parameter domain `{(y, τ) : 0 ≤ τ ≤ τ_end(y)}` of a null hypersurface sheet. -/
def sheetDomain {B₀ : Type*} (τ_end : B₀ → ℝ) : Set (B₀ × ℝ) :=
  {q : B₀ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ τ_end q.1}

/-- A smooth embedded achronal future-directed null hypersurface sheet `N ⊂ M \ S_set` swept from
an initial spacelike `2`-surface cut `{τ = 0}` outside `J^+(S_set)` to an ending spacelike cut
`{τ = τ_end(y)}` by affine null geodesic generators of nonpositive initial expansion. -/
structure AchronalIncomingNullSheet {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (S_set : Set M) (B₀ : Type*) [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀] where
  U_sheet : Set (B₀ × ℝ)
  isOpen_U : IsOpen U_sheet
  τ_end : B₀ → ℝ
  smooth_τ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ τ_end
  nonneg_τ : ∀ y : B₀, 0 ≤ τ_end y
  domain_sub : sheetDomain τ_end ⊆ U_sheet
  Φ : B₀ × ℝ → M
  smooth_Φ : ContMDiffOn (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ ∞ Φ U_sheet
  isEmbedding_Φ : Topology.IsEmbedding (U_sheet.domRestrict Φ)
  spacelike_cuts : ∀ q ∈ U_sheet, ∀ w : TangentSpace I₂ q.1, w ≠ 0 →
    0 < g.form (Φ q) (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
      (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
  null_geodesic : ∀ y : B₀,
    IsGeodesicOn D (fun τ => Φ (y, τ)) {τ : ℝ | (y, τ) ∈ U_sheet}
  future_null_vel : ∀ q ∈ U_sheet,
    let K := curveVelocity (I := I₄) (fun τ => Φ (q.1, τ)) q.2
    K ≠ 0 ∧ g.FutureCausalAt (T.field (Φ q)) K ∧ g.form (Φ q) K K = 0
  orthogonal_cuts : ∀ q ∈ U_sheet, ∀ w : TangentSpace I₂ q.1,
    g.form (Φ q) (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
      (curveVelocity (I := I₄) (fun τ => Φ (q.1, τ)) q.2) = 0
  achronal : CauchySplitting.Achronal T (Φ '' sheetDomain τ_end)
  disjoint_surface : Disjoint S_set (Φ '' sheetDomain τ_end)
  start_outside : ∀ y : B₀, Φ (y, 0) ∉ T.causalFuture S_set
  nonpos_initial_expansion : ∀ (y : B₀) (u₁ u₂ : TangentSpace I₂ y),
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
    {S_set : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D S_set B₀) (y : B₀) : M :=
  N.Φ (y, N.τ_end y)

/-- An `S`-independent smooth embedded achronal future-directed incoming null sheet anchored at
`{τ = 0}` on an initial Cauchy surface `A_cauchy ⊆ M`, with nonpositive initial null expansion and
**zero hypothesis** referencing any trapped surface `S` or its causal future `J^+(S)`. -/
structure CauchyIncomingNullSheet {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (A_cauchy : Set M) (B₀ : Type*) [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀] where
  U_sheet : Set (B₀ × ℝ)
  isOpen_U : IsOpen U_sheet
  τ_end : B₀ → ℝ
  smooth_τ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ τ_end
  nonneg_τ : ∀ y : B₀, 0 ≤ τ_end y
  domain_sub : sheetDomain τ_end ⊆ U_sheet
  Φ : B₀ × ℝ → M
  smooth_Φ : ContMDiffOn (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ ∞ Φ U_sheet
  isEmbedding_Φ : Topology.IsEmbedding (U_sheet.domRestrict Φ)
  spacelike_cuts : ∀ q ∈ U_sheet, ∀ w : TangentSpace I₂ q.1, w ≠ 0 →
    0 < g.form (Φ q) (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
      (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
  null_geodesic : ∀ y : B₀,
    IsGeodesicOn D (fun τ => Φ (y, τ)) {τ : ℝ | (y, τ) ∈ U_sheet}
  future_null_vel : ∀ q ∈ U_sheet,
    let K := curveVelocity (I := I₄) (fun τ => Φ (q.1, τ)) q.2
    K ≠ 0 ∧ g.FutureCausalAt (T.field (Φ q)) K ∧ g.form (Φ q) K K = 0
  orthogonal_cuts : ∀ q ∈ U_sheet, ∀ w : TangentSpace I₂ q.1,
    g.form (Φ q) (mfderiv I₂ I₄ (fun y => Φ (y, q.2)) q.1 w)
      (curveVelocity (I := I₄) (fun τ => Φ (q.1, τ)) q.2) = 0
  achronal : CauchySplitting.Achronal T (Φ '' sheetDomain τ_end)
  start_on_cauchy : ∀ y : B₀, Φ (y, 0) ∈ A_cauchy
  nonpos_initial_expansion : ∀ (y : B₀) (u₁ u₂ : TangentSpace I₂ y),
    let V₁ := fun τ => mfderiv I₂ I₄ (fun y' => Φ (y', τ)) y u₁
    let V₂ := fun τ => mfderiv I₂ I₄ (fun y' => Φ (y', τ)) y u₂
    g.form (Φ (y, 0)) (V₁ 0) (V₁ 0) = 1 →
    g.form (Φ (y, 0)) (V₂ 0) (V₂ 0) = 1 →
    g.form (Φ (y, 0)) (V₁ 0) (V₂ 0) = 0 →
      g.form (Φ (y, 0)) (V₁ 0) (Jacobi.alongRate D (fun τ => Φ (y, τ)) V₁ 0) +
        g.form (Φ (y, 0)) (V₂ 0) (Jacobi.alongRate D (fun τ => Φ (y, τ)) V₂ 0) ≤ 0

/-- The ending spacelike `2`-surface cut `y ↦ Φ(y, τ_end(y))` of a Cauchy-anchored null sheet. -/
def CauchyIncomingNullSheet.endCut
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {A_cauchy : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : CauchyIncomingNullSheet g T D A_cauchy B₀) (y : B₀) : M :=
  N.Φ (y, N.τ_end y)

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

/-- An `S`-independent asymptotic sequence `(n : ℕ)` of physical exterior double-null strips
`[u_{-,n}, u_{+,n}] × [R_n, 2 R_n] × closedBall(0, r_ang)` (`R_n → +∞`) with **uniform**
local metric bounds `(r_ang, c_lapse, c_met, C_met, C_shift)` across all `n`,
metric `-2 Ω_n² (du dv + dv du) + (γ_n)_{AB} (dϑ^A - b_n^A du)(dϑ^B - b_n^B du)`, and outer
incoming cuts `{u = u_cut, v = 2 R_n}` covered by `CauchyIncomingNullSheet`s anchored on the
initial Cauchy surface `A_cauchy` whose initial footprints on `A_cauchy` escape compact sets as
`n → ∞`. The hypotheses do not prescribe convergence to a flat metric, a globally injective
strip chart, or a common physical retarded-time normalization. -/
structure CauchyExteriorStripFamily {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (A_cauchy : Set M) (B₀ : Type*) [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀] where
  r_ang : ℝ
  c_lapse : ℝ
  c_met : ℝ
  C_met : ℝ
  C_shift : ℝ
  hr_ang : 0 < r_ang
  hc_lapse : 0 < c_lapse
  hc_met : 0 < c_met
  hC_met : c_met ≤ C_met
  hC_shift : 0 ≤ C_shift
  u_minus : ℕ → ℝ
  u_plus : ℕ → ℝ
  R : ℕ → ℝ
  hu : ∀ n : ℕ, u_minus n ≤ u_plus n
  hR : ∀ n : ℕ, 0 < R n
  tendsto_R : Tendsto R atTop atTop
  U_strip : ℕ → Set (ℝ × ℝ × V₂)
  isOpen_U_strip : ∀ n : ℕ, IsOpen (U_strip n)
  box_sub : ∀ n : ℕ, exteriorStripBox (u_minus n) (u_plus n) (R n) r_ang ⊆ U_strip n
  χ : ℕ → ℝ × ℝ × V₂ → M
  smooth_χ : ∀ n : ℕ, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ ∞ (χ n) (U_strip n)
  Ω : ℕ → ℝ × ℝ × V₂ → ℝ
  b : ℕ → ℝ × ℝ × V₂ → V₂
  γ : ℕ → ℝ × ℝ × V₂ → Matrix (Fin 2) (Fin 2) ℝ
  pullback_metric : ∀ (n : ℕ), ∀ z ∈ exteriorStripBox (u_minus n) (u_plus n) (R n) r_ang,
    ∀ w₁ w₂ : ℝ × ℝ × V₂,
      let X₁ := mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ (χ n) z w₁
      let X₂ := mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ (χ n) z w₂
      g.form (χ n z) X₁ X₂ =
        -2 * (Ω n z) ^ 2 * (w₁.1 * w₂.2.1 + w₁.2.1 * w₂.1) +
          ∑ a : Fin 2, ∑ c : Fin 2,
            γ n z a c * (w₁.2.2 a - b n z a * w₁.1) * (w₂.2.2 c - b n z c * w₂.1)
  future_dv : ∀ (n : ℕ), ∀ z ∈ exteriorStripBox (u_minus n) (u_plus n) (R n) r_ang,
    let Xv := mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I₂)) I₄ (χ n) z (0, 1, 0)
    Xv ≠ 0 ∧ g.FutureCausalAt (T.field (χ n z)) Xv
  lapse_lower : ∀ (n : ℕ), ∀ z ∈ exteriorStripBox (u_minus n) (u_plus n) (R n) r_ang,
    c_lapse ≤ Ω n z
  gamma_symm : ∀ (n : ℕ), ∀ z ∈ exteriorStripBox (u_minus n) (u_plus n) (R n) r_ang,
    (γ n z).IsSymm
  gamma_bounds : ∀ (n : ℕ), ∀ z ∈ exteriorStripBox (u_minus n) (u_plus n) (R n) r_ang,
    ∀ ξ : V₂,
      c_met * (R n) ^ 2 * ‖ξ‖ ^ 2 ≤ ∑ a : Fin 2, ∑ c : Fin 2, γ n z a c * ξ a * ξ c ∧
      (∑ a : Fin 2, ∑ c : Fin 2, γ n z a c * ξ a * ξ c) ≤ C_met * (R n) ^ 2 * ‖ξ‖ ^ 2
  shift_bound : ∀ (n : ℕ), ∀ z ∈ exteriorStripBox (u_minus n) (u_plus n) (R n) r_ang,
    ‖b n z‖ ≤ C_shift / (R n)
  inj_outer_cut : ∀ (n : ℕ), ∀ u_cut ∈ Icc (u_minus n) (u_plus n),
    Set.InjOn (fun ϑ : V₂ => χ n (u_cut, 2 * R n, ϑ)) (Metric.ball (0 : V₂) r_ang)
  incoming_sheet : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop,
    ∀ u_cut ∈ Icc (u_minus n) (u_plus n),
      ∃ N : CauchyIncomingNullSheet g T D A_cauchy B₀,
        (∀ y : B₀, N.Φ (y, 0) ∉ K) ∧
        (fun ϑ : V₂ => χ n (u_cut, 2 * R n, ϑ)) '' Metric.ball (0 : V₂) r_ang ⊆
          Set.range N.endCut

/-! ### 4. Main Claim -/

/-- **Physical-spacetime trapped-surface causal-shadow area bound (`≤ 2 Area(S)`), Cauchy-anchored
quantitative retardation-width deficit and uniform-margin asymptotic exterior invisibility,
connected-sheet 4D pure-vacuum factor-`2` sharpness, and joint curved 4D pure-vacuum (`g.IsVacuum`,
`Riem|_S ≠ 0`) strictly trapped black-hole & exterior-strip witness.** -/
def Claim.trappedSurfaceVisibility.{u, v, w} : Prop :=
  -- (1) Universal incoming-sheet causal-shadow area bound `Area(B_end ∩ J^+(S)) ≤ 2 Area(S)`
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
        {B₀ : Type w} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
        [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
        [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
        (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀),
        inducedAreaMeasure g W.ι Set.univ < ⊤ ∧
        inducedAreaMeasure g N.endCut {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)} ≤
          2 * inducedAreaMeasure g W.ι Set.univ) ∧
  -- (2) Cauchy-anchored quantitative retardation-width deficit & uniform-margin asymptotic invisibility
  (∀ {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U),
      IsGloballyHyperbolic T →
      SatisfiesNullConvergence g D hs ht →
      ∀ (A_cauchy : Set M),
        CauchySplitting.Achronal T A_cauchy →
        T.IsCauchyOn A_cauchy Set.univ →
        ∀ {B₀ : Type w} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
          [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
          [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
          (F : CauchyExteriorStripFamily g T D A_cauchy B₀)
          {S : Type v} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
          [SecondCountableTopology S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
          [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
          (W : WeaklyFutureTrappedSurface g T D S),
          let c₀ := stripTimeScale F.c_lapse F.C_met F.C_shift
          let C₀ := stripAreaConst F.r_ang F.c_lapse F.c_met F.C_met
          let A_S := (inducedAreaMeasure g W.ι Set.univ).toReal
          0 < c₀ ∧ 0 < C₀ ∧
          (∀ᶠ n in atTop, ∀ u_p ∈ Icc (F.u_minus n) (F.u_plus n),
            F.χ n (u_p, F.R n, 0) ∈ T.causalFuture (Set.range W.ι) →
              F.R n * min (F.u_plus n - u_p) (c₀ * F.R n) ≤ C₀ * A_S) ∧
          (∀ Δu : ℝ, 0 < Δu → ∀ᶠ n in atTop, ∀ u_p ∈ Icc (F.u_minus n) (F.u_plus n),
            Δu ≤ F.u_plus n - u_p →
              F.χ n (u_p, F.R n, 0) ∉ T.causalFuture (Set.range W.ι))) ∧
  -- (3) Connected-sheet exact attainment of the universal factor `2` in 4D pure Einstein vacuum
  (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
      (_ : SecondCountableTopology M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (_ : ChartedSpace V₄ M) (_ : IsManifold I₄ ∞ M)
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (_ : D.torsion = 0)
      (_ : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
      (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : Nonempty S) (_ : SecondCountableTopology S)
      (_ : SigmaCompactSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : ChartedSpace V₂ S) (_ : IsManifold I₂ ∞ S)
      (W : WeaklyFutureTrappedSurface g T D S)
      (B₀ : Type) (_ : TopologicalSpace B₀) (_ : T2Space B₀) (_ : CompactSpace B₀)
      (_ : ConnectedSpace B₀) (_ : SecondCountableTopology B₀) (_ : SigmaCompactSpace B₀)
      (_ : MeasurableSpace B₀) (_ : BorelSpace B₀) (_ : ChartedSpace V₂ B₀) (_ : IsManifold I₂ ∞ B₀)
      (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀),
      IsGloballyHyperbolic T ∧
      g.IsVacuum ∧
      0 < inducedAreaMeasure g W.ι Set.univ ∧
      inducedAreaMeasure g W.ι Set.univ < ⊤ ∧
      inducedAreaMeasure g N.endCut {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)} =
        2 * inducedAreaMeasure g W.ι Set.univ) ∧
  -- (4) Joint curved 4D pure-vacuum (`g.IsVacuum`, `Riem|_S ≠ 0`) strictly trapped & exterior-family witness
  (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
      (_ : SecondCountableTopology M) (_ : SigmaCompactSpace M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : ChartedSpace V₄ M) (_ : IsManifold I₄ ∞ M)
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
      (A_cauchy : Set M)
      (B₀ : Type) (_ : TopologicalSpace B₀) (_ : T2Space B₀) (_ : CompactSpace B₀)
      (_ : ConnectedSpace B₀) (_ : SecondCountableTopology B₀) (_ : SigmaCompactSpace B₀)
      (_ : MeasurableSpace B₀) (_ : BorelSpace B₀) (_ : ChartedSpace V₂ B₀) (_ : IsManifold I₂ ∞ B₀)
      (F : CauchyExteriorStripFamily g T D A_cauchy B₀)
      (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : Nonempty S) (_ : SecondCountableTopology S)
      (_ : SigmaCompactSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : ChartedSpace V₂ S) (_ : IsManifold I₂ ∞ S)
      (W : WeaklyFutureTrappedSurface g T D S),
      IsGloballyHyperbolic T ∧
      g.IsVacuum ∧
      CauchySplitting.Achronal T A_cauchy ∧
      T.IsCauchyOn A_cauchy Set.univ ∧
      Tendsto F.u_minus atTop atBot ∧
      Tendsto F.u_plus atTop atTop ∧
      Set.range W.ι ⊆ T.chronologicalFuture A_cauchy ∧
      W.IsStrictlyFutureTrapped ∧
      0 < inducedAreaMeasure g W.ι Set.univ ∧
      (∀ x : S, curvatureTensor D hs ht (W.ι x) ≠ 0))

end TruthMines.Results.TrappedSurfaceVisibility
