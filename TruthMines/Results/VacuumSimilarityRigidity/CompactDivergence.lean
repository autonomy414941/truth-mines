module

public import TruthMines.Results.VacuumSimilarityRigidity.Cutoff
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem

/-! # The signed volume integral in one chart of a noncompact spacetime -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open NullOptics
variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)

theorem expansion_smul (D : Conn) {f : M → ℝ} {X : Fld} {p : M}
    (df : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f p)
    (dx : MDifferentiableAt I₄ (I₄).tangent (T% X) p) :
    expansion D (f • X) p = f p * expansion D X p + mvfderiv I₄ f p (X p) := by
  unfold expansion
  have he : (D (f • X) p).toLinearMap = f p • (D X p).toLinearMap +
      (mvfderiv I₄ f p).toLinearMap.smulRight (X p) := by
    rw [D.isCovariantDerivativeOnUniv.leibniz dx df]
    rfl
  rw [he, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

theorem expansion_vanishes (D : Conn) {f : M → ℝ} {X : Fld} {p : M}
    (df : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ f) (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X))
    (hp : p ∉ tsupport f) : expansion D (f • X) p = 0 := by
  have he := locally_zero hp
  rw [expansion_smul D ((df p).mdifferentiableAt (by simp)) ((dx p).mdifferentiableAt (by simp)),
    same_deriv he, he.eq_of_nhds, mvfderiv_const]
  simp

omit [IsManifold I₄ ∞ M] in
theorem support_times (f : M → ℝ) (X : Fld) : tsupport (f • X) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro p hp
  by_contra h
  exact hp (by simp [image_eq_zero_of_notMem_tsupport h])

variable [T2Space M]

include hc ht in
theorem continuous_expansion {X : Fld} (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X)) :
    Continuous (expansion D X) := by
  have h := dx.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have he : metricDivergence g.toPseudoRiemannianMetric X = expansion D X :=
    funext fun _ => metricDivergence_eq_covDivergence admissibleModel_boundaryless
      g.toPseudoRiemannianMetric D hc ht h BoundarylessManifold.isInteriorPoint
  rw [← he]
  exact metricDivergence_continuous admissibleModel_boundaryless _ h

include hc ht in
theorem continuous_directional {f : M → ℝ} {X : Fld} (df : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ f)
    (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X)) :
    Continuous (fun p => mvfderiv I₄ f p (X p)) := by
  have he : (fun p => mvfderiv I₄ f p (X p)) = expansion D (f • X) - f * expansion D X := by
    funext p
    rw [Pi.sub_apply, Pi.mul_apply, expansion_smul D ((df p).mdifferentiableAt (by simp))
      ((dx p).mdifferentiableAt (by simp)), add_sub_cancel_left]
  rw [he]
  exact (continuous_expansion hc ht (X := f • X) (df.smul_section dx)).sub
    (df.continuous.mul (continuous_expansion hc ht dx))

variable [MeasurableSpace M] [BorelSpace M]

include hc ht in
theorem integral_divergence {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) {X : Fld}
    (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X)) (hk : HasCompactSupport X)
    (hu : tsupport X ⊆ e.source) :
    ∫ p, expansion D X p ∂(chartMeasure g.toPseudoRiemannianMetric e) = 0 := by
  let m := g.toPseudoRiemannianMetric
  have h := dx.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  rw [chartMeasure_integral_eq_chartIntegral m he (continuous_expansion hc ht dx),
    ← chart_divergence_integral_eq_zero_boundaryless m he h hk hu]
  refine setIntegral_congr_fun (measurableSet_extend_target e) fun y hy => ?_
  have hp := (e.extend I₄).map_target hy
  rw [e.extend_source] at hp
  rw [← metricDivergence_eq_chartDivergence admissibleModel_boundaryless m he h hp,
    metricDivergence_eq_covDivergence admissibleModel_boundaryless m D hc ht h
      BoundarylessManifold.isInteriorPoint]

include hc ht in
theorem integrable_divergence {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) {f : M → ℝ} {X : Fld}
    (df : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ f) (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X))
    (hk : HasCompactSupport f) (hu : tsupport f ⊆ e.source) :
    Integrable (expansion D (f • X)) (chartMeasure g.toPseudoRiemannianMetric e) := by
  have hs : tsupport (expansion D (f • X)) ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro p hp
    by_contra h
    exact hp (expansion_vanishes D df dx h)
  exact chartMeasure_integrable_of_hasCompactSupport _ he
    (continuous_expansion hc ht (X := f • X) (df.smul_section dx))
    (hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hu)

end TruthMines.Results.VacuumSimilarityRigidity
