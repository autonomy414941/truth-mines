module

public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# The native Ricci trace in an atlas chart

This is the shared, basis-polymorphic coordinate computation. It contains
no orthogonal transitivity, vacuum, metric signature, or orbit hypotheses.
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff BigOperators Topology

namespace TruthMines.Core.Geometry.Lorentzian.AtlasChart

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

local notation "I₀" => 𝓘(ℝ,E)
variable (b : Module.Basis ι ℝ E)

/-- The chart frame is the pullback of the supplied model basis by the
actual chart differential. -/
theorem tangentBasis_of_chart (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X) {p : X} (hp : p ∈ c.source) :
    ∃ bt : Module.Basis ι ℝ (TangentSpace I₀ p),
      (∀ i, bt i = field c (b i) p) ∧
        ∀ v i, bt.equivFun v i = b.repr (mvfderiv I₀ c p v) i := by
  obtain ⟨e,he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
  let bt := b.map e.symm.toLinearEquiv
  refine ⟨bt,?_,?_⟩
  · intro i
    apply e.injective
    change e (e.symm (b i)) = e.toContinuousLinearMap (field c (b i) p)
    rw [e.apply_symm_apply,he]
    exact (AtlasChart.push_field c hc (b i) hp).symm
  · intro v i
    rw [Module.Basis.equivFun_apply]
    change b.repr (e v) i = _
    exact congrArg (fun w : E => b.repr w i) (DFunLike.congr_fun he v)

/-- The existing linear basis constructor assembles the projected actual
connection action. This is not a second definition of a connection. -/
def connectionSymbol (c : OpenPartialHomeomorph X E)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _)) (p : X) : E →L[ℝ] E →L[ℝ] E :=
  (b.constr ℝ (fun j => (b.constr ℝ (fun i =>
    mvfderiv I₀ c p (D (field c (b j)) p (field c (b i) p)))).toContinuousLinearMap)).toContinuousLinearMap

omit [CompleteSpace E] [Fintype ι] in
theorem connectionSymbol_basis (c : OpenPartialHomeomorph X E)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _)) (p : X) (i j : ι) :
    connectionSymbol b c D p (b j) (b i) =
      mvfderiv I₀ c p (D (field c (b j)) p (field c (b i) p)) := by
  let coeff (j : ι) : E →L[ℝ] E :=
    (b.constr ℝ (fun i =>
      mvfderiv I₀ c p (D (field c (b j)) p (field c (b i) p)))).toContinuousLinearMap
  change (b.constr ℝ coeff) (b j) (b i) = _
  rw [Module.Basis.constr_basis]
  change (b.constr ℝ (fun k =>
    mvfderiv I₀ c p (D (field c (b j)) p (field c (b k) p)))) (b i) = _
  rw [Module.Basis.constr_basis]

theorem connection_eq_chart_symbol (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    {p : X} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₀ X) (hy : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent (fun q => TotalSpace.mk' E q (Y q)) p) :
    D Y p = AtlasConnection.connectionFromCoefficients c (connectionSymbol b c D) Y p := by
  obtain ⟨bt,hb,_⟩ := tangentBasis_of_chart b c hc hp
  refine AtlasConnection.operation_eq_of_frame hp D _ D.isCovariantDerivativeOn
    (AtlasConnection.connectionFromCoefficients_isCovariant c _ hc) bt (fun i => field c (b i)) hb
    (fun i => AtlasChart.field_mdifferentiable c hc _ hp) ?_ Y hy
  intro i j
  obtain ⟨e,he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
  apply e.injective
  change e.toContinuousLinearMap _ = e.toContinuousLinearMap _
  rw [he,AtlasConnection.chartAction_frame c hc _ p hp]
  exact (connectionSymbol_basis b c D p i j).symm

/-- Project the action of the actual covariant derivative on any tangent
direction to the model space. Both the ordinary derivative and the
bilinear symbol are in the same atlas chart. -/
theorem projected_covariant_action_vec (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    {p : X} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₀ X) (hy : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent (fun q => TotalSpace.mk' E q (Y q)) p)
    (v : TangentSpace I₀ p) :
    mvfderiv I₀ c p (D Y p v) =
      mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p v +
        connectionSymbol b c D p (AtlasConnection.coordinateVelocity c Y p) (mvfderiv I₀ c p v) := by
  rw [connection_eq_chart_symbol b c hc D hp Y hy]
  unfold AtlasConnection.connectionFromCoefficients
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply]
  rw [(AtlasConnection.mvfderiv_chart_isInvertible c hc hp).self_apply_inverse]

/-- The bilinear symbol evaluated on arbitrary chart vectors is the actual
projected covariant derivative of the two chart fields. -/
theorem connectionSymbol_apply (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X) (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _)) {p : X} (hp : p ∈ c.source)
    (u v : E) :
    AtlasChart.connectionSymbol b c D p u v =
      mvfderiv I₀ c p (D (AtlasChart.field c u) p (AtlasChart.field c v p)) := by
  have e := AtlasChart.projected_covariant_action_vec b c hc D hp (AtlasChart.field c u)
    (AtlasChart.field_mdifferentiable c hc _ hp) (AtlasChart.field c v p)
  rw [AtlasConnection.coordinateVelocity_frame_derivative c hc p hp u,
    zero_apply,zero_add] at e
  change mvfderiv I₀ c p (D (AtlasChart.field c u) p (AtlasChart.field c v p)) =
    AtlasChart.connectionSymbol b c D p (mvfderiv I₀ c p (AtlasChart.field c u p))
      (mvfderiv I₀ c p (AtlasChart.field c v p)) at e
  rw [show mvfderiv I₀ c p (AtlasChart.field c u p) = u from AtlasChart.push_field c hc u hp,
    show mvfderiv I₀ c p (AtlasChart.field c v p) = v from AtlasChart.push_field c hc v hp] at e
  exact e.symm

/-- The complete native curvature, projected into a genuine coordinate
frame. The input directions are arbitrary model vectors, not only members of
the chosen basis used to assemble the connection symbol. -/
theorem curvatureTensor_chart (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) {p : X} (hp : p ∈ c.source) (u v w : E) :
    mvfderiv I₀ c p (CurvatureOperator.curvatureTensor D hreg ht p
      (field c u p) (field c v p) (field c w p)) =
      fderiv ℝ (fun y => connectionSymbol b c D (c.symm y) w v) (c p) u -
      fderiv ℝ (fun y => connectionSymbol b c D (c.symm y) w u) (c p) v +
      connectionSymbol b c D p (connectionSymbol b c D p w v) u -
      connectionSymbol b c D p (connectionSymbol b c D p w u) v := by
  have hsm (a : E) : ContMDiffOn I₀ (𝓘(ℝ,E)).tangent ∞
      (fun q => TotalSpace.mk' E q (field c a q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  have hdouble (a d k : E) :
      mvfderiv I₀ c p (CurvatureOperator.along D (field c a)
        (CurvatureOperator.along D (field c d) (field c k)) p) =
      fderiv ℝ (fun y => connectionSymbol b c D (c.symm y) k d) (c p) a +
        connectionSymbol b c D p (connectionSymbol b c D p k d) a := by
    let Y := CurvatureOperator.along D (field c d) (field c k)
    have hy : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent
        (fun q => TotalSpace.mk' E q (Y q)) p :=
      (CurvatureOperator.covAction_mdifferentiable D c.open_source
        (hreg c.source c.open_source) hp _ (hsm k)).clm_bundle_apply
        (AtlasChart.field_mdifferentiable c hc _ hp)
    have rule := AtlasChart.projected_covariant_action_vec b c hc D hp Y hy (field c a p)
    have atY : AtlasConnection.coordinateVelocity c Y p = connectionSymbol b c D p k d := by
      exact (AtlasChart.connectionSymbol_apply b c hc D hp k d).symm
    have eq : (fun y => AtlasConnection.coordinateVelocity c Y (c.symm y)) =ᶠ[𝓝 (c p)]
        (fun y => connectionSymbol b c D (c.symm y) k d) := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
      exact (AtlasChart.connectionSymbol_apply b c hc D (c.map_target hy) k d).symm
    have dr : mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (field c a p) =
      fderiv ℝ (fun y => connectionSymbol b c D (c.symm y) k d) (c p) a := by
      calc
        _ = fderiv ℝ (fun y => AtlasConnection.coordinateVelocity c Y (c.symm y)) (c p) a :=
          AtlasChart.rate c hc hp (AtlasConnection.coordinateVelocity c Y) a
        _ = _ := congrArg (fun L : E →L[ℝ] E => L a) eq.fderiv_eq
    change mvfderiv I₀ c p (D Y p (field c a p)) = _
    rw [rule,dr,atY,show mvfderiv I₀ c p (field c a p) = a from AtlasChart.push_field c hc a hp]
  rw [CurvatureOperator.curvatureTensor_apply D hreg ht c.open_source hp
    (field c u) (field c v) (field c w) (hsm u) (hsm v) (hsm w)]
  have hzero : CurvatureOperator.along D
      (VectorField.mlieBracket I₀ (field c u) (field c v)) (field c w) p = 0 := by
    unfold CurvatureOperator.along
    rw [AtlasChart.field_bracket c hc _ _ hp,map_zero]
  simp only [CurvatureOperator.curvature,Pi.sub_apply,hzero,sub_zero,map_sub]
  rw [hdouble u v w,hdouble v u w]
  abel

private theorem projected_covariant_action (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    {p : X} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₀ X) (hy : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent (fun q => TotalSpace.mk' E q (Y q)) p) (i : ι) :
    mvfderiv I₀ c p (D Y p (field c (b i) p)) =
      mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (field c (b i) p) +
        connectionSymbol b c D p (AtlasConnection.coordinateVelocity c Y p) (b i) := by
  rw [projected_covariant_action_vec b c hc D hp Y hy]
  rw [show mvfderiv I₀ c p (field c (b i) p) = b i
      from AtlasChart.push_field c hc _ hp]

omit [Fintype ι] in
private theorem coordinate_rate_component (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {p : X} (hp : p ∈ c.source) (Y : PseudoRiemannianMetric.TangentField I₀ X)
    (hy : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent
      (fun q => TotalSpace.mk' E q (Y q)) p) (i σ : ι) :
    b.repr (mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (field c (b i) p)) σ =
      fderiv ℝ (fun y => b.repr (AtlasConnection.coordinateVelocity c Y (c.symm y)) σ) (c p)
        (b i) := by
  let pr : E →L[ℝ] ℝ := (b.coord σ).toContinuousLinearMap
  let H := AtlasConnection.coordinateVelocity c Y
  have hdH : MDifferentiableAt I₀ I₀ H p :=
    AtlasConnection.coordinateVelocity_mdifferentiable c hc hp Y hy
  have hpr : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) pr (H p) := pr.differentiableAt.mdifferentiableAt
  have h := congrArg (fun L : TangentSpace I₀ p →L[ℝ] ℝ => L (field c (b i) p))
    (mvfderiv_comp p hpr hdH)
  change (mvfderiv I₀ (pr ∘ H) p (field c (b i) p)) =
    (mvfderiv I₀ pr (H p)).comp (mvfderiv I₀ H p) (field c (b i) p) at h
  have he : mvfderiv I₀ pr (H p) = pr := by
    rw [mvfderiv_eq_fderiv,pr.fderiv]
    rfl
  rw [ContinuousLinearMap.comp_apply,he] at h
  exact h.symm.trans (AtlasChart.rate c hc hp (pr ∘ H) _)

omit [CompleteSpace E] in
private theorem connectionSymbol_component (c : OpenPartialHomeomorph X E)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _)) (p : X) (v : E) (i σ : ι) :
    b.repr (connectionSymbol b c D p v (b i)) σ =
      ∑ k : ι, b.repr v k * b.repr
        (mvfderiv I₀ c p (D (field c (b k)) p (field c (b i) p))) σ := by
  calc
    b.repr (connectionSymbol b c D p v (b i)) σ =
        b.repr (connectionSymbol b c D p (∑ k : ι, b.repr v k • b k) (b i)) σ := by
      rw [b.sum_repr]
    _ = _ := by
      let P : E →L[ℝ] ℝ := (b.coord σ).toContinuousLinearMap.comp ((connectionSymbol b c D p).flip (b i))
      change P (∑ k : ι, b.repr v k • b k) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change b.repr (connectionSymbol b c D p (b.repr v k • b k) (b i)) σ = _
      simp only [map_smul,smul_apply,connectionSymbol_basis,Finsupp.smul_apply,smul_eq_mul]

/-- A genuine connection coefficient, obtained by projecting the covariant
derivative of one chart-basis field along another. -/
def connectionCoefficient (c : OpenPartialHomeomorph X E)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    (p : X) (σ i j : ι) : ℝ :=
  b.repr (AtlasConnection.coordinateVelocity c (CurvatureOperator.along D (field c (b i))
    (field c (b j))) p) σ

/-- A second native covariant derivative in the coordinate frame; the
derivative term is the ordinary chart derivative of a genuine connection
coefficient, not an independently specified jet. -/
private theorem projected_double_covariant_action (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {p : X} (hp : p ∈ c.source) (σ i j k : ι) :
    b.repr (mvfderiv I₀ c p (CurvatureOperator.along D (field c (b i))
      (CurvatureOperator.along D (field c (b j)) (field c (b k))) p)) σ =
    fderiv ℝ (fun y => connectionCoefficient b c D (c.symm y) σ j k) (c p)
        (b i) +
      ∑ m : ι, connectionCoefficient b c D p m j k * connectionCoefficient b c D p σ i m := by
  let Y := CurvatureOperator.along D (field c (b j)) (field c (b k))
  have hk : ContMDiffOn I₀ (𝓘(ℝ,E)).tangent ∞
      (fun q => TotalSpace.mk' E q (field c (b k) q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  have hdY : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent
      (fun q => TotalSpace.mk' E q (Y q)) p :=
    (CurvatureOperator.covAction_mdifferentiable D c.open_source
      (hreg c.source c.open_source) hp _ hk).clm_bundle_apply (AtlasChart.field_mdifferentiable c hc _ hp)
  have h := congrArg (fun v : E => b.repr v σ) (projected_covariant_action b c hc D hp Y hdY i)
  simp only [map_add, Finsupp.add_apply] at h
  change b.repr (mvfderiv I₀ c p (D Y p (field c (b i) p))) σ =
    b.repr (mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (field c (b i) p)) σ +
      b.repr (connectionSymbol b c D p (AtlasConnection.coordinateVelocity c Y p) (b i)) σ at h
  rw [coordinate_rate_component b c hc hp Y hdY i σ,connectionSymbol_component] at h
  exact h

/-- Ordinary coordinate derivative of the actual connection coefficient. -/
def connectionCoefficientRate (c : OpenPartialHomeomorph X E)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    (p : X) (a σ i j : ι) : ℝ :=
  fderiv ℝ (fun y => connectionCoefficient b c D (c.symm y) σ i j) (c p)
    (b a)

/-- Coordinate Ricci trace of the native curvature of a smooth torsion-free
connection, in any finite model basis. The derivative of each coefficient
is taken in the actual manifold chart. -/
theorem ricciTensor_basis (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : X → Type _))
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) {p : X} (hp : p ∈ c.source) (i j : ι) :
    CurvatureOperator.ricciTensor D hreg ht p (field c (b j) p) (field c (b i) p) =
      ∑ a : ι, (connectionCoefficientRate b c D p a a i j - connectionCoefficientRate b c D p i a a j +
        ∑ k : ι, (connectionCoefficient b c D p k i j * connectionCoefficient b c D p a a k -
          connectionCoefficient b c D p k a j * connectionCoefficient b c D p a i k)) := by
  classical
  obtain ⟨bt,hb,hrepr⟩ := tangentBasis_of_chart b c hc hp
  let R := CurvatureOperator.curvatureTensor D hreg ht p
  let op := ((R.flip (field c (b i) p)).flip (field c (b j) p)).toLinearMap
  change LinearMap.trace ℝ (TangentSpace I₀ p) op = _
  rw [LinearMap.trace_eq_matrix_trace ℝ bt]
  change (∑ a : ι, LinearMap.toMatrix bt bt op a a) = _
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.toMatrix_apply,← Module.Basis.equivFun_apply,hrepr,hb a]
  change b.repr (mvfderiv I₀ c p
    (R (field c (b a) p) (field c (b i) p) (field c (b j) p))) a = _
  have hsm (t : ι) : ContMDiffOn I₀ (𝓘(ℝ,E)).tangent ∞
      (fun q => TotalSpace.mk' E q (field c (b t) q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  rw [CurvatureOperator.curvatureTensor_apply D hreg ht c.open_source hp
    (field c (b a)) (field c (b i)) (field c (b j)) (hsm a) (hsm i) (hsm j)]
  have hzero : CurvatureOperator.along D
      (VectorField.mlieBracket I₀ (field c (b a)) (field c (b i)))
      (field c (b j)) p = 0 := by
    unfold CurvatureOperator.along
    rw [AtlasChart.field_bracket c hc _ _ hp,map_zero]
  simp only [CurvatureOperator.curvature,Pi.sub_apply,hzero,sub_zero,map_sub,Finsupp.sub_apply]
  change b.repr (mvfderiv I₀ c p (CurvatureOperator.along D (field c (b a))
        (CurvatureOperator.along D (field c (b i)) (field c (b j))) p)) a -
    b.repr (mvfderiv I₀ c p (CurvatureOperator.along D (field c (b i))
        (CurvatureOperator.along D (field c (b a)) (field c (b j))) p)) a = _
  rw [projected_double_covariant_action b c hc D hreg hp a a i j,
    projected_double_covariant_action b c hc D hreg hp a i a j,Finset.sum_sub_distrib]
  unfold connectionCoefficientRate
  ring

end
end TruthMines.Core.Geometry.Lorentzian.AtlasChart
