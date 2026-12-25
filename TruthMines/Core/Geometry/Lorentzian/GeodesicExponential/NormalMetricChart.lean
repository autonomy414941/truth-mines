module

public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking

/-! # Metric compatibility and symmetry in a genuine manifold chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.AtlasChart
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The genuine chart symbol is symmetric for any torsion-free tangent
connection, because the pulled-back constant vector fields commute. -/
theorem connectionSymbol_symmetric (D : Conn) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {p : M} (hp : p ∈ c.source) (u v : E) :
    connectionSymbol (Module.finBasis ℝ E) c D p u v =
      connectionSymbol (Module.finBasis ℝ E) c D p v u := by
  have h := D.torsion_eq_zero_iff.mp ht (field_mdifferentiable c hc v hp) (field_mdifferentiable c hc u hp)
  rw [field_bracket c hc _ _ hp] at h
  rw [connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp,
    connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp]
  exact congrArg (fun x : TangentSpace I₀ p => mfderiv I₀ I₀ c p x) (sub_eq_zero.mp h)

private theorem symbolField (D : Conn) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source) (u v : E) :
    field c (connectionSymbol (Module.finBasis ℝ E) c D p u v) p = D (field c u) p (field c v p) := by
  apply (deriv_invertible c hc hp).injective
  rw [push_field c hc _ hp]
  exact connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp u v

/-- The actual compatible connection differentiates the transported chart
metric by the full two argument corrections. The derivative acts on the
actual operator-valued chart metric, not on a separate coordinate proxy. -/
theorem metricInChart_compatible_rate (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hmet : g.Compatible D) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ c.target) (s u w : E) :
    fderiv ℝ (metricInChart g c) y s u w =
      metricInChart g c y (connectionSymbol (Module.finBasis ℝ E) c D (c.symm y) u s) w +
      metricInChart g c y (connectionSymbol (Module.finBasis ℝ E) c D (c.symm y) w s) u := by
  let p := c.symm y
  have hp : p ∈ c.source := c.map_target hy
  rw [←metricRate_chart g c hc hy]
  unfold PseudoRiemannianMetric.metricRate
  rw [hmet p _ _ (field_mdifferentiable c hc u hp) (field_mdifferentiable c hc w hp)]
  change g.form p (D (field c u) p (field c s p)) (field c w p) +
      g.form p (D (field c w) p (field c s p)) (field c u p) =
    g.form p (field c (connectionSymbol (Module.finBasis ℝ E) c D p u s) p) (field c w p) +
      g.form p (field c (connectionSymbol (Module.finBasis ℝ E) c D p w s) p) (field c u p)
  rw [symbolField D c hc hp u s,symbolField D c hc hp w s]

/-- In any real smooth chart the transported constant field is the actual
differential of the inverse chart on its target. -/
theorem field_eq_inverse_derivative (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ c.target) (u : E) :
    field c u (c.symm y) = mfderiv I₀ I₀ c.symm y u := by
  apply (deriv_invertible c hc (c.map_target hy)).injective
  rw [push_field c hc _ (c.map_target hy)]
  exact (inverse_chart_derivative c hc hy u).symm

end TruthMines.Core.Geometry.Lorentzian.AtlasChart
