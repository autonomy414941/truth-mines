module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.FilteredDerivative
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeLeibniz
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HodgeCircleType

/-!
# Filtered smooth forms on complex manifolds

The weights are measured in the preferred chart at each point. The
transition from any other holomorphic chart preserves the weights.
Thus the germ calculation of the exterior derivative applies on an
arbitrary complex manifold, without a choice of global frame.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms

open TorusHodge TorusHodge.Spectral TorusHodgeRiemann Filter IsManifold
open scoped Manifold ContDiff Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  {k l p q : ℕ}

/-- The holomorphic filtration on global smooth k-forms. -/
def InFiltration (q : ℕ) (a : SmoothForm E M k) : Prop :=
  ∀ x, Filtered (E := E) q (a.field x)

theorem InFiltration.of_type {a : SmoothForm E M k} (ha : a.HasHodgeType p)
    (hp : p ≤ k) (hq : q ≤ p) : InFiltration q a :=
  fun x => Filtered.of_eigen hp hq (ha x)

theorem InFiltration.wedge [FiniteDimensional ℝ E] {a : SmoothForm E M k}
    {b : SmoothForm E M l} (ha : InFiltration p a) (hb : InFiltration q b) :
    InFiltration (p+q) (a.wedge b) := fun x => (ha x).wedge (hb x)

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chart_center (a : FormField E M k) (x : M) :
    chartForm a x (chartAt E x x) = (a x : Alt k E) := by
  have h := pull_chartForm_center a x
  have he : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := x)
  rw [he] at h
  exact h

omit [IsManifold 𝓘(ℝ, E) ∞ M] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem holomorphic_transition {x z : M} {y : E}
    (h : y ∈ (chartTransition (E := E) x z).source) :
    DifferentiableAt ℂ (chartTransition (E := E) x z) y := by
  obtain ⟨hz, hx⟩ := chartTransition_source h
  have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x)
      ((chartAt E z).symm y) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx
  have h₂ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hz
  exact (contMDiffAt_iff_contDiffAt.mp (h₁.comp y h₂)).differentiableAt (by simp)

theorem InFiltration.chart {a : SmoothForm E M k} (ha : InFiltration q a)
    (x : M) {y : E} (hy : y ∈ (chartAt E x).target) :
    Filtered q (chartForm a.field x y) := by
  let z := (chartAt E x).symm y
  have h : y ∈ (chartTransition (E := E) z x).source := ⟨hy, mem_chart_source E z⟩
  rw [chartForm_transition _ h]
  change Filtered q ((chartForm a.field z (chartAt E z z)).compContinuousLinearMap _)
  rw [chart_center, (holomorphic_transition h).fderiv_restrictScalars (𝕜 := ℝ)]
  apply (ha z).pull
  intro c v
  exact map_smul (fderiv ℂ (chartTransition (E := E) z x) y) c v

/-- The exterior differential of an arbitrary filtered form stays
in the same holomorphic filtration. -/
theorem InFiltration.derivative {a : SmoothForm E M k} (ha : InFiltration q a) :
    InFiltration q a.exteriorDerivative := by
  intro x
  have hy := (chartAt E x).map_source (mem_chart_source E x)
  have he : (extDeriv (chartForm a.field x) (chartAt E x x)) =
      (a.exteriorDerivative.field x : Alt (k+1) E) :=
    (chartForm_exteriorDerivativeField a x hy).symm.trans (chart_center _ x)
  rw [← he]
  apply Filtered.extDeriv_mem ((a.contDiffAt_chartForm x hy).differentiableAt (by simp))
  filter_upwards [(chartAt E x).open_target.mem_nhds hy] with y h
  exact ha.chart x h

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms
