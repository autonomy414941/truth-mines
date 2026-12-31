module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRham
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeLeibniz

/-!
# The two existing smooth form models on a torus

A genuine smooth differential form in the covering atlas is exactly
a torus smooth form. The comparison keeps the fields unchanged and
intertwines the two constructions of exterior differentiation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

attribute [local instance] torusChartedSpace torus_isRealManifold

/-- The chart description and the periodic description of smooth
forms agree, even without cocompactness. -/
def smoothEquiv (k : ℕ) : SmoothForm E (ComplexTorus L) k ≃+ TorusSmoothForm L k where
  toFun a := ⟨a.field, (torusFormLift_contDiff_iff_chart a.field).mpr a.smooth_chart⟩
  invFun a := ⟨a.val, a.smooth_in_chart⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem exteriorD {k : ℕ} (a : SmoothForm E (ComplexTorus L) k) :
    smoothEquiv L _ a.exteriorDerivative = TorusSmoothForm.exteriorD L k (smoothEquiv L k a) := by
  apply Subtype.ext
  funext q
  have hx := (chartAt E q).map_source (mem_chart_source E q)
  have hd := congrFun (TorusSmoothForm.exteriorD_in_chart L (smoothEquiv L k a) q)
    (chartAt E q q)
  have he := (chartForm_exteriorDerivativeField a q hx).trans hd.symm
  change chartForm a.exteriorDerivative.field q (chartAt E q q) =
    chartForm (TorusSmoothForm.exteriorD L k (smoothEquiv L k a)).val q (chartAt E q q) at he
  change a.exteriorDerivative.field q = (TorusSmoothForm.exteriorD L k (smoothEquiv L k a)).val q
  rw [← pull_chartForm_center a.exteriorDerivative.field q,
    ← pull_chartForm_center (TorusSmoothForm.exteriorD L k (smoothEquiv L k a)).val q, he]

/-- The invariant smooth form with a given constant coefficient. -/
def invariant {k : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ) : SmoothForm E (ComplexTorus L) k :=
  (smoothEquiv L k).symm (TorusSmoothForm.constant L k a)

theorem invariant_field {k : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ) (x : ComplexTorus L) :
    ((invariant L a).field x : E [⋀^Fin k]→L[ℝ] ℂ) = a := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := congrFun (TorusSmoothForm.lift_constant L a) y
  rw [TorusSmoothForm.lift_apply] at h
  exact h

theorem invariant_closed {k : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ) :
    (invariant L a).exteriorDerivative = 0 := by
  apply (smoothEquiv L _).injective
  rw [exteriorD, invariant, AddEquiv.apply_symm_apply, TorusSmoothForm.exteriorD_constant, map_zero]

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus
