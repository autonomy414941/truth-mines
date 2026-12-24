module

public import TruthMines.Core.Geometry.Lorentzian.AchronalBoundary.SteepChart
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! # Actual transverse coordinates about a timelike chart axis

Every nonzero axis has a normalized continuous transverse covector. Its
kernel has codimension one; the corresponding product coordinates are a
genuine affine-linear change of an actual manifold chart. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {M : Type*} [TopologicalSpace M]

/-- The genuine chart parametrization after translating its center and
splitting its model vector space along the chosen axis. -/
def axisParametrization (e : OpenPartialHomeomorph M E) (y u : E)
    (l : E →L[ℝ] ℝ) (h : l u = 1) : OpenPartialHomeomorph (ℝ×l.ker) M :=
  (((ContinuousLinearEquiv.equivOfRightInverse l
    (ContinuousLinearMap.toSpanSingleton ℝ u) (by intro t; simp [h])).symm.toHomeomorph).trans
    (Homeomorph.addLeft y)).toOpenPartialHomeomorph.trans e.symm

theorem axisParametrization_apply (e : OpenPartialHomeomorph M E) (y u : E)
    (l : E →L[ℝ] ℝ) (h : l u = 1) (z : ℝ×l.ker) :
    axisParametrization e y u l h z = e.symm (y+(z.1 • u+(z.2:E))) := rfl

theorem axisParametrization_mem_source (e : OpenPartialHomeomorph M E) (y u : E)
    (l : E →L[ℝ] ℝ) (h : l u = 1) (z : ℝ×l.ker) :
    z ∈ (axisParametrization e y u l h).source ↔ y+(z.1 • u+(z.2:E)) ∈ e.target := by
  unfold axisParametrization
  rw [OpenPartialHomeomorph.trans_source]
  simp [ContinuousLinearEquiv.equivOfRightInverse_symm_apply]

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
