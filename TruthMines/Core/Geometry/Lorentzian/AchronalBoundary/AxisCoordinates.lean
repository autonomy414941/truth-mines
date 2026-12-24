module

public import TruthMines.Core.Geometry.Lorentzian.AchronalBoundary.SteepChart
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Abel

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

/-- A continuous covector taking value one on the chosen nonzero axis. -/
theorem exists_axis_covector {u : E} (hu : u ≠ 0) :
    ∃ l : E →L[ℝ] ℝ, l u = 1 := by
  obtain ⟨l,_,hl⟩ := exists_dual_vector'' ℝ u
  refine ⟨‖u‖⁻¹ • l,?_⟩
  have hl' : l u = ‖u‖ := by simpa using hl
  rw [smul_apply,smul_eq_mul,hl',inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- Split off the axis as a genuine linear equivalence, whose other factor
is the kernel of the normalized covector. -/
def axisLinearEquiv (u : E) (l : E →L[ℝ] ℝ) (h : l u = 1) :
    (ℝ × l.ker) ≃ₗ[ℝ] E where
  toFun z := z.1 • u+(z.2 : E)
  invFun x := (l x,⟨x-(l x) • u,by simp [h]⟩)
  left_inv z := by
    rcases z with ⟨t,w⟩
    have hw : l (w : E) = 0 := w.2
    have ht : l (t • u+(w:E)) = t := by simp [h,hw]
    apply Prod.ext
    · exact ht
    · apply Subtype.ext
      change t • u+(w:E)-(l (t • u+(w:E))) • u = (w:E)
      rw [ht]
      abel
  right_inv x := by
    change (l x) • u+(x-(l x) • u) = x
    abel
  map_add' := by
    rintro ⟨s,v⟩ ⟨t,w⟩
    change (s+t) • u+((v:E)+(w:E)) = (s • u+(v:E))+(t • u+(w:E))
    rw [add_smul]
    abel
  map_smul' := by
    intro a z
    change (a*z.1) • u+a • (z.2:E) = a • (z.1 • u+(z.2:E))
    rw [smul_add,smul_smul]

variable [FiniteDimensional ℝ E]

/-- The transverse coordinate hyperplane has exactly one fewer dimension. -/
theorem axis_kernel_finrank (u : E) (l : E →L[ℝ] ℝ) (h : l u = 1) :
    Module.finrank ℝ l.ker+1 = Module.finrank ℝ E := by
  have eq := (axisLinearEquiv u l h).finrank_eq
  simpa [Module.finrank_prod,add_comm] using eq

variable {M : Type*} [TopologicalSpace M]

/-- The genuine chart parametrization after translating its center and
splitting its model vector space along the chosen axis. -/
def axisParametrization (e : OpenPartialHomeomorph M E) (y u : E)
    (l : E →L[ℝ] ℝ) (h : l u = 1) : OpenPartialHomeomorph (ℝ×l.ker) M :=
  (((axisLinearEquiv u l h).toContinuousLinearEquiv.toHomeomorph).trans
    (Homeomorph.addLeft y)).toOpenPartialHomeomorph.trans e.symm

theorem axisParametrization_apply (e : OpenPartialHomeomorph M E) (y u : E)
    (l : E →L[ℝ] ℝ) (h : l u = 1) (z : ℝ×l.ker) :
    axisParametrization e y u l h z = e.symm (y+(z.1 • u+(z.2:E))) := rfl

theorem axisParametrization_mem_source (e : OpenPartialHomeomorph M E) (y u : E)
    (l : E →L[ℝ] ℝ) (h : l u = 1) (z : ℝ×l.ker) :
    z ∈ (axisParametrization e y u l h).source ↔ y+(z.1 • u+(z.2:E)) ∈ e.target := by
  unfold axisParametrization
  rw [OpenPartialHomeomorph.trans_source]
  simp [axisLinearEquiv]

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
