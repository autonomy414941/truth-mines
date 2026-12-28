module

public import TruthMines.Core.Geometry.Lorentzian.NormalCoordinates
public import TruthMines.Results.VacuumTrappedSurfaces.NativeMarkedVacuumGerm
/-!
# Marked embedded spacelike hypersurfaces

The native, arbitrary-dimensional spacelike collar from Core specializes to the
existing four-dimensional vacuum chart API, with the full chosen normal vector.
The adapted ambient chart is an output, not part of the initial data.
-/
@[expose] public section
open Set Filter Finset Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness TruthMines.VacuumTrappedSurfaces
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
noncomputable section
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M:Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- The four-dimensional specialization of the shared native marking. -/
abbrev SpacelikeMarking (G:LorentzianMetric I₄ M) (S:Type*) [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S] :=
  TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking G Vec3 S
variable {G:LorentzianMetric I₄ M}
/-- An output chart that flattens the true embedding and sends its specified
normal to the actual time axis, on an open part of the original initial manifold. -/
structure SpacelikeMarking.Adapted (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (a:OpenPartialHomeomorph M Vec4) (D:Set Vec3):Prop where
  atlas:a∈IsManifold.maximalAtlas I₄ ∞ M
  spatial:IsOpen D
  ident:∀y∈D,y∈u.target ∧ m.map (u.symm y)∈a.source ∧
    a (m.map (u.symm y))=initialSlice y ∧
    mvfderiv I₄ a (m.map (u.symm y)) (m.normal (u.symm y))=basisVec4 0

/-- The adapted ambient chart is constructed around every point of an arbitrary
genuinely spacelike embedding, with any chosen smooth spatial coordinates. -/
theorem SpacelikeMarking.exists_adapted_chart (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (hu:u∈IsManifold.maximalAtlas I₃ ∞ S) {p:S} (pu:p∈u.source) :
    ∃(a:OpenPartialHomeomorph M Vec4) (D:Set Vec3),u p∈D ∧ m.Adapted u a D :=by
  obtain ⟨e,D,pD,h⟩ := m.exists_normalCoordinatesOn splitChart.symm.toLinearEquiv.finrank_eq u hu pu
  let a := e.trans splitChart.symm.toHomeomorph.toOpenPartialHomeomorph
  have ha : a ∈ IsManifold.maximalAtlas I₄ ∞ M := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      exact (splitChart.symm.contDiff.contDiffAt.contMDiffAt.comp q
        (h.smooth.contMDiffAt (e.open_source.mem_nhds hq.1))).contMDiffWithinAt
    · intro x hx
      exact ((h.inverse.contMDiffAt (e.open_target.mem_nhds hx.2)).comp x
        splitChart.contDiff.contDiffAt.contMDiffAt).contMDiffWithinAt
  refine ⟨a,D,pD,ha,h.spatial,?_⟩
  intro y hy
  obtain ⟨uy,ey,along,_⟩ := h.slice y hy
  have src : m.map (u.symm y) ∈ e.source := along ▸ e.map_target ey
  have pos : e (m.map (u.symm y)) = (0,y) := along ▸ e.right_inv ey
  refine ⟨uy,⟨src,mem_univ _⟩,?_,?_⟩
  · change splitChart.symm (e (m.map (u.symm y))) = _
    rw [pos,← split_initial,splitChart.symm_apply_apply]
  · let q := m.map (u.symm y)
    have ch := mfderiv_comp_apply (g := (splitChart.symm : ℝ × Vec3 → Vec4)) (f := (e : M → ℝ × Vec3)) q
      splitChart.symm.differentiableAt.mdifferentiableAt
      ((h.smooth.contMDiffAt (e.open_source.mem_nhds src)).mdifferentiableAt (by simp)) (m.normal (u.symm y))
    change mfderiv I₄ I₄ ((splitChart.symm : ℝ × Vec3 → Vec4) ∘ (e : M → ℝ × Vec3)) q (m.normal (u.symm y)) = _
    rw [ch,mfderiv_eq_fderiv,splitChart.symm.fderiv]
    change splitChart.symm (mfderiv I₄ 𝓘(ℝ,ℝ × Vec3) e (m.map (u.symm y)) (m.normal (u.symm y))) = _
    rw [(h.normal_axis hy).2,← split_time_axis,splitChart.symm_apply_apply]
    rfl


end
end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
