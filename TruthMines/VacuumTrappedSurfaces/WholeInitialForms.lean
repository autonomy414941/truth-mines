module

public import TruthMines.VacuumTrappedSurfaces.SolvedInitialCharts
public import TruthMines.VacuumTrappedSurfaces.MarkedFrameCriterion

/-!
# Both native fundamental forms on the entire constructed vacuum spacetime

All vacuum patches are compared to the original abstract spatial labels.
The signed normal component of the covariant derivative is transported by a
genuine isometry. Thus equality of the extrinsic curvature is not inferred
merely from a metric equality on the initial section.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.VacuumTrappedSurfaces.NormalDevelopment
open TruthMines.VacuumTrappedSurfaces.ProductSpacetime TruthMines.VacuumTrappedSurfaces.IsometryGerm
open TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment (InitialFrameAt formCoordinates marking_of_local_initial_frames)
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ}

def WholeVacuumNeighborhood.zero (Z : WholeVacuumNeighborhood h k) (s : S) : Z.N := ⟨((0:ℝ),s),Z.full s⟩

theorem WholeVacuumNeighborhood.initial_frame (Z : WholeVacuumNeighborhood h k) (p : S) :
    Nonempty (InitialFrameAt Z.metric Z.zero (fun s => timeVectorOn Z.N (Z.zero s)) h.form k p) := by
  let P := Z.patch p
  let A := Z.gauge p
  let ne : Nonempty Z.N := ⟨Z.zero p⟩
  obtain ⟨V,oV,pe,iso⟩ := Z.compare p p (P.center_in_normalDomain A)
  let e := P.solvedMap A ne V oV
  let d := P.ambientChart
  let a := e.trans d
  let x := Z.zero p
  have ex : x ∈ e.source := pe
  have cmp : Z.metric.IsLocalIsometry P.metric e := iso
  have ha : a ∈ IsManifold.maximalAtlas I₄ ∞ Z.N := isometric_chart_maximal cmp d P.ambient_atlas
  have hc (z : P.U) : z ∈ d.source := mem_chart_source Vec4 z
  have ax : x ∈ a.source := ⟨ex,hc (e x)⟩
  have sm := (zero_section_smooth_embedding Z.N Z.full).contMDiff
  have near : ∀ᶠ s in 𝓝 p, Z.zero s ∈ e.source :=
    sm.continuous.continuousAt.tendsto (e.open_source.mem_nhds ex)
  have idg : ∀ᶠ s in 𝓝 p, Z.zero s ∈ a.source ∧ a (Z.zero s) = initialSlice (P.spatial s) ∧
      mvfderiv I₄ a (Z.zero s) (timeVectorOn Z.N (Z.zero s)) = basisVec4 0 := by
    filter_upwards [near] with s hs
    exact ⟨⟨hs,hc _⟩,P.solved_initial_jet A Z.full s hs⟩
  have nx : timeVectorOn Z.N x = AtlasChart.field a (basisVec4 0) x := by
    apply (AtlasConnection.mvfderiv_chart_isInvertible a ha ax).injective
    exact idg.self_of_nhds.2.2.trans (AtlasChart.push_field a ha _ ax).symm
  have axis (i : Fin 4) : mfderiv I₄ I₄ (e : Z.N → P.U) x (AtlasChart.field a (basisVec4 i) x) =
      basisVec4 i := (isometric_chart_field cmp d P.ambient_atlas ax _).trans (open_frame P.U _)
  have normal : mfderiv I₄ I₄ (e : Z.N → P.U) x (timeVectorOn Z.N x) = basisVec4 0 := nx ▸ axis 0
  have xe : e x = (⟨initialSlice (P.spatial p),P.contains⟩ : P.U) := Subtype.ext idg.self_of_nhds.2.1
  have sol : GaussianData.HasInitialFormsAt P.metric (e x) (formCoordinates P.spatial h.form (P.spatial p))
      (formCoordinates P.spatial k (P.spatial p)) := xe.symm ▸ P.forms _ P.belongs P.contains
  obtain ⟨unit,orth,first,second⟩ := sol
  have coeff (T : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ) (i j : Fin 3) :
      formCoordinates P.spatial T (P.spatial p) i j =
        T p (AtlasChart.field P.spatial (basisVec3 i) p) (AtlasChart.field P.spatial (basisVec3 j) p) := by
    unfold formCoordinates
    rw [P.spatial.left_inv P.center]
  refine ⟨⟨P.spatial,a,P.atlas,ha,P.center,idg,?_,?_,?_,?_⟩⟩
  · have z := cmp.2.2 x ex (timeVectorOn Z.N x) (timeVectorOn Z.N x)
    rw [normal] at z
    exact z.symm.trans (by simpa only [open_frame] using unit)
  · intro i
    have z := cmp.2.2 x ex (timeVectorOn Z.N x) (AtlasChart.field a (basisVec4 i.succ) x)
    rw [normal,axis] at z
    exact z.symm.trans (by simpa only [open_frame] using orth i)
  · intro i j
    have z := cmp.2.2 x ex (AtlasChart.field a (basisVec4 i.succ) x) (AtlasChart.field a (basisVec4 j.succ) x)
    rw [axis,axis] at z
    exact z.symm.trans ((by simpa only [open_frame] using first i j :
      P.metric.form (e x) (basisVec4 i.succ) (basisVec4 j.succ) = _).trans (coeff h.form i j))
  · intro D cg tg i j
    obtain ⟨D',_,ch,th,_⟩ := intrinsicChartLeviCivita4_holds P.metric.toPseudoRiemannianMetric
    have z := cmp.2.2 x ex (timeVectorOn Z.N x)
      (D (AtlasChart.field a (basisVec4 j.succ)) x (AtlasChart.field a (basisVec4 i.succ) x))
    rw [normal,isometric_chart_covariant cmp d P.ambient_atlas D D' cg tg ch th ax i.succ j.succ] at z
    let c := chartAt Vec4 (e x)
    have fields (v : Vec4) : AtlasChart.field c v = AtlasChart.field d v :=
      funext fun y => (open_frame P.U _).trans (open_frame P.U _).symm
    have rhs := second D' ch th i j
    change P.metric.form (e x) (AtlasChart.field c (basisVec4 0) (e x))
      (D' (AtlasChart.field c (basisVec4 j.succ)) (e x) (AtlasChart.field c (basisVec4 i.succ) (e x))) = _ at rhs
    rw [show AtlasChart.field c (basisVec4 0) (e x) = basisVec4 0 from open_frame P.U _,fields,fields] at rhs
    exact z.symm.trans (rhs.trans (coeff k i j))

theorem WholeVacuumNeighborhood.marked (Z : WholeVacuumNeighborhood h k) (data : SmoothVacuumData h k) :
    ∃ m : SpacelikeMarking Z.metric Vec3 S, m.map = Z.zero ∧
      (∀ s, (m.normal s : Vec4) = timeVectorOn Z.N (Z.zero s)) ∧
      (∀ s v w, Z.metric.sliceFlat I₃ m.map s v w = h.form s v w) ∧ m.HasSecondForm k :=
  marking_of_local_initial_frames Z.metric Z.zero (zero_section_smooth_embedding Z.N Z.full) _
    ((timeVectorOn_smooth Z.N).comp (zero_section_smooth_embedding Z.N Z.full).contMDiff)
    h.form k data.positive Z.initial_frame

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
