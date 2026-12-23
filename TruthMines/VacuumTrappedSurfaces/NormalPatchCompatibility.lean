module

public import TruthMines.VacuumTrappedSurfaces.LocalPatchCompatibility
public import TruthMines.VacuumTrappedSurfaces.NormalGeodesicCongruence

/-!
# Agreement of the normal gauges of independently constructed vacuum patches

Geometric uniqueness gives a native isometry on a common marked spatial
patch. In the actual charts of both open spacetime domains its initial
position is the spatial coordinate change, and its initial time derivative
is the time axis. These are precisely the data for uniqueness of the
geodesic sprays. In particular, accidental equality of harmonic coordinates
from different gauges is never assumed.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.VacuumTrappedSurfaces.IsometryGerm
open TruthMines.VacuumTrappedSurfaces.NormalDevelopment
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ} {p r : S}

def LocalDevelopment.ambientChart (P : LocalDevelopment h k p) : OpenPartialHomeomorph P.U Vec4 :=
  chartAt Vec4 (⟨initialSlice (P.spatial p),P.contains⟩ : P.U)

theorem LocalDevelopment.ambient_atlas (P : LocalDevelopment h k p) :
    P.ambientChart ∈ IsManifold.maximalAtlas I₄ ∞ P.U := IsManifold.chart_mem_maximalAtlas _

theorem LocalDevelopment.ambient_axis (P : LocalDevelopment h k p) (q : P.U) :
    mvfderiv I₄ P.ambientChart q (basisVec4 0) = basisVec4 0 := by
  have s : q ∈ P.ambientChart.source := mem_chart_source Vec4 q
  have df : mvfderiv I₄ P.ambientChart q (AtlasChart.field P.ambientChart (basisVec4 0) q) = basisVec4 0 :=
    AtlasChart.push_field P.ambientChart P.ambient_atlas (basisVec4 0) s
  simpa only [LocalDevelopment.ambientChart,open_frame] using df

theorem LocalDevelopment.initial_isometry_jet (P : LocalDevelopment h k p)
    (Q : LocalDevelopment h k r) (data : SmoothVacuumData h k) (s : S)
    (ps : s ∈ P.spatialPatch) (qs : s ∈ Q.spatialPatch) :
    let c := P.ambientChart
    let d := Q.ambientChart
    let κ := P.spatial.symm.trans Q.spatial
    ∃ e : OpenPartialHomeomorph Vec4 Vec4,
      e.source ⊆ c.target ∧ e.target ⊆ d.target ∧ initialSlice (P.spatial s) ∈ e.source ∧
      IsLocalIsometry4 ⊤ (metricInChart4 P.metric.toPseudoRiemannianMetric c)
        (metricInChart4 Q.metric.toPseudoRiemannianMetric d) e.source e.target e ∧
      ∀ᶠ y in 𝓝 (P.spatial s), e (initialSlice y) = initialSlice (κ y) ∧
        fderiv ℝ (e : Vec4 → Vec4) (initialSlice y) (basisVec4 0) = basisVec4 0 := by
  let O := P.spatialPatch ⊓ Q.spatialPatch
  let z : O := ⟨s,ps,qs⟩
  let ne : Nonempty O := ⟨z⟩
  let u := P.spatial.subtypeRestr ne
  let c := P.ambientChart
  let d := Q.ambientChart
  let κ := P.spatial.symm.trans Q.spatial
  obtain ⟨m,n,F,mm,nn,atF,iso,mark⟩ := P.compare_on_overlap Q data s ps qs
  let e := (c.symm.trans F).trans d
  obtain ⟨coord,jets⟩ := isometry_in_charts P.metric Q.metric c d P.ambient_atlas Q.ambient_atlas F iso
  have source (q : P.U) (qF : q ∈ F.source) : c q ∈ e.source := by
    have cq : q ∈ c.source := mem_chart_source Vec4 q
    change (c q ∈ c.target ∧ c.symm (c q) ∈ F.source) ∧ F (c.symm (c q)) ∈ d.source
    rw [c.left_inv cq]
    exact ⟨⟨c.map_source cq,qF⟩,mem_chart_source Vec4 (F q)⟩
  have atE : initialSlice (P.spatial s) ∈ e.source := (mm z).1 ▸ source (m.map z) atF
  refine ⟨e,(fun _ hx => hx.1.1),(fun _ hx => hx.1),atE,coord,?_⟩
  have uz : z ∈ u.source := by
    simpa only [u,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using
      (show s ∈ P.spatial.source from ps.1)
  have xu : u z = P.spatial s := rfl
  have uz' : P.spatial s ∈ u.target := xu ▸ u.map_source uz
  have back : Tendsto (u.symm : Vec3 → O) (𝓝 (P.spatial s)) (𝓝 z) :=
    u.left_inv uz ▸ (u.symm.continuousOn.continuousAt (u.open_target.mem_nhds (u.map_source uz))).tendsto
  have nF : ∀ᶠ q in 𝓝 z, m.map q ∈ F.source :=
    m.embedded.contMDiff.continuous.continuousAt.tendsto (F.open_source.mem_nhds atF)
  filter_upwards [back (mark.1.and (mark.2.and nF)),u.open_target.mem_nhds uz'] with y hq yu
  let q := u.symm y
  have yy : P.spatial q.val = y := u.right_inv yu
  have orig : q.val = P.spatial.symm y := P.spatial.subtypeRestr_symm_apply ne yu
  have tgt : Q.spatial q.val = κ y := congrArg (fun v : S => Q.spatial v) orig
  have cq : m.map q ∈ c.source := mem_chart_source Vec4 (m.map q)
  have dF : F (m.map q) ∈ d.source := mem_chart_source Vec4 (F (m.map q))
  have point : F (m.map q) = n.map q := hq.1
  have plane : c (m.map q) = initialSlice y := (mm q).1.trans (congrArg initialSlice yy)
  have tangent : mfderiv I₄ I₄ (F : P.U → Q.U) (m.map q) (basisVec4 0) = basisVec4 0 := by
    have t := congrArg (fun a : TangentBundle I₄ Q.U => (a.2 : Vec4)) hq.2.1
    change mfderiv I₄ I₄ (F : P.U → Q.U) (m.map q) (m.normal q) = n.normal q at t
    simpa only [(mm q).2,(nn q).2] using t
  constructor
  · rw [←plane]
    change d (F (c.symm (c (m.map q)))) = _
    rw [c.left_inv cq,point]
    exact (nn q).1.trans (congrArg initialSlice tgt)
  · have j := jets (m.map q) cq hq.2.2 dF (basisVec4 0)
    rw [plane,P.ambient_axis,tangent,Q.ambient_axis] at j
    exact j

/-- Full tensor-germ agreement for two independently constructed patches of
one actual pair of abstract vacuum data. Exponential charts may be centered
elsewhere: the statement holds at every common point of their zero sections. -/
theorem LocalDevelopment.normal_pairings_on_overlap (P : LocalDevelopment h k p)
    (Q : LocalDevelopment h k r) (data : SmoothVacuumData h k)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p))
    (B : CoordinateGeodesicChart Q.metric Q.ambientChart (Q.spatial r))
    (s : S) (ps : s ∈ P.spatialPatch) (qs : s ∈ Q.spatialPatch)
    (asrc : ((0:ℝ),P.spatial s) ∈ A.chart.source)
    (bsrc : ((0:ℝ),Q.spatial s) ∈ B.chart.source) :
    let κ := P.spatial.symm.trans Q.spatial
    ∀ᶠ q in 𝓝 ((0:ℝ),P.spatial s), ∀ a b : ℝ × Vec3,
      B.pairing (spatialChange κ q) (fderiv ℝ (spatialChange κ) q a)
        (fderiv ℝ (spatialChange κ) q b) = A.pairing q a b := by
  let κ := P.spatial.symm.trans Q.spatial
  have atκ : P.spatial s ∈ κ.source := by
    change P.spatial s ∈ P.spatial.target ∧ P.spatial.symm (P.spatial s) ∈ Q.spatial.source
    rw [P.spatial.left_inv ps.1]
    exact ⟨P.spatial.map_source ps.1,qs.1⟩
  have tr : κ (P.spatial s) = Q.spatial s := congrArg (fun z : S => Q.spatial z) (P.spatial.left_inv ps.1)
  have smooth : ContDiffOn ℝ ∞ (κ : Vec3 → Vec3) κ.source := by
    intro y hy
    exact (((contMDiffAt_of_mem_maximalAtlas Q.atlas hy.2).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas P.atlas hy.1)).contDiffAt).contDiffWithinAt
  let A' : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial s) := {A with center := asrc}
  let B' : CoordinateGeodesicChart Q.metric Q.ambientChart (κ (P.spatial s)) :=
    {B with center := tr.symm ▸ bsrc}
  obtain ⟨e,uc,vd,atE,iso,mark⟩ := P.initial_isometry_jet Q data s ps qs
  exact A'.pairing_overlap κ atκ smooth B' Q.ambient_atlas uc vd iso atE mark

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
