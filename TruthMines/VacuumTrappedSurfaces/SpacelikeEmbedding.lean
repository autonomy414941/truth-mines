module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
public import TruthMines.VacuumTrappedSurfaces.NativeMarkedVacuumGerm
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
  let c:=chartAt Vec4 (m.map p)
  have hc:c∈IsManifold.maximalAtlas I₄ ∞ M:=IsManifold.chart_mem_maximalAtlas (m.map p)
  have pc:m.map p∈c.source:=mem_chart_source Vec4 (m.map p)
  obtain ⟨W,e,oW,qW,bounds,_,qe,_,_,se,si,jets⟩:=m.local_collar splitChart.symm.toLinearEquiv.finrank_eq u c hu hc pu pc
  let l:=splitChart.toHomeomorph.toOpenPartialHomeomorph
  let φ:=l.trans e
  let a:=c.trans φ.symm
  let D:Set Vec3:=W∩(fun y:Vec3=>((0:ℝ),y)) ⁻¹' e.source
  have oD:IsOpen D:=oW.inter (e.open_source.preimage (continuous_const.prodMk continuous_id))
  have pD:u p∈D:=⟨qW,qe⟩
  have sp:ContDiffOn ℝ ∞ (φ:Vec4→Vec4) φ.source:=se.comp splitChart.contDiff.contDiffOn (fun _ h=>h.2)
  have ps:ContDiffOn ℝ ∞ (φ.symm:Vec4→Vec4) φ.target:=
    splitChart.symm.contDiff.comp_contDiffOn (si.mono (fun _ h=>h.1))
  have ha:a∈IsManifold.maximalAtlas I₄ ∞ M:=by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      have q1:q∈c.source:=hq.1
      have q2:c q∈φ.target:=hq.2
      exact (((ps.contDiffAt (φ.open_target.mem_nhds q2)).contMDiffAt).comp q
        (contMDiffAt_of_mem_maximalAtlas hc q1)).contMDiffWithinAt
    · intro y hy
      have y1:y∈φ.source:=hy.1
      have y2:φ y∈c.target:=hy.2
      exact ((contMDiffAt_symm_of_mem_maximalAtlas hc y2).comp y
        ((sp.contDiffAt (φ.open_source.mem_nhds y1)).contMDiffAt)).contMDiffWithinAt
  refine ⟨a,D,pD,ha,oD,?_⟩
  intro y hy
  let x:=initialSlice y
  let q:=u.symm y
  have msc:m.map q∈c.source:=(bounds y hy.1).2
  have lx:splitChart x=((0:ℝ),y):=split_initial y
  have xe:x∈φ.source:=by
    refine ⟨Set.mem_univ _,?_⟩
    change splitChart x∈e.source;rw [lx];exact hy.2
  have px:φ x=c (m.map q):=by
    change e (splitChart x)=c (m.map q);rw [lx];exact (jets y hy.1).1
  have cmt:c (m.map q)∈φ.target:=px ▸ φ.map_source xe
  have ma:m.map q∈a.source:=⟨msc,cmt⟩
  have am:a (m.map q)=x:=by change φ.symm (c (m.map q))=x;rw [←px,φ.left_inv xe]
  refine ⟨(bounds y hy.1).1,ma,am,?_⟩
  let n:=m.normalCoordinates u c y
  have dn:fderiv ℝ (φ:Vec4→Vec4) x (basisVec4 0)=n:=by
    have ex:splitChart x∈e.source:=by rw [lx];exact hy.2
    have H:=((se.contDiffAt (e.open_source.mem_nhds ex)).differentiableAt (by simp)).hasFDerivAt.comp x splitChart.hasFDerivAt
    change fderiv ℝ ((e:ℝ×Vec3→Vec4)∘splitChart) x (basisVec4 0)=n
    rw [H.fderiv,ContinuousLinearMap.comp_apply,lx]
    have tm:splitChart (basisVec4 0)=((1:ℝ),(0:Vec3)):=split_time_axis
    change fderiv ℝ e ((0:ℝ),y) (splitChart (basisVec4 0))=n
    rw [tm,(jets y hy.1).2]
    simp [SpacelikeCollar.collarTangent,n]
  have inv:fderiv ℝ (φ.symm:Vec4→Vec4) (φ x) (fderiv ℝ (φ:Vec4→Vec4) x (basisVec4 0))=basisVec4 0:=by
    have q1: (φ.symm:Vec4→Vec4)∘(φ:Vec4→Vec4)=ᶠ[𝓝 x] id:=
      Filter.mem_of_superset (φ.open_source.mem_nhds xe) (fun z hz=>φ.left_inv hz)
    have der:=congrArg (fun K:Vec4→L[ℝ]Vec4=>K (basisVec4 0)) q1.fderiv_eq
    rw [fderiv_comp x ((ps.contDiffAt (φ.open_target.mem_nhds (φ.map_source xe))).differentiableAt (by simp))
      ((sp.contDiffAt (φ.open_source.mem_nhds xe)).differentiableAt (by simp)),fderiv_id] at der
    exact der
  have ch:=mvfderiv_comp_apply (f:=(c:M→Vec4)) (g:=(φ.symm:Vec4→Vec4)) (m.map q)
    (((ps.contDiffAt (φ.open_target.mem_nhds cmt)).differentiableAt (by simp)).mdifferentiableAt)
    ((contMDiffAt_of_mem_maximalAtlas hc msc).mdifferentiableAt (by simp)) (m.normal q)
  rw [mvfderiv_eq_fderiv] at ch
  change mvfderiv I₄ ((φ.symm:Vec4→Vec4)∘(c:M→Vec4)) (m.map q) (m.normal q)=basisVec4 0
  change _=fderiv ℝ (φ.symm:Vec4→Vec4) (c (m.map q)) n at ch
  rw [ch,←px,←dn]
  exact inv


end
end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
