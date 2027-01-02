/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticHalfSpaceChartFlowData
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInwardCollar

/-! # Actual native boundary flow collar

The source, inverse chart, and open image are genuine local manifold
data. No global flow, product, or exit time is assumed here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

abbrev CollarCoord := ℝ×HalfSpaceTangentialEuc
variable {N : Type*} [TopologicalSpace N] [ChartedSpace HalfSpace3 N] [IsManifold I3 ∞ N]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 N
local notation "I₀" => 𝓘(ℝ,Euc3)

structure NativeBoundaryCollar (p : N) (Y : Fld) where
  chart : OpenPartialHomeomorph N HalfSpace3
  chart_atlas : chart∈IsManifold.maximalAtlas I3 ∞ N
  chart_center : p∈chart.source
  b : HalfSpaceTangentialEuc
  center_eq : halfSpacePack (chart.extend I3 p)=(0,b)
  model : OpenPartialHomeomorph CollarCoord CollarCoord
  radius : ℝ
  radius_pos : 0<radius
  center_mem : (0,b)∈model.source
  source_sub : model.source⊆ball (0,b) radius
  model_center : model (0,b)=(0,b)
  model_C1 : ContDiffOn ℝ 1 model (ball (0,b) radius)
  model_sign : ∀ z∈ball (0,b) radius,
    (0≤(model z).1↔0≤z.1) ∧ (0<(model z).1↔0<z.1)
  model_face : ∀ y∈ball b radius, model (0,y)=(0,y)
  model_target : ∀ z∈ball (0,b) radius, 0≤z.1 →
    halfSpacePack.symm (model z)∈(chart.extend I3).target
  model_velocity : ∀ z∈ball (0,b) radius, 0≤z.1 →
    HasDerivAt (fun t=>model (t,z.2))
      (halfSpacePack (halfSpaceChartVelocity chart Y
        ((chart.extend I3).symm (halfSpacePack.symm (model z))))) z.1
  model_face_smooth : ∀ y∈ball b radius,
    ContDiffWithinAt ℝ ∞ model (ball (0,b) radius∩positiveHalfSpace HalfSpaceTangentialEuc) (0,y)

theorem exists_nativeBoundaryCollar {p : N} (hp : p∈I3.boundary N)
    (F : N→ℝ) (hF : ContMDiff I3 𝓘(ℝ,ℝ) ∞ F)
    (hF0 : F p=0) (hFnon : ∀ q,0≤F q)
    (Y : Fld) (hY : ContMDiff I3 I3.tangent ∞ (T% Y))
    (hpos : 0<mvfderiv I3 F p (Y p)) :
    Nonempty (NativeBoundaryCollar p Y) := by
  let e := chartAt HalfSpace3 p
  have he : e∈IsManifold.maximalAtlas I3 ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hep : p∈e.source := mem_chart_source _ _
  let a := halfSpacePack (e.extend I3 p)
  have hpa : a.1=0 := (isBoundaryPoint_iff_extend_zero he hep).mp hp
  have ha : a=(0,a.2) := Prod.ext hpa rfl
  obtain ⟨X,R,hR,hX,hEq⟩ := halfSpaceChartVelocity_cutoff e he hep Y hY
  have hXa : X a=halfSpacePack (halfSpaceChartVelocity e Y p) := by
    have hm : a∈ball a R∩positiveHalfSpace HalfSpaceTangentialEuc :=
      ⟨mem_ball_self hR,⟨by rw [hpa]; exact le_rfl,mem_univ _⟩⟩
    have h := (hEq a hm).2
    simpa only [a,ContinuousLinearEquiv.symm_apply_apply,e.extend_left_inv hep] using h
  have hXa' : 0<(X (0,a.2)).1 := by
    rw [←ha,hXa,halfSpacePack_fst]
    exact halfSpaceChartVelocity_inward e he hep F hF hF0 hFnon Y hpos
  obtain ⟨P,ρ,hρ,hPcenter,hPsub,hP0,hPC,hPsign,hPface,hPder,hPS⟩ :=
    inward_halfSpace_collar X hX a.2 hXa' hR
  have hsign : ∀ z∈ball (0,a.2) ρ, (0≤(P z).1↔0≤z.1) ∧ (0<(P z).1↔0<z.1) :=
    fun z hz=>(hPsign z hz).2
  have htarget (z : CollarCoord) (hz : z∈ball (0,a.2) ρ) (ht : 0≤z.1) :
      P z∈ball a R∩positiveHalfSpace HalfSpaceTangentialEuc := by
    refine ⟨?_,⟨(hsign z hz).1.mpr ht,mem_univ _⟩⟩
    rw [ha]; exact (hPsign z hz).1
  exact ⟨{
    chart := e, chart_atlas := he, chart_center := hep, b := a.2, center_eq := ha
    model := P, radius := ρ, radius_pos := hρ, center_mem := hPcenter, source_sub := hPsub
    model_center := hP0, model_C1 := hPC, model_sign := hsign, model_face := hPface
    model_target := fun z hz ht=>(hEq _ (htarget z hz ht)).1
    model_velocity := fun z hz ht=>by
      rw [←(hEq _ (htarget z hz ht)).2]
      exact hPder z hz ht
    model_face_smooth := hPS }⟩

namespace NativeBoundaryCollar
variable {p : N} {Y : PseudoRiemannianMetric.TangentField I3 N} (C : NativeBoundaryCollar p Y)

def domain : Set CollarCoord := C.model.source∩positiveHalfSpace HalfSpaceTangentialEuc

def neighborhood : Set N :=
  C.chart.source∩(halfSpacePack ∘ C.chart.extend I3) ⁻¹' C.model.target

def point (z : CollarCoord) : N :=
  (C.chart.extend I3).symm (halfSpacePack.symm (C.model z))

def coord (q : N) : CollarCoord :=
  C.model.symm (halfSpacePack (C.chart.extend I3 q))

omit [IsManifold I3 ∞ N] in
theorem domain_center : (0,C.b)∈C.domain := ⟨C.center_mem,le_rfl,mem_univ _⟩

omit [IsManifold I3 ∞ N] in
theorem neighborhood_open : IsOpen C.neighborhood := by
  have hc : ContinuousOn (halfSpacePack ∘ C.chart.extend I3) C.chart.source :=
    halfSpacePack.continuous.comp_continuousOn (by
      simpa only [C.chart.extend_source] using C.chart.continuousOn_extend (I:=I3))
  exact hc.isOpen_inter_preimage C.chart.open_source C.model.open_target

omit [IsManifold I3 ∞ N] in
theorem point_chart (z : CollarCoord) (hz : z∈C.domain) :
    C.point z∈C.chart.source ∧ halfSpacePack (C.chart.extend I3 (C.point z))=C.model z := by
  have ht := C.model_target z (C.source_sub hz.1) hz.2.1
  refine ⟨?_,?_⟩
  · exact (C.chart.extend_source (I:=I3)) ▸ (C.chart.extend I3).map_target ht
  · simp only [point,(C.chart.extend I3).right_inv ht,ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold I3 ∞ N] in
theorem point_mem (z : CollarCoord) (hz : z∈C.domain) :
    C.point z∈C.neighborhood := by
  have h := C.point_chart z hz
  refine ⟨h.1,?_⟩
  change halfSpacePack (C.chart.extend I3 (C.point z))∈C.model.target
  rw [h.2]
  exact C.model.map_source hz.1

omit [IsManifold I3 ∞ N] in
theorem point_center : C.point (0,C.b)=p := by
  unfold point
  rw [C.model_center,←C.center_eq,ContinuousLinearEquiv.symm_apply_apply,
    C.chart.extend_left_inv C.chart_center]

omit [IsManifold I3 ∞ N] in
theorem neighborhood_center : p∈C.neighborhood := by
  exact Eq.mp (congrArg (fun q=>q∈C.neighborhood) C.point_center)
    (C.point_mem _ C.domain_center)

omit [IsManifold I3 ∞ N] in
theorem coord_mem (q : N) (hq : q∈C.neighborhood) : C.coord q∈C.domain := by
  have ht : halfSpacePack (C.chart.extend I3 q)∈C.model.target := hq.2
  have hs : C.coord q∈C.model.source := C.model.map_target ht
  have hEq : C.model (C.coord q)=halfSpacePack (C.chart.extend I3 q) :=
    C.model.right_inv ht
  have hR : C.chart.extend I3 q∈range I3 :=
    C.chart.extend_target_subset_range ((C.chart.extend I3).map_source (by rw [C.chart.extend_source]; exact hq.1))
  have hn := (halfSpacePack_mem _).mpr hR
  have hn' : 0≤(C.model (C.coord q)).1 := by rw [hEq]; exact hn.1
  exact ⟨hs,(C.model_sign _ (C.source_sub hs)).1.mp hn',mem_univ _⟩

omit [IsManifold I3 ∞ N] in
theorem coord_point (z : CollarCoord) (hz : z∈C.domain) :
    C.coord (C.point z)=z := by
  unfold coord
  rw [(C.point_chart z hz).2,C.model.left_inv hz.1]

omit [IsManifold I3 ∞ N] in
theorem point_coord (q : N) (hq : q∈C.neighborhood) : C.point (C.coord q)=q := by
  exact calc
    C.point (C.coord q)=(C.chart.extend I3).symm
      (halfSpacePack.symm (halfSpacePack (C.chart.extend I3 q))) := by
        unfold point coord
        rw [C.model.right_inv (show halfSpacePack (C.chart.extend I3 q)∈C.model.target from hq.2)]
    _=q := by rw [ContinuousLinearEquiv.symm_apply_apply,C.chart.extend_left_inv hq.1]

omit [IsManifold I3 ∞ N] in
theorem point_boundary_iff (z : CollarCoord) (hz : z∈C.domain) :
    C.point z∈I3.boundary N↔z.1=0 := by
  have h := C.point_chart z hz
  rw [show C.point z∈I3.boundary N↔C.chart.extend I3 (C.point z) 0=0 from
    isBoundaryPoint_iff_extend_zero C.chart_atlas h.1]
  have hh := congrArg Prod.fst h.2
  rw [halfSpacePack_fst] at hh
  rw [hh]
  constructor
  · intro he
    have hz0 := hz.2.1
    by_contra hn
    have hp : 0<z.1 := lt_of_le_of_ne hz0 (Ne.symm hn)
    have hh' := (C.model_sign z (C.source_sub hz.1)).2.mpr hp
    linarith
  · intro he
    have hnon := (C.model_sign z (C.source_sub hz.1)).1.mpr hz.2.1
    have hnot : ¬0<(C.model z).1 := by
      intro hp
      have hp' := (C.model_sign z (C.source_sub hz.1)).2.mp hp
      linarith
    exact le_antisymm (le_of_not_gt hnot) hnon

omit [IsManifold I3 ∞ N] in
theorem point_interior_iff (z : CollarCoord) (hz : z∈C.domain) :
    C.point z∈I3.interior N↔0<z.1 := by
  rw [←I3.compl_boundary,mem_compl_iff,C.point_boundary_iff z hz]
  exact ⟨fun hn=>lt_of_le_of_ne hz.2.1 (Ne.symm hn),fun h=>h.ne'⟩

omit [IsManifold I3 ∞ N] in
theorem point_continuousOn : ContinuousOn C.point C.domain := by
  unfold point
  have h₁ := C.model.continuousOn.mono (inter_subset_left : C.domain⊆C.model.source)
  have h₂ := halfSpacePack.symm.continuous.comp_continuousOn h₁
  exact (C.chart.continuousOn_extend_symm (I:=I3)).comp h₂
    (fun z hz=>C.model_target z (C.source_sub hz.1) hz.2.1)

omit [IsManifold I3 ∞ N] in
theorem coord_continuousOn : ContinuousOn C.coord C.neighborhood := by
  unfold coord
  have hc : ContinuousOn (C.chart.extend I3) C.neighborhood :=
    C.chart.continuousOn_extend.mono (fun q hq=>by rw [C.chart.extend_source]; exact hq.1)
  exact C.model.continuousOn_symm.comp (halfSpacePack.continuous.comp_continuousOn hc)
    (fun q hq=>hq.2)

end NativeBoundaryCollar

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
