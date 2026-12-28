module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsRicciToRouthianBridge
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic

/-! # Genuine pseudo-Riemannian realization of the frozen circular metric

The coordinate definition is realized on its actual open Euclidean
product chart. The metric form uses all entries of the full block
matrix, including the off-diagonal rotating Gram entry. Its
nondegeneracy follows from the inverse of that same matrix. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Matrix
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeCircular
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
local notation "Plane" => (ℝ×ℝ)

def interior : Set Plane := Exterior

theorem interior_open : IsOpen interior := isOpen_Ioo.prod isOpen_Ioo

def exterior : TopologicalSpace.Opens SpacetimeModel :=
  ⟨proj ⁻¹' interior,interior_open.preimage proj.continuous⟩

def M (S:Space)(p:SpacetimeModel):Matrix CircularSlot CircularSlot ℝ :=
  blockRepresentative (Q S) (G S) p

theorem M_symmetric (S:Space)(p:SpacetimeModel)(i j:CircularSlot):
    M S p i j=M S p j i:=by
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem M_smooth (S:Space)(i j:CircularSlot):
    ContDiff ℝ ∞ (fun p=>M S p i j):=by
  cases i <;> cases j
  · exact (Q_smooth S _ _).comp proj.contDiff
  · exact contDiff_const
  · exact contDiff_const
  · exact (G_smooth S _ _).comp proj.contDiff

theorem M_unit (S:Space)(p:exterior):IsUnit (M S p.1).det:=by
  unfold M blockRepresentative
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact ((regularBlocks S).q_inv _ p.2).mul ((regularBlocks S).g_inv _ p.2)

def nativeForm (S:Space)(p:SpacetimeModel):
    SpacetimeModel→L[ℝ]SpacetimeModel→L[ℝ]ℝ :=
  ∑ i:CircularSlot,∑ j:CircularSlot,M S p i j •
    (EuclideanSpace.proj (𝕜:=ℝ) (chartIndex i)).smulRight
      (EuclideanSpace.proj (𝕜:=ℝ) (chartIndex j))

private theorem form_apply (S:Space)(p u v:SpacetimeModel):
    nativeForm S p u v=∑ i:CircularSlot,∑ j:CircularSlot,
      M S p i j*u.ofLp (chartIndex i)*v.ofLp (chartIndex j):=by
  unfold nativeForm
  simp only [_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem form_smooth (S:Space):ContDiff ℝ ∞ (nativeForm S) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  simp_rw [form_apply]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((M_smooth S i j).mul contDiff_const).mul contDiff_const

private theorem form_on_basis (S:Space)(p z:SpacetimeModel)(j:CircularSlot):
    nativeForm S p z (chartDirection j)=∑ i:CircularSlot,M S p i j*z.ofLp (chartIndex i):=by
  rw [form_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp [chartDirection]
  · intro k _ hk
    have ne:chartIndex k≠chartIndex j:=fun h=>hk (chartIndex.injective h)
    simp [chartDirection,Ne.symm ne]
  · simp

private theorem chart_deriv_id (p q:exterior):
    mvfderiv I₀ (chartAt SpacetimeModel p) q=ContinuousLinearMap.id ℝ SpacetimeModel := by
  have hmd : MDifferentiableAt I₀ I₀ (chartAt SpacetimeModel p : exterior→SpacetimeModel) q :=
    (contMDiff_subtype_val (U:=exterior) (n:=∞)).mdifferentiable (by simp) q
  have hev : ((chartAt SpacetimeModel p : exterior→SpacetimeModel)∘
      (chartAt SpacetimeModel q).symm)=ᶠ[𝓝 ((chartAt SpacetimeModel q) q)] id:=by
    filter_upwards [(chartAt SpacetimeModel q).open_target.mem_nhds
      ((chartAt SpacetimeModel q).map_source (mem_chart_source _ q))] with z hz
    change ((chartAt SpacetimeModel q).symm z).1=z
    exact (chartAt SpacetimeModel q).right_inv hz
  rw [mvfderiv,mfderiv,ite_eq_left hmd]
  simp only [writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,chartAt_self_eq,
    Function.id_comp,Function.comp_id,range_id,fderivWithin_univ]
  rw [show (↑(OpenPartialHomeomorph.refl SpacetimeModel):SpacetimeModel→SpacetimeModel)=id from rfl,
    Function.id_comp,hev.fderiv_eq,fderiv_id]
  rfl

def metric (S:Space) : PseudoRiemannianMetric I₀ exterior where
  form p:=nativeForm S p.1
  smooth_form := by
    intro p
    rw [Bundle.contMDiffAt_section p]
    have hsub:ContMDiffAt I₀ I₀ ∞ (Subtype.val:exterior→SpacetimeModel) p:=
      contMDiff_subtype_val.contMDiffAt
    refine ((form_smooth S).contDiffAt.contMDiffAt.comp p hsub).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt SpacetimeModel p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
    ext u v
    have hbq:q∈(trivializationAt SpacetimeModel (TangentSpace I₀) p).baseSet:=by
      simpa [TangentBundle.trivializationAt_baseSet] using hq
    have hbase:q∈(trivializationAt (SpacetimeModel→L[ℝ]ℝ)
        (fun x:exterior=>TangentSpace I₀ x→L[ℝ]ℝ) p).baseSet:=⟨hbq,mem_univ _⟩
    let t:=trivializationAt SpacetimeModel (TangentSpace I₀) p
    let e:=t.continuousLinearEquivAt ℝ q hbq
    have hsymm(w:SpacetimeModel):t.symmL ℝ q w=w:=by
      have hj:mvfderiv I₀ (chartAt SpacetimeModel p) q=e.toContinuousLinearMap:=
        (AtlasConnection.mvfderiv_chart_trivialization p q hq).trans (t.coe_continuousLinearEquivAt_eq' hbq).symm
      have hid(x:TangentSpace I₀ q):e x=x:=by
        have H:(mvfderiv I₀ (chartAt SpacetimeModel p) q) x=e x:=DFunLike.congr_fun hj x
        rw [←H,chart_deriv_id];rfl
      rw [(show t.symmL ℝ q=e.symm.toContinuousLinearMap from (t.symm_continuousLinearEquivAt_eq' hbq).symm)]
      have h:=e.apply_symm_apply w
      rwa [hid (e.symm w)] at h
    change (ContinuousLinearMap.inCoordinates SpacetimeModel (TangentSpace I₀)
        (SpacetimeModel→L[ℝ]ℝ) (fun x:exterior=>TangentSpace I₀ x→L[ℝ]ℝ) p q p q
        (nativeForm S q.1)) u v=nativeForm S q.1 u v
    simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply,Trivialization.linearMapAt_apply,
      hbase,hom_trivializationAt_apply,ite_true]
    simp only [show trivializationAt SpacetimeModel (TangentSpace I₀) p=t from rfl,hsymm]
    simp
    rfl

  symmetric := by
    intro p u v
    change nativeForm S p.1 u v=nativeForm S p.1 v u
    rw [form_apply,form_apply,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [M_symmetric S p.1 i j]
    ring
  nondegenerate := by
    intro p u v eq
    let A:=M S p.1
    let x:CircularSlot→ℝ:=fun i=>u.ofLp (chartIndex i)
    let y:CircularSlot→ℝ:=fun i=>v.ofLp (chartIndex i)
    have H(j:CircularSlot):A.mulVec x j=A.mulVec y j:=by
      have E:=DFunLike.congr_fun eq (chartDirection j)
      change nativeForm S p.1 u (chartDirection j)=nativeForm S p.1 v (chartDirection j) at E
      rw [form_on_basis,form_on_basis] at E
      simp only [Matrix.mulVec,dotProduct,A,x,y]
      simpa only [M_symmetric S p.1] using E
    have e:=congrArg A⁻¹.mulVec (funext H)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (M_unit S p),Matrix.one_mulVec,Matrix.one_mulVec] at e
    apply PiLp.ext
    intro k
    have E:=congrFun e (chartIndex.symm k)
    simpa [x,y] using E

def point (q:Plane)(hq:q∈interior):exterior :=
  ⟨sample 0 0 q,by
    change proj (sample 0 0 q)∈interior
    have E:proj (sample 0 0 q)=q:=by
      unfold sample chartProduct proj chartIndex
      rcases q with ⟨x,y⟩
      ext <;> simp
    rwa [E]⟩

def chart : OpenPartialHomeomorph exterior SpacetimeModel :=
  chartAt SpacetimeModel (point (Real.pi/2,Real.pi/2)
    ⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩)

theorem chart_atlas:chart∈IsManifold.maximalAtlas I₀ ∞ exterior :=
  IsManifold.chart_mem_maximalAtlas _

theorem chart_eq_val(p:exterior):chart p=p.1:=rfl

theorem chart_source(p:exterior):p∈chart.source:=by
  change p ∈ (chartAt SpacetimeModel _).source
  trivial

theorem native_coordinateField(p:exterior)(i:CircularSlot):
    coordinateField chart i p=chartDirection i:=by
  unfold coordinateField AtlasChart.field VectorField.mpullback
  have H : mfderiv I₀ I₀ chart p=ContinuousLinearMap.id ℝ SpacetimeModel :=
    chart_deriv_id _ p
  rw [H]
  change (ContinuousLinearMap.id ℝ SpacetimeModel).inverse (chartDirection i)=chartDirection i
  rw [ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply]


theorem metric_basis (S:Space)(p:exterior)(i j:CircularSlot):
    (metric S).form p (coordinateField chart i p) (coordinateField chart j p)=
      M S p.1 i j:=by
  rw [native_coordinateField,native_coordinateField]
  change nativeForm S p.1 (chartDirection i) (chartDirection j)=_
  rw [form_on_basis,Finset.sum_eq_single i]
  · simp [chartDirection]
  · intro k _ hk
    have ne:chartIndex k≠chartIndex i:=fun h=>hk (chartIndex.injective h)
    simp [chartDirection,Ne.symm ne]
  · simp

theorem metric_represents (S:Space)(p:exterior):
    blockMetric (metric S) chart=ᶠ[𝓝 (chart p)] blockRepresentative (Q S) (G S):=by
  filter_upwards [chart.open_target.mem_nhds (chart.map_source (chart_source p))] with z hz
  ext i j
  have H:=metric_basis S (chart.symm z) i j
  change _=M S _ i j at H
  have E:(chart.symm z).1=z:=chart.right_inv hz
  rw [E] at H
  exact H

theorem point_proj (q:Plane)(hq:q∈interior):proj (chart (point q hq))=q:=by
  rw [chart_eq_val]
  change proj (sample 0 0 q)=q
  unfold sample chartProduct proj chartIndex
  rcases q with ⟨x,y⟩
  ext <;> simp

end TruthMines.Results.KerrDeSitterUniqueness.NativeCircular
