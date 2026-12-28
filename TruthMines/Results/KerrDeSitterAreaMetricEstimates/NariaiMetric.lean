module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.CircularGeometry
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic

/-! # The genuine Nariai metric on its open product chart

The underlying open manifold is a subset of the four-dimensional Euclidean
model. The continuous bilinear form is the actual diagonal Lorentzian
product metric, not an arbitrary assignment of curvature components. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Matrix
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Nariai
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
local notation "Plane" => (ℝ×ℝ)

def interior : Set Plane := Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi

theorem interior_open : IsOpen interior := isOpen_Ioo.prod isOpen_Ioo

def exterior : TopologicalSpace.Opens SpacetimeModel :=
  ⟨proj ⁻¹' interior,interior_open.preimage proj.continuous⟩

def U (p:Plane):ℝ:=Real.sin p.1
def V (p:Plane):ℝ:=Real.sin p.2

theorem Upos {p:Plane}(hp:p∈interior):0<U p:=Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
theorem Vpos {p:Plane}(hp:p∈interior):0<V p:=Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2

def Q : Plane→OrbitMatrix:=conformalBase 1 (fun _=>0)
def G : Plane→OrbitMatrix:=lapseAxialGram U V (fun _=>0)

theorem Q_eq : Q=(fun _=>1) := by
  funext p
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Q,conformalBase,CircularNative.sym2,Matrix.one_apply]

theorem G_eq (p:Plane):G p=Matrix.diagonal ![V p^2,-U p^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G,lapseAxialGram,CircularNative.sym2]

def d (p:SpacetimeModel) (i:CircularSlot):ℝ :=
  match i with
  | .inl _ => 1
  | .inr j => ![V (proj p)^2,-U (proj p)^2] j

def nariaiForm (p:SpacetimeModel):
    SpacetimeModel→L[ℝ]SpacetimeModel→L[ℝ]ℝ :=
  ∑ i:CircularSlot,d p i • (EuclideanSpace.proj (𝕜:=ℝ) (chartIndex i)).smulRight
    (EuclideanSpace.proj (𝕜:=ℝ) (chartIndex i))

private theorem form_apply (p u v:SpacetimeModel):
    nariaiForm p u v=∑i:CircularSlot,d p i * u.ofLp (chartIndex i)*v.ofLp (chartIndex i):=by
  unfold nariaiForm
  simp only [_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem form_smooth:ContDiff ℝ ∞ nariaiForm := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  simp_rw [form_apply]
  apply ContDiff.sum
  intro i _
  have hd:ContDiff ℝ ∞ (fun p:SpacetimeModel=>d p i):=by
    cases i with
    | inl i => exact contDiff_const
    | inr i =>
      fin_cases i
      · exact ((Real.contDiff_sin.comp (contDiff_snd.comp proj.contDiff)).pow 2)
      · exact ((Real.contDiff_sin.comp (contDiff_fst.comp proj.contDiff)).pow 2).neg
  exact (hd.mul contDiff_const).mul contDiff_const

private theorem d_nz (p:exterior)(i:CircularSlot):d p.1 i≠0:=by
  cases i with
  | inl i => exact one_ne_zero
  | inr i =>
    fin_cases i
    · exact pow_ne_zero _ (Vpos p.2).ne'
    · exact neg_ne_zero.mpr (pow_ne_zero _ (Upos p.2).ne')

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

/-- Nariai, with unit de Sitter and unit spherical factors, on the open
rectangle times the two cyclic coordinates. -/
def metric : PseudoRiemannianMetric I₀ exterior where
  form p:=nariaiForm p.1
  smooth_form := by
    intro p
    rw [Bundle.contMDiffAt_section p]
    have hsub:ContMDiffAt I₀ I₀ ∞ (Subtype.val:exterior→SpacetimeModel) p:=
      contMDiff_subtype_val.contMDiffAt
    refine (form_smooth.contDiffAt.contMDiffAt.comp p hsub).congr_of_eventuallyEq ?_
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
        (nariaiForm q.1)) u v=nariaiForm q.1 u v
    simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply,Trivialization.linearMapAt_apply,
      hbase,hom_trivializationAt_apply,ite_true]
    simp only [show trivializationAt SpacetimeModel (TangentSpace I₀) p=t from rfl,hsymm]
    simp
    rfl
  symmetric := by
    intro p u v
    let u' : SpacetimeModel := u
    let v' : SpacetimeModel := v
    change nariaiForm p.1 u' v'=nariaiForm p.1 v' u'
    rw [form_apply,form_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  nondegenerate := by
    intro p u v huv
    apply PiLp.ext
    intro k
    let i:=chartIndex.symm k
    let u' : SpacetimeModel := u
    let v' : SpacetimeModel := v
    have E := DFunLike.congr_fun huv (chartDirection i)
    change nariaiForm p.1 u' (chartDirection i)=nariaiForm p.1 v' (chartDirection i) at E
    rw [form_apply,form_apply] at E
    have H (z:SpacetimeModel) :
        (∑ j:CircularSlot,d p.1 j*z.ofLp (chartIndex j)*(chartDirection i).ofLp (chartIndex j))=
          d p.1 i*z.ofLp (chartIndex i):=by
      rw [Finset.sum_eq_single i]
      · simp [chartDirection]
      · intro j _ hj
        have ne:chartIndex j≠chartIndex i:=fun h=>hj (chartIndex.injective h)
        simp [chartDirection,Ne.symm ne]
      · simp
    rw [H u',H v'] at E
    simpa [i] using (mul_left_cancel₀ (d_nz p i) E)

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

theorem metric_basis(p:exterior)(i j:CircularSlot):
    metric.form p (coordinateField chart i p) (coordinateField chart j p)=
      blockRepresentative Q G p.1 i j:=by
  rw [native_coordinateField,native_coordinateField]
  change nariaiForm p.1 (chartDirection i) (chartDirection j)=_
  rw [form_apply]
  rw [Finset.sum_eq_single i]
  · cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
      simp [chartDirection,d,blockRepresentative,Q_eq,G_eq]
  · intro k _ hk
    have ne:chartIndex k≠chartIndex i:=fun h=>hk (chartIndex.injective h)
    simp [chartDirection,Ne.symm ne]
  · simp

theorem metric_represents(p:exterior):
    blockMetric metric chart=ᶠ[𝓝 (chart p)] blockRepresentative Q G:=by
  filter_upwards [chart.open_target.mem_nhds (chart.map_source (chart_source p))] with z hz
  ext i j
  have H:=metric_basis (chart.symm z) i j
  change _=blockRepresentative Q G _ i j at H
  have E:(chart.symm z).1=z:=chart.right_inv hz
  rw [E] at H
  exact H

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Nariai
