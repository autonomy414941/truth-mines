module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.NariaiRicci
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Solution
import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Nonvacuity: the unit Nariai solution

On the open static patch the metric is
`dx² + dy² + sin²(y)dφ² - sin²(x)dt²`.
Its intrinsic Levi-Civita Ricci tensor is equal to the metric. The
two axes and the two horizons have the required smooth reflected
profiles. This gives an actual spacetime witness of the full hypotheses
and realizes equality in the area bound. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff Interval Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Nariai
local notation "Plane" => (ℝ×ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

private theorem uDiff : ContDiff ℝ ∞ U:=Real.contDiff_sin.comp contDiff_fst
private theorem vDiff : ContDiff ℝ ∞ V:=Real.contDiff_sin.comp contDiff_snd

private theorem regular : RegularBlocks Q G interior := by
  refine ⟨interior_open,?_,?_,?_,?_⟩
  · intro p _
    simp [Q_eq]
  · intro p hp
    rw [G_eq,Matrix.det_diagonal,Fin.prod_univ_two]
    simpa using (mul_ne_zero (pow_ne_zero 2 (Vpos hp).ne')
      (neg_ne_zero.mpr (pow_ne_zero 2 (Upos hp).ne')))
  · intro p _ i j
    rw [Q_eq]
    exact differentiableAt_const _
  · intro p _ i j
    simp_rw [G_eq]
    fin_cases i <;> fin_cases j <;> simp
    all_goals first

      | exact ((vDiff.pow 2).differentiable (by simp) p)
      | exact ((uDiff.pow 2).differentiable (by simp) p)

private theorem chartInterior (p:exterior):proj (chart p)∈interior:=by
  rw [chart_eq_val]
  exact p.2

private theorem ricci_equal
    (D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:exterior→Type _))
    (hc:metric.Compatible D)(ht:D.torsion=0)(p:exterior):
    CurvatureOperator.ricciTensor D (metric.compatible_torsionFree_smooth D hc ht) ht p=
      metric.form p:=by
  let R:=CurvatureOperator.ricciTensor D (metric.compatible_torsionFree_smooth D hc ht) ht p
  obtain ⟨b,hb,_⟩:=native_chart_basis chart chart_atlas (chart_source p)
  have H(i j:CircularSlot): R (b i) (b j) = metric.form p (b i) (b j):=by
    rw [hb,hb,metric_basis]
    change CurvatureOperator.ricciTensor D (metric.compatible_torsionFree_smooth D hc ht) ht p
      (coordinateField chart i p) (coordinateField chart j p)=_
    rw [native_ricci_all_blocks metric D hc ht _ chart chart_atlas regular (chart_source p) (chartInterior p)
      (metric_represents p) (symbol_diff (chartInterior p)),ricci_symbol (chartInterior p)]
    rw [chart_eq_val,blockRepresentative,Q_eq,G_eq]
    cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> simp
  change R=metric.form p
  have L:R.toLinearMap=(metric.form p).toLinearMap:=by
    apply b.ext
    intro i
    apply ContinuousLinearMap.ext
    intro w
    have K:(R (b i)).toLinearMap=(metric.form p (b i)).toLinearMap:=
      b.ext fun j=>H i j
    exact LinearMap.congr_fun K w
  ext v w
  exact DFunLike.congr_fun (LinearMap.congr_fun L v) w

private theorem point_proj (q:Plane)(hq:q∈interior):proj (chart (point q hq))=q:=by
  rw [chart_eq_val]
  change proj (sample 0 0 q)=q
  unfold sample chartProduct proj chartIndex
  rcases q with ⟨x,y⟩
  ext <;> simp

private theorem every (D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:exterior→Type _))
    (hc:metric.Compatible D)(ht:D.torsion=0):
    ∀q∈interior,∃p:exterior,proj (chart p)=q∧Nonempty
      (CircularEinsteinPoint metric D chart p Q U V (fun _=>0) interior 1):=by
  intro q hq
  let p:=point q hq
  refine ⟨p,point_proj q hq,⟨{
    compatible:=hc
    torsion:=ht
    smooth:=metric.compatible_torsionFree_smooth D hc ht
    atlas:=chart_atlas
    regular:=regular
    lapse:=(uDiff.of_le (by norm_num)).contDiffOn
    axial:=(vDiff.of_le (by norm_num)).contDiffOn
    angular:=differentiableOn_const 0
    nonzero:=fun y hy=>⟨(Upos hy).ne',(Vpos hy).ne'⟩
    source:=chart_source p
    interior:=chartInterior p
    represents:=metric_represents p
    christoffel:=symbol_diff (chartInterior p)
    einstein:=?_ }⟩⟩
  intro v w
  rw [ricci_equal D hc ht p,one_mul]

/-- The lapse, squared-orbit reduction and twist are obtained from the
same native Nariai metric. -/
def fields : Fields:=⟨U,V,fun _=>0,fun _=>0⟩

private theorem dxU:dxConformal U=fun p=>Real.cos p.1:=by
  funext p
  change orbitD 0 U p=Real.cos p.1
  simpa using Uder 0 p

private theorem dyU:dyConformal U=fun _=>0:=by
  funext p
  change orbitD 1 U p=0
  simpa using Uder 1 p

private theorem dxV:dxConformal V=fun _=>0:=by
  funext p
  change orbitD 0 V p=0
  simpa using Vder 0 p

private theorem dyV:dyConformal V=fun p=>Real.cos p.2:=by
  funext p
  change orbitD 1 V p=Real.cos p.2
  simpa using Vder 1 p

private theorem dxZ:dxConformal (fun _=>0)=fun _=>0:=by
  funext p
  simp [directional]

private theorem dyZ:dyConformal (fun _=>0)=fun _=>0:=by
  funext p
  simp [directional]

private theorem dxxU:dxConformal (fun p=>Real.cos p.1)=fun p=>-U p:=by
  funext p
  have H:HasFDerivAt (fun p:Plane=>Real.cos p.1)
      (-U p • ContinuousLinearMap.fst ℝ ℝ ℝ) p:=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold dxConformal directional
  rw [H.fderiv]
  simp [directions,radial]

private theorem dyyV:dyConformal (fun p=>Real.cos p.2)=fun p=>-V p:=by
  funext p
  have H:HasFDerivAt (fun p:Plane=>Real.cos p.2)
      (-V p • ContinuousLinearMap.snd ℝ ℝ ℝ) p:=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  unfold dyConformal directional
  rw [H.fderiv]
  simp [directions,polar]

private theorem solved : fields.Solves 1 1 interior := by
  refine ⟨(uDiff.of_le (by norm_num)).contDiffOn,
    (vDiff.of_le (by norm_num)).contDiffOn,contDiffOn_const,contDiffOn_const,
    fun p hp=>⟨Upos hp,Vpos hp⟩,?_,?_,?_,?_⟩
  · intro p _
    simp [fields,conformalEqA,conformalLaplacian,conformalDot,dxZ,dyZ,dxU,dyU,dxV,dyV]
  · intro p _
    simp [fields,conformalEqU,conformalLaplacian,conformalDot,dxZ,dyZ,dxU,dyU,dxV,dyV,dxxU]
  · intro p _
    simp [fields,conformalEqV,conformalLaplacian,conformalDot,dxZ,dyZ,dxU,dyU,dxV,dyV,dyyV]
  · intro p _
    simp [fields,conformalEqY,conformalDiv,dxZ,dyZ]

private theorem isShift : fields.IsShift 1 (fun _=>0) interior := by
  intro p _
  have H : fields.dragForm 1 p=0 := by
    simp [Routhian.VacuumFields.dragForm,fields,dxZ,dyZ]
  rw [H]
  exact hasFDerivAt_const _ _

/-- Realize every hypothesis of the sharp distance theorem with the
genuine nondegenerate Einstein metric and its torsion-free compatible
connection, not a stipulated reduced-system solution. -/
theorem nonvacuous:
    ∃ D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:exterior→Type _),
      (∀q∈interior,∃p:exterior,proj (chart p)=q∧Nonempty
        (CircularEinsteinPoint metric D chart p Q U V (fun _=>0) interior 1)) ∧
      fields.Solves 1 1 interior ∧ fields.IsShift 1 (fun _=>0) interior:=by
  obtain ⟨D,hc,ht⟩:=AtlasConnection.existsCompatibleTorsionFree metric
  exact ⟨D,every D hc ht,solved,isShift⟩

/-- The headline theorem is applicable, and yields the true meridian
distance 2 in the unit Nariai product (both horizon areas are 4π). -/
theorem meridian_distance :
    (areaDistance 1 fields Dπ (0,0) (0,Real.pi)).toReal = 2 := by
  obtain ⟨D,he,hs,hshift⟩:=nonvacuous
  have H:=horizonMeridianAreaSpin (X:=exterior) (g:=metric) (D:=D) (c:=chart)
    (F:=fields) (shift:=fun _=>0) (u:=fun _=>1) (v:=fun _=>1) (a:=fun _=>0)
    (μ:=1) (Λ:=1) (J:=0) (by norm_num) (by norm_num) hs hshift he
    contDiff_const contDiff_const contDiff_const contDiff_const contDiff_const
    (by intro q; simp [fields,U]) (by intro q; simp [fields,V]) rfl
    (by intro q _; norm_num)
    (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp [fields]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp [fields])
  have h:=H.2.2.1
  have B(x:ℝ): (∫y in (0:ℝ)..Real.pi,completionDensity fields (x,y))=2 := by
    norm_num [completionDensity,fields,V]
  rw [B,B,min_self] at h
  convert h using 1
  field_simp [Real.pi_pos.ne']

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Nariai
