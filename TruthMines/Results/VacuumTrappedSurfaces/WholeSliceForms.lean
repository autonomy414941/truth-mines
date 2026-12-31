module

public import TruthMines.Results.VacuumTrappedSurfaces.InitialSliceMarking
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.SecondForm
public import TruthMines.Core.Geometry.Lorentzian.CauchyHypersurface

/-! # The glued metric realizes both prescribed intrinsic initial forms -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.GaussianData
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Bilin" => (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

/-- Extensionality for genuine covariant two-tensors tested on the actual
spatial chart frame. -/
theorem spatial_bilinear_ext (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) (s : S) (hs : s∈c.source)
    (B C : TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (h : ∀ i j : Fin 3, B (AtlasChart.field c (basisVec3 i) s) (AtlasChart.field c (basisVec3 j) s) =
      C (AtlasChart.field c (basisVec3 i) s) (AtlasChart.field c (basisVec3 j) s)) : B=C := by
  let β := InitialDataChart.basis3
  let L : TangentSpace I₃ s →L[ℝ] Vec3 := mfderiv I₃ I₃ c s
  let e := fun i : Fin 3 => AtlasChart.field c (basisVec3 i) s
  have rep (w : Vec3) (i : Fin 3) : β.repr w i = w i := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  have exp (v : TangentSpace I₃ s) : v = ∑ i : Fin 3,(L v) i • e i := by
    apply (AtlasChart.deriv_invertible c hc hs).injective
    change L v = L (∑ i : Fin 3,(L v) i • e i)
    have push (i : Fin 3) : L (e i) = basisVec3 i := AtlasChart.push_field c hc _ hs
    simp only [map_sum,map_smul,push]
    simpa only [rep,show ∀ i : Fin 3, β i = basisVec3 i from fun i => EuclideanSpace.basisFun_apply (Fin 3) ℝ i]
      using (β.sum_repr (L v)).symm
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  conv_lhs => rw [exp u,exp v]
  conv_rhs => rw [exp u,exp v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,e,h]

/-- The realized whole-slice vacuum metric and its actual local representatives. -/
structure WholeSliceRealization (a : VacuumInitialData Vec3 S) where
  P : S → GaussianInitialPatch a
  N : TopologicalSpace.Opens (ℝ × S)
  covers : ∀ s : S, ((0:ℝ),s)∈N
  B : (ℝ × S) → Bilin
  local_rep : ∀ z∈N,∃ i, z∈(P i).domain ∧ B =ᶠ[𝓝 z] (P i).form
  G : LorentzianMetric I₄ N
  metric_eq : G.form = restrictForm N B
  vacuum : G.IsVacuum

namespace WholeSliceRealization
variable {a : VacuumInitialData Vec3 S} (A : WholeSliceRealization a)
variable [Nonempty S]

theorem nonempty : Nonempty A.N := ⟨wholeSlice A.N A.covers (Classical.choice inferInstance)⟩

def chart (i : S) : OpenPartialHomeomorph A.N Vec4 := (A.P i).restrictedChart A.N A.nonempty

theorem chart_mem (i : S) : A.chart i ∈ IsManifold.maximalAtlas I₄ ∞ A.N :=
  (A.P i).restrictedChart_mem A.N A.nonempty

theorem chart_source {i : S} {q : A.N} (hq : q.val∈(A.P i).domain) : q∈(A.chart i).source := by
  rw [chart,GaussianInitialPatch.restrictedChart_source]
  exact hq.1

/-- Local representatives identify the full native tangent pairing exactly. -/
theorem pair (i : S) (q : A.N) (hq : q.val∈(A.P i).domain) (eq : A.B =ᶠ[𝓝 q.val] (A.P i).form)
    (u v : TangentSpace I₄ q) : A.G.form q u v =
      matrixPair ((A.P i).h (A.chart i q)) (mfderiv I₄ I₄ (A.chart i) q u) (mfderiv I₄ I₄ (A.chart i) q v) := by
  rw [A.metric_eq,restrictForm_local (A.P i) A.N A.nonempty A.B hq eq.self_of_nhds]
  rfl

/-- Coordinate differential of the actual marked initial slice in one local patch. -/
theorem slice_push (i s : S) (hs : s∈(A.P i).c.source) (v : TangentSpace I₃ s) :
    mfderiv I₄ I₄ (A.chart i) (wholeSlice A.N A.covers s)
      (mfderiv I₃ I₄ (wholeSlice A.N A.covers) s v) =
        splitChart.symm (0,mfderiv I₃ I₃ (A.P i).c s v) :=
  wholeSlice_push A.N A.nonempty A.covers (A.P i).c (A.P i).atlas_mem s hs v

/-- The global time field is a genuine unit timelike field. -/
theorem time_unit (q : A.N) : A.G.form q (wholeTime A.N q) (wholeTime A.N q) = -1 := by
  obtain ⟨i,iq,eq⟩ := A.local_rep q.val q.property
  have cs : q.val.2∈(A.P i).c.source := by
    have E := iq.1
    rw [productChart_source] at E
    exact E
  have time : wholeTime A.N q = AtlasChart.field (A.chart i) (basisVec4 0) q :=
    wholeTime_eq A.N A.nonempty q (A.P i).c (A.P i).atlas_mem cs
  rw [A.pair i q iq eq,time,AtlasChart.push_field _ (A.chart_mem i) _ (A.chart_source iq),TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4]
  exact (A.P i).block.unit _ iq.2

/-- The smoothly marked original slice, with the actual future unit normal
and positive intrinsic spatial tangent form. -/
def marking : SpacelikeMarking A.G Vec3 S := by
  let f := wholeSlice A.N A.covers
  refine ⟨f,wholeSlice_embedded A.N A.covers,fun s => wholeTime A.N (f s),?_,fun s => A.time_unit (f s),?_,?_⟩
  · exact (wholeTime_smooth A.N A.nonempty).comp (wholeSlice_embedded A.N A.covers).contMDiff
  · intro s v
    obtain ⟨i,iq,eq⟩ := A.local_rep (f s).val (f s).property
    have cs := ((A.P i).mem_slice s).1 iq
    let C := A.chart i
    have time : wholeTime A.N (f s) = AtlasChart.field C (basisVec4 0) (f s) :=
      wholeTime_eq A.N A.nonempty (f s) (A.P i).c (A.P i).atlas_mem cs.1
    have push : mfderiv I₄ I₄ C (f s) (mfderiv I₃ I₄ f s v) = splitChart.symm (0,mfderiv I₃ I₃ (A.P i).c s v) := A.slice_push i s cs.1 v
    rw [A.pair i (f s) iq eq,time,AtlasChart.push_field C (A.chart_mem i) _ (A.chart_source iq),push,spatial_expansion]
    have ort (j : Fin 3) : (A.P i).h (A.chart i (f s)) 0 j.succ = 0 := (A.P i).block.orthogonal _ iq.2 j
    simp [map_sum,map_smul,TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4,ort]
  · intro s v hv
    obtain ⟨i,iq,eq⟩ := A.local_rep (f s).val (f s).property
    have cs := ((A.P i).mem_slice s).1 iq
    have nc : mfderiv I₃ I₃ (A.P i).c s v ≠ 0 := by
      intro hz
      apply hv
      exact (AtlasChart.deriv_invertible (A.P i).c (IsManifold.subset_maximalAtlas (A.P i).atlas_mem) cs.1).injective (hz.trans (map_zero _).symm)
    change 0 < A.G.form (f s) (mfderiv I₃ I₄ f s v) (mfderiv I₃ I₄ f s v)
    have push : mfderiv I₄ I₄ (A.chart i) (f s) (mfderiv I₃ I₄ f s v) = splitChart.symm (0,mfderiv I₃ I₃ (A.P i).c s v) := A.slice_push i s cs.1 v
    rw [A.pair i (f s) iq eq,push]
    exact (A.P i).block.positive _ iq.2 _ nc

/-- The chosen orientation is the actual global smooth unit timelike field. -/
def timeOrientation : TimeOrientation A.G :=
  ⟨wholeTime A.N,(wholeTime_smooth A.N A.nonempty).continuous,fun q => by rw [A.time_unit]; norm_num⟩

/-- The first fundamental form is the original intrinsic metric, as a
bilinear tensor (not merely coordinate coefficients). -/
theorem first_form (s : S) (u v : TangentSpace I₃ s) :
    A.G.sliceFlat I₃ A.marking.map s u v = a.metric.form s u v := by
  let f := wholeSlice A.N A.covers
  obtain ⟨i,iq,eq⟩ := A.local_rep (f s).val (f s).property
  let c := (A.P i).c
  let C := A.chart i
  have cs := ((A.P i).mem_slice s).1 iq
  have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.subset_maximalAtlas (A.P i).atlas_mem
  have cp : C (f s) = initialSlice (c s) := by
    apply splitChart.injective
    change splitChart (splitChart.symm (0,c s)) = _
    rw [splitChart.apply_symm_apply,split_initial]
  let B := (A.G.form (f s)).bilinearComp (mfderiv I₃ I₄ f s) (mfderiv I₃ I₄ f s)
  have E : B = a.metric.form s := by
    apply spatial_bilinear_ext c hc s cs.1
    intro j k
    change A.G.form (f s) (mfderiv I₃ I₄ f s (AtlasChart.field c (basisVec3 j) s))
      (mfderiv I₃ I₄ f s (AtlasChart.field c (basisVec3 k) s)) = _
    have push (j : Fin 3) : mfderiv I₄ I₄ C (f s) (mfderiv I₃ I₄ f s (AtlasChart.field c (basisVec3 j) s)) =
      splitChart.symm (0,mfderiv I₃ I₃ c s (AtlasChart.field c (basisVec3 j) s)) := A.slice_push i s cs.1 _
    rw [A.pair i (f s) iq eq,push,push,
      AtlasChart.push_field c hc _ cs.1,AtlasChart.push_field c hc _ cs.1]
    have ax (j : Fin 3) : splitChart.symm (0,basisVec3 j) = basisVec4 j.succ := by
      apply splitChart.injective
      rw [splitChart.apply_symm_apply,basisVec4,split_spatial_axis]
      rfl
    rw [ax,ax,TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4,cp,((A.P i).initial _ cs.2).1]
    change InitialDataChart.metric a c (c s) j k = _
    unfold InitialDataChart.metric EmbeddedDevelopment.formCoordinates
    rw [c.left_inv cs.1]
  change B u v = _
  rw [E]

/-- The future time field and marked normal agree at every initial point. -/
theorem oriented (s : S) : A.G.form (A.marking.map s) (A.timeOrientation.field (A.marking.map s)) (A.marking.normal s) < 0 := by
  change A.G.form (wholeSlice A.N A.covers s) (wholeTime A.N _) (wholeTime A.N _) < 0
  rw [A.time_unit]
  norm_num

end WholeSliceRealization
end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
