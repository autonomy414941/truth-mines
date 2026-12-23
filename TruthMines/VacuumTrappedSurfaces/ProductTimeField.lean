module

public import TruthMines.VacuumTrappedSurfaces.ProductNormalPatch
public import TruthMines.Core.Geometry.Lorentzian.MetricDescent

/-!
# The intrinsic time direction on the product of time and initial data

It is the actual velocity of the line through the spatial point. The
standard four-vector time axis represents it in every spatial product
chart, including on every open submanifold. Constant-coordinate vectors
on unrelated charts are not silently identified.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
namespace TruthMines.VacuumTrappedSurfaces.ProductSpacetime
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

def timeLine (s : S) (t : ℝ) : ℝ × S := (t,s)

theorem timeLine_smooth (s : S) : ContMDiff 𝓘(ℝ,ℝ) I₄ ∞ (timeLine s) := by
  intro t
  let u := chartAt Vec3 s
  let c := chart u
  have su : s ∈ u.source := mem_chart_source Vec3 s
  have sq : (t,s) ∈ c.source := ⟨⟨mem_univ _,su⟩,mem_univ _⟩
  let l := fun r : ℝ => splitChart.symm (r,u s)
  have sm : ContDiff ℝ ∞ l := splitChart.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have cmax : c ∈ IsManifold.maximalAtlas I₄ ∞ (ℝ × S) := chart_mem_maximal (IsManifold.chart_mem_maximalAtlas s)
  have dt := (contMDiffAt_symm_of_mem_maximalAtlas cmax (c.map_source sq)).comp (f := l) t sm.contMDiff.contMDiffAt
  apply dt.congr_of_eventuallyEq
  exact .of_forall fun r => (c.left_inv (show (r,s) ∈ c.source from ⟨⟨mem_univ _,su⟩,mem_univ _⟩)).symm

def timeVector (q : ℝ × S) : TangentSpace I₄ q :=
  mfderiv 𝓘(ℝ,ℝ) I₄ (timeLine q.2) q.1 (1 : ℝ)

theorem timeVector_in_chart (u : OpenPartialHomeomorph S Vec3) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {q : ℝ × S} (hs : q.2 ∈ u.source) :
    mvfderiv I₄ (chart u) q (timeVector q) = basisVec4 0 := by
  obtain ⟨t,s⟩ := q
  have qc : (t,s) ∈ (chart u).source := ⟨⟨mem_univ _,hs⟩,mem_univ _⟩
  have ct := (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximal hu) qc).mdifferentiableAt (by simp)
  have st := (timeLine_smooth s t).mdifferentiableAt (by simp)
  have chain := mvfderiv_comp_apply (f := timeLine s) (g := (chart u : ℝ × S → Vec4)) t ct st
    (show TangentSpace 𝓘(ℝ,ℝ) t from (1 : ℝ))
  change mvfderiv I₄ (chart u) ((timeLine s) t) (mfderiv 𝓘(ℝ,ℝ) I₄ (timeLine s) t (1 : ℝ)) = _
  rw [←chain,mvfderiv_eq_fderiv]
  have lin := splitChart.symm.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t (u s))
  change fderiv ℝ ((splitChart.symm : (ℝ × Vec3) → Vec4) ∘ (fun r : ℝ => (r,u s))) t 1 = _
  rw [lin.fderiv]
  apply splitChart.injective
  change splitChart (splitChart.symm (1,0)) = _
  rw [splitChart.apply_symm_apply]
  exact (show splitChart (basisVec4 0) = ((1:ℝ),0) from split_time_axis).symm

/-- The canonical lift to an open domain. It is smooth in its genuine
tangent bundle, even if the vertical line is only locally in the domain. -/
def timeVectorOn (U : TopologicalSpace.Opens (ℝ × S)) (q : U) : TangentSpace I₄ q :=
  (mfderiv I₄ I₄ (Subtype.val : U → ℝ × S) q).inverse (timeVector q.val)

theorem inclusion_invertible {U : TopologicalSpace.Opens (ℝ × S)} (q : U) :
    (mfderiv I₄ I₄ (Subtype.val : U → ℝ × S) q).IsInvertible := by
  let r := OpenPartialHomeomorph.refl (ℝ × S)
  let ne : Nonempty U := ⟨q⟩
  have sm : ContMDiffOn I₄ I₄ ∞ (r : ℝ × S → ℝ × S) r.source := contMDiff_id.contMDiffOn
  have si : ContMDiffOn I₄ I₄ ∞ (r.symm : ℝ × S → ℝ × S) r.target := contMDiff_id.contMDiffOn
  have src : q ∈ (r.subtypeRestr ne).source := by
    simp only [OpenPartialHomeomorph.subtypeRestr_source,mem_preimage]
    exact mem_univ _
  exact (AtlasChart.localDiffeomorph_of_smooth_inverse (r.subtypeRestr ne) (AtlasChart.subtypeRestr_smooth ne r sm)
    (AtlasChart.subtypeRestr_inverse_smooth ne r si) src).isInvertible_mfderiv (by simp)

theorem push_timeVectorOn (U : TopologicalSpace.Opens (ℝ × S)) (q : U) :
    mfderiv I₄ I₄ (Subtype.val : U → ℝ × S) q (timeVectorOn U q) = timeVector q.val :=
  (inclusion_invertible q).self_apply_inverse _

theorem timeVectorOn_eq_frame (U : TopologicalSpace.Opens (ℝ × S)) (ne : Nonempty U)
    (u : OpenPartialHomeomorph S Vec3) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {q : U} (hs : q.val.2 ∈ u.source) :
    timeVectorOn U q = AtlasChart.field ((chart u).subtypeRestr ne) (basisVec4 0) q := by
  have src : q.val ∈ (chart u).source := ⟨⟨mem_univ _,hs⟩,mem_univ _⟩
  apply (inclusion_invertible q).injective
  rw [push_timeVectorOn,AtlasChart.restrict_field ne (chart u) (chart_mem_maximal hu) src]
  apply (AtlasConnection.mvfderiv_chart_isInvertible (chart u) (chart_mem_maximal hu) src).injective
  exact (timeVector_in_chart u hu hs).trans (AtlasChart.push_field (chart u) (chart_mem_maximal hu) _ src).symm

theorem timeVectorOn_smooth (U : TopologicalSpace.Opens (ℝ × S)) :
    ContMDiff I₄ (I₄).tangent ∞ (fun q : U => (TotalSpace.mk' Vec4 q (timeVectorOn U q) : TangentBundle I₄ U)) := by
  intro q
  let u := chartAt Vec3 q.val.2
  let ne : Nonempty U := ⟨q⟩
  let a := (chart u).subtypeRestr ne
  have su : q.val.2 ∈ u.source := mem_chart_source Vec3 q.val.2
  have sa : q ∈ a.source := by
    simpa only [a,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using
      (show q.val ∈ (chart u).source from ⟨⟨mem_univ _,su⟩,mem_univ _⟩)
  have hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas _
  have ha := AtlasChart.restrict_maximal ne (chart u) (chart_mem_maximal hu)
  apply (AtlasChart.field_smooth a ha (basisVec4 0) sa).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds sa] with z hz
  have inChart : z.val ∈ (chart u).source := by
    simpa only [a,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hz
  have h : z.val.2 ∈ u.source := inChart.1.2
  exact congrArg (fun v : TangentSpace I₄ z => (TotalSpace.mk' Vec4 z v : TangentBundle I₄ U))
    (timeVectorOn_eq_frame U ne u hu h)

end TruthMines.VacuumTrappedSurfaces.ProductSpacetime
