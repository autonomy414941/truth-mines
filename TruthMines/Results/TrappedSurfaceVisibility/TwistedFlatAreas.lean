module

public import TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatTorus
public import TruthMines.Results.TrappedSurfaceVisibility.AreaMeasure

/-!
# Exact induced areas in the flat quotient

The two maps have identical intrinsic transverse coordinates, but the
source has half the transverse first period of each incoming cut.
This factor is computed for the actual induced measure of the statement.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
local notation "coverProj" => TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat.π

theorem deckLinear_transverse (g : Deck) (u : V₄) (hu : u 1=0) :
    deckLinear g u=u := by
  ext i
  by_cases hi : i=1
  · simp [deckLinear_eval,hi,hu]
  · simp [deckLinear_eval,hi]

theorem source_mfderiv (x : Torus) :
    mfderiv I₂ I₄ source x = sourceLinear := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  change mfderiv I₂ I₄ source (torusProj y) = sourceLinear
  have hl : source ∘ torusProj = coverProj ∘ sourceRaw := funext source_proj
  have h₁ := mfderiv_comp y (source_smooth.mdifferentiableAt (by simp))
    (torusProj_smooth.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp y (projection_smooth.mdifferentiableAt (by simp))
    (sourceRaw_contDiff.contMDiff.mdifferentiableAt (by simp))
  rw [hl,h₂,torusProj_mfderiv] at h₁
  obtain ⟨g,hg⟩ := projection_mfderiv (sourceRaw y)
  have hd : mfderiv I₂ I₄ sourceRaw y=sourceLinear := by
    rw [← show ⇑sourceLinear = sourceRaw from funext sourceLinear_eq,mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  ext u
  have he := congrArg (fun f : V₂ →L[ℝ] V₄ => f u) h₁
  change (mfderiv I₄ I₄ coverProj (sourceRaw y)) (mfderiv I₂ I₄ sourceRaw y u) =
      mfderiv I₂ I₄ source (torusProj y) u at he
  rw [hg,hd] at he
  exact he.symm.trans (deckLinear_transverse g (sourceLinear u) (by rw [sourceLinear_eq]; rfl))

/-- An incoming cut at a fixed affine parameter. -/
def cut (t : ℝ) (x : Torus) : Spacetime := incoming (x,t)

theorem cut_smooth (t : ℝ) : ContMDiff I₂ I₄ ∞ (cut t) := by
  exact incoming_smooth.comp (contMDiff_id.prodMk contMDiff_const)

theorem cutRaw_mfderiv (y : V₂) (t : ℝ) :
    mfderiv I₂ I₄ (fun z => incomingRaw z t) y = incomingLinear := by
  rw [mfderiv_eq_fderiv]
  exact ((incomingLinear.hasFDerivAt.add_const (incomingRaw 0 t)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => incomingRaw_affine z t)).fderiv

theorem cut_mfderiv (t : ℝ) (x : Torus) :
    mfderiv I₂ I₄ (cut t) x = incomingLinear := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  change mfderiv I₂ I₄ (cut t) (torusProj y) = incomingLinear
  have hl : cut t ∘ torusProj = coverProj ∘ (fun z => incomingRaw z t) :=
    funext fun z => incoming_proj z t
  have h₁ := mfderiv_comp y ((cut_smooth t).mdifferentiableAt (by simp))
    (torusProj_smooth.mdifferentiableAt (by simp))
  have hsm : ContDiff ℝ ∞ (fun z => incomingRaw z t) := by
    rw [show (fun z => incomingRaw z t) = (fun z => incomingLinear z+incomingRaw 0 t) from
      funext fun z => incomingRaw_affine z t]
    exact incomingLinear.contDiff.add contDiff_const
  have h₂ := mfderiv_comp y (projection_smooth.mdifferentiableAt (by simp))
    (hsm.contMDiff.mdifferentiableAt (by simp))
  rw [hl,h₂,torusProj_mfderiv] at h₁
  obtain ⟨g,hg⟩ := projection_mfderiv (incomingRaw y t)
  ext u
  have he := congrArg (fun f : V₂ →L[ℝ] V₄ => f u) h₁
  change (mfderiv I₄ I₄ coverProj (incomingRaw y t)) (mfderiv I₂ I₄ (fun z => incomingRaw z t) y u) =
      mfderiv I₂ I₄ (cut t) (torusProj y) u at he
  rw [hg,cutRaw_mfderiv] at he
  exact he.symm.trans (deckLinear_transverse g (incomingLinear u) (by rw [incomingLinear_eval]; rfl))

theorem source_pair (x : Torus) (u v : V₂) :
    metric.form (source x) (mfderiv I₂ I₄ source x u) (mfderiv I₂ I₄ source x v) =
      u 0*v 0/4 + u 1*v 1 := by
  rw [source_mfderiv]
  change flatPair (sourceLinear u) (sourceLinear v) = _
  rw [sourceLinear_eq,sourceLinear_eq,flatPair_eval,Fin.sum_univ_three]
  norm_num
  simp [sourceRaw]
  ring

theorem cut_pair (t : ℝ) (x : Torus) (u v : V₂) :
    metric.form (cut t x) (mfderiv I₂ I₄ (cut t) x u) (mfderiv I₂ I₄ (cut t) x v) =
      u 0*v 0 + u 1*v 1 := by
  rw [cut_mfderiv]
  change flatPair (incomingLinear u) (incomingLinear v) = _
  rw [incomingLinear_eval,incomingLinear_eval,flatPair_eval,Fin.sum_univ_three]
  norm_num

theorem source_spacelike (x : Torus) (u : TangentSpace I₂ x) (hu : u≠0) :
    0 < metric.form (source x) (mfderiv I₂ I₄ source x u) (mfderiv I₂ I₄ source x u) := by
  change V₂ at u
  rw [source_pair]
  have h : (u : V₂) 0 ≠ 0 ∨ (u : V₂) 1 ≠ 0 := by
    by_contra! he
    apply hu
    change (u : V₂) = (0 : V₂)
    ext i; fin_cases i <;> tauto
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg ((u:V₂) 1)]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg ((u:V₂) 0)]

theorem cut_spacelike (t : ℝ) (x : Torus) (u : TangentSpace I₂ x) (hu : u≠0) :
    0 < metric.form (cut t x) (mfderiv I₂ I₄ (cut t) x u) (mfderiv I₂ I₄ (cut t) x u) := by
  change V₂ at u
  rw [cut_pair]
  have h : (u : V₂) 0 ≠ 0 ∨ (u : V₂) 1 ≠ 0 := by
    by_contra! he
    apply hu
    change (u : V₂) = (0 : V₂)
    ext i; fin_cases i <;> tauto
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg ((u:V₂) 1)]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg ((u:V₂) 0)]

private theorem torus_chart_deriv (x q : Torus) (hq : q ∈ (chartAt V₂ x).source) :
    mfderiv I₂ I₂ (chartAt V₂ x) q = ContinuousLinearMap.id ℝ V₂ := by
  let e := chartAt V₂ x
  have hlocal : (torusProj ∘ e) =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds hq] with z hz
    change torusProj (e z)=z
    rw [← congrFun (torus_chart_inverse x) (e z)]
    exact e.left_inv hz
  have h := hlocal.mfderiv_eq (I:=I₂) (I':=I₂)
  have hsm : ContMDiffAt I₂ I₂ ∞ e q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hq
  have he : MDifferentiableAt I₂ I₂ e q := hsm.mdifferentiableAt (by simp)
  have hid : mfderiv I₂ I₂ (id : Torus → Torus) q = ContinuousLinearMap.id ℝ V₂ := mfderiv_id
  rw [mfderiv_comp q (torusProj_smooth.mdifferentiableAt (by simp)) he,torusProj_mfderiv,hid] at h
  ext u
  have ht := congrArg (fun f : V₂ →L[ℝ] V₂ => f u) h
  change mfderiv I₂ I₂ e q u = u at ht
  exact ht

private theorem torus_chart_field (x q : Torus) (hq : q ∈ (chartAt V₂ x).source) (u : V₂) :
    AtlasChart.field (chartAt V₂ x) u q = u := by
  have h := AtlasChart.push_field (chartAt V₂ x) (IsManifold.chart_mem_maximalAtlas x) u hq
  rw [torus_chart_deriv x q hq] at h
  exact h

private theorem source_density (x : Torus) {y : V₂} (hy : y ∈ (chartAt V₂ x).target) :
    inducedChartAreaDensity metric source (chartAt V₂ x) y = 1/2 := by
  let e := chartAt V₂ x
  have he := e.map_target hy
  have hm : inducedChartGram metric source e y = !![1/4,0;0,1] := by
    ext a b
    unfold inducedChartGram
    rw [source_pair]
    have hf (i : Fin 2) : AtlasChart.field e (axes2 i) (e.symm y) = axes2 i :=
      torus_chart_field x (e.symm y) he (axes2 i)
    rw [hf,hf]
    fin_cases a <;> fin_cases b <;> norm_num [axes2,EuclideanSpace.basisFun_apply]
  unfold inducedChartAreaDensity
  rw [hm,Matrix.det_fin_two]
  norm_num
  norm_num [Real.sqrt_div (show (0:ℝ) ≤ 1 by norm_num)]
  have h : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [h]
  norm_num

private theorem cut_density (t : ℝ) (x : Torus) {y : V₂} (hy : y ∈ (chartAt V₂ x).target) :
    inducedChartAreaDensity metric (cut t) (chartAt V₂ x) y = 1 := by
  let e := chartAt V₂ x
  have he := e.map_target hy
  have hm : inducedChartGram metric (cut t) e y = !![1,0;0,1] := by
    ext a b
    unfold inducedChartGram
    rw [cut_pair]
    have hf (i : Fin 2) : AtlasChart.field e (axes2 i) (e.symm y) = axes2 i :=
      torus_chart_field x (e.symm y) he (axes2 i)
    rw [hf,hf]
    fin_cases a <;> fin_cases b <;> norm_num [axes2,EuclideanSpace.basisFun_apply]
  unfold inducedChartAreaDensity
  rw [hm,Matrix.det_fin_two]
  norm_num

private theorem chart_area_double (t : ℝ) (x : Torus) :
    inducedChartMeasure metric (cut t) (chartAt V₂ x) =
      (2:ℝ≥0∞) • inducedChartMeasure metric source (chartAt V₂ x) := by
  let e := chartAt V₂ x
  unfold inducedChartMeasure
  have hs : (volume.restrict e.target).withDensity
      (fun y => ENNReal.ofReal (inducedChartAreaDensity metric source e y)) =
      (volume.restrict e.target).withDensity (fun _ => (1/2:ℝ≥0∞)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
    rw [source_density x hy, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ))]
    norm_num
  have ht : (volume.restrict e.target).withDensity
      (fun y => ENNReal.ofReal (inducedChartAreaDensity metric (cut t) e y)) =
      (volume.restrict e.target).withDensity (fun _ => (1:ℝ≥0∞)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
    rw [cut_density t x hy]
    norm_num
  have hm : AEMeasurable e.symm (volume.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  rw [hs,ht,withDensity_const,withDensity_const,Measure.map_smul _ hm,Measure.map_smul _ hm,smul_smul]
  have h : (2:ℝ≥0∞)*(1/2)=1 := by rw [div_eq_mul_inv,one_mul,ENNReal.mul_inv_cancel] <;> norm_num
  rw [h,one_smul]

/-- The actual induced area measure of each incoming cut is exactly
twice the actual induced area measure of the central source. -/
theorem area_double (t : ℝ) :
    inducedAreaMeasure metric (cut t) = (2:ℝ≥0∞) • inducedAreaMeasure metric source := by
  unfold inducedAreaMeasure
  simp_rw [chart_area_double,withDensity_smul_measure]
  ext A hA
  simp only [Measure.sum_apply _ hA,Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.tsum_mul_left]

end TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat
