module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Basic
public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Quantitative control of the true transported cone

The negative pairing of a future causal vector with a timelike axis remains
uniformly strict (relative to the vector norm) even when the metric is
evaluated at another sufficiently nearby point of the chart. The transported
metric is locally Lipschitz. Both facts concern the existing native metric
and inverse chart differential. -/

@[expose] public noncomputable section
open Set Filter Bundle ContinuousLinearMap
open scoped Topology Manifold ContDiff NNReal
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
namespace CausalRelations


omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Scalar evaluation of the difference between two continuous bilinear maps
is controlled by their operator-metric distance, in both vector arguments. -/
theorem bilinear_eval_dist (B D : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    B u v-D u v ≤ dist B D*‖u‖*‖v‖ := by
  have eu : LipschitzWith ‖u‖₊ (fun f : E →L[ℝ] E →L[ℝ] ℝ => f u) :=
    ContinuousLinearMap.lipschitzWith_apply u
  have ev : LipschitzWith ‖v‖₊ (fun f : E →L[ℝ] ℝ => f v) :=
    ContinuousLinearMap.lipschitzWith_apply v
  have hu : dist (B u) (D u) ≤ ‖u‖*dist B D := eu.dist_le_mul B D
  have hv : dist (B u v) (D u v) ≤ ‖v‖*dist (B u) (D u) := ev.dist_le_mul (B u) (D u)
  calc
    B u v-D u v ≤ |B u v-D u v| := le_abs_self _
    _ = dist (B u v) (D u v) := (Real.dist_eq _ _).symm
    _ ≤ ‖v‖*dist (B u) (D u) := hv
    _ ≤ ‖v‖*(‖u‖*dist B D) := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ = dist B D*‖u‖*‖v‖ := by ring

/-- Evaluation of the existing chart metric is precisely the native metric
evaluated on two actual inverse chart derivatives. -/
theorem metric_pair (G : LorentzianMetric I₀ M) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ e.target) (u v : E) :
    AtlasChart.metricInChart G.toPseudoRiemannianMetric e y u v =
      G.form (e.symm y) (mfderiv I₀ I₀ e.symm y u) (mfderiv I₀ I₀ e.symm y v) := by
  change G.form (e.symm y) (AtlasChart.field e u (e.symm y))
    (AtlasChart.field e v (e.symm y)) = _
  rw [AtlasChart.field_eq_inverse_derivative e he hy,AtlasChart.field_eq_inverse_derivative e he hy]

/-- A pulled-back constant vector which is future timelike at one chart
point remains future timelike in an open chart neighborhood. -/
theorem axis_future_near {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ e.target) (u : E)
    (ht : G.form (e.symm y) (mfderiv I₀ I₀ e.symm y u)
      (mfderiv I₀ I₀ e.symm y u) < 0)
    (hf : G.form (e.symm y) (T.field (e.symm y)) (mfderiv I₀ I₀ e.symm y u) < 0) :
    ∃ U : Set E, IsOpen U ∧ y ∈ U ∧ U ⊆ e.target ∧ ∀ z ∈ U,
      G.form (e.symm z) (mfderiv I₀ I₀ e.symm z u) (mfderiv I₀ I₀ e.symm z u) < 0 ∧
      G.form (e.symm z) (T.field (e.symm z)) (mfderiv I₀ I₀ e.symm z u) < 0 := by
  let b : e.target → M := fun z => e.symm z.1
  have cb : Continuous b := continuous_iff_continuousAt.2 fun z =>
    (contMDiffAt_symm_of_mem_maximalAtlas he z.2).continuousAt.comp continuous_subtype_val.continuousAt
  let F : e.target → TangentBundle I₀ M :=
    fun z => TotalSpace.mk' E (b z) (AtlasChart.field e u (b z))
  have cf : Continuous F := continuous_iff_continuousAt.2 fun z => by
    change ContinuousAt ((fun q : M => TotalSpace.mk' E q (AtlasChart.field e u q)) ∘ b) z
    have hf : ContinuousAt (fun q : M => TotalSpace.mk' E q (AtlasChart.field e u q)) (b z) := by
      exact (AtlasChart.field_smooth e he u (show b z ∈ e.source from e.map_target z.2)).continuousAt
    exact hf.comp (cb.continuousAt (x := z))
  have cs := G.toPseudoRiemannianMetric.continuous_pair cb cf cf
  have ct := G.toPseudoRiemannianMetric.continuous_pair cb (T.continuous.comp cb) cf
  let S : Set e.target := {z | G.form (b z) (AtlasChart.field e u (b z)) (AtlasChart.field e u (b z)) < 0
    ∧ G.form (b z) (T.field (b z)) (AtlasChart.field e u (b z)) < 0}
  have os : IsOpen S := (isOpen_lt cs continuous_const).inter (isOpen_lt ct continuous_const)
  have mem : (⟨y,hy⟩ : e.target) ∈ S := by
    change G.form (e.symm y) (AtlasChart.field e u (e.symm y)) (AtlasChart.field e u (e.symm y)) < 0 ∧
      G.form (e.symm y) (T.field (e.symm y)) (AtlasChart.field e u (e.symm y)) < 0
    rw [AtlasChart.field_eq_inverse_derivative e he hy]
    exact ⟨ht,hf⟩
  refine ⟨Subtype.val '' S,e.open_target.isOpenMap_subtype_val _ os,⟨⟨y,hy⟩,mem,rfl⟩,
    ?_,?_⟩
  · rintro z ⟨w,_,rfl⟩
    exact w.2
  · rintro z ⟨w,hw,rfl⟩
    change G.form (b w) (mfderiv I₀ I₀ e.symm w.1 u) (mfderiv I₀ I₀ e.symm w.1 u) < 0 ∧
      G.form (b w) (T.field (b w)) (mfderiv I₀ I₀ e.symm w.1 u) < 0
    rw [←AtlasChart.field_eq_inverse_derivative e he w.2]
    exact hw

/-- Local control on an actual chart, including a pairing estimate between
vectors at two possibly distinct nearby chart positions. -/
structure FutureChartControl {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (e : OpenPartialHomeomorph M E) (y : E) where
  atlas : e ∈ IsManifold.maximalAtlas I₀ ∞ M
  axis : E
  radius : ℝ
  radius_pos : 0 < radius
  sep : ℝ
  sep_pos : 0 < sep
  slope : NNReal
  ball_target : Metric.ball y radius ⊆ e.target
  axis_future : ∀ z ∈ Metric.ball y radius,
    G.form (e.symm z) (mfderiv I₀ I₀ e.symm z axis) (mfderiv I₀ I₀ e.symm z axis) < 0 ∧
    G.form (e.symm z) (T.field (e.symm z)) (mfderiv I₀ I₀ e.symm z axis) < 0
  metric_lipschitz : LipschitzOnWith slope (AtlasChart.metricInChart G.toPseudoRiemannianMetric e)
    (Metric.ball y radius)
  cross : ∀ z ∈ Metric.ball y radius, ∀ w ∈ Metric.ball y radius, ∀ v : E,
    G.FutureCausalAt (T.field (e.symm z)) (mfderiv I₀ I₀ e.symm z v) →
    AtlasChart.metricInChart G.toPseudoRiemannianMetric e w axis v ≤ -sep * ‖v‖

/-- Every smooth chart at an actual point admits quantitative future cone
control, with a constant axis representing the selected time orientation. -/
theorem exists_futureChartControl {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ e.target) :
    Nonempty (FutureChartControl T e y) := by
  let p := e.symm y
  let u : E := mfderiv I₀ I₀ e p (T.field p)
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric e
  have hp : p ∈ e.source := e.map_target hy
  have field_eq : AtlasChart.field e u p = T.field p := by
    apply (AtlasChart.deriv_invertible e he hp).injective
    rw [AtlasChart.push_field e he u hp]
  have ue : mfderiv I₀ I₀ e.symm y u = T.field p :=
    (AtlasChart.field_eq_inverse_derivative e he hy u).symm.trans field_eq
  have ht : G.form p (mfderiv I₀ I₀ e.symm y u) (mfderiv I₀ I₀ e.symm y u) < 0 := by
    rw [ue]
    exact T.timelike p
  have hf : G.form p (T.field p) (mfderiv I₀ I₀ e.symm y u) < 0 := by
    rw [ue]
    exact T.timelike p
  obtain ⟨U,oU,yU,Utarget,axis⟩ := axis_future_near T e he hy u ht hf
  let l : E →L[ℝ] ℝ := -B y u
  have positive (v : E) (nz : v ≠ 0)
      (hv : G.FutureCausalAt (T.field p) (mfderiv I₀ I₀ e.symm y v)) : 0 < l v := by
    have dnz : mfderiv I₀ I₀ e.symm y v ≠ 0 := by
      rw [←AtlasChart.field_eq_inverse_derivative e he hy]
      intro eq
      have h := AtlasChart.push_field e he v hp
      rw [eq,map_zero] at h
      exact nz h.symm
    have neg := G.pair_neg_of_future (T.timelike p) ht hf hv dnz
    change 0 < -(B y u v)
    rw [metric_pair G e he hy]
    exact neg_pos.mpr neg
  have esmooth : ContMDiffOn I₀ I₀ ∞ (e.symm : E → M) e.target :=
    fun z hz => (contMDiffAt_symm_of_mem_maximalAtlas he hz).contMDiffWithinAt
  obtain ⟨V,oV,yV,_,speed,sp,speedbound⟩ := T.chart_cone_speed e esmooth hy l positive
  let d : ℝ := (2*speed)⁻¹
  have dp : 0 < d := inv_pos.mpr (by positivity)
  let δ : ℝ := d / (‖u‖+1)
  have δp : 0 < δ := div_pos dp (by positivity)
  have Bsmooth := (AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric e he).contDiffAt
    (e.open_target.mem_nhds hy)
  obtain ⟨K,S,hS,lip⟩ := (Bsmooth.of_le (by simp : 1 ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨r₀,r₀p,inside₀⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (oU.mem_nhds yU) (oV.mem_nhds yV)) hS)
  let r := min r₀ (δ/((K : ℝ)+1))
  have rp : 0 < r := lt_min r₀p (div_pos δp (by positivity))
  have inside {z : E} (hz : z ∈ Metric.ball y r) : z ∈ (U ∩ V) ∩ S :=
    inside₀ (Metric.ball_subset_ball (min_le_left _ _) hz)
  have inU {z : E} (hz : z ∈ Metric.ball y r) : z ∈ U := (inside hz).1.1
  have inV {z : E} (hz : z ∈ Metric.ball y r) : z ∈ V := (inside hz).1.2
  have inS {z : E} (hz : z ∈ Metric.ball y r) : z ∈ S := (inside hz).2
  refine ⟨⟨he,u,r,rp,d,dp,K,fun z hz => Utarget (inU hz),fun z hz => axis z (inU hz),
    lip.mono (fun _ hz => inS hz),?_⟩⟩
  intro z hz w hw v hv
  have bound := speedbound z (inV hz) v hv
  change ‖v‖ ≤ speed * (-(B y u v)) at bound
  have invbound : (2*d)*‖v‖ ≤ -(B y u v) := by
    have eq : 2*d*speed = 1 := by dsimp [d]; field_simp
    calc
      (2*d)*‖v‖ ≤ (2*d)*(speed * (-B y u v)) :=
        mul_le_mul_of_nonneg_left bound (by positivity)
      _ = -(B y u v) := by rw [←mul_assoc,eq,one_mul]
  have diffnorm : dist (B w) (B y) ≤ δ := by
    have h := lip.dist_le_mul w (inS hw) y (mem_of_mem_nhds hS)
    have distw : dist w y ≤ δ/((K : ℝ)+1) :=
      (Metric.mem_ball.1 hw).le.trans (min_le_right _ _)
    have den : 0 < (K : ℝ)+1 := by positivity
    have eq : ((K : ℝ)+1)*(δ/((K : ℝ)+1)) = δ := by field_simp
    calc
      dist (B w) (B y) ≤ (K : ℝ)*dist w y := h
      _ ≤ ((K : ℝ)+1)*(δ/((K : ℝ)+1)) :=
        mul_le_mul (by linarith) distw dist_nonneg (by positivity)
      _ = δ := eq
  have δu : δ * ‖u‖ ≤ d := by
    have eδ : δ*(‖u‖+1) = d := by dsimp [δ]; field_simp
    calc
      δ * ‖u‖ ≤ δ*(‖u‖+1) := mul_le_mul_of_nonneg_left (by linarith) δp.le
      _ = d := eδ
  have err : B w u v-B y u v ≤ d * ‖v‖ := by
    calc
      B w u v-B y u v ≤ (dist (B w) (B y) * ‖u‖) * ‖v‖ := bilinear_eval_dist (B w) (B y) u v
      _ ≤ (δ*‖u‖)*‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right diffnorm (norm_nonneg _)) (norm_nonneg _)
      _ ≤ d*‖v‖ := mul_le_mul_of_nonneg_right δu (norm_nonneg _)
  change B w u v ≤ -d * ‖v‖
  linarith

end CausalRelations
end TruthMines.Core.Geometry.Lorentzian
