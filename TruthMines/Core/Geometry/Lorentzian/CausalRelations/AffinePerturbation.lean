module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChartCurves
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict timelike perturbation of short causal pieces

On a short enough parameter interval, shifting linearly along the constant
future axis dominates the genuine metric variation. This works even for a
null tangent: the axis-square contribution is strictly negative. Either
endpoint can be fixed by the same estimate. -/

@[expose] public noncomputable section
open Set Filter Bundle ContinuousLinearMap
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem affine_smooth {x : ℝ → E} {t : ℝ} (h : ContDiffAt ℝ ∞ x t)
    (c ε : ℝ) (u : E) : ContDiffAt ℝ ∞ (fun s => x s + (ε*(s-c)) • u) t :=
  h.add ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).smul contDiffAt_const)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem affine_deriv {x : ℝ → E} {t : ℝ} (h : ContDiffAt ℝ ∞ x t)
    (c ε : ℝ) (u : E) :
    deriv (fun s => x s + (ε*(s-c)) • u) t = deriv x t + ε • u := by
  have dx := (h.differentiableAt (by simp)).hasDerivAt
  have ds := ((hasDerivAt_id t).sub_const c).const_mul ε
  have d := (dx.add (ds.smul_const u)).deriv
  have fe : x+(fun s => (ε*(s-c)) • u) = (fun s => x s+(ε*(s-c)) • u) := by
    funext s
    rw [Pi.add_apply]
  simp only [id_eq] at d
  rw [fe] at d
  simpa using d

/-- A sufficiently small affine future-axis displacement of a causal
coordinate curve is an actual strictly timelike coordinate curve in the
controlled chart. The starting displacement need not be zero. -/
theorem FutureChartControl.affine_perturbation_data {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y)
    {a b c ε V L : ℝ} (ep : 0 < ε)
    (offset : ∀ t ∈ Icc a b, |t-c| ≤ L)
    (width : ε*L*‖C.axis‖ < C.radius/2)
    (short : (C.slope : ℝ)*L*‖C.axis‖*V ≤ C.sep)
    (x : ℝ → E) (smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ Metric.ball y (C.radius/2))
    (speed : ∀ t ∈ Icc a b, ‖deriv x t‖ ≤ V)
    (causal : ∀ t ∈ Icc a b, G.FutureCausalAt (T.field (e.symm (x t)))
      (mfderiv I₀ I₀ e.symm (x t) (deriv x t))) :
    let z : ℝ → E := fun t => x t + (ε*(t-c)) • C.axis
    let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric e
    (∀ t ∈ Icc a b, z t ∈ Metric.ball y C.radius) ∧
      (∀ t ∈ Icc a b, B (z t) (deriv z t) (deriv z t) < 0 ∧
        B (z t) C.axis (deriv z t) < 0) := by
  let z : ℝ → E := fun t => x t + (ε*(t-c)) • C.axis
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric e
  have xball (t : ℝ) (ht : t ∈ Icc a b) : x t ∈ Metric.ball y C.radius :=
    Metric.ball_subset_ball (by linarith [C.radius_pos]) (inside t ht)
  have move (t : ℝ) (ht : t ∈ Icc a b) :
      ‖z t-x t‖ ≤ ε*L*‖C.axis‖ := by
    have h : |t-c| ≤ L := offset t ht
    have eq : z t-x t = (ε*(t-c)) • C.axis := by simp [z,add_sub_cancel_left]
    rw [eq,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos ep]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ep.le) (norm_nonneg _)
  have zball (t : ℝ) (ht : t ∈ Icc a b) : z t ∈ Metric.ball y C.radius := by
    have distb : dist (z t) (x t) ≤ ε*L*‖C.axis‖ := by simpa only [dist_eq_norm] using move t ht
    have mid : dist (x t) y < C.radius/2 := inside t ht
    exact Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt (by linarith))
  refine ⟨zball,?_⟩
  intro t ht
  let v := deriv x t
  let w := z t
  have dz : deriv z t = v + ε • C.axis := affine_deriv (smooth t ht) c ε C.axis
  have q0 : B (x t) v v ≤ 0 := by
    rw [metric_pair G e C.atlas (C.ball_target (xball t ht))]
    exact (causal t ht).1
  have cross := C.cross (x t) (xball t ht) w (zball t ht) v (causal t ht)
  have qaxis : B w C.axis C.axis < 0 := by
    rw [metric_pair G e C.atlas (C.ball_target (zball t ht))]
    exact (C.axis_future w (zball t ht)).1
  have dm : dist (B w) (B (x t)) ≤ (C.slope : ℝ)*‖w-x t‖ := by
    rw [←dist_eq_norm w (x t)]
    exact C.metric_lipschitz.dist_le_mul w (zball t ht) (x t) (xball t ht)
  have dm' : dist (B w) (B (x t)) ≤ (C.slope : ℝ)*(ε*L*‖C.axis‖) :=
    dm.trans (mul_le_mul_of_nonneg_left (move t ht) C.slope.coe_nonneg)
  have Ln : 0 ≤ L := (abs_nonneg _).trans (offset t ht)
  have smallv : (C.slope : ℝ)*L*‖C.axis‖*‖v‖ ≤ C.sep :=
    (mul_le_mul_of_nonneg_left (speed t ht) (by positivity)).trans short
  have err : B w v v-B (x t) v v ≤ ε*C.sep*‖v‖ := by
    calc
      B w v v-B (x t) v v ≤ dist (B w) (B (x t))*‖v‖*‖v‖ := bilinear_eval_dist (B w) (B (x t)) v v
      _ ≤ ((C.slope : ℝ)*(ε*L*‖C.axis‖))*‖v‖*‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dm' (norm_nonneg _)) (norm_nonneg _)
      _ = ε*((C.slope : ℝ)*L*‖C.axis‖*‖v‖)*‖v‖ := by ring
      _ ≤ ε*C.sep*‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left smallv ep.le) (norm_nonneg _)
  have qbound : B w v v ≤ ε*C.sep*‖v‖ := by
    linarith
  have sym : B w v C.axis = B w C.axis v := by
    rw [metric_pair G e C.atlas (C.ball_target (zball t ht)),
      metric_pair G e C.atlas (C.ball_target (zball t ht))]
    exact G.symmetric _ _ _
  have qexpand : B w (v+ε • C.axis) (v+ε • C.axis) =
      B w v v + 2*ε*B w C.axis v + ε^2*B w C.axis C.axis := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,sym]
    ring
  have mix := mul_le_mul_of_nonneg_left cross (show 0 ≤ 2*ε by positivity)
  have negsq := mul_neg_of_pos_of_neg (sq_pos_of_pos ep) qaxis
  have nonneg : 0 ≤ ε*C.sep*‖v‖ := mul_nonneg (mul_nonneg ep.le C.sep_pos.le) (norm_nonneg _)
  change B w (deriv z t) (deriv z t) < 0 ∧ B w C.axis (deriv z t) < 0
  rw [dz,qexpand]
  refine ⟨by linarith only [qbound,mix,negsq,nonneg],?_⟩
  simp only [map_add,map_smul,smul_eq_mul]
  have neg := mul_neg_of_pos_of_neg ep qaxis
  have sep : -C.sep*‖v‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr C.sep_pos.le) (norm_nonneg _)
  linarith only [cross,neg,sep]


/-- In the actual controlled chart an affine future-axis displacement yields
a strictly timelike lift, with arbitrary fixed parameter in the interval.
The length restriction depends only on the local metric Lipschitz constant,
the compact-piece velocity bound and the genuine cone separation. -/
theorem FutureChartControl.affine_perturbation {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y)
    {a b c ε V : ℝ} (ab : a < b) (hc : c ∈ Icc a b) (ep : 0 < ε)
    (width : ε*(b-a)*‖C.axis‖ < C.radius/2)
    (short : (C.slope : ℝ)*(b-a)*‖C.axis‖*V ≤ C.sep)
    (x : ℝ → E) (smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ Metric.ball y (C.radius/2))
    (speed : ∀ t ∈ Icc a b, ‖deriv x t‖ ≤ V)
    (causal : ∀ t ∈ Icc a b, G.FutureCausalAt (T.field (e.symm (x t)))
      (mfderiv I₀ I₀ e.symm (x t) (deriv x t))) :
    T.TimelikePiece (e.symm (x a + (ε*(a-c)) • C.axis))
      (e.symm (x b + (ε*(b-c)) • C.axis)) := by
  have offset (t : ℝ) (ht : t ∈ Icc a b) : |t-c| ≤ b-a :=
    abs_le.2 ⟨by linarith [ht.1,hc.2],by linarith [ht.2,hc.1]⟩
  obtain ⟨ball,future⟩ := C.affine_perturbation_data ep offset width short x smooth inside speed causal
  exact C.lift_piece ab _ (fun t ht => affine_smooth (smooth t ht) c ε C.axis) ball future

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
