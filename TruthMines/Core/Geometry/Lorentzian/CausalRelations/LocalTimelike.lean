module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChartCurves
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Openness of actual short timelike pieces at either endpoint

The strict timelike cone conditions are open jointly in the chart point and
chart velocity. Affine vector perturbations of a sufficiently short
subpiece realize every nearby endpoint while keeping the other fixed. -/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- Strict axis-oriented timelikeness is open in the true chart point and
velocity simultaneously. -/
theorem FutureChartControl.timelike_neighborhood {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y)
    {z v : E} (hz : z ∈ Metric.ball y C.radius)
    (hsq : AtlasChart.metricInChart G.toPseudoRiemannianMetric e z v v < 0)
    (hpair : AtlasChart.metricInChart G.toPseudoRiemannianMetric e z C.axis v < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z' ∈ Metric.ball z ρ, ∀ v' ∈ Metric.ball v ρ,
      z' ∈ Metric.ball y C.radius ∧
      AtlasChart.metricInChart G.toPseudoRiemannianMetric e z' v' v' < 0 ∧
      AtlasChart.metricInChart G.toPseudoRiemannianMetric e z' C.axis v' < 0 := by
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric e
  have cb : ContinuousAt B z := ((AtlasChart.metricInChart_smooth _ e C.atlas).contDiffAt
    (e.open_target.mem_nhds (C.ball_target hz))).continuousAt
  have cb' : ContinuousAt (fun w : E×E => B w.1) (z,v) :=
    cb.comp' (continuous_fst.continuousAt (x := (z,v)))
  have cs : ContinuousAt (fun w : E×E => B w.1 w.2 w.2) (z,v) :=
    (cb'.clm_apply continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt
  have cp : ContinuousAt (fun w : E×E => B w.1 C.axis w.2) (z,v) :=
    (cb'.clm_apply continuousAt_const).clm_apply continuous_snd.continuousAt
  have h1 : ∀ᶠ w : E×E in 𝓝 (z,v), w.1 ∈ Metric.ball y C.radius :=
    continuous_fst.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hz)
  have h2 := cs.eventually_lt continuousAt_const hsq
  have h3 := cp.eventually_lt continuousAt_const hpair
  obtain ⟨U,hU,V,hV,cover⟩ := mem_nhds_prod_iff.mp (h1.and (h2.and h3))
  obtain ⟨r₁,p₁,sub₁⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂,p₂,sub₂⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min r₁ r₂,lt_min p₁ p₂,?_⟩
  intro z' hz' v' hv'
  exact cover (show (z',v') ∈ U ×ˢ V from
    ⟨sub₁ (Metric.ball_subset_ball (min_le_left r₁ r₂) hz'),
      sub₂ (Metric.ball_subset_ball (min_le_right r₁ r₂) hv')⟩)

/-- Every parameter of a smooth timelike piece has a small interval such that
all its shorter pieces admit arbitrary nearby points at either endpoint.
The other endpoint is left unchanged. -/
theorem local_timelike_endpoints {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q : M}
    (c : SmoothCurvePiece I₀ p q) (timelike : c.IsFutureTimelike T)
    {s : ℝ} (hs : s ∈ Icc c.start c.finish) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Icc c.start c.finish, ∀ b ∈ Icc c.start c.finish,
      a ∈ Metric.ball s r → b ∈ Metric.ball s r → a < b →
      (∀ᶠ p' in 𝓝 (c.curve a), T.TimelikePiece p' (c.curve b)) ∧
      (∀ᶠ q' in 𝓝 (c.curve b), T.TimelikePiece (c.curve a) q') := by
  let m := c.curve s
  let e := chartAt E m
  have he : e ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas m
  have hm : m ∈ e.source := mem_chart_source E m
  let y : E := e m
  have hy : y ∈ e.target := e.map_source hm
  obtain ⟨C⟩ := exists_futureChartControl T e he hy
  let x : ℝ → E := (e : M → E) ∘ c.curve
  let v : E := deriv x s
  have yb : y ∈ Metric.ball y C.radius := Metric.mem_ball_self C.radius_pos
  have ori : G.form (e.symm y) (mfderiv I₀ I₀ e.symm y v) (mfderiv I₀ I₀ e.symm y v) < 0 ∧
      G.form (e.symm y) (T.field (e.symm y)) (mfderiv I₀ I₀ e.symm y v) < 0 := by
    change G.form (e.symm (e m)) (mfderiv I₀ I₀ e.symm (e m) (deriv x s))
      (mfderiv I₀ I₀ e.symm (e m) (deriv x s)) < 0 ∧
      G.form (e.symm (e m)) (T.field (e.symm (e m)))
        (mfderiv I₀ I₀ e.symm (e m) (deriv x s)) < 0
    rw [chart_velocity e he hm (c.smooth s hs),e.left_inv hm]
    exact timelike.2 s hs
  obtain ⟨sq,pair⟩ := C.neg_pair_of_future yb ori.1 ori.2
  obtain ⟨ρ,ρp,safe⟩ := C.timelike_neighborhood yb sq pair
  have sm0 : ContDiffAt ℝ ∞ x s := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas he hm).comp s (c.smooth s hs))
  have dcont : ContinuousAt (fun t => deriv x t) s := by
    change ContinuousAt (fun t => fderiv ℝ x t (1:ℝ)) s
    exact (sm0.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have near_source : ∀ᶠ t in 𝓝 s, c.curve t ∈ e.source :=
    (c.smooth s hs).continuousAt.tendsto.eventually (e.open_source.mem_nhds hm)
  have near_pos : ∀ᶠ t in 𝓝 s, x t ∈ Metric.ball y (ρ/2) :=
    sm0.continuousAt.tendsto.eventually (Metric.ball_mem_nhds y (by linarith))
  have near_vel : ∀ᶠ t in 𝓝 s, deriv x t ∈ Metric.ball v (ρ/2) :=
    dcont.tendsto.eventually (Metric.ball_mem_nhds v (by linarith))
  obtain ⟨r,rp,balls⟩ := Metric.mem_nhds_iff.1 (near_source.and (near_pos.and near_vel))
  refine ⟨r,rp,?_⟩
  intro a ha b hb ar br ab
  have near (t : ℝ) (ht : t ∈ Icc a b) :
      c.curve t ∈ e.source ∧ x t ∈ Metric.ball y (ρ/2) ∧
      deriv x t ∈ Metric.ball v (ρ/2) := by
    apply balls
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ar br ⊢
    exact ⟨by linarith [ar.1,ht.1],by linarith [br.2,ht.2]⟩
  have int (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Icc c.start c.finish :=
    ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have sm (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ x t :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas he (near t ht).1).comp t (c.smooth t (int t ht)))
  let δ := min (ρ/4) (ρ/(4*(b-a)))
  have dp : 0 < δ := lt_min (by positivity) (div_pos ρp (by positivity))
  have perturb (w : E) (hw : ‖w‖ < δ) {d : ℝ} (hd : d ∈ Icc a b) :
      T.TimelikePiece (e.symm (x a+(a-d) • w)) (e.symm (x b+(b-d) • w)) := by
    let z : ℝ → E := fun t => x t + (t-d) • w
    have dz (t : ℝ) (ht : t ∈ Icc a b) : deriv z t = deriv x t+w := by
      have h := (((sm t ht).differentiableAt (by simp)).hasDerivAt.add
        (((hasDerivAt_id t).sub_const d).smul_const w)).deriv
      have fe : x+(fun s => (s-d) • w) = z := by funext s; simp [z,Pi.add_apply]
      simp only [id_eq] at h
      rw [fe] at h
      simpa using h
    have sz (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ z t :=
      (sm t ht).add ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const)
    have vn : ‖w‖ < ρ/4 := hw.trans_le (min_le_left _ _)
    have small : (b-a)*‖w‖ < ρ/4 := by
      have h := hw.trans_le (min_le_right _ _)
      have hbpos : 0 < b-a := sub_pos.mpr ab
      have eq : (b-a)*(ρ/(4*(b-a))) = ρ/4 := by field_simp
      rw [←eq]
      exact mul_lt_mul_of_pos_left h hbpos
    have local_safe (t : ℝ) (ht : t ∈ Icc a b) :
        z t ∈ Metric.ball y C.radius ∧
        AtlasChart.metricInChart G.toPseudoRiemannianMetric e (z t) (deriv z t) (deriv z t) < 0 ∧
        AtlasChart.metricInChart G.toPseudoRiemannianMetric e (z t) C.axis (deriv z t) < 0 := by
      have dt : |t-d| ≤ b-a := abs_le.2 ⟨by linarith [ht.1,hd.2],by linarith [ht.2,hd.1]⟩
      have shift : dist (z t) (x t) < ρ/4 := by
        rw [dist_eq_norm,show z t-x t = (t-d) • w by simp [z,add_sub_cancel_left],
          norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right dt (norm_nonneg _)).trans_lt small
      have zp : z t ∈ Metric.ball y ρ := by
        have h := (near t ht).2.1
        exact Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt (by
          have h' : dist (x t) y < ρ/2 := h
          linarith))
      have zv : deriv z t ∈ Metric.ball v ρ := by
        have distv : dist (deriv z t) (deriv x t) = ‖w‖ := by
          rw [dz t ht,dist_eq_norm,add_sub_cancel_left]
        have h' : dist (deriv x t) v < ρ/2 := (near t ht).2.2
        exact Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt (by rw [distv]; linarith))
      exact safe _ zp _ zv
    exact C.lift_piece ab z sz (fun t ht => (local_safe t ht).1)
      (fun t ht => (local_safe t ht).2)
  have asource := (near a ⟨le_rfl,ab.le⟩).1
  have bsource := (near b ⟨ab.le,le_rfl⟩).1
  constructor
  · let W : M → E := fun m' => (a-b)⁻¹ • (e m'-x a)
    have hwc : ContinuousAt W (c.curve a) :=
      continuousAt_const.smul ((contMDiffAt_of_mem_maximalAtlas he asource).continuousAt.sub continuousAt_const)
    have hw0 : W (c.curve a) = 0 := by simp [W,x]
    have wn := hwc.norm.eventually_lt continuousAt_const (show ‖W (c.curve a)‖ < δ by simpa [hw0] using dp)
    filter_upwards [wn,e.open_source.mem_nhds asource] with p' wp ps
    have h := perturb (W p') wp (show b ∈ Icc a b from ⟨ab.le,le_rfl⟩)
    have shift : (a-b) • W p' = e p'-x a := by
      dsimp [W]
      rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr ab.ne),one_smul]
    rw [shift,add_sub_cancel, e.left_inv ps,sub_self,zero_smul,add_zero] at h
    exact (show T.TimelikePiece p' (e.symm (x b)) from h)
      |> (fun h => (congrArg (fun z => T.TimelikePiece p' z) (e.left_inv bsource)).mp h)
  · let W : M → E := fun m' => (b-a)⁻¹ • (e m'-x b)
    have hwc : ContinuousAt W (c.curve b) :=
      continuousAt_const.smul ((contMDiffAt_of_mem_maximalAtlas he bsource).continuousAt.sub continuousAt_const)
    have hw0 : W (c.curve b) = 0 := by simp [W,x]
    have wn := hwc.norm.eventually_lt continuousAt_const (show ‖W (c.curve b)‖ < δ by simpa [hw0] using dp)
    filter_upwards [wn,e.open_source.mem_nhds bsource] with q' wq qs
    have h := perturb (W q') wq (show a ∈ Icc a b from ⟨le_rfl,ab.le⟩)
    have shift : (b-a) • W q' = e q'-x b := by
      dsimp [W]
      rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr ab.ne'),one_smul]
    rw [shift,add_sub_cancel,e.left_inv qs,sub_self,zero_smul,add_zero] at h
    exact (congrArg (fun z => T.TimelikePiece z q') (e.left_inv asource)).mp h

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
