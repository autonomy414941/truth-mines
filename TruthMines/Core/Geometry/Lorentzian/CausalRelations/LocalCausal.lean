module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.AffinePerturbation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local causal approximation along actual smooth curves

No globally controlled chart is required. Every parameter of a smooth
future causal piece has a small interval on which either end can be held
fixed while the opposite end is approximated by strictly timelike pieces.
This is the local input for the global push-up theorem. -/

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

private theorem positive_near_zero {S : Set ℝ} (hS : S ∈ 𝓝 (0 : ℝ)) :
    ∃ ε ∈ S, 0 < ε := by
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.1 hS
  have hp : 0 < r/2 := by linarith
  refine ⟨r/2,sub (Metric.mem_ball.2 ?_),hp⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  linarith

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
private theorem shift_continuousAt {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {q : E} (hq : q ∈ e.target)
    (u : E) (k : ℝ) :
    ContinuousAt (fun ε : ℝ => e.symm (q + (ε*k) • u)) 0 := by
  have h : Continuous (fun ε : ℝ => q + (ε*k) • u) :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  exact (contMDiffAt_symm_of_mem_maximalAtlas he hq).continuousAt.comp_of_eq h.continuousAt (by simp)

theorem FutureChartControl.approximate_endpoints {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y)
    {a b V : ℝ} (ab : a < b)
    (short : (C.slope : ℝ)*(b-a)*‖C.axis‖*V ≤ C.sep)
    (x : ℝ → E) (smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ Metric.ball y (C.radius/2))
    (speed : ∀ t ∈ Icc a b, ‖deriv x t‖ ≤ V)
    (causal : ∀ t ∈ Icc a b, G.FutureCausalAt (T.field (e.symm (x t)))
      (mfderiv I₀ I₀ e.symm (x t) (deriv x t))) :
    e.symm (x b) ∈ closure {q | T.Chronological (e.symm (x a)) q} ∧
    e.symm (x a) ∈ closure {p | T.Chronological p (e.symm (x b))} := by
  have atarget : x a ∈ e.target := C.ball_target
    (Metric.ball_subset_ball (by linarith [C.radius_pos]) (inside a ⟨le_rfl,ab.le⟩))
  have btarget : x b ∈ e.target := C.ball_target
    (Metric.ball_subset_ball (by linarith [C.radius_pos]) (inside b ⟨ab.le,le_rfl⟩))
  have width : ∀ᶠ ε : ℝ in 𝓝 0, ε*(b-a)*‖C.axis‖ < C.radius/2 := by
    have h : Continuous (fun ε : ℝ => ε*(b-a)*‖C.axis‖) :=
      (continuous_id.mul continuous_const).mul continuous_const
    exact h.continuousAt.eventually_lt continuousAt_const (by
      change (0:ℝ)*(b-a)*‖C.axis‖ < C.radius/2
      simp [C.radius_pos])
  constructor
  · apply mem_closure_iff_nhds.2
    intro U hU
    have h := shift_continuousAt C.atlas btarget C.axis (b-a)
    have into : ∀ᶠ ε : ℝ in 𝓝 0, e.symm (x b + (ε*(b-a)) • C.axis) ∈ U := by
      exact h.tendsto.eventually (by simpa using hU)
    obtain ⟨ε,hε,ep⟩ := positive_near_zero (into.and width)
    obtain ⟨mem,wide⟩ := hε
    have rel := C.affine_perturbation ab (show a ∈ Icc a b from ⟨le_rfl,ab.le⟩)
      ep wide short x smooth inside speed causal
    have start : e.symm (x a + (ε*(a-a)) • C.axis) = e.symm (x a) := by simp
    rw [start] at rel
    exact ⟨_,mem,rel.chronological⟩
  · apply mem_closure_iff_nhds.2
    intro U hU
    have h := shift_continuousAt C.atlas atarget C.axis (a-b)
    have into : ∀ᶠ ε : ℝ in 𝓝 0, e.symm (x a + (ε*(a-b)) • C.axis) ∈ U := by
      exact h.tendsto.eventually (by simpa using hU)
    obtain ⟨ε,hε,ep⟩ := positive_near_zero (into.and width)
    obtain ⟨mem,wide⟩ := hε
    have rel := C.affine_perturbation ab (show b ∈ Icc a b from ⟨ab.le,le_rfl⟩)
      ep wide short x smooth inside speed causal
    have finish : e.symm (x b + (ε*(b-b)) • C.axis) = e.symm (x b) := by simp
    rw [finish] at rel
    exact ⟨_,mem,rel.chronological⟩

/-- Around every parameter of a genuine causal curve piece, endpoint
approximation holds for all sufficiently short subpieces, with no
assumption that the entire curve lies in a chart. -/
theorem local_causal_approximation {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q : M}
    (c : SmoothCurvePiece I₀ p q) (causal : c.IsFutureCausal T)
    {s : ℝ} (hs : s ∈ Icc c.start c.finish) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Icc c.start c.finish, ∀ b ∈ Icc c.start c.finish,
      a ∈ Metric.ball s r → b ∈ Metric.ball s r → a < b →
      c.curve b ∈ closure {q | T.Chronological (c.curve a) q} ∧
      c.curve a ∈ closure {p | T.Chronological p (c.curve b)} := by
  let m := c.curve s
  let e := chartAt E m
  have he : e ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas m
  have hm : m ∈ e.source := mem_chart_source E m
  let y : E := e m
  have hy : y ∈ e.target := e.map_source hm
  obtain ⟨C⟩ := exists_futureChartControl T e he hy
  let x : ℝ → E := (e : M → E) ∘ c.curve
  have sm0 : ContDiffAt ℝ ∞ x s := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas he hm).comp s (c.smooth s hs))
  let V : ℝ := ‖deriv x s‖+1
  have vp : 0 < V := by dsimp [V]; positivity
  have dcont : ContinuousAt (fun t => deriv x t) s := by
    change ContinuousAt (fun t => fderiv ℝ x t (1:ℝ)) s
    exact (sm0.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have near_speed : ∀ᶠ t in 𝓝 s, ‖deriv x t‖ < V :=
    dcont.norm.eventually_lt continuousAt_const (by dsimp [V]; linarith)
  have near_source : ∀ᶠ t in 𝓝 s, c.curve t ∈ e.source :=
    (c.smooth s hs).continuousAt.tendsto.eventually (e.open_source.mem_nhds hm)
  have near_pos : ∀ᶠ t in 𝓝 s, x t ∈ Metric.ball y (C.radius/2) :=
    sm0.continuousAt.tendsto.eventually (Metric.ball_mem_nhds y (by linarith [C.radius_pos]))
  obtain ⟨r₀,r₀p,balls⟩ := Metric.mem_nhds_iff.1 (near_source.and (near_speed.and near_pos))
  let D : ℝ := (C.slope : ℝ)*‖C.axis‖*V
  have Dp : 0 ≤ D := by dsimp [D]; positivity
  let r := min r₀ (C.sep/(2*(D+1)))
  have rp : 0 < r := lt_min r₀p (div_pos C.sep_pos (by positivity))
  refine ⟨r,rp,?_⟩
  intro a ha b hb ar br ab
  have short : (C.slope : ℝ)*(b-a)*‖C.axis‖*V ≤ C.sep := by
    have aa := Metric.mem_ball.1 ar
    have bb := Metric.mem_ball.1 br
    rw [Real.dist_eq,abs_lt] at aa bb
    have dt : b-a ≤ 2*r := by linarith
    have dr : r ≤ C.sep/(2*(D+1)) := min_le_right _ _
    have de : 2*(D+1)*(C.sep/(2*(D+1))) = C.sep := by field_simp
    calc
      (C.slope : ℝ)*(b-a)*‖C.axis‖*V = D*(b-a) := by dsimp [D]; ring
      _ ≤ D*(2*r) := mul_le_mul_of_nonneg_left dt Dp
      _ ≤ (D+1)*(2*r) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2*(D+1))*r := by ring
      _ ≤ (2*(D+1))*(C.sep/(2*(D+1))) := mul_le_mul_of_nonneg_left dr (by positivity)
      _ = C.sep := de
  have near (t : ℝ) (ht : t ∈ Icc a b) :
      c.curve t ∈ e.source ∧ ‖deriv x t‖ < V ∧ x t ∈ Metric.ball y (C.radius/2) := by
    apply balls
    apply Metric.ball_subset_ball (min_le_left _ _)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ar br ⊢
    exact ⟨by linarith [ar.1,ht.1],by linarith [br.2,ht.2]⟩
  have int (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Icc c.start c.finish :=
    ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have sm (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ x t :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas he (near t ht).1).comp t (c.smooth t (int t ht)))
  have cc (t : ℝ) (ht : t ∈ Icc a b) : G.FutureCausalAt (T.field (e.symm (x t)))
      (mfderiv I₀ I₀ e.symm (x t) (deriv x t)) :=
    chart_velocity_causal T e he (near t ht).1 (c.smooth t (int t ht)) (causal t (int t ht)).1
  have h := C.approximate_endpoints ab short x sm (fun t ht => (near t ht).2.2)
    (fun t ht => (near t ht).2.1.le) cc
  change e.symm (e (c.curve b)) ∈ closure {q | T.Chronological (e.symm (e (c.curve a))) q} ∧
    e.symm (e (c.curve a)) ∈ closure {p | T.Chronological p (e.symm (e (c.curve b)))} at h
  rw [e.left_inv (near a ⟨le_rfl,ab.le⟩).1,e.left_inv (near b ⟨ab.le,le_rfl⟩).1] at h
  exact h

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
