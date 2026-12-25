module

public import TruthMines.Core.Geometry.Lorentzian.NormalCausality.Timelike
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.AffinePerturbation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Closed-cone preservation for general causal curves

At a nonzero radial future causal point the Gauss pairing with every
local future timelike displacement is strictly negative. Hence a small
positive displacement along the local axis moves a closed-cone point
into the open cone, including at the origin. The existing affine
perturbation estimate supplies strict timelike curves on short intervals.
Taking the displacement to zero and applying continuous induction to the
closed base cone proves preservation on arbitrary compact parameter
intervals in the normal chart.
-/

@[expose] public noncomputable section
open Set Filter Bundle ContinuousLinearMap
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalChartAt
open CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M}
variable (N : NormalChartAt G p) (T : TimeOrientation G)

/-- A future timelike displacement at a closed radial-cone point enters
the strict base cone for sufficiently small positive parameters. -/
theorem causal_enters_strict {y w : E} (hy : y ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) y)
    (hw : T.FutureTimelikeAt (N.exp y) (mfderiv I₀ I₀ (N.exp : E → M) y w)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, T.FutureTimelikeAt p (y+ε • w) := by
  by_cases hz : y = 0
  · subst y
    rw [N.exp_zero,N.derivative_zero] at hw
    change T.FutureTimelikeAt p w at hw
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [zero_add] using hw.smul_pos hε
  have radial := N.radial_future T hy hc (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [show (1:ℝ) • y = y from one_smul ℝ _] at radial
  have mix := G.pair_neg_of_future (T.timelike (N.exp y)) hw.1 hw.2 radial
    (N.derivative_ne_zero hy hz)
  rw [G.symmetric] at mix
  have ga := N.gauss y hy 1 w
  rw [one_smul] at ga
  rw [ga] at mix
  have orient : G.form p (T.field p) y < 0 := lt_of_le_of_ne hc.2
    (fun h => (ObserverFrame.positive_perpendicular G (T.timelike p) hz h).not_ge hc.1)
  have coef : ∀ᶠ ε : ℝ in 𝓝 0, 2*G.form p y w+ε*G.form p w w < 0 := by
    have c : Continuous (fun ε : ℝ => 2*G.form p y w+ε*G.form p w w) :=
      continuous_const.add (continuous_id.mul continuous_const)
    apply c.continuousAt.eventually_lt continuousAt_const
    change 2*G.form p y w+(0:ℝ)*G.form p w w < 0
    linarith
  have ori : ∀ᶠ ε : ℝ in 𝓝 0, G.form p (T.field p) (y+ε • w) < 0 := by
    have c : Continuous (fun ε : ℝ => G.form p (T.field p) (y+ε • w)) :=
      (G.form p (T.field p)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    apply c.continuousAt.eventually_lt continuousAt_const
    simpa using orient
  filter_upwards [coef.filter_mono nhdsWithin_le_nhds,ori.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε he ho ep
  refine ⟨?_,ho⟩
  have expand : G.form p (y+ε • w) (y+ε • w) =
      G.form p y y+ε*(2*G.form p y w+ε*G.form p w w) := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,G.symmetric p w y]
    ring
  rw [expand]
  exact add_neg_of_nonpos_of_neg hc.1 (mul_neg_of_pos_of_neg ep he)

/-- Local closed-cone preservation by strict approximations which remain
in the very same normal domain. -/
theorem causal_short_preserves_closed {y : E} (C : FutureChartControl T N.exp.symm y)
    {a b V : ℝ} (ab : a < b)
    (short : (C.slope : ℝ)*(2*(b-a))*‖C.axis‖*V ≤ C.sep)
    (x : ℝ → E) (sm : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ Metric.ball y (C.radius/2))
    (speed : ∀ t ∈ Icc a b, ‖deriv x t‖ ≤ V)
    (future : ∀ t ∈ Icc a b, G.FutureCausalAt (T.field (N.exp (x t)))
      (mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t)))
    (start : G.FutureCausalAt (T.field p) (x a)) :
    G.FutureCausalAt (T.field p) (x b) := by
  let c := a-(b-a)
  have offset (t : ℝ) (ht : t ∈ Icc a b) : |t-c| ≤ 2*(b-a) := by
    dsimp [c]
    exact abs_le.2 ⟨by linarith [ht.1,ab],by linarith [ht.2]⟩
  have ba : x a ∈ Metric.ball y C.radius :=
    Metric.ball_subset_ball (by linarith [C.radius_pos]) (inside a ⟨le_rfl,ab.le⟩)
  have ax : T.FutureTimelikeAt (N.exp (x a))
      (mfderiv I₀ I₀ (N.exp : E → M) (x a) C.axis) := C.axis_future (x a) ba
  have ax' : T.FutureTimelikeAt (N.exp (x a))
      (mfderiv I₀ I₀ (N.exp : E → M) (x a) ((b-a) • C.axis)) := by
    rw [map_smul]
    exact ax.smul_pos (sub_pos.mpr ab)
  have enter := N.causal_enters_strict T (C.ball_target ba) start ax'
  have width : ∀ᶠ ε : ℝ in 𝓝 0, ε*(2*(b-a))*‖C.axis‖ < C.radius/2 := by
    have H : Continuous (fun ε : ℝ => ε*(2*(b-a))*‖C.axis‖) :=
      (continuous_id.mul continuous_const).mul continuous_const
    exact H.continuousAt.eventually_lt continuousAt_const (by simp [C.radius_pos])
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      G.FutureCausalAt (T.field p) (x b+(ε*(b-c)) • C.axis) := by
    filter_upwards [enter,width.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε en wi ep
    obtain ⟨ball,cond⟩ := C.affine_perturbation_data ep offset wi short x sm inside speed future
    let z : ℝ → E := fun t => x t+(ε*(t-c)) • C.axis
    have zsm (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ z t :=
      (sm t ht).add ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).smul contDiffAt_const)
    have zt (t : ℝ) (ht : t ∈ Icc a b) :
        T.FutureTimelikeAt (N.exp (z t)) (mfderiv I₀ I₀ (N.exp : E → M) (z t) (deriv z t)) := by
      have h := cond t ht
      have pair := C.future_of_neg_pair (ball t ht) h.1 h.2
      have sq := h.1
      rw [metric_pair G N.exp.symm C.atlas (C.ball_target (ball t ht))] at sq
      exact ⟨sq,pair⟩
    have zstart : T.FutureTimelikeAt p (z a) := by
      have eq : a-c = b-a := by dsimp [c]; ring
      simpa only [z,eq,smul_smul] using en
    exact (N.timelike_preserves_strict T ab.le z zsm
      (fun t ht => C.ball_target (ball t ht)) zt zstart).causal
  have lim : Tendsto (fun ε : ℝ => x b+(ε*(b-c)) • C.axis) (𝓝[>] 0) (𝓝 (x b)) := by
    have H : Continuous (fun ε : ℝ => x b+(ε*(b-c)) • C.axis) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    simpa using (H.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  exact (T.isClosed_futureCausalAt p).mem_of_tendsto lim ev

/-- Arbitrary future causal curves contained in an actual normal chart
preserve the closed radial future cone, with no global uniformity bound. -/
theorem causal_preserves_closed {a b : ℝ} (ab : a ≤ b) (x : ℝ → E)
    (sm : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ N.exp.source)
    (future : ∀ t ∈ Icc a b, G.FutureCausalAt (T.field (N.exp (x t)))
      (mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t)))
    (start : G.FutureCausalAt (T.field p) (x a)) :
    G.FutureCausalAt (T.field p) (x b) := by
  let S : Set ℝ := {t | G.FutureCausalAt (T.field p) (x t)}
  have xc : ContinuousOn x (Icc a b) := fun t ht => (sm t ht).continuousAt.continuousWithinAt
  have closed : IsClosed (S ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.inter_preimage_val_iff.mp
      ((T.isClosed_futureCausalAt p).preimage (continuousOn_iff_continuous_domRestrict.mp xc))
  apply closed.mem_of_ge_of_forall_exists_gt start ab
  intro s hs
  have hi : s ∈ Icc a b := ⟨hs.2.1,hs.2.2.le⟩
  obtain ⟨C⟩ := exists_futureChartControl T N.exp.symm N.atlas (inside s hi)
  let V := ‖deriv x s‖+1
  have vp : 0 < V := by dsimp [V]; positivity
  have dcont : ContinuousAt (fun t => deriv x t) s := by
    change ContinuousAt (fun t => fderiv ℝ x t (1:ℝ)) s
    exact ((sm s hi).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have near_speed : ∀ᶠ t in 𝓝 s, ‖deriv x t‖ < V :=
    dcont.norm.eventually_lt continuousAt_const (by dsimp [V]; linarith)
  have near_pos : ∀ᶠ t in 𝓝 s, x t ∈ Metric.ball (x s) (C.radius/2) :=
    (sm s hi).continuousAt.tendsto.eventually (Metric.ball_mem_nhds (x s) (by linarith [C.radius_pos]))
  obtain ⟨r,rp,near⟩ := Metric.mem_nhds_iff.1 (near_speed.and near_pos)
  let D := (C.slope : ℝ)*‖C.axis‖*V
  have Dn : 0 ≤ D := by dsimp [D]; positivity
  let δ := min (r/2) (min ((b-s)/2) (C.sep/(2*(D+1))))
  have δp : 0 < δ := lt_min (by positivity)
    (lt_min (by linarith [hs.2.2]) (div_pos C.sep_pos (by positivity)))
  let t := s+δ
  have st : s < t := by dsimp [t]; linarith
  have dr : δ ≤ r/2 := min_le_left _ _
  have db : δ ≤ (b-s)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have dd : δ ≤ C.sep/(2*(D+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have tb : t ≤ b := by dsimp [t]; linarith [hs.2.2]
  have short : (C.slope : ℝ)*(2*(t-s))*‖C.axis‖*V ≤ C.sep := by
    calc
      (C.slope : ℝ)*(2*(t-s))*‖C.axis‖*V = 2*D*δ := by dsimp [D,t]; ring
      _ ≤ 2*(D+1)*δ := mul_le_mul_of_nonneg_right (by linarith) δp.le
      _ ≤ 2*(D+1)*(C.sep/(2*(D+1))) := mul_le_mul_of_nonneg_left dd (by positivity)
      _ = C.sep := by field_simp
  have nearby (u : ℝ) (hu : u ∈ Icc s t) : ‖deriv x u‖ < V ∧
      x u ∈ Metric.ball (x s) (C.radius/2) := by
    apply near
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [t] at hu
    constructor <;> linarith [hu.1,hu.2]
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hi.1 tb
  have endpoint := N.causal_short_preserves_closed T C st short x
    (fun u hu => sm u (sub hu)) (fun u hu => (nearby u hu).2)
    (fun u hu => (nearby u hu).1.le) (fun u hu => future u (sub hu)) hs.1
  exact ⟨t,endpoint,st,tb⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalChartAt
