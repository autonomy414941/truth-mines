module

public import TruthMines.Results.Quantization.Objective

/-!
# Attainment with independent score noise

Replacing all sufficiently distant centers by zero helps on a large
ball by a fixed positive expected amount. A Gaussian tail pays for
the possible loss outside the ball.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private def bonus (r : ℝ) (i : ι) (x : E) :=
  win (Function.update (fun _ => ‖x‖^2 / (2*r)) i (-1)) i

private def gain (r M : ℝ) (i : ι) (x : E) : ℝ :=
  if ‖x‖ ≤ M then bonus r i x
  else -(‖x‖^2 / (2*r) + (Fintype.card ι:ℝ)^2 + Fintype.card ι)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bonus_weight (r : ℝ) (i : ι) : UnitWeight (bonus (E := E) r i) :=
  (win_weight i).comp ((show Continuous (fun x : E => fun _ : ι => ‖x‖^2/(2*r))
    from continuous_pi fun _ => by fun_prop).update i continuous_const)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gain_bound (r M : ℝ) (i : ι) (x : E) :
    ‖gain r M i x‖ ≤ 1 + ‖‖x‖^2 / (2*r) + (Fintype.card ι:ℝ)^2 + Fintype.card ι‖ := by
  unfold gain
  split
  · exact ((bonus_weight r i).norm_le x).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [norm_neg]
    exact le_add_of_nonneg_left one_pos.le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem gain_meas (r M : ℝ) (i : ι) : Measurable (gain (E := E) r M i) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (bonus_weight r i).cont.measurable (by fun_prop)

private theorem gain_env (r : ℝ) (ι : Type*) [Fintype ι] : Integrable (fun x : E =>
    1 + ‖‖x‖^2 / (2*r) + (Fintype.card ι:ℝ)^2 + Fintype.card ι‖) γ :=
  (integrable_const _).fun_add ((((norm_sq_int.div_const _).fun_add (integrable_const _)).fun_add
    (integrable_const _)).norm)

private theorem gain_large (r : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ i : ι, 0 < ∫ x, gain r M i x ∂γ := by
  apply eventually_all.mpr
  intro i
  have H := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (μ := γ) (F := fun M => gain r M i) (f := bonus r i) _
    (Eventually.of_forall fun _ => (gain_meas ..).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ (gain_bound _ _ _)) (gain_env r ι)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop ‖x‖] with M h
      exact (ite_eq_left h).symm))
  exact H.eventually (lt_mem_nhds (bonus_weight r i).mean_pos)

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem remote {r M : ℝ} (hr : 0 < r) (c : ι → E) {x : E} (hx : ‖x‖ ≤ M)
    {i : ι} (hi : 1 + 2*(M+1)/r < ‖c i‖) : score r c x i ≤ -1 := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  have h1 : 1 < ‖c i‖ := lt_trans (lt_add_of_pos_right _ (by positivity)) hi
  have h2 : M+1 ≤ r * ‖c i‖ / 2 := by
    have := (div_lt_iff₀ hr).mp (show 2*(M+1)/r < ‖c i‖ by linarith)
    linarith
  unfold score
  have h3 := ((le_abs_self _).trans (abs_real_inner_le_norm (c i) x)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (c i))]

variable [Nonempty ι]

theorem exists_best {r : ℝ} (hr : 0 < r) :
    ∃ c : ι → E, ∀ b : ι → E, objective r b ≤ objective r c := by
  obtain ⟨M, hM, hg⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (gain_large (E := E) (ι := ι) r)).exists
  let R := 1 + 2*(M+1)/r
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨c, _, hc⟩ := (isCompact_closedBall (0 : ι → E) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ (objective_cont r).continuousOn
  refine ⟨c, fun b => ?_⟩
  by_cases hb : ∀ i, ‖b i‖ ≤ R
  · exact hc (show b ∈ Metric.closedBall (0 : ι → E) R by
      rwa [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le])
  push Not at hb
  obtain ⟨i, hi⟩ := hb
  let d : ι → E := fun k => if ‖b k‖ ≤ R then b k else 0
  have hd : d ∈ Metric.closedBall (0 : ι → E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    intro k
    unfold d
    split
    · assumption
    · simpa using hR.le
  have hz (x : E) : score r d x i = 0 := by simp [score, d, not_le.mpr hi]
  have H (x : E) : gain r M i x ≤ smooth (score r d x) - smooth (score r b x) := by
    unfold gain
    split
    next hx =>
      apply smooth_gain i _ (remote hr b hx hi) (hz x) (score_bound hr d x)
      intro k
      by_cases h : ‖b k‖ ≤ R
      · simp [score, d, h]
      · have hk : score r d x k = 0 := by simp [score, d, h]
        rw [hk]
        exact (remote hr b hx (lt_of_not_ge h)).trans (by norm_num)
    next =>
      have hp := peak_ge (score r d x) i
      obtain ⟨j, hj⟩ := peak_attains (score r b x)
      linarith [hz x, smooth_upper (score r b x), smooth_lower (score r d x), score_bound hr b x j]
  have he := integral_mono ((gain_env r ι).mono' (gain_meas r M i).aestronglyMeasurable
    (ae_of_all _ (gain_bound r M i))) ((smooth_int r d).sub (smooth_int r b)) H
  simp only [Pi.sub_apply] at he
  rw [integral_sub (smooth_int r d) (smooth_int r b)] at he
  exact (sub_nonneg.mp ((hg i).le.trans he)).trans (hc hd)

end TruthMines.Results.Quantization
