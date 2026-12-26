module

public import TruthMines.Results.Quantization.Averages
public import TruthMines.Results.Quantization.Smoothing

/-!
# Smoothed and unsmoothed Gaussian objectives
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
theorem score_bound {r : ℝ} (hr : 0 < r) (c : ι → E) (x : E) (i : ι) :
    score r c x i ≤ ‖x‖^2 / (2*r) := by
  rw [le_div_iff₀ (by positivity)]
  unfold score
  nlinarith [sq_nonneg (r * ‖c i‖ - ‖x‖),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm (c i) x)) hr.le]

omit [DecidableEq ι] in
theorem score_envelope (r : ℝ) (c : ι → E) (x : E) (i : ι) {M : ℝ} (hc : ‖c‖ ≤ M) :
    |score r c x i| ≤ M * ‖x‖ + |r| * M^2 / 2 := by
  have hh := (norm_le_pi_norm c i).trans hc
  unfold score
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖c i‖), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
    (by gcongr)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem norm_sq_int : Integrable (fun x : E => ‖x‖^2) γ :=
  (memLp_two_iff_integrable_sq_norm (by fun_prop : AEStronglyMeasurable (id : E → E) γ)).mp
    IsGaussian.memLp_two_id

variable [Nonempty ι]

def objective (r : ℝ) (c : ι → E) :=
  ∫ x, smooth (score r c x) ∂γ

def value (c : ι → E) :=
  ∫ x, peak (score 1 c x) ∂γ

private def allowance (ι : Type*) [Fintype ι] : ℝ :=
  Fintype.card ι + (Fintype.card ι:ℝ)^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
private theorem peak_bound (r : ℝ) (c : ι → E) (x : E) {M : ℝ} (hc : ‖c‖ ≤ M) :
    ‖peak (score r c x)‖ ≤ M * ‖x‖ + |r| * M^2 / 2 := by
  obtain ⟨i, hi⟩ := peak_attains (score r c x)
  rw [Real.norm_eq_abs, hi]
  exact score_envelope r c x i hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_bound (r : ℝ) (c : ι → E) (x : E) {M : ℝ} (hc : ‖c‖ ≤ M) :
    ‖smooth (score r c x)‖ ≤ M * ‖x‖ + |r| * M^2 / 2 + allowance ι := by
  have h := peak_bound r c x hc
  rw [Real.norm_eq_abs, abs_le] at h ⊢
  unfold allowance
  constructor
  · linarith [smooth_lower (score r c x), sq_nonneg (Fintype.card ι:ℝ)]
  · linarith [smooth_upper (score r c x), Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

private theorem envelope_int (r M : ℝ) :
    Integrable (fun x : E => M * ‖x‖ + |r| * M^2 / 2) γ :=
  (IsGaussian.integrable_fun_id.norm.const_mul M).fun_add (integrable_const _)

theorem peak_int (r : ℝ) (c : ι → E) :
    Integrable (fun x => peak (score r c x)) γ :=
  (envelope_int r ‖c‖).mono' (continuous_peak.comp (continuous_score r c)).aestronglyMeasurable
    (ae_of_all _ fun x => peak_bound _ _ x le_rfl)

theorem smooth_int (r : ℝ) (c : ι → E) :
    Integrable (fun x => smooth (score r c x)) γ :=
  ((envelope_int r ‖c‖).fun_add (integrable_const (allowance ι))).mono'
    (continuous_smooth.comp (continuous_score r c)).aestronglyMeasurable
    (ae_of_all _ fun x => smooth_bound _ _ x le_rfl)

theorem objective_cont (r : ℝ) : Continuous (objective (ι := ι) (E := E) r) := by
  rw [continuous_iff_continuousAt]
  intro c
  apply continuousAt_of_dominated (F := fun b x => smooth (score r b x)) _ _
    ((envelope_int r (‖c‖+1)).fun_add (integrable_const (allowance ι))) _
  · exact Eventually.of_forall fun b => (smooth_int r b).aestronglyMeasurable
  · filter_upwards [continuousAt_id.norm (gt_mem_nhds (lt_add_one ‖c‖))] with b hb
    exact ae_of_all _ fun x => smooth_bound _ _ x hb.le
  · apply ae_of_all
    intro x
    apply continuous_smooth.continuousAt.comp
    apply Continuous.continuousAt
    apply continuous_pi
    intro i
    unfold score
    fun_prop

end TruthMines.Results.Quantization
