module

public import TruthMines.Results.WilsonWeakCoupling.Chord

/-!
# Integrable cost of normalizing a family of quaternionic interpolants
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

open Real

private def envelope (c x : ℝ) : ℝ := c / max (c/4) (2 * (1-x))

private theorem envelope_cont {c : ℝ} (hc : 0 < c) : Continuous (envelope c) :=
  continuous_const.div (continuous_const.max
    (continuous_const.mul (continuous_const.sub continuous_id)))
    fun _ => (lt_of_lt_of_le (by positivity : 0 < c/4) (le_max_left _ _)).ne'

private theorem envelope_integral {c : ℝ} (hc : 0 < c) (S : SUN 2) :
    (∫ R, envelope c (halfTrace (R * S⁻¹)) ∂sunHaar 2) ≤ 2 * c := by
  rw [integral_mul_right_eq_self (μ := sunHaar 2) (fun R => envelope c (halfTrace R)) S⁻¹,
    integral_halfTrace_sunHaar (envelope c) (envelope_cont hc)]
  have h (t : ℝ) : sin t ^ 2 * envelope c (cos t) ≤ c := by
    unfold envelope
    rw [← mul_div_assoc, div_le_iff₀
      (lt_of_lt_of_le (by positivity : 0 < c/4) (le_max_left _ _)), mul_comm]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply le_trans _ (le_max_right _ _)
    nlinarith [sin_sq_add_cos_sq t, sq_nonneg (1-cos t)]
  have hi : Continuous (fun t => sin t ^ 2 * envelope c (cos t)) :=
    (continuous_sin.pow 2).mul ((envelope_cont hc).comp continuous_cos)
  have he := intervalIntegral.integral_mono_on pi_pos.le
    (hi.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (continuous_const.intervalIntegrable _ _) fun t _ => h t
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 / π)).trans_eq ?_
  field_simp [pi_pos.ne']

/-- A single common quaternion can be used at all vertices. Cost
functions need no continuity at exceptional points of radial projection. -/
theorem choose_rotation {ι : Type*} [Fintype ι] (cost : ι → SUN 2 → ℝ)
    (budget : ι → ℝ) (hp : ∀ i, 0 < budget i) (hu : ∀ i R, cost i R ≤ 4)
    (hc : ∀ i, ∃ S, ∀ R, chord R S ^ 2 * cost i R ≤ budget i) :
    ∃ R, ∑ i, cost i R ≤ 2 * ∑ i, budget i := by
  choose S hS using hc
  let f (i : ι) (R : SUN 2) := envelope (budget i) (halfTrace (R * (S i)⁻¹))
  have hf (i) : Continuous (f i) := (envelope_cont (hp i)).comp
    (continuous_halfTrace.comp (continuous_id.mul continuous_const))
  have hm (i R) : cost i R ≤ f i R := by
    have hi := hp i
    unfold f envelope
    rw [← chord_sq, le_div_iff₀
      (lt_of_lt_of_le (by positivity : 0 < budget i / 4) (le_max_left _ _))]
    rcases le_total (chord R (S i)^2) (budget i / 4) with h|h
    · rw [max_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_right (hu i R) hi.le]
    · rw [max_eq_right h, mul_comm]
      exact hS i R
  obtain ⟨R,hR⟩ := exists_le_integral (intC (sunHaar 2)
    (continuous_finsetSum Finset.univ fun i _ => hf i))
  refine ⟨R,(Finset.sum_le_sum (fun i _ => hm i R)).trans (hR.trans ?_)⟩
  rw [integral_finsetSum _ (fun i _ => intC _ (hf i)), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => envelope_integral (hp i) (S i)

end TruthMines.WilsonWeakCoupling
