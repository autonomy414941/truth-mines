import TruthMines.SpinTransport.LightCone
import TruthMines.SpinTransport.RampWeight
import TruthMines.SpinTransport.SumRule

/-!
# Reading the signed moment from changes of ramp width

At positive time t take two sufficiently separated pairs of ramps of
widths l and L. Once both widths exceed the light cone, subtracting
the two variances gives twice (L−l) times the signed second moment,
up to an error at most a fixed constant times L. Only the exponentially
small part of the correlation outside the cone is taken in absolute value.
-/

open Filter Real
noncomputable section
namespace TruthMines.SpinTransport

/-- The spatial second moment of the bulk spin correlation, with both
directions counted and with signs preserved. -/
def signedMoment (t : ℝ) := ∑' d : ℕ, (d:ℝ)^2 * shell t d

variable {t : ℝ} {k l K L d : ℕ}

theorem signed_sum (ht : 0 ≤ t) :
    HasSum (fun d : ℕ => (d:ℝ)^2 * shell t d) (signedMoment t) := by
  apply Summable.hasSum
  apply Summable.of_abs
  simpa only [abs_mul, abs_pow, Nat.abs_cast] using shell_summable ht 2

private def tailTerm (d : ℕ) := 40 * ((d:ℝ)^2 * exp (-(1/4))^d)

def tailCost := ∑' d, tailTerm d

private lemma tail_sum : HasSum tailTerm tailCost := by
  have hh : ‖exp (-(1/4))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
    norm_num
  exact ((summable_pow_mul_geometric_of_norm_lt_one 2 hh).mul_left 40).hasSum

theorem tail_nonneg : 0 ≤ tailCost := by
  unfold tailCost tailTerm
  exact tsum_nonneg fun _ => by positivity

private lemma pointwise (ht : 0 < t) (h : 64*t ≤ l) (hw : l ≤ L)
    (hk : 2*l ≤ k) (hK : 2*L ≤ K) (d : ℕ) :
    |2 * ((weight K L 0 - weight K L d) * shell t d) -
      2 * ((weight k l 0 - weight k l d) * shell t d) -
      2 * ((L:ℝ)-l) * ((d:ℝ)^2 * shell t d)| ≤ L * tailTerm d := by
  rw [show 2 * ((weight K L 0 - weight K L d) * shell t d) -
      2 * ((weight k l 0 - weight k l d) * shell t d) -
      2 * ((L:ℝ)-l) * ((d:ℝ)^2 * shell t d) =
      2 * ((weight K L 0 - weight K L d) - (weight k l 0 - weight k l d) -
        ((L:ℝ)-l) * d^2) * shell t d by ring]
  unfold tailTerm
  rcases le_or_gt d l with hd | hd
  · rw [ramp_difference hd hw hk hK, sub_self, mul_zero, zero_mul, abs_zero]
    positivity
  obtain ⟨hl,hu⟩ := weight_cost k l d
  obtain ⟨hl',hu'⟩ := weight_cost K L d
  have hb : |2 * ((weight K L 0 - weight K L d) - (weight k l 0 - weight k l d) -
      ((L:ℝ)-l) * d^2)| ≤ 10*L*(d:ℝ)^2 := by
    have hc := mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ L by exact_mod_cast hw)
      (sq_nonneg (d:ℝ))
    have hn : 0 ≤ (l:ℝ)*d^2 := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul]
  exact (mul_le_mul hb (shell_cone ht (h.trans (by exact_mod_cast hd.le))) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem variance_difference (ht : 0 < t) (h : 64*t ≤ l) (hw : l ≤ L)
    (hk : 2*l ≤ k) (hK : 2*L ≤ K) :
    |variance t K L - variance t k l - 2*((L:ℝ)-l)*signedMoment t| ≤ L*tailCost := by
  have hs := ((variance_formula ht K L).sub (variance_formula ht k l)).sub
    ((signed_sum ht.le).mul_left (2*((L:ℝ)-l)))
  have hb := tail_sum.mul_left (L:ℝ)
  exact abs_le.mpr ⟨hasSum_le (fun d => (abs_le.mp (pointwise ht h hw hk hK d)).1) hb.neg hs,
    hasSum_le (fun d => (abs_le.mp (pointwise ht h hw hk hK d)).2) hs hb⟩

theorem variance_ballistic (ht : 0 < t) (k l : ℕ) :
    0 ≤ variance t k l ∧ variance t k l ≤ 16*t^2*l := by
  have he := variance_limit ht.le 0 k l Axis.z
  refine ⟨ge_of_tendsto he (.of_forall fun _ => sq_nonneg _), le_of_tendsto he ?_⟩
  filter_upwards [eventually_ge_atTop (k+l+1)] with N hN
  refine (pow_le_pow_left₀ (size_nn _) (box_step_size Axis.z
    (by omega : N+0+k+l < 3*N) ht) 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem signed_ballistic (ht : 0 < t) : signedMoment t ≤ 16*t^2 + tailCost := by
  obtain ⟨l,hl⟩ := exists_nat_gt (64*t)
  have hc : 0 < (l:ℝ) := by linarith
  have he := (abs_le.mp (variance_difference ht hl.le (show l ≤ 2*l by omega)
    le_rfl le_rfl)).1
  have hv := (variance_ballistic ht (2*(2*l)) (2*l)).2
  push_cast at he hv
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [he, hv, (variance_ballistic ht (2*l) l).1]

end TruthMines.SpinTransport
