module

public import TruthMines.Results.CancellativeStability.Tilt

/-!
# An estimate on one rate

Charge the first direction above its symmetric allowance against
one of the two scalar losses and a linear function of the two
deviations from one half.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass

private def err (x : ℝ) :=
  2*x*(1-2*x)*log 2 - 2*binEntropy x + phi (2*x)

private theorem deriv {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt err (2*tilt x) x := by
  have ha := (hasDerivAt_id' x).const_mul 2
  have hb := ((ha.mul (ha.const_sub 1)).mul_const (log 2)).sub
    ((hasDerivAt_binEntropy hx.ne' hu.ne).const_mul 2)
  convert hb.add (phi_deriv hx) using 1
  · rfl
  unfold tilt
  rw [log_mul (by norm_num) hx.ne']
  ring

private theorem err_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : 0 ≤ err x := by
  have hc : Continuous err := ((show Continuous (fun x : ℝ ↦ 2*x*(1-2*x)*log 2) by
    fun_prop).sub (continuous_const.mul binEntropy_continuous)).add
      (continuous_phi.comp (by fun_prop : Continuous (fun x : ℝ ↦ 2*x)))
  rcases le_total x (1/4) with h|h
  · have hm : MonotoneOn err (Set.Icc 0 (1/4)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ 2*tilt x)
        (convex_Icc ..) hc.continuousOn
      · rw [interior_Icc]
        exact fun _ hh ↦ (deriv hh.1 (lt_trans hh.2 (by norm_num))).hasDerivWithinAt
      rw [interior_Icc]
      exact fun _ hh ↦ mul_nonneg (by norm_num) (tilt_pos hh.1.le hh.2.le)
    exact (show 0 ≤ err 0 by simp [err]).trans (hm ⟨le_rfl,by norm_num⟩ ⟨hx,h⟩ hx)
  have hm : AntitoneOn err (Set.Icc (1/4) (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ 2*tilt x)
      (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      exact fun _ hh ↦ (deriv (lt_trans (by norm_num) hh.1)
        (lt_trans hh.2 (by norm_num))).hasDerivWithinAt
    rw [interior_Icc]
    exact fun _ hh ↦ mul_nonpos_of_nonneg_of_nonpos (by norm_num) (tilt_neg hh.1.le hh.2.le)
  have hh : err (1/2) = 0 := by
    rw [err,show (2:ℝ)*(1/2)=1 by norm_num,phi,one_add_one_eq_two,log_one,one_div,
      binEntropy_two_inv]
    ring
  exact hh.ge.trans (hm ⟨h,hu⟩ ⟨by norm_num,le_rfl⟩ hu)

theorem loss_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ gap x :=
  le_trans (by positivity) (remainder hx hu)

theorem credit {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    binEntropy x ≤ 2*x*log 2 + gap x + 2*x*log 2*|1-2*x| := by
  rcases le_total x (1/2) with h|h
  · have ht := err_nonneg hx h
    unfold gap
    unfold err at ht
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-2*x)]
    linarith only [ht]
  have hp : 0 < log 2 := by linarith only [low_two]
  linarith only [binEntropy_le_log_two (p := x),loss_nonneg hx hu,
    mul_le_mul_of_nonneg_right h hp.le,show 0 ≤ 2*x*log 2*|1-2*x| by positivity]

def oneWay (a b : ℝ) := b*binEntropy a - a*phi (2*b) + 2*a*b*log 2

theorem directional {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    oneWay a b ≤ b*gap a + 2*a*b*log 2*(|1-2*a|+|1-2*b|) := by
  unfold oneWay
  have hp : 0 < log 2 := by linarith only [low_two]
  linarith only [mul_le_mul_of_nonneg_left (credit ha ha') hb,
    mul_le_mul_of_nonneg_left (phi_lower hb hb') ha,
    mul_le_mul_of_nonneg_left (neg_le_abs (1-2*b)) (show (0:ℝ) ≤ 2*a*b*log 2 by positivity)]


end TruthMines.Cancellative.Stability
