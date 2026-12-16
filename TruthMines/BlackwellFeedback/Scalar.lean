module

public import TruthMines.Sandglass.Edges
public import TruthMines.Sandglass.Tangent

/-!
# The sharp single-coordinate inequality at mask odds two

The entropy gap vanishes at zero and one half. In the interior
its derivative is the logarithm of a rational function. Subtracting
one from that function gives a numerator with just two roots.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical
open TruthMines.Sandglass

private def gap (x : ℝ) :=
  (1+2*x) * log (1+2*x) - x * log x + (1-x) * log (1-x) - 4*x*log 2

private def slope (x : ℝ) :=
  log ((1+2*x)^2) - log (16*x*(1-x))

private theorem cont : Continuous gap := by
  unfold gap
  exact (((continuous_mul_log.comp (by fun_prop : Continuous (fun x : ℝ ↦ 1+2*x))).sub
    continuous_mul_log).add
      (continuous_mul_log.comp (by fun_prop : Continuous (fun x : ℝ ↦ 1-x)))).sub (by fun_prop)

private theorem deriv_gap {x : ℝ} (h : 0 < x) (h' : x < 1) :
    HasDerivAt gap (slope x) x := by
  have ha := ((hasDerivAt_id' x).const_mul 2).const_add 1
  have hb := (hasDerivAt_id' x).const_sub 1
  have hc := ((hasDerivAt_id' x).const_mul 4).mul_const (log 2)
  have he := ((((hasDerivAt_mul_log (show 1+2*x ≠ 0 by positivity)).comp x ha).sub
    (hasDerivAt_mul_log h.ne')).add
      ((hasDerivAt_mul_log (sub_pos.mpr h').ne').comp x hb)).sub hc
  convert he using 1
  · rfl
  unfold slope
  rw [log_pow,log_mul (by positivity) (sub_pos.mpr h').ne',
    log_mul (by norm_num) h.ne',show (16:ℝ) = 2^4 by norm_num,log_pow]
  ring

private theorem signs {x : ℝ} (h : 0 < x) (h' : x < 1) :
    ((1-2*x)*(1-10*x) ≥ 0 → 0 ≤ slope x) ∧
    ((1-2*x)*(1-10*x) ≤ 0 → slope x ≤ 0) := by
  unfold slope
  constructor
  · intro hs
    exact sub_nonneg.mpr (log_le_log (mul_pos (by positivity) (sub_pos.mpr h')) (by linarith))
  · intro hs
    exact sub_nonpos.mpr (log_le_log (by positivity) (by linarith))

private theorem gap_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ gap x := by
  have h₀ : gap 0 = 0 := by simp [gap]
  have h₁ : gap (1/2) = 0 := by
    unfold gap
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,show (1:ℝ)+2*(1/2)=2 by norm_num]
    ring
  rcases le_total x (1/10) with h|h
  · have hm : MonotoneOn gap (Set.Icc 0 (1/10)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope)
        (convex_Icc ..) cont.continuousOn
      · rw [interior_Icc]
        exact fun _ ht ↦ (deriv_gap ht.1 (lt_trans ht.2 (by norm_num))).hasDerivWithinAt
      rw [interior_Icc]
      rintro y ⟨hl,hu⟩
      exact (signs hl (by linarith)).1 (mul_nonneg (by linarith) (by linarith))
    exact h₀.ge.trans (hm ⟨le_rfl,by norm_num⟩ ⟨hx,h⟩ hx)
  rcases le_total x (1/2) with k|k
  · have hm : AntitoneOn gap (Set.Icc (1/10) (1/2)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope)
        (convex_Icc ..) cont.continuousOn
      · rw [interior_Icc]
        exact fun _ ht ↦ (deriv_gap (lt_trans (by norm_num) ht.1)
          (lt_trans ht.2 (by norm_num))).hasDerivWithinAt
      rw [interior_Icc]
      rintro y ⟨hl,hu⟩
      exact (signs (x := y) (by linarith) (by linarith)).2
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    exact h₁.ge.trans (hm ⟨h,k⟩ ⟨by norm_num,le_rfl⟩ k)
  have hm : MonotoneOn gap (Set.Icc (1/2) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope)
      (convex_Icc ..) cont.continuousOn
    · rw [interior_Icc]
      exact fun _ ht ↦ (deriv_gap (lt_trans (by norm_num) ht.1) ht.2).hasDerivWithinAt
    rw [interior_Icc]
    rintro y ⟨hl,hu⟩
    exact (signs (by linarith) hu).1 (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  exact h₁.ge.trans (hm ⟨le_rfl,by norm_num⟩ ⟨k,hx'⟩ k)

theorem local_inequality {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    binEntropy x + 2*x*log 2 ≤ phi (2*x) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,phi,
    log_mul (by norm_num) hx.ne']
  have hh := gap_pos hx.le hx'
  unfold gap at hh
  linarith only [hh]


end TruthMines.BMC.Feedback
