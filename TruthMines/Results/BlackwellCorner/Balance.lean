module

public import TruthMines.Results.BlackwellCorner.Achieve
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Paying for rare forward information

Set d = p (1 + q/4), where q = 1/(2m+1) is the probability of the
exceptional pair. Its log(m+1) term offsets the loss from decreasing the
opening probability from d to p. The remaining gain comes from the
ordinary pairs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical

open Pairs
open TruthMines.Core.InformationTheory

theorem entropy_formula (x : ℝ) :
    binEntropy x = -x * log x - (1-x) * log (1-x) :=
  binEntropy_eq_neg_mul_log x

theorem cross {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [log_div hb.ne' ha.ne',mul_sub a (b/a) 1,mul_one,mul_div_cancel₀ _ ha.ne'] at hh

theorem entropy_upper {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    binEntropy a ≤ -a*log b - (1-a)*log (1-b) :=
  binEntropy_le_cross ha.le ha'.le hb hb'

theorem entropy_move {p d : ℝ} (hp : 0 < p) (h : p ≤ d) (hd : d < 1) :
    binEntropy d ≤ binEntropy p + (d-p)*(-log p) := by
  have hu : p < 1 := h.trans_lt hd
  refine (entropy_upper (hp.trans_le h) hd hp hu).trans ?_
  rw [entropy_formula]
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
    (log_nonpos (by linarith : 0 ≤ 1-p) (by linarith))]

theorem entropy_small {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    binEntropy (x^2) ≤ x * (2 * negMulLog x + x) := by
  have hh := negMulLog_le_one_sub_self (show 0 ≤ 1-x^2 by nlinarith)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  apply le_trans (add_le_add le_rfl hh)
  simp only [negMulLog_def,log_pow]
  push_cast
  linarith

private theorem residue {p m : ℝ} (hp : 0 < p) (hm : 0 < m)
    (h : 1 ≤ (m+1)^2*p) :
    (-log p)/2 + m/(m+1) ≤ ent m 1 := by
  have hp' : 0 < m+1 := by linarith
  have hl := log_nonneg h
  rw [log_mul (by positivity) hp.ne',log_pow] at hl
  push_cast at hl
  have hb : 1/(m+1) ≤ log (m+1) - log m := by
    rw [div_le_iff₀ hp']
    linarith [cross hp' hm]
  rw [ent,log_one]
  linarith [mul_le_mul_of_nonneg_left hb hm.le,show m * (1/(m+1)) = m/(m+1) by ring]

theorem extra_forward {p d m q : ℝ} (hp : 0 < p) (hd : d < 1) (hm : 0 < m)
    (hq : q = 1/(2*m+1)) (h : d = p * (1+q/4)) (hh : 1 ≤ (m+1)^2*p) :
    binEntropy d/2 + p/4*q*(m/(m+1)) ≤ sent p m := by
  have hq' : 0 < q := by rw [hq]; positivity
  have he := entropy_move hp (show p ≤ d by nlinarith) hd
  have ha := mul_le_mul_of_nonneg_left (residue hp hm hh) (show 0 ≤ p/4*q by positivity)
  have hc : ahead m = q * ent m 1 := by rw [ahead,hq]; ring
  rw [sent,hc]
  linarith [congrArg (fun z ↦ z * log p) h]

theorem extra_reverse {p d m q : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hq : q = 1/(2*m+1)) (hm : 0 < m) (h : d = p * (1+q/4)) :
    (1+p/4)*((1-d)*log 2) ≤ received p m := by
  have he : back m = (1-q)*log 2 := by rw [back,hq]; field_simp; ring
  rw [received,he]
  have hh : (1+p/4)*(1-d) ≤ (1-p)+p/4*(1-q) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh ln2_pos.le]

end TruthMines.BMC.Corner
