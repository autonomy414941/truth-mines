module

public import TruthMines.Results.BlackwellSharp.Approximate
public import TruthMines.Results.BlackwellSharp.Parameters

/-!
# Balance of directional rates

Write d = x². Reduce the opening silence probability just enough to
pay for the exceptional rows. The leading log(1/x) from the forced
actions cancels the entropy cost of reducing the opening probability.
The linear term left in the forward gain gives the full coefficient.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel (ln2_pos)
open scoped Classical

def boost (q β x : ℝ) := β*q/(1+q*x)

def factor (q β x : ℝ) := 1 + boost q β x * x

def silence (q β x : ℝ) := x^2 / factor q β x

def correction (q β x : ℝ) :=
  (boost q β x * (1 - log (factor q β x) / 2) - β*(2*negMulLog x + x)/2) /
    (factor q β x * (1+silence q β x*β))

variable {q x β p : ℝ}

theorem factor_one (hq : 0 < q) (hb : 0 < β) (hx : 0 < x) : 1 ≤ factor q β x :=
  le_add_of_nonneg_right (by unfold boost; positivity)

private theorem row_lower (hx : 0 < x) :
    x*(1-log x) ≤ ent 1 x := by
  have hh := cross (show 0 < 1+x by positivity) one_pos
  rw [ent,log_one]
  rw [log_one] at hh
  linarith

private theorem forward (hq : 0 < q) (hb : 0 < β) (hx : 0 < x) (hu : x < 1)
    (hp : 0 < p) (hp' : p ≤ x^2) (he : p * factor q β x = x^2) :
    binEntropy (x^2)/2 + p*boost q β x*x*(1-log (factor q β x)/2) ≤ send q β p x := by
  have hf : 0 < factor q β x := zero_lt_one.trans_le (factor_one hq hb hx)
  have hc : log p = 2*log x - log (factor q β x) := by
    have hh := congrArg log he
    rw [log_mul hp.ne' hf.ne',log_pow] at hh
    push_cast at hh
    linarith
  have ha : x^2-p = p*boost q β x*x := by unfold factor at he; linarith
  have hm := entropy_move hp hp' (by nlinarith)
  rw [hc,ha] at hm
  have hg : p*boost q β x*(x*(1-log x)) ≤ p*β*front q x := by
    rw [show p*β*front q x = p*boost q β x*ent 1 x by unfold boost front; ring]
    exact mul_le_mul_of_nonneg_left (row_lower hx) (by unfold boost; positivity)
  unfold send
  linarith

theorem balance_forward (hq : 0 < q) (hb : 0 < β) (hx : 0 < x) (hu : x < 1)
    (hp : 0 < p) (hp' : p ≤ x^2) (he : p * factor q β x = x^2)
    (hs : silence q β x = p) :
    (1+p*β) * (binEntropy (x^2)/2 + x^2*x*correction q β x) ≤ send q β p x := by
  have hf : 0 < factor q β x := zero_lt_one.trans_le (factor_one hq hb hx)
  have hw : (1+p*β) * (x^2*x*correction q β x) =
      p*x*(boost q β x * (1 - log (factor q β x)/2) - β*(2*negMulLog x+x)/2) := by
    rw [correction,hs,← he]
    field_simp
  rw [mul_add,hw]
  linarith [forward hq hb hx hu hp hp' he,
    mul_le_mul_of_nonneg_left (entropy_small hx hu) (show 0 ≤ p*β by positivity)]

theorem balance_reverse (hq : 0 < q) (hb : 0 < β) (hx : 0 < x) (hp : 0 < p)
    (he : p * factor q β x = x^2) :
    (1+p*β) * ((1-x^2)*log 2) ≤ receive q β p x := by
  have h₀ : receive q β p x = (1 + p*β - p*factor q β x)*log 2 := by
    unfold receive factor boost backRate
    field_simp
    ring
  rw [h₀,he]
  have := ln2_pos
  linarith [show 0 < p*β*x^2*log 2 by positivity]

theorem achieved_square {d : ℝ} (h : Scheme q β d)
    (hq : 0 < q) (hb : 0 < β) (hd : 0 < d) (hx : 0 < x) (hu : x < 1) (hf : d*x^2 < 1) :
    Rates (binEntropy (x^2)/2 + x^2*x*correction q β x) ((1-x^2)*log 2) 1 := by
  let p := silence q β x
  have hh := factor_one hq hb hx
  have hs : 0 < factor q β x := zero_lt_one.trans_le hh
  have hp : 0 < p := div_pos (by positivity) hs
  have he : p * factor q β x = x^2 := div_mul_cancel₀ _ hs.ne'
  have hp' : p ≤ x^2 := (le_mul_of_one_le_right hp.le hh).trans_eq he
  have hr := h.rates hq hb.le hd hp (hp'.trans_lt (by nlinarith))
    ((mul_le_mul_of_nonneg_left hp' hd.le).trans_lt hf) hx hu
  have ht : 0 < 1+p*β := by positivity
  have hv := (hr.mono (balance_forward hq hb hx hu hp hp' he rfl)
    (balance_reverse hq hb hx hp he) le_rfl).scale (inv_pos.mpr ht)
  rw [inv_mul_cancel_left₀ ht.ne',inv_mul_cancel_left₀ ht.ne',inv_mul_cancel₀ ht.ne'] at hv
  exact hv

end TruthMines.BMC.Corner.Sharp
