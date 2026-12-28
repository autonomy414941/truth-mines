module

public import TruthMines.Results.FewDistances.ThreeDistance64.TailSupport

/-! # The small-epsilon tail envelopes at fixed rational constants -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- Either the local height bound or the cross-chord physical height
bound suffices for the common tail norm lower bound. -/
theorem small_tail_norm_and_slope_bounds {n s : ℝ}
    (hdiag : 1-3/32+|s|-(5/28)*max (35/32) |s|≤n)
    (hupper : n≤35/32+|s|)
    (hrange : |s|≤(33/23)*(35/32) ∨ |s|≤(2/3)*n) :
    |s|+5/8≤n ∧ |s|≤35/16 := by
  by_cases hs : |s|≤(33/23)*(35/32)
  · have hM : max (35/32:ℝ) |s|≤(33/23)*(35/32) := max_le (by norm_num) hs
    constructor
    · linarith only [hdiag,hM]
    · linarith only [hs]
  · have h := hrange.resolve_left hs
    constructor
    · linarith only [h,lt_of_not_ge hs]
    · linarith only [h,hupper]

/-- Any normer of a tail direction has positive horizontal evaluation
on the whole tail, with enough margin for either possible axial sign. -/
theorem small_tail_normer_horizontal_lower {n s a b w τ τ' : ℝ}
    (hn : |s|+5/8≤n) (he : n=a+τ*w+s*b)
    (hτ : |τ|≤3/16) (hτ' : |τ'|≤3/16)
    (ha : |a|≤1) (hb : |b|≤1) (hw : |w|≤1-|a|/2) :
    27/80≤a+τ'*w := by
  have hP := mul_le_mul hτ hw (abs_nonneg w) (by norm_num : (0:ℝ)≤3/16)
  have hP' : τ*w≤(3/16)*(1-|a|/2) := by
    have hh := le_abs_self (τ*w)
    rw [abs_mul] at hh
    exact hh.trans hP
  have hz : s*b≤|s| := by
    have hh := le_abs_self (s*b)
    rw [abs_mul] at hh
    exact hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg s))
  have habs := le_abs_self a
  have hA : 12/25≤a := by linarith only [hn,he,hP',hz,habs]
  have hOther := mul_le_mul hτ' hw (abs_nonneg w) (by norm_num : (0:ℝ)≤3/16)
  have hOther' : -((3/16)*(1-|a|/2))≤τ'*w := by
    have hh := neg_abs_le (τ'*w)
    rw [abs_mul] at hh
    linarith only [hh,hOther]
  linarith only [hA,hOther',habs]

/-- A normer with the opposite axial sign yields the stronger
forty-nine-over-one-twenty-eight slope estimate. -/
theorem small_tail_normer_opposite_sign {n s a b w τ : ℝ}
    (hn : |s|+5/8≤n) (he : n=a+τ*w+s*b)
    (hτ : |τ|≤3/16) (ha : |a|≤1) (hw : |w|≤1-|a|/2)
    (hdiag : 1-3/32+|s|-(5/28)*max (35/32) |s|≤n)
    (hsb : s*b≤0) :
    |s| * (1+|b|)≤49/128 := by
  have hP := mul_le_mul hτ hw (abs_nonneg w) (by norm_num : (0:ℝ)≤3/16)
  have hP' : τ*w≤(3/16)*(1-|a|/2) := by
    have hh := le_abs_self (τ*w)
    rw [abs_mul] at hh
    exact hh.trans hP
  have hSB : s*b= -(|s| * |b|) := by rw [← abs_mul,abs_of_nonpos hsb,neg_neg]
  have hap := le_abs_self a
  have hA : a≤1 := hap.trans ha
  have hEval : n≤35/32-|s| * |b| := by linarith only [hP',he,hSB,hap,hA]
  have hsT : |s|≤35/32 := by
    have hprod := mul_nonneg (abs_nonneg s) (abs_nonneg b)
    linarith only [hn,hEval,hprod]
  rw [max_eq_left hsT] at hdiag
  linarith only [hdiag,hEval]

end TruthMines.FewDistances.ThreeDistance64
