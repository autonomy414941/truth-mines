module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # The exact two-color tail compatibility inequality -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The sign convention used for zero tail heights and zero color scores. -/
noncomputable def signPlus (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem signPlus_bounds {x : ℝ} : -1 ≤ signPlus x ∧ signPlus x ≤ 1 := by
  unfold signPlus
  split <;> norm_num

/-- Equal colors force a strictly positive evaluation on the other
normalized direction, from the fixed tail constants. -/
theorem tail_eval_pos_of_same_color {H b b' s s' : ℝ}
    (hH : 27/80 ≤ H) (hb : |b| ≤ 1) (hs' : |s'| ≤ 35/16)
    (hwrong : s'*b' ≤ 0 → |s'| * (1+|b'|) ≤ 49/128)
    (hcolor : (0 ≤ b + (3/20 : ℝ)*signPlus s) ↔
      (0 ≤ b' + (3/20 : ℝ)*signPlus s')) : 0 < H + b*s' := by
  by_cases hnegative : b*s' < 0
  swap
  · linarith [le_of_not_gt hnegative]
  have hfinish (h : |b*s'| < (27/80 : ℝ)) : 0 < H+b*s' := by
    rw [abs_of_neg hnegative] at h
    linarith
  apply hfinish
  rw [abs_mul]
  by_cases hsmall : |b| ≤ 3/20
  · have hmul := mul_le_mul hsmall hs' (abs_nonneg s') (by norm_num : 0 ≤ (3/20 : ℝ))
    linarith
  · have hlarge := lt_of_not_ge hsmall
    have hother : 3/20 ≤ |b'| ∧ s'*b' ≤ 0 := by
      by_cases hb' : 0 ≤ b
      · rw [abs_of_nonneg hb'] at hlarge
        have hsNeg : s' < 0 := by
          by_contra! h
          linarith [mul_nonneg hb' h]
        have hcpos : 0 ≤ b + (3/20 : ℝ)*signPlus s := by
          have h := mul_le_mul_of_nonneg_left (signPlus_bounds (x := s)).1
            (by norm_num : 0 ≤ (3/20 : ℝ))
          linarith
        have hc' := hcolor.mp hcpos
        have hb'p : 3/20 ≤ b' := by
          simp [signPlus, not_le_of_gt hsNeg] at hc'
          linarith
        exact ⟨hb'p.trans (le_abs_self _),
          mul_nonpos_of_nonpos_of_nonneg hsNeg.le (by linarith)⟩
      · have hbNeg : b < 0 := lt_of_not_ge hb'
        rw [abs_of_neg hbNeg] at hlarge
        have hsPos : 0 < s' := by
          by_contra! h
          linarith [mul_nonneg_of_nonpos_of_nonpos hbNeg.le h]
        have hcneg : ¬ 0 ≤ b + (3/20 : ℝ)*signPlus s := by
          have h := mul_le_mul_of_nonneg_left (signPlus_bounds (x := s)).2
            (by norm_num : 0 ≤ (3/20 : ℝ))
          linarith
        have hc' : b' + (3/20 : ℝ)*signPlus s' < 0 := lt_of_not_ge (fun h => hcneg (hcolor.mpr h))
        have hb'n : b' < -(3/20 : ℝ) := by
          simp [signPlus, hsPos.le] at hc'
          linarith
        exact ⟨(show (3/20 : ℝ) ≤ -b' by linarith).trans (neg_le_abs _),
          mul_nonpos_of_nonneg_of_nonpos hsPos.le (by linarith)⟩
    have hw := hwrong hother.2
    have hsMul := mul_le_mul_of_nonneg_left (show (23/20 : ℝ) ≤ 1+|b'| by linarith [hother.1])
      (abs_nonneg s')
    have hp := mul_le_mul_of_nonneg_right hb (abs_nonneg s')
    linarith

end TruthMines.FewDistances.ThreeDistance64
