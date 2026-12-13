import TruthMines.AbcCounting.Interval

/-!
# Uniform counting even below the hit threshold

Use the least abc multiplier to remove the restriction that the defect
cap is nonnegative. This step will allow summation over large common
divisors when constructing a lower bound. Keeping an additive 1 in the
count for every divisor would be too expensive.
-/

open Real Finset TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace AbcCounting

def FullBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H Z : ℝ, 0 ≤ H →
    ∀ s : Finset RawTriple, (∀ t ∈ s, Admissible t ∧ log t.2.2 ≤ H ∧ defect t ≤ Z) →
    (#s : ℝ) ≤ C * exp (Z + ε * H)

lemma compensate (hABC : EffectiveBound) {δ H Z : ℝ} (hd : 0 < δ) (hH : 0 ≤ H)
    {t : RawTriple} (ht : Admissible t) (hc : log t.2.2 ≤ H) (hz : defect t ≤ Z) :
    exp (max Z 0) ≤ (1 + optimum δ) * exp (Z + δ * H) := by
  obtain ⟨_,ho,hm,_⟩ := hABC.optimal δ hd
  rcases le_total 0 Z with hZ | hZ
  · rw [max_eq_left hZ, exp_add]
    conv_lhs => rw [← mul_one (exp Z), ← one_mul (exp Z * 1)]
    exact mul_le_mul (le_add_of_nonneg_right ho.le)
      (mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (mul_nonneg hd.le hH)) (exp_pos _).le)
      (by positivity) (by positivity)
  have he : (t.2.2 : ℝ) ≤ optimum δ * (rad t : ℝ) ^ (1 + δ) := hm.1 _ _ _ ht
  have hr : 0 < (rad t : ℝ) := Nat.cast_pos.mpr (rad_pos _)
  have hl := log_le_log (Nat.cast_pos.mpr (sum_pos ht)) he
  rw [log_mul ho.ne' (rpow_pos_of_pos hr _).ne', log_rpow hr] at hl
  unfold defect at hz
  have h₁ : log (rad t) ≤ H := by linarith
  have h₂ : 0 ≤ log (optimum δ) + (Z + δ * H) := by
    linarith only [hl, hz, mul_le_mul_of_nonneg_left h₁ hd.le]
  rw [max_eq_right hZ, exp_zero]
  have h₃ := one_le_exp_iff.mpr h₂
  rw [exp_add, exp_log ho] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)

theorem DefectBound.transfer {ε : ℝ} (hu : DefectBound (ε / 2)) (hABC : EffectiveBound)
    (he : 0 < ε) :
    FullBound ε := by
  obtain ⟨C,hC,h⟩ := hu
  have hδ : 0 < ε / 2 := by positivity
  have hp := (hABC.optimal _ hδ).2.1
  refine ⟨C * (1 + optimum (ε / 2)), by positivity, ?_⟩
  intro H Z hH s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨t,ht⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨ha,hb,hc⟩ := hs t ht
  have hu' := compensate hABC hδ hH ha hb hc
  refine (h H (max Z 0) hH (le_max_right _ _) s (fun i hi =>
    ⟨(hs i hi).1,(hs i hi).2.1,(hs i hi).2.2.trans (le_max_left _ _)⟩)).trans ?_
  rw [exp_add (max _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' (exp_pos _).le) hC.le).trans ?_
  rw [show Z + ε * H = (Z + ε / 2 * H) + ε / 2 * H by ring, exp_add (Z + _)]
  exact le_of_eq (by ring)

lemma defect_iff {t : RawTriple} (ht : Admissible t) {A : ℝ} (hA : 0 < A) :
    defect t ≤ log A ↔ (rad t : ℝ) ≤ A * t.2.2 := by
  have hc : 0 < (t.2.2 : ℝ) := Nat.cast_pos.mpr (sum_pos ht)
  rw [defect, sub_le_iff_le_add, ← log_mul hA.ne' hc.ne',
    log_le_log_iff (Nat.cast_pos.mpr (rad_pos _)) (mul_pos hA hc)]

/-- A multiplicative version suitable for summing over divisors. -/
def RatioBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X A : ℝ, 1 ≤ X → 0 < A →
    ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ (t.2.2 : ℝ) ≤ X ∧ (rad t : ℝ) ≤ A * t.2.2) →
    (#s : ℝ) ≤ C * X ^ ε * A

theorem FullBound.ratios {ε : ℝ} (hu : FullBound ε) : RatioBound ε := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  intro X A hX hA s hs
  refine (h (log X) (log A) (log_nonneg hX) s (fun i hi => ?_)).trans ?_
  · obtain ⟨ha,hb,hc⟩ := hs i hi
    exact ⟨ha,log_le_log (Nat.cast_pos.mpr (sum_pos ha)) hb,(defect_iff ha hA).mpr hc⟩
  rw [exp_add, exp_log hA, Real.rpow_def_of_pos (zero_lt_one.trans_le hX), mul_comm ε]
  exact le_of_eq (by ring)

end AbcCounting
