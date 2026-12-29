module

public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-! # Exact local apex array inequalities -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

private theorem select_nonpositive_with_other_nonneg (a : Fin 3 → ℝ)
    (ha : ∃ i, a i ≤ 0) (hneg : ∀ i j, i ≠ j → ¬ (a i < 0 ∧ a j < 0)) :
    ∃ i, a i ≤ 0 ∧ ∀ j, j ≠ i → 0 ≤ a j := by
  by_cases h : ∃ i, a i < 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i,hi.le,fun j hj => le_of_not_gt (fun hj' => hneg i j hj.symm ⟨hi,hj'⟩)⟩
  · obtain ⟨i,hi⟩ := ha
    exact ⟨i,hi,fun j _ => le_of_not_gt (fun hj => h ⟨j,hj⟩)⟩

/-- Choose the two nonpositive indices preferentially at genuine negatives,
retaining a third index where both arrays are nonnegative. -/
theorem exists_local_apex_indices (a b l : Fin 3 → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hl : ∀ i, 0 < l i)
    (he : ∀ i, β * a i + α * b i = l i)
    (ha : ∃ i, a i ≤ 0) (hb : ∃ i, b i ≤ 0)
    (hna : ∀ i j, i ≠ j → ¬ (a i < 0 ∧ a j < 0))
    (hnb : ∀ i j, i ≠ j → ¬ (b i < 0 ∧ b j < 0)) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i ≤ 0 ∧ b j ≤ 0 ∧ 0 ≤ a k ∧ 0 ≤ b k := by
  obtain ⟨i,hi,hi'⟩ := select_nonpositive_with_other_nonneg a ha hna
  obtain ⟨j,hj,hj'⟩ := select_nonpositive_with_other_nonneg b hb hnb
  have hij : i ≠ j := by
    intro hij
    subst j
    linarith [mul_nonpos_of_nonneg_of_nonpos hβ hi, mul_nonpos_of_nonneg_of_nonpos hα hj,
      he i, hl i]
  have hthird : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,hik,hjk⟩ := hthird i j
  exact ⟨i,j,k,hij,hik,hjk,hi,hj,hi' k hik.symm,hj' k hjk.symm⟩

/-- The two witness evaluations give both exact local height controls. -/
theorem local_height_from_apex_witnesses {α β l z x N : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hl : 0 < l) (hz : 0 ≤ z)
    (hab : α+β = 1) (hla : l ≤ α) (hlb : l ≤ β)
    (h₁ : 0 ≤ l - α * x / z) (h₂ : 0 ≤ l + β * x / z) (hz' : 0 < z)
    (hn₁ : (z/β)*(1-l)-x ≤ N) (hn₂ : (z/α)*(1-l)+x ≤ N) :
    z+|x| ≤ N ∧ min α β * |x| / l ≤ z := by
  have ht₁ : α*x ≤ l*z := (div_le_iff₀ hz').mp (by linarith)
  have ht₂ : -(β*x) ≤ l*z := by
    apply (div_le_iff₀ hz').mp
    rw [neg_div]
    linarith
  have hlowβ : z ≤ (z/β)*(1-l) := by
    calc
      z = (z/β)*β := (div_mul_cancel₀ _ hβ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hz hβ.le)
  have hlowα : z ≤ (z/α)*(1-l) := by
    calc
      z = (z/α)*α := (div_mul_cancel₀ _ hα.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hz hα.le)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact ⟨by linarith, (div_le_iff₀ hl).2
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans (by simpa [mul_comm] using ht₁))⟩
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    rw [abs_of_nonpos hx']
    have hb : β * (-x) ≤ z*l := by simpa [mul_neg, mul_comm] using ht₂
    exact ⟨by linarith, (div_le_iff₀ hl).2
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (neg_nonneg.mpr hx')).trans hb)⟩

end TruthMines.FewDistances.ThreeDistance64
