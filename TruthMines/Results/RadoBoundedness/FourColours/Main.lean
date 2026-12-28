module

public import TruthMines.Results.RadoBoundedness.FourColours.Certificates

/-!
# No Non-Regular Equation with Coefficients up to 8 Is 4-Regular

Every homogeneous linear equation in three variables whose coefficients are non-zero, at most 8 in
absolute value, and fail Rado's condition has a 4-colouring of `ℕ` without a monochromatic positive
solution (`avoidsColoring_four_of_coeff_le_eight`).

`Certificates` proves this for the 187 equations `a x + b y = c z` with `1 ≤ a ≤ b ≤ 8`,
`1 ≤ c ≤ 8`, `gcd(a, b, c) = 1` and `a ≠ c`, `b ≠ c`, `a + b ≠ c`. This file reduces the general
case to that list: coefficients of one sign give no positive solution, a sign change and a
permutation bring the others to the form `a x + b y = c z` with positive `a`, `b`, `c`, and
`coverCheck` verifies that dividing by the greatest common divisor and sorting `a ≤ b` lands in
the list for all `8 ^ 3` positive triples that are not regular.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- The triple `(a, b, c)` with the common factor divided out and the first two sorted. -/
def normTriple (a b c : ℕ) : ℕ × ℕ × ℕ :=
  (min a b / Nat.gcd a (Nat.gcd b c), max a b / Nat.gcd a (Nat.gcd b c),
    c / Nat.gcd a (Nat.gcd b c))

/-- Every triple `1 ≤ a, b, c ≤ 8` with `a ≠ c`, `b ≠ c`, `a + b ≠ c` normalises into
`certTriples`. -/
def coverCheck : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun c =>
    decide (a = 0) || decide (b = 0) || decide (c = 0) || decide (a = c) || decide (b = c) ||
      decide (a + b = c) || decide (normTriple a b c ∈ certTriples)

theorem coverCheck_eq_true : coverCheck = true := by decide +kernel

theorem fourGood_of_le_eight {a b c : ℕ} (ha : 0 < a) (ha8 : a ≤ 8) (hb : 0 < b) (hb8 : b ≤ 8)
    (hc : 0 < c) (hc8 : c ≤ 8) (hac : a ≠ c) (hbc : b ≠ c) (habc : a + b ≠ c) :
    FourGood a b c := by
  have hmem : normTriple a b c ∈ certTriples := by
    have h := coverCheck_eq_true
    simp only [coverCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h a (by omega) b (by omega) c (by omega) with
      (((((h' | h') | h') | h') | h') | h') | h'
    all_goals first | exact h' | omega
  have hgood := certTriples_allFourGood _ hmem
  have hg : 0 < Nat.gcd a (Nat.gcd b c) := Nat.gcd_pos_of_pos_left _ ha
  have hga : Nat.gcd a (Nat.gcd b c) ∣ a := Nat.gcd_dvd_left _ _
  have hgb : Nat.gcd a (Nat.gcd b c) ∣ b :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgc : Nat.gcd a (Nat.gcd b c) ∣ c :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  simp only [normTriple] at hgood
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hgood
    exact fourGood_of_div hg hga hgb hgc hgood
  · rw [min_eq_right hab, max_eq_left hab] at hgood
    exact fourGood_swap (fourGood_of_div hg hgb hga hgc hgood)

/-- Two positive coefficients and one negative one. -/
private lemma avoidsThree_four_pos_pos_neg {a₁ a₂ a₃ : ℤ} (h₁ : 0 < a₁) (h₁' : a₁ ≤ 8)
    (h₂ : 0 < a₂) (h₂' : a₂ ≤ 8) (h₃ : a₃ < 0) (h₃' : -8 ≤ a₃) (h₁₃ : a₁ + a₃ ≠ 0)
    (h₂₃ : a₂ + a₃ ≠ 0) (h₁₂₃ : a₁ + a₂ + a₃ ≠ 0) : AvoidsThree a₁ a₂ a₃ 4 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, a₁ = (a : ℤ) := ⟨a₁.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a₂ = (b : ℤ) := ⟨a₂.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, a₃ = -(c : ℤ) := ⟨(-a₃).toNat, by omega⟩
  exact fourGood_of_le_eight (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem avoidsThree_four_of_abs_le_eight {a₁ a₂ a₃ : ℤ} (h : NonRadoThree a₁ a₂ a₃)
    (hb₁ : |a₁| ≤ 8) (hb₂ : |a₂| ≤ 8) (hb₃ : |a₃| ≤ 8) : AvoidsThree a₁ a₂ a₃ 4 := by
  obtain ⟨h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, h₁₂₃⟩ := h
  obtain ⟨l₁, u₁⟩ := abs_le.mp hb₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp hb₂
  obtain ⟨l₃, u₃⟩ := abs_le.mp hb₃
  rcases lt_or_gt_of_ne h₁ with s₁ | s₁ <;> rcases lt_or_gt_of_ne h₂ with s₂ | s₂ <;>
    rcases lt_or_gt_of_ne h₃ with s₃ | s₃
  · exact avoidsThree_neg (avoidsThree_mono (by norm_num)
      (avoidsThree_of_pos (by omega) (by omega) (by omega)))
  · exact avoidsThree_neg (avoidsThree_four_pos_pos_neg (a₁ := -a₁) (a₂ := -a₂) (a₃ := -a₃)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
  · exact avoidsThree_neg (avoidsThree_swap₂₃ (avoidsThree_four_pos_pos_neg (a₁ := -a₁)
      (a₂ := -a₃) (a₃ := -a₂) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)))
  · exact avoidsThree_swap₁₃ (avoidsThree_four_pos_pos_neg (a₁ := a₃) (a₂ := a₂) (a₃ := a₁)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
  · exact avoidsThree_neg (avoidsThree_swap₁₃ (avoidsThree_four_pos_pos_neg (a₁ := -a₃)
      (a₂ := -a₂) (a₃ := -a₁) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)))
  · exact avoidsThree_swap₂₃ (avoidsThree_four_pos_pos_neg (a₁ := a₁) (a₂ := a₃) (a₃ := a₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
  · exact avoidsThree_four_pos_pos_neg (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · exact avoidsThree_mono (by norm_num) (avoidsThree_of_pos s₁ s₂ s₃)

/-- **No non-regular equation with coefficients up to 8 is 4-regular.** Every three-variable
homogeneous linear equation with non-zero integer coefficients of absolute value at most 8 that
fail Rado's condition has a 4-colouring of `ℕ` without a monochromatic positive solution. -/
theorem avoidsColoring_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : AvoidsColoring a 4 :=
  avoidsColoring_of_avoidsThree (avoidsThree_four_of_abs_le_eight
    (nonRadoThree_of_not_radoCondition ha) (hb 0).2 (hb 1).2 (hb 2).2)

theorem minColours_le_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : minColours a ≤ 4 :=
  minColours_le_of_avoids (avoidsColoring_four_of_coeff_le_eight a hb ha)

end TruthMines.RadoBoundedness
