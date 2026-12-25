module

public import TruthMines.Results.GeneralizedSidon.Templates

/-!
# Additional finite templates

Three explicit witnesses improve even on the four-block formula. To verify
each sum, count possible first coordinates in the witness.
-/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.Results.GeneralizedSidon
open Finset

private theorem check_sums {A : Finset ℕ} {w g : ℕ} (hw : ∀ a ∈ A, a < w)
    (h : ∀ s ∈ range (2*w), (A.filter fun a => a ≤ s ∧ s - a ∈ A).card ≤ g) :
    ∀ s, reps A A s ≤ g := by
  intro s
  by_cases hs : s < 2*w
  · apply le_trans _ (h s (mem_range.mpr hs))
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hm,he⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      change x + y = s at he
      exact mem_filter.mpr ⟨hx, by change x ≤ s; omega,
        by change s - x ∈ A; rwa [show s - x = y by omega]⟩
    · rintro ⟨x,y⟩ hxy ⟨z,t⟩ hzt he
      have h₁ : x + y = s := (mem_filter.mp hxy).2
      have h₂ : z + t = s := (mem_filter.mp hzt).2
      change x = z at he
      exact Prod.ext he (show y = t by omega)
  · unfold reps
    rw [filter_eq_empty_iff.mpr, card_empty]
    · exact Nat.zero_le _
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have := hw x hx
      have := hw y hy
      change x + y ≠ s
      omega

set_option maxHeartbeats 800000 in
theorem template_12_aux :
    ∃ A : Finset ℕ, A.card = 26 ∧ (∀ x ∈ A, x < 46) ∧ (∀ s, reps A A s ≤ 12) ∧
      (size 12)^2 * 46 < A.card^2 * width 12 := by
  let A : Finset ℕ := {0,1,2,4,5,14,15,16,17,18,21,26,30,32,33,34,35,36,37,38,39,40,41,43,44,45}
  have hw : ∀ a ∈ A, a < 46 := by decide +kernel
  exact ⟨A, by decide +kernel, hw, check_sums hw (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 800000 in
theorem template_14_aux :
    ∃ A : Finset ℕ, A.card = 29 ∧ (∀ x ∈ A, x < 49) ∧ (∀ s, reps A A s ≤ 14) ∧
      (size 14)^2 * 49 < A.card^2 * width 14 := by
  let A : Finset ℕ := {0,1,2,5,7,9,10,11,12,13,15,16,18,19,20,21,22,24,25,27,
    40,41,42,43,44,45,46,47,48}
  have hw : ∀ a ∈ A, a < 49 := by decide +kernel
  exact ⟨A, by decide +kernel, hw, check_sums hw (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 800000 in
theorem template_16_aux :
    ∃ A : Finset ℕ, A.card = 32 ∧ (∀ x ∈ A, x < 52) ∧ (∀ s, reps A A s ≤ 16) ∧
      (size 16)^2 * 52 < A.card^2 * width 16 := by
  let A : Finset ℕ := {0,1,2,4,6,7,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25,
    29,35,37,43,45,46,47,48,49,50,51}
  have hw : ∀ a ∈ A, a < 52 := by decide +kernel
  exact ⟨A, by decide +kernel, hw, check_sums hw (by decide +kernel), by decide +kernel⟩

/-- The extra small witnesses extend the uniform even-budget bound down to 12. -/
theorem even_template {g : ℕ} (hg : 12 ≤ g) (he : g % 2 = 0) :
    ∃ w : ℕ, 0 < w ∧ ∃ A : Finset ℕ, (∀ a ∈ A, a < w) ∧ (∀ s, reps A A s ≤ g) ∧
      169 * g * w ≤ 138 * A.card^2 := by
  rcases (show g = 12 ∨ g = 14 ∨ g = 16 ∨ 18 ≤ g by omega) with rfl | rfl | rfl | h
  · obtain ⟨A,ha,hw,hr,_⟩ := template_12_aux
    exact ⟨46, by decide, A, hw, hr, by rw [ha]; decide⟩
  · obtain ⟨A,ha,hw,hr,_⟩ := template_14_aux
    exact ⟨49, by decide, A, hw, hr, by rw [ha]; decide⟩
  · obtain ⟨A,ha,hw,hr,_⟩ := template_16_aux
    exact ⟨52, by decide, A, hw, hr, by rw [ha]; decide⟩
  · obtain ⟨A,ha,hw,hr⟩ := template_aux g (by omega)
    have hpos : 0 < width g := by unfold width; split_ifs <;> omega
    refine ⟨width g, hpos, A, hw, hr, ?_⟩
    rw [ha, Nat.mul_assoc]
    have hb := (uniform_ratio h).2 he
    rw [Nat.mul_assoc] at hb
    omega

end TruthMines.Results.GeneralizedSidon
