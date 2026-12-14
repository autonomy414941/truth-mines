import TruthMines.CubicSurfaces.Moments

/-! # Energy bounds for large residue classes -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {α β : Type} {s : Finset α} {t : Finset β} {P Q L : ℕ}

def large (s : Finset α) (t : Finset β) (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (L : ℕ) := t.filter (fun y => #s ≤ L * #{x ∈ s | r x y})

lemma large_mass (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (ht : #t ≤ P*Q) (hs : ∀ x ∈ s, P ≤ 2 * #{y ∈ t | r x y})
    (hl : 4*Q ≤ L) (hq : 0 < Q) :
    P * #s ≤ 4 * ∑ y ∈ large s t r L, #{x ∈ s | r x y} := by
  let f (y : β) := #{x ∈ s | r x y}
  let l := large s t r L
  have he : P*#s ≤ 2 * ∑ y ∈ t, f y := by
    dsimp [f]
    rw [first_moment, mul_sum]
    simpa [mul_comm] using sum_le_sum hs
  have hlt : l ⊆ t := filter_subset _ _
  have low : 4 * (∑ y ∈ t \ l, f y) ≤ P * #s := by
    apply le_of_mul_le_mul_left _ hq
    calc
      _ = ∑ y ∈ t \ l, 4*Q*f y := by rw [← mul_assoc, mul_comm Q, mul_sum]
      _ ≤ ∑ _ ∈ t \ l, #s := by
        refine sum_le_sum fun y hy => ?_
        have hh := mem_sdiff.mp hy
        have hn : ¬ #s ≤ L * f y := fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
        exact (Nat.mul_le_mul_right _ hl).trans (lt_of_not_ge hn).le
      _ ≤ Q*(P*#s) := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
        rw [← mul_assoc, mul_comm Q]
        exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans ht)
  rw [← sum_sdiff hlt] at he
  change _ ≤ 4 * ∑ y ∈ l, f y
  omega

lemma large_energy (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (ht : #t ≤ P*Q) (hs : ∀ x ∈ s, P ≤ 2 * #{y ∈ t | r x y})
    (hl : 4*Q ≤ L) (hq : 0 < Q) (hp : 0 < P) :
    P * (#s)^2 ≤ 16 * Q * ∑ y ∈ large s t r L, (#{x ∈ s | r x y})^2 := by
  have he := large_mass r ht hs hl hq
  have hc := cauchy_nat (large s t r L) (fun y => #{x ∈ s | r x y})
  have hs' : #(large s t r L) ≤ P*Q := (card_le_card (filter_subset _ _)).trans ht
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (P * #s)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left he 2
    _ = 16 * (∑ y ∈ large s t r L, #{x ∈ s | r x y})^2 := by rw [mul_pow]; rfl
    _ ≤ 16 * (P*Q * ∑ y ∈ large s t r L, (#{x ∈ s | r x y})^2) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hs'))
    _ = _ := by ring

/-- Count coincidences only inside the specified subset. -/
lemma collisions (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    {C : ℕ} (hd : ∀ x ∈ s, #{y ∈ t | r x y} ≤ P)
    (hc : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → #{y ∈ t | r x y ∧ r z y} ≤ C)
    (u : Finset α) (hu : u ⊆ s) :
    ∑ y ∈ t, (#{x ∈ u | r x y})^2 ≤ #u * P + (#u)^2*C := by
  rw [second_moment]
  have h := diagonal_sum u (fun x z => #{y ∈ t | r x y ∧ r z y}) (fun _ => P)
    (fun x hx => by simpa using hd x (hu hx)) (fun x hx z hz => hc x (hu hx) z (hu hz))
  simpa using h

end CubicSurfaces
