module

public import TruthMines.Results.RationalTwists.Binary

/-!
# Counting by finite subsets

This lets us combine estimates before choosing representatives or
truncating the heights of the solutions.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {α β : Type} {P Q : α → Prop} {A B : ℝ}

def Bound (P : α → Prop) (A : ℝ) :=
  ∀ s : Finset α, (∀ x ∈ s, P x) → (#s : ℝ) ≤ A

lemma Bound.weaken (h : Bound P A) (he : A ≤ B) : Bound P B :=
  fun s hs => (h s hs).trans he

lemma Bound.mono (h : Bound P A) (he : ∀ x, Q x → P x) : Bound Q A :=
  fun s hs => h s (fun x hx => he x (hs x hx))

lemma Bound.of_subset {s : Finset α} (hs : ∀ x, P x → x ∈ s) (h : (#s : ℝ) ≤ A) : Bound P A :=
  fun _ hu => (Nat.cast_le.mpr (card_le_card fun x hx => hs x (hu x hx))).trans h

lemma Bound.or (h : Bound P A) (k : Bound Q B) : Bound (fun x => P x ∨ Q x) (A+B) := by
  intro s hs
  have hh := h (s.filter P) (fun _ hx => (mem_filter.mp hx).2)
  have hk := k (s.filter fun x => ¬P x) (fun x hx =>
    (hs x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  exact add_le_add hh hk

lemma Bound.union {t : Finset β} {R : β → α → Prop} {w : β → ℝ}
    (h : ∀ i ∈ t, Bound (R i) (w i)) :
    Bound (fun x => ∃ i ∈ t, R i x) (∑ i ∈ t, w i) := by
  intro s hs
  have hi : s ⊆ t.biUnion (fun i => s.filter (R i)) := by
    intro x hx
    obtain ⟨i,hi,hr⟩ := hs x hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hr⟩⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hi).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  exact sum_le_sum fun i hi => h i hi _ (fun x hx => (mem_filter.mp hx).2)

lemma Bound.uniform {t : Finset β} {R : β → α → Prop} (h : ∀ i ∈ t, Bound (R i) A) :
    Bound (fun x => ∃ i ∈ t, R i x) (#t * A) := by
  simpa only [sum_const,nsmul_eq_mul] using Bound.union (w := fun _ => A) h

lemma eventually_linear (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C * X ≤ ε * X^2 := by
  filter_upwards [eventually_ge_atTop (C/ε),eventually_ge_atTop 0] with X hX hp
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' he).mp hX) hp

lemma eventually_constant (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C ≤ ε * X^2 := by
  filter_upwards [eventually_linear |C| he,eventually_ge_atTop 1] with X hx hX
  exact (le_abs_self C).trans ((le_mul_of_one_le_right (abs_nonneg _) hX).trans hx)

end RationalTwists
