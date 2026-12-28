module

public import TruthMines.Results.RationalTwists.Sizes
public import TruthMines.Results.IntegralTwists.Dyadic

/-!
# Finite coverings and dyadic decompositions
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open IntegralTwists

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {A B : ℝ}

lemma Bound.map [Nonempty α] (h : Bound P A) (f : α → β) :
    Bound (fun y => ∃ x, P x ∧ f x = y) A := by
  intro s hs
  choose! g hg he using hs
  have hi : Set.InjOn g ↑s := by
    intro x hx y hy hxy
    rw [← he x hx,← he y hy,hxy]
  rw [← card_image_of_injOn hi]
  apply h
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hg y hy

lemma Bound.index [Nonempty α] (h : Bound P A) {R : α → β → Prop}
    (hb : 0 ≤ B) (k : ∀ i, P i → Bound (R i) B) :
    Bound (fun y => ∃ i, P i ∧ R i y) (A*B) := by
  intro s hs
  choose! g hg he using hs
  have hi : (#(s.image g) : ℝ) ≤ A := by
    apply h
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact hg _ hy
  apply le_trans _ (mul_le_mul_of_nonneg_right hi hb)
  refine Bound.uniform (R := R) ?_ s fun y hy => ⟨g y,mem_image_of_mem _ hy,he y hy⟩
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  exact k _ (hg y hy)

lemma Bound.dyadic (u : α → ℝ) {C T q : ℝ}
    (hq : q < 0) (hc : 0 ≤ C) (ht : 1 ≤ T)
    (h : ∀ H : ℝ, T ≤ H → Bound (fun i => P i ∧ H ≤ u i ∧ u i ≤ 2*H) (C * H^q)) :
    Bound (fun i => P i ∧ T ≤ u i) (geometric q * C * T^q) := by
  intro s hs
  have hh := dyadic_sum (fun _ => 1) u hq hc ht s (fun i hi => (hs _ hi).2) (by
    intro B hB t hsub hb
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact h B hB t (fun i hi => ⟨(hs _ (hsub hi)).1,hb i hi⟩))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using hh

lemma Bound.product (h : Bound P A) (k : Bound Q B) :
    Bound (fun z : α × β => P z.1 ∧ Q z.2) (A*B) := by
  intro s hs
  have hi : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hi))
  rw [card_product,Nat.cast_mul]
  have h₁ : (#(s.image Prod.fst) : ℝ) ≤ A := by
    apply h
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hs _ hz).1
  apply mul_le_mul h₁ _ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₁)
  apply k
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (hs _ hz).2

lemma Bound.naturals {H : ℝ} (hH : 0 ≤ H) :
    Bound (fun y : ℕ => 1 ≤ y ∧ (y : ℝ) ≤ H) H := by
  refine Bound.of_subset (s := Icc 1 ⌊H⌋₊) (fun y hy =>
    mem_Icc.mpr ⟨hy.1,Nat.le_floor hy.2⟩) ?_
  simpa using Nat.floor_le hH

end RationalTwists
