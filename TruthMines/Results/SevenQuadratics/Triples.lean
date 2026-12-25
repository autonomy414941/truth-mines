module

public import TruthMines.Results.SevenQuadratics.Directions

/-! Discard triples whose scalar differences have large gcd with the modulus. -/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

section

variable {α β : Type} [DecidableEq β]

def collisions (s : Finset α) (f : α → β) :=
  (s ×ˢ s).filter fun p ↦ f p.1 = f p.2

lemma collision_cs {s : Finset α} {t : Finset β} (f : α → β)
    (h : ∀ a ∈ s, f a ∈ t) : #s ^ 2 ≤ #t * #(collisions s f) := by
  let F (b : β) := s.filter fun a ↦ f a = b
  have he : #s = ∑ b ∈ t, #(F b) := card_eq_sum_card_fiberwise
    (f := f) fun a ha ↦ h a ha
  have hc : #(collisions s f) = ∑ b ∈ t, #(F b) ^ 2 := by
    have hm : Set.MapsTo (fun p ↦ f p.1) (↑(collisions s f) : Set (α × α)) ↑t :=
      fun p hp ↦ h p.1 (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro b _
    have hf : {p ∈ collisions s f | f p.1 = b} = F b ×ˢ F b := by
      ext p
      simp only [F, collisions, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
        exact ⟨⟨h1,h4⟩, h2, h3.symm.trans h4⟩
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨⟨h1,h3⟩, h2.trans h4.symm⟩, h2⟩
    rw [hf, card_product, sq]
  rw [hc, he]
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq t (fun _ ↦ 1) (fun b ↦ #(F b))

end

variable {q K H M : ℕ} [NeZero q] {E : Finset (Param (ZMod q))}

def Capped (E : Finset (Param (ZMod q))) (M : ℕ) : Prop :=
  ∀ r, #{p ∈ E | p.1 = r} ≤ M

def triples (E : Finset (Param (ZMod q))) := E ×ˢ E ×ˢ E

def spacedTriples (E : Finset (Param (ZMod q))) (H : ℕ) :=
  (triples E).filter fun p ↦ Spaced H p.1.1 p.2.1.1 p.2.2.1

omit [NeZero q] in
lemma mem_triples {p : Triple (ZMod q)} :
    p ∈ triples E ↔ p.1 ∈ E ∧ p.2.1 ∈ E ∧ p.2.2 ∈ E := by
  simp only [triples, mem_product]

omit [NeZero q] in
lemma Capped.mono {F : Finset (Param (ZMod q))} {N : ℕ} (h : Capped E M) (hF : F ⊆ E)
    (hN : M ≤ N) : Capped F N :=
  fun r ↦ (card_le_card (filter_subset_filter _ hF)).trans ((h r).trans hN)

omit [NeZero q] in
lemma Capped.triples (h : Capped E M) (r s t : ZMod q) :
    #{p ∈ SevenQuadratics.triples E | p.1.1 = r ∧ p.2.1.1 = s ∧ p.2.2.1 = t} ≤ M ^ 3 := by
  let F (a : ZMod q) := E.filter fun p ↦ p.1 = a
  calc
    _ ≤ #(F r ×ˢ F s ×ˢ F t) := by
      apply card_le_card
      intro p hp
      obtain ⟨hp,h1,h2,h3⟩ := mem_filter.mp hp
      obtain ⟨ha,hb,hc⟩ := mem_triples.mp hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,h1⟩, mem_product.mpr
        ⟨mem_filter.mpr ⟨hb,h2⟩, mem_filter.mpr ⟨hc,h3⟩⟩⟩
    _ ≤ _ := by
      rw [card_product, card_product, pow_succ, sq, mul_comm (M*M)]
      exact Nat.mul_le_mul (h r) (Nat.mul_le_mul (h s) (h t))

lemma Capped.cost_sum (h : Capped E M) (r : ZMod q) :
    ∑ p ∈ E, cost (p.1 - r) ≤ M * (q * #q.divisors) := by
  calc
    _ ≤ ∑ y : ZMod q, M * cost y := by
      apply sum_count_all (s := E) (fun p ↦ p.1 - r)
      intro y u hu he
      have hh : #u ≤ M := by
        refine (card_le_card ?_).trans (h (y+r))
        exact fun p hp ↦ mem_filter.mpr ⟨hu hp, sub_eq_iff_eq_add.mp (he p hp)⟩
      calc
        _ = ∑ _ ∈ u, cost y := sum_congr rfl fun p hp ↦ congrArg cost (he p hp)
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hh
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_cost q)

lemma cost_box (h : Capped E M) :
    ∑ p ∈ triples E, (cost (p.2.1.1 - p.2.2.1) + cost (p.2.2.1 - p.1.1) +
      cost (p.2.1.1 - p.1.1)) ≤ 3 * #E ^ 2 * (M * (q * #q.divisors)) := by
  let c := M * (q * #q.divisors)
  have hc (r : ZMod q) : ∑ p ∈ E, cost (p.1 - r) ≤ c := h.cost_sum r
  have h1 : (∑ p ∈ triples E, cost (p.2.1.1 - p.2.2.1)) ≤ #E * (#E * c) := by
    simp only [triples, sum_product]
    rw [sum_const, smul_eq_mul, sum_comm]
    exact Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ c fun p _ ↦ hc p.1)
  have h2 : (∑ p ∈ triples E, cost (p.2.2.1 - p.1.1)) ≤ #E * (#E * c) := by
    simp only [triples, sum_product]
    apply sum_le_card_nsmul
    intro p _
    exact sum_le_card_nsmul _ _ c fun _ _ ↦ hc p.1
  have h3 : (∑ p ∈ triples E, cost (p.2.1.1 - p.1.1)) ≤ #E * (#E * c) := by
    simp only [triples, sum_product]
    apply sum_le_card_nsmul
    intro p _
    rw [sum_comm]
    exact sum_le_card_nsmul _ _ c fun _ _ ↦ hc p.1
  rw [sum_add_distrib, sum_add_distrib]
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq (by unfold c; ring)

lemma many_spaced (h : Capped E M) (hH : 0 < H)
    (hb : 6 * M * (q * #q.divisors) ≤ H * #E) :
    #E ^ 3 ≤ 2 * #(spacedTriples E H) := by
  let T := triples E
  let U := spacedTriples E H
  let c (p : Triple (ZMod q)) := cost (p.2.1.1 - p.2.2.1) +
    cost (p.2.2.1 - p.1.1) + cost (p.2.1.1 - p.1.1)
  have hsub : U ⊆ T := filter_subset _ _
  have bad : #(T \ U) * H ≤ 3 * #E ^ 2 * (M * (q * #q.divisors)) := by
    calc
      _ = ∑ _ ∈ T \ U, H := by simp
      _ ≤ ∑ p ∈ T \ U, c p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        have hn' : ¬Spaced H p.1.1 p.2.1.1 p.2.2.1 := fun hh ↦ hn (mem_filter.mpr ⟨hp,hh⟩)
        unfold Spaced at hn'
        unfold c
        omega
      _ ≤ ∑ p ∈ T, c p := sum_le_sum_of_subset (sdiff_subset)
      _ ≤ _ := cost_box h
  have hc : #T = #E ^ 3 := by simp only [T, triples, card_product]; ring
  have hh : 2 * #(T \ U) ≤ #E ^ 3 := by
    apply Nat.le_of_mul_le_mul_right _ hH
    calc
      _ = 2 * (#(T \ U) * H) := by ring
      _ ≤ 2 * (3 * #E ^ 2 * (M * (q * #q.divisors))) := Nat.mul_le_mul_left _ bad
      _ = #E ^ 2 * (6 * M * (q * #q.divisors)) := by ring
      _ ≤ #E ^ 2 * (H * #E) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  change #E ^ 3 ≤ 2 * #U
  have hd := card_sdiff_add_card_eq_card hsub
  omega

end TruthMines.Results.SevenQuadratics
