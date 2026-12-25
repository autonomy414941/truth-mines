module

public import TruthMines.Results.SevenQuadratics.Sumsets
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A dense bipartite graph supplies a large set of vertices joined by many
four-step paths. The index set can have repeated labels. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics.Paths

variable {α : Type} [DecidableEq α] {D : ℕ} (E : Finset α) (B : α → Finset α)

def shared (y z : α) : Finset α := E.filter fun x ↦ y ∈ B x ∧ z ∈ B x

def bad (D : ℕ) (y z : α) : Prop := 32 * D^2 * #(shared E B y z) < #E

def misses (D : ℕ) (s : Finset α) :=
  (s ×ˢ s).filter fun p ↦ bad E B D p.1 p.2

lemma misses_sum (sub : ∀ x ∈ E, B x ⊆ E) :
    32 * D^2 * ∑ x ∈ E, #(misses E B D (B x)) ≤ #E ^ 3 := by
  let T := misses E B D E
  let rel (x : α) (p : α × α) := p.1 ∈ B x ∧ p.2 ∈ B x
  have he (x) (hx : x ∈ E) :
      misses E B D (B x) = bipartiteAbove rel T x := by
    ext p
    simp only [misses, mem_filter, mem_product, mem_bipartiteAbove, rel, T]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨sub x hx h1, sub x hx h2⟩,h3⟩,h1,h2⟩
    · exact fun h ↦ ⟨h.2,h.1.2⟩
  have ht : #T ≤ #E * #E := (card_filter_le _ _).trans_eq (card_product E E)
  calc
    _ = 32 * D^2 * ∑ x ∈ E, #(bipartiteAbove rel T x) := congrArg _ (sum_congr rfl fun x hx ↦
      congrArg Finset.card (he x hx))
    _ = ∑ p ∈ T, 32 * D^2 * #(bipartiteBelow rel E p) := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
    _ ≤ ∑ _ ∈ T, #E := sum_le_sum fun p hp ↦
      Nat.le_of_lt (show bad E B D p.1 p.2 from (mem_filter.mp hp).2)
    _ = #T * #E := by simp
    _ ≤ #E * #E * #E := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

lemma popular (hE : E.Nonempty) (sub : ∀ x ∈ E, B x ⊆ E)
    (hd : #E ^ 2 ≤ D * ∑ x ∈ E, #(B x)) :
    ∃ x ∈ E, #E ≤ 2 * D * #(B x) ∧ 16 * #(misses E B D (B x)) ≤ #(B x)^2 := by
  have hpos := card_pos.mpr hE
  have hl : #E ^ 3 ≤ D^2 * ∑ x ∈ E, #(B x)^2 := by
    have hc : (∑ x ∈ E, #(B x))^2 ≤ #E * ∑ x ∈ E, #(B x)^2 := by
      simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using
        sum_mul_sq_le_sq_mul_sq E (fun _ ↦ 1) (fun x ↦ #(B x))
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      _ = (#E ^ 2) ^ 2 := by ring
      _ ≤ (D * ∑ x ∈ E, #(B x)) ^ 2 := Nat.pow_le_pow_left hd _
      _ = D ^ 2 * (∑ x ∈ E, #(B x)) ^ 2 := by ring
      _ ≤ D ^ 2 * (#E * ∑ x ∈ E, #(B x)^2) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  have hp : ∃ x ∈ E, #E ^ 2 + 64 * D^2 * #(misses E B D (B x)) < 4 * D^2 * #(B x)^2 := by
    by_contra! h
    have hh := sum_le_sum h
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hh
    have hb := misses_sum (D := D) E B sub
    rw [show 4 * D^2 * (∑ x ∈ E, #(B x)^2) = 4 * (D^2 * ∑ x ∈ E, #(B x)^2) by ring,
      show 64 * D^2 * (∑ x ∈ E, #(misses E B D (B x))) =
        2 * (32 * D^2 * ∑ x ∈ E, #(misses E B D (B x))) by ring,
      show #E * #E ^ 2 = #E ^ 3 by ring] at hh
    have : 0 < #E ^ 3 := pow_pos hpos 3
    omega
  obtain ⟨x,hx,hh⟩ := hp
  refine ⟨x,hx,?_,?_⟩
  · have hh' : #E ^ 2 < (2 * D * #(B x)) ^ 2 := by
      rw [show (2 * D * #(B x)) ^ 2 = 4 * D^2 * #(B x)^2 by ring]
      omega
    exact le_of_not_gt fun h ↦ hh'.not_ge (Nat.pow_le_pow_left h.le _)
  · have hh' : 4 * D^2 * (16 * #(misses E B D (B x))) < 4 * D^2 * #(B x)^2 := by
      rw [show 4 * D^2 * (16 * #(misses E B D (B x))) =
        64 * D^2 * #(misses E B D (B x)) by ring]
      omega
    exact (Nat.lt_of_mul_lt_mul_left hh').le

def pathSet (y z : α) : Finset (α × α × α) :=
  (E ×ˢ E ×ˢ E).filter fun p ↦
    p.2.1 ∈ shared E B y p.1 ∧ p.2.2 ∈ shared E B z p.1

lemma path_sum (y z : α) : #(pathSet E B y z) =
    ∑ t ∈ E, #(shared E B y t) * #(shared E B z t) := by
  have hm : Set.MapsTo Prod.fst (↑(pathSet E B y z) : Set (α × α × α)) ↑E :=
    fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro t ht
  have hh : {p ∈ pathSet E B y z | p.1 = t} =
      {t} ×ˢ shared E B y t ×ˢ shared E B z t := by
    ext ⟨a,b,c⟩
    simp only [pathSet, shared, mem_filter, mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨_,hb,hc⟩,rfl⟩
      exact ⟨rfl,hb,hc⟩
    · rintro ⟨rfl,hb,hc⟩
      exact ⟨⟨⟨ht,hb.1,hc.1⟩,hb,hc⟩,rfl⟩
  rw [hh, card_product, card_product, card_singleton, one_mul]

lemma many (hE : E.Nonempty) (sub : ∀ x ∈ E, B x ⊆ E)
    (hd : #E ^ 2 ≤ D * ∑ x ∈ E, #(B x)) :
    ∃ F ⊆ E, #E ≤ 4 * D * #F ∧
      ∀ y ∈ F, ∀ z ∈ F, #E ^ 3 ≤ 4096 * D ^ 5 * #(pathSet E B y z) := by
  obtain ⟨x,hx,hs,hb⟩ := popular E B hE sub hd
  let s := B x
  let L (y : α) := s.filter (bad E B D y)
  let F := s.filter fun y ↦ 4 * #(L y) ≤ #s
  have hpos : 0 < #s := Nat.pos_of_mul_pos_left ((card_pos.mpr hE).trans_le hs)
  have he : ∑ y ∈ s, #(L y) = #(misses E B D s) := by
    simp only [L, misses, card_filter, sum_product]
  have hF : F ⊆ s := filter_subset _ _
  have half : #s ≤ 2 * #F := by
    have hcc : #(s \ F) * #s ≤ 4 * #(misses E B D s) := by
      calc
        _ = ∑ _ ∈ s \ F, #s := by simp
        _ ≤ ∑ y ∈ s \ F, 4 * #(L y) := by
          refine sum_le_sum fun y hy ↦ ?_
          obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
          exact (lt_of_not_ge (fun hh ↦ h2 (mem_filter.mpr ⟨h1,hh⟩))).le
        _ ≤ ∑ y ∈ s, 4 * #(L y) := sum_le_sum_of_subset sdiff_subset
        _ = _ := by rw [← mul_sum,he]
    change 16 * #(misses E B D s) ≤ #s ^ 2 at hb
    have hh : 2 * #(s \ F) ≤ #s := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      rw [mul_assoc, ← sq]
      omega
    have := card_sdiff_add_card_eq_card hF
    omega
  refine ⟨F, hF.trans (sub x hx), hs.trans ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ half).trans_eq (by ring)
  intro y hy z hz
  let T := s \ (L y ∪ L z)
  have hT : T ⊆ E := sdiff_subset.trans (sub x hx)
  have ht : #s ≤ 2 * #T := by
    have hy' : 4 * #(L y) ≤ #s := (mem_filter.mp hy).2
    have hz' : 4 * #(L z) ≤ #s := (mem_filter.mp hz).2
    have hh := card_union_le (L y) (L z)
    have h' := card_sdiff_add_card_eq_card (show L y ∪ L z ⊆ s from
      union_subset (filter_subset _ _) (filter_subset _ _))
    unfold T
    omega
  have hnb : #E ≤ 4 * D * #T := hs.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring))
  have hp : #T * #E ^ 2 ≤ (32 * D^2)^2 * #(pathSet E B y z) := by
    rw [path_sum]
    calc
      _ = ∑ _ ∈ T, #E ^ 2 := by simp
      _ ≤ ∑ t ∈ T, (32 * D^2)^2 * (#(shared E B y t) * #(shared E B z t)) := by
        apply sum_le_sum
        intro t h
        obtain ⟨ht',hn⟩ := mem_sdiff.mp h
        have h1 : #E ≤ 32 * D^2 * #(shared E B y t) :=
          le_of_not_gt fun h ↦ hn (mem_union_left _ (mem_filter.mpr ⟨ht',h⟩))
        have h2 : #E ≤ 32 * D^2 * #(shared E B z t) :=
          le_of_not_gt fun h ↦ hn (mem_union_right _ (mem_filter.mpr ⟨ht',h⟩))
        rw [sq]
        exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum_of_subset hT
  calc
    _ = #E * #E ^ 2 := by ring
    _ ≤ 4 * D * #T * #E ^ 2 := Nat.mul_le_mul_right _ hnb
    _ = 4 * D * (#T * #E ^ 2) := by ring
    _ ≤ 4 * D * ((32 * D^2)^2 * #(pathSet E B y z)) := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

end TruthMines.Results.SevenQuadratics.Paths
