module

public import TruthMines.Results.FixedOrderBases.Partners

/-! # Counting labels across components of the witness family -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I C : Type} [Fintype T] [Fintype I] [Fintype C] {h : ℕ}

noncomputable def outside (f : I → C) (c : C) : Finset I := univ.filter fun i => f i ≠ c

omit [Fintype C] in
lemma mem_outside {f : I → C} {c : C} {i : I} : i ∈ outside f c ↔ f i ≠ c := by
  simp [outside]

/-- Every label missing at most one component is counted at least once.
The labels common to all partner sets are counted once per component. -/
private theorem repeated_core (P : I → Finset T) (L : Finset T) (f : I → C)
    (hc : 2 ≤ Fintype.card C)
    (hf : ∀ l ∈ L, ∀ i j, l ∉ P i → l ∉ P j → f i = f j) :
    L.card + (Fintype.card C - 1) * (core P univ).card ≤
    ∑ c, (core P (outside f c)).card := by
  let A := core P univ
  let B (c : C) := core P (outside f c)
  have he (c : C) : A ⊆ B c := fun _ h => mem_core.mpr fun i _ =>
    mem_core.mp h i (mem_univ i)
  have hs : L ⊆ A ∪ univ.biUnion (fun c => B c \ A) := by
    intro l hl
    by_cases ha : l ∈ A
    · exact mem_union_left _ ha
    · have hnot : ¬∀ i, l ∈ P i := fun h => ha (mem_core.mpr fun i _ => h i)
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      exact mem_union_right _ (mem_biUnion.mpr ⟨f i, mem_univ _, mem_sdiff.mpr
        ⟨mem_core.mpr fun j hj => by_contra fun hn =>
          mem_outside.mp hj (hf l hl j i hn hi), ha⟩⟩)
  have hl := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hh : ∑ c, (B c).card = (∑ c, (B c \ A).card) + Fintype.card C * A.card := by
    have hh' (c : C) : (B c).card = (B c \ A).card + A.card := by
      rw [card_sdiff_of_subset (he c), Nat.sub_add_cancel (card_le_card (he c))]
    simp_rw [hh']
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  change L.card + _ * A.card ≤ ∑ c, (B c).card
  rw [hh]
  have he' : (Fintype.card C - 1) * A.card + A.card = Fintype.card C * A.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

private theorem sum_outside (w : I → ℕ) (f : I → C) :
    (∑ c, ∑ i ∈ outside f c, w i) = (Fintype.card C - 1) * ∑ i, w i := by
  unfold outside
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, filter_ne, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, smul_eq_mul]

private theorem outside_upper {P : I → Finset T} (hp : Critical h P) (f : I → C)
    (hc : 2 ≤ Fintype.card C) (hs : Function.Surjective f) (c : C) :
    (core P (outside f c)).card + (∑ i ∈ outside f c, wt h P i) +
      (if 2 ≤ (outside f c).card then 1 else 0) ≤ h := by
  have hn : (outside f c).Nonempty := by
    have he : ∃ d : C, d ≠ c := by
      by_contra! h
      have hh := (card_le_one (s := (univ : Finset C))).mpr fun a _ b _ => (h a).trans (h b).symm
      rw [card_univ] at hh
      omega
    obtain ⟨d, hd⟩ := he
    obtain ⟨i, rfl⟩ := hs d
    exact ⟨i, mem_outside.mpr hd⟩
  split
  · next htwo =>
      have hlt : (outside f c).card < Fintype.card I := by
        obtain ⟨i, rfl⟩ := hs c
        rw [← card_univ]
        exact card_lt_card ⟨subset_univ _, fun h => mem_outside.mp (h (mem_univ i)) rfl⟩
      exact hp.proper _ htwo hlt
  · next hsmall =>
      have := card_pos.mpr hn
      obtain ⟨i, hi⟩ := card_eq_one.mp (show (outside f c).card = 1 by omega)
      have ha : core P {i} = P i := by ext; simp [mem_core]
      rw [hi, ha, sum_singleton, wt]
      have := hp.small i
      omega

private theorem outside_slack (f : I → C) (hm : 2 < Fintype.card I) :
    Fintype.card C - 1 ≤ ∑ c, if 2 ≤ (outside f c).card then 1 else 0 := by
  let S := (univ : Finset C).filter fun c => 2 ≤ (outside f c).card
  have he : ((univ : Finset C) \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro c hc d hd
    by_contra hne
    have hu : (univ : Finset I) ⊆ outside f c ∪ outside f d := by
      intro i _
      simp only [mem_union, mem_outside]
      by_cases h : f i = c
      · exact Or.inr (h ▸ hne : f i ≠ d)
      · exact Or.inl h
    have hcc : ¬2 ≤ (outside f c).card := fun h =>
      (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hdd : ¬2 ≤ (outside f d).card := fun h =>
      (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have := (card_le_card hu).trans (card_union_le _ _)
    rw [card_univ] at this
    omega
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at he
  rw [sum_boole, Nat.cast_id]
  change _ ≤ S.card
  omega

/-- The number of independent directions needed fits the dimension
obtained by joining indices that miss a common label. -/
theorem component_count {P : I → Finset T} (hp : Critical h P)
    (hstrong : 2 < Fintype.card I ∨ h < (core P univ).card + ∑ i, wt h P i)
    (L : Finset T) (f : I → C) (hc : 2 ≤ Fintype.card C) (hs : Function.Surjective f)
    (hf : ∀ l ∈ L, ∀ i j, l ∉ P i → l ∉ P j → f i = f j) :
    L.card + (Fintype.card C - 1) ≤ h := by
  have hsum := sum_le_sum (s := univ) (fun c _ => outside_upper hp f hc hs c)
  rw [sum_add_distrib, sum_add_distrib, sum_outside, sum_const, card_univ, smul_eq_mul] at hsum
  have hl := repeated_core P L f hc hf
  let a := Fintype.card C - 1
  have htotal : a * h + a ≤ a * (core P univ).card + a * (∑ i, wt h P i) +
      (∑ c, if 2 ≤ (outside f c).card then 1 else 0) := by
    rw [← mul_add]
    rcases hstrong with hm | he
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ hp.full) (outside_slack f hm)
    · apply le_trans _ (Nat.le_add_right _ _)
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ he
  have hb : Fintype.card C * h = a * h + h := by
    rw [← Nat.succ_mul]; congr 1; unfold a; omega
  unfold a at htotal hb
  omega

end TruthMines.Results.FixedOrderBases
