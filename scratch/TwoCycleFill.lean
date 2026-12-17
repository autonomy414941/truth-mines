import TruthMines.CoincidingCyclesReset.TwoCycles

namespace TruthMines.CoincidingCyclesReset
open Finset TruthMines.CernyCubicResetBound
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

lemma card_orbit_bad_indices_le {a : α} (hc : IsSingleCycle A a)
    {p : Q} (hp : p ∈ movedSet A a) (O : Finset Q)
    {m : ℕ} (hm : m ≤ (movedSet A a).card) :
    ((Finset.range m).filter (fun i => iterStep A a i p ∉ O)).card ≤
      ((movedSet A a) \ O).card := by
  let B := (Finset.range m).filter (fun i => iterStep A a i p ∉ O)
  have he : (B.image (fun i => iterStep A a i p)).card = B.card :=
    Finset.card_image_iff.mpr (by
      intro i hi j hj h
      exact hc.injOn_iterStep hp
        (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) hm)
        (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hm) h)
  have hsub : B.image (fun i => iterStep A a i p) ⊆ (movedSet A a) \ O := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨hc.iterStep_mem_of_mem hp i, (Finset.mem_filter.mp hi).2⟩
  rw [← he]
  exact Finset.card_le_card hsub

theorem exists_short_first_hit {a : α} (hc : IsSingleCycle A a)
    {p : Q} (hp : p ∈ movedSet A a) (O : Finset Q)
    (hGood : ∃ q ∈ movedSet A a, q ∈ O) :
    ∃ i ≤ ((movedSet A a) \ O).card, iterStep A a i p ∈ O := by
  have hlt : ((movedSet A a) \ O).card < (movedSet A a).card := by
    obtain ⟨q, hq, hqo⟩ := hGood
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq =>
      (Finset.mem_sdiff.mp (hEq.symm ▸ hq)).2 hqo⟩
  by_contra! h
  let t := ((movedSet A a) \ O).card
  have hFull : (Finset.range (t + 1)).filter (fun i => iterStep A a i p ∉ O) =
      Finset.range (t + 1) := by
    exact Finset.filter_true_of_mem (fun i hi => h i (by have := Finset.mem_range.mp hi; omega))
  have hb := card_orbit_bad_indices_le A hc hp O (show t + 1 ≤ (movedSet A a).card by omega)
  rw [hFull, Finset.card_range] at hb
  omega

theorem pair_hit_or_cycle_short {a : α} (hc : IsSingleCycle A a)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (O : Finset Q) :
    (∃ i ≤ 2 * ((movedSet A a) \ O).card, iterStep A a i p ∈ O ∧ iterStep A a i q ∈ O) ∨
      (movedSet A a).card ≤ 2 * ((movedSet A a) \ O).card := by
  by_cases hm : (movedSet A a).card ≤ 2 * ((movedSet A a) \ O).card
  · exact Or.inr hm
  · apply Or.inl
    by_contra! h
    let m := 2 * ((movedSet A a) \ O).card + 1
    let P := (Finset.range m).filter (fun i => iterStep A a i p ∉ O)
    let Q' := (Finset.range m).filter (fun i => iterStep A a i q ∉ O)
    have hs : Finset.range m ⊆ P ∪ Q' := by
      intro i hi
      have hi' : i ≤ 2 * ((movedSet A a) \ O).card := by
        have hi'' := Finset.mem_range.mp hi
        dsimp [m] at hi''
        omega
      by_cases hp' : iterStep A a i p ∈ O
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, h i hi' hp'⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, hp'⟩))
    have hm' : m ≤ (movedSet A a).card := by dsimp [m]; omega
    have hP : P.card ≤ ((movedSet A a) \ O).card := card_orbit_bad_indices_le A hc hp O hm'
    have hQ : Q'.card ≤ ((movedSet A a) \ O).card := card_orbit_bad_indices_le A hc hq O hm'
    have hC := Finset.card_le_card hs
    have hU := Finset.card_union_le P Q'
    rw [Finset.card_range] at hC
    dsimp [m] at hC
    omega

#print axioms pair_hit_or_cycle_short
end TruthMines.CoincidingCyclesReset

namespace TruthMines.CoincidingCyclesReset
open Finset TruthMines.CernyCubicResetBound
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.fill_inter_private {a b : α} (H : TwoCycleSetup A a b)
    {u v : Q} (hu : u ∈ movedSet A a \ movedSet A b)
    (hv : v ∈ movedSet A b) (O : Finset Q)
    (hA : ∃ x ∈ movedSet A a, x ∈ O)
    (hB : ∃ x ∈ movedSet A b, x ∈ O \ movedSet A a) :
    ∃ w : List α, WordIn ({a, b} : Set α) w ∧
      w.length ≤ ((movedSet A b) \ (O \ movedSet A a)).card +
                 ((movedSet A a) \ O).card ∧
      A.eval u w ∈ O ∧ A.eval v w ∈ O := by
  obtain ⟨j, hj, hjO⟩ := exists_short_first_hit A H.hCb hv (O \ movedSet A a) hB
  obtain ⟨i, hi, hiO⟩ := exists_short_first_hit A H.hCa (Finset.mem_sdiff.mp hu).1 O hA
  refine ⟨List.replicate j b ++ List.replicate i a, ?_, ?_, ?_, ?_⟩
  · exact wordIn_append
      (wordIn_replicate (show b ∈ ({a, b} : Set α) by simp) j)
      (wordIn_replicate (show a ∈ ({a, b} : Set α) by simp) i)
  · simpa only [List.length_append, List.length_replicate] using Nat.add_le_add hj hi
  · rw [Automaton.eval_append, eval_replicate, eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hu).2]
    exact hiO
  · rw [Automaton.eval_append, eval_replicate, eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hjO).2]
    exact (Finset.mem_sdiff.mp hjO).1

#print axioms TwoCycleSetup.fill_inter_private
end TruthMines.CoincidingCyclesReset

namespace TruthMines.CoincidingCyclesReset
open Finset TruthMines.CernyCubicResetBound
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

theorem TwoCycleSetup.split_a_to_private_inter {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q) :
    ∃ u ∈ movedSet A a \ movedSet A b, ∃ v ∈ movedSet A a ∩ movedSet A b, ∃ i : ℕ,
      i ≤ max (movedSet A a \ movedSet A b).card (movedSet A a ∩ movedSet A b).card - 1 ∧
      A.image ({p, q} : Finset Q) (List.replicate i a) = {u, v} := by
  by_cases hpb : p ∈ movedSet A b <;> by_cases hqb : q ∈ movedSet A b
  · obtain ⟨u, hu, v, hv, e, hle, he⟩ := H.split_inter_pair
      (Finset.mem_inter.mpr ⟨hp, hpb⟩) (Finset.mem_inter.mpr ⟨hq, hqb⟩) hne
    exact ⟨u, hu, v, hv, e, by omega, he⟩
  · refine ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqb⟩, p, Finset.mem_inter.mpr ⟨hp, hpb⟩, 0,
      by omega, ?_⟩
    rw [image_pair_eq]
    simp [Finset.pair_comm]
  · refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpb⟩, q, Finset.mem_inter.mpr ⟨hq, hqb⟩, 0,
      by omega, ?_⟩
    rw [image_pair_eq]
    simp
  · obtain ⟨u, hu, v, hv, e, hle, he⟩ := H.split_sdiff_pair
      (Finset.mem_sdiff.mpr ⟨hp, hpb⟩) (Finset.mem_sdiff.mpr ⟨hq, hqb⟩) hne
    exact ⟨u, hu, v, hv, e, by omega, he⟩

theorem TwoCycleSetup.fill_inside_a_small_overlap {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a) (hq : q ∈ movedSet A a) (hne : p ≠ q)
    (O : Finset Q) (hA : ∃ x ∈ movedSet A a, x ∈ O)
    (hB : ∃ x ∈ movedSet A b, x ∈ O \ movedSet A a)
    (hk : (movedSet A a ∩ movedSet A b).card ≤ (movedSet A a \ movedSet A b).card) :
    ∃ w : List α, WordIn ({a,b} : Set α) w ∧
      w.length ≤ 3 * (movedSet A a \ O).card + ((movedSet A b \ movedSet A a) \ O).card ∧
      A.image ({p,q} : Finset Q) w ⊆ O := by
  rcases pair_hit_or_cycle_short A H.hCa hp hq O with ⟨i, hi, hpi, hqi⟩ | hShort
  · refine ⟨List.replicate i a, wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i, ?_, ?_⟩
    · rw [List.length_replicate]; omega
    · rw [image_pair_eq, eval_replicate, eval_replicate]
      exact Finset.insert_subset_iff.mpr ⟨hpi, Finset.singleton_subset_iff.mpr hqi⟩
  · obtain ⟨u, hu, v, hv, i, hi, hImage⟩ := H.split_a_to_private_inter A hp hq hne
    obtain ⟨w, hw, hwLen, huw, hvw⟩ := H.fill_inter_private A hu (Finset.mem_inter.mp hv).2 O hA hB
    refine ⟨List.replicate i a ++ w,
      wordIn_append (wordIn_replicate (show a ∈ ({a,b} : Set α) by simp) i) hw, ?_, ?_⟩
    · have hSet : movedSet A b \ (O \ movedSet A a) =
          (movedSet A a ∩ movedSet A b) ∪ ((movedSet A b \ movedSet A a) \ O) := by
        ext x
        by_cases ha : x ∈ movedSet A a <;> by_cases hb : x ∈ movedSet A b <;>
          by_cases ho : x ∈ O <;> simp [ha,hb,ho]
      have hDis : Disjoint (movedSet A a ∩ movedSet A b)
          ((movedSet A b \ movedSet A a) \ O) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (Finset.mem_inter.mp hx).1
      rw [hSet, Finset.card_union_of_disjoint hDis] at hwLen
      rw [max_eq_left hk] at hi
      have ha := H.card_movedSet_a
      rw [List.length_append, List.length_replicate]
      omega
    · rw [Automaton.image_append, hImage, image_pair_eq]
      exact Finset.insert_subset_iff.mpr ⟨huw, Finset.singleton_subset_iff.mpr hvw⟩

#print axioms TwoCycleSetup.fill_inside_a_small_overlap
end TruthMines.CoincidingCyclesReset
