module

public import TruthMines.Results.MixedBasisBalance.Weights

/-!
# Changing the signs of whole groups

A sign change affects a short relation only if a group occurs once or at least
three times. In the first case, either the index is exceptional or its short
representation uses a member of its bounded transversal from a different group.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset
open scoped BigOperators Classical

variable {I V G : Type} [Fintype I] [Fintype G] [DecidableEq G]
  [AddCommGroup V] [Module F V] {k : ℕ}

def singles (E : Finset I) : Finset (Finset I) :=
  E.image (fun i => {i})

def pairs (b : I → Finset I) (g : I → G) : Finset (Finset I) :=
  univ.biUnion fun i => ((b i).filter fun j => g i ≠ g j).image (fun j => {i,j})

def triples (g : I → G) : Finset (Finset I) :=
  univ.biUnion fun i => (univ.filter fun j => g j = g i).powersetCard 3

def changed (v : I → V) (g : I → G) (σ : G → ℝ) : Finset (Finset I) :=
  (reps v 0).filter fun s => ∏ i ∈ s, σ (g i) ≠ 1

omit [Fintype I] [Module F V] in
private theorem bad_group (g : I → G) (σ : G → ℝ) (hσ : ∀ z, |σ z| = 1)
    (s : Finset I) (hs : ∏ i ∈ s, σ (g i) ≠ 1) :
    ∃ z, (s.filter fun i => g i = z).card = 1 ∨
      2 < (s.filter fun i => g i = z).card := by
  by_contra! h
  apply hs
  rw [← prod_fiberwise s g]
  apply prod_eq_one
  intro z _
  obtain ⟨hn,hle⟩ := h z
  let t := s.filter fun i => g i = z
  change ∏ i ∈ t, σ (g i) = 1
  rw [show ∏ i ∈ t, σ (g i) = ∏ _i ∈ t, σ z from
    prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], prod_const]
  change t.card ≠ 1 at hn
  change t.card ≤ 2 at hle
  rcases (show t.card = 0 ∨ t.card = 2 by omega) with ht|ht
  · rw [ht, pow_zero]
  · rw [ht, ← sq_abs, hσ]; norm_num

theorem short_witness (v : I → V) (g : I → G) (σ : G → ℝ) (hσ : ∀ z, |σ z| = 1)
    (r : ℕ) (E : Finset I) (b : I → Finset I)
    (hb : ∀ i ∉ E, ∀ t : Finset I, t.card ≤ r → ∑ j ∈ t, v j = v i → ¬ Disjoint t (b i))
    (s : Finset I) (hs : s ∈ changed v g σ) (hr : s.card ≤ r) :
    ∃ t ∈ singles E ∪ pairs b g ∪ triples g, t ⊆ s := by
  obtain ⟨he,hp⟩ := mem_filter.mp hs
  obtain ⟨z,hz|hz⟩ := bad_group g σ hσ s hp
  · obtain ⟨i,hi⟩ := card_eq_one.mp hz
    obtain ⟨his,hig⟩ := mem_filter.mp (show i ∈ s.filter fun j => g j = z by simp [hi])
    by_cases hie : i ∈ E
    · exact ⟨{i},mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hie)),
        singleton_subset_iff.mpr his⟩
    have hu : ∑ j ∈ s.erase i, v j = v i := by
      rw [sum_erase_eq_sub his, mem_reps.mp he, zero_sub,
        neg_eq_iff_add_eq_zero.mpr (twice_eq_zero (v i))]
    obtain ⟨j,hj,hjb⟩ := not_disjoint_iff.mp
      (hb i hie (s.erase i) (card_erase_le.trans hr) hu)
    obtain ⟨hji,hjs⟩ := mem_erase.mp hj
    have hij : g i ≠ g j := by
      intro hh
      have hm : j ∈ s.filter fun j => g j = z := mem_filter.mpr ⟨hjs, hh.symm.trans hig⟩
      exact hji (mem_singleton.mp (hi ▸ hm))
    refine ⟨{i,j}, mem_union_left _ (mem_union_right _ ?_), by exact insert_subset his (singleton_subset_iff.mpr hjs)⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hjb,hij⟩)⟩
  · obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := two_lt_card_iff.mp hz
    obtain ⟨his,hig⟩ := mem_filter.mp hi
    obtain ⟨hjs,hjg⟩ := mem_filter.mp hj
    obtain ⟨hls,hlg⟩ := mem_filter.mp hl
    refine ⟨{i,j,l}, mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩),
      insert_subset his (insert_subset hjs (singleton_subset_iff.mpr hls))⟩
    rw [mem_powersetCard]
    refine ⟨insert_subset (by simp) (insert_subset (by simp [hjg,hig])
      (singleton_subset_iff.mpr (by simp [hlg,hig]))), ?_⟩
    simp [hij,hil,hjl]

variable {v : I → V} {u τ C : ℝ} {B D : ℕ}

omit [Module F V] [Fintype G] in
private theorem pair_cost (g : I → G) (b : I → Finset I) (hb : ∀ i, (b i).card ≤ B)
    (hτ : 0 < τ) (hg : ∀ i j, τ ≤ mass v u (v i + v j) → g i = g j) :
    ∑ a ∈ pairs b g, charge v u a ≤ Fintype.card I * B * (u^2 * τ) := by
  have hc : (pairs b g).card ≤ Fintype.card I * B := by
    unfold pairs
    rw [← card_univ]
    exact card_biUnion_le_card_mul _ _ _ fun i _ =>
      card_image_le.trans ((card_filter_le _ _).trans (hb i))
  refine (sum_le_card_nsmul _ _ (u ^ 2 * τ) ?_).trans ?_
  · intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hij := (mem_filter.mp hj).2
    have hne : i ≠ j := fun h => hij (congrArg g h)
    unfold charge
    rw [card_pair hne, sum_pair hne]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun h => hij (hg i j h))) (sq_nonneg _)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

omit [Module F V] [Fintype G] in
private theorem triple_cost [Fintype V] (g : I → G)
    (hd : ∀ z, (univ.filter fun i => g i = z).card ≤ D)
    (hu : 0 ≤ u) (hc : 0 ≤ C) (hC : ∑ z, (mass v u z)^2 ≤ C) :
    ∑ a ∈ triples g, charge v u a ≤ Fintype.card I * (D:ℝ)^3 * (u^3 * (C + 1)) := by
  have ht : (triples g).card ≤ Fintype.card I * D^3 := by
    unfold triples
    rw [← card_univ]
    apply card_biUnion_le_card_mul
    intro i _
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ 3).trans (Nat.pow_le_pow_left (hd _) _)
  refine (sum_le_card_nsmul _ _ (u ^ 3 * (C+1)) ?_).trans ?_
  · intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    unfold charge
    rw [(mem_powersetCard.mp hi).2]
    exact mul_le_mul_of_nonneg_left (mass_le hC _) (by positivity)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

omit [Module F V] in
private theorem union_charge (v : I → V) (hu : 0 ≤ u) (A B : Finset (Finset I)) :
    ∑ a ∈ A ∪ B, charge v u a ≤ (∑ a ∈ A, charge v u a) + ∑ a ∈ B, charge v u a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => charge_nn _ hu _)

theorem changed_weight [Fintype V] (hv : Thin k v) (hu : 0 ≤ u) (hτ : 0 < τ)
    (hc : 0 ≤ C) (hC : ∑ z, (mass v u z)^2 ≤ C)
    (hC' : ∑ z, (mass v (2*u) z)^2 ≤ C)
    (r : ℕ) (E : Finset I) (b : I → Finset I) (hb : ∀ i, (b i).card ≤ B)
    (hit : ∀ i ∉ E, ∀ t : Finset I, t.card ≤ r → ∑ j ∈ t, v j = v i → ¬ Disjoint t (b i))
    (g : I → G) (hg : ∀ i j, τ ≤ mass v u (v i + v j) → g i = g j)
    (hd : ∀ z, (univ.filter fun i => g i = z).card ≤ D)
    (σ : G → ℝ) (hσ : ∀ z, |σ z| = 1) :
    ∑ s ∈ changed v g σ, u ^ s.card ≤
      (1/2:ℝ)^r * (C + 1) +
        (Real.sqrt ((E.card : ℝ) * u^2 * (k * C)) +
        Fintype.card I * B * (u^2 * τ) + Fintype.card I * (D:ℝ)^3 * (u^3 * (C + 1))) := by
  refine (witness_bound v hu r (changed v g σ) _ (filter_subset _ _)
    (short_witness v g σ hσ r E b hit)).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left (mass_le hC' _) (by positivity)) ?_
  refine (union_charge _ hu _ _).trans (add_le_add ?_ (triple_cost g hd hu hc hC))
  exact (union_charge _ hu _ _).trans (add_le_add (singleton_charge hv E hC)
    (pair_cost g b hb hτ hg))

end TruthMines.Results.MixedBasisBalance
