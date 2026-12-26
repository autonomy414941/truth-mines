module

public import TruthMines.Results.HyperDeck.Positions

/-!
# Inversion on the subsets of an observed card

The weight assigned to each submask depends only on n and k. The
weights of the submasks containing a fixed pattern add up to the
reciprocal of the number of cards that contain that pattern. We can
therefore recover every multilinear statistic of degree at most k.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real

variable {n k : ℕ} {J A : Mask}

lemma triangular (f : Mask → ℂ) (A : Mask) (u : Finset Mask) (hu : u ⊆ A.powerset) :
    ∃ c : Mask → ℂ, ∀ T ∈ u, ∑ I ∈ A.powerset, c I*mono T I = f T := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    by_cases h : u.Nonempty
    · obtain ⟨J,hJ,hmin⟩ := exists_min_image u card h
      obtain ⟨c,hc⟩ := ih (u.erase J) (erase_ssubset hJ) ((erase_subset _ _).trans hu)
      let b := f J - ∑ I ∈ A.powerset, c I*mono J I
      refine ⟨fun I => c I + if I = J then b else 0,fun T ht => ?_⟩
      simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',ite_eq_left (hu hJ)]
      by_cases he : T = J
      · subst T
        simp [mono,b]
      have hne : ¬T ⊆ J := fun hs => he (eq_of_subset_of_card_le hs (hmin T ht))
      rw [hc T (mem_erase.mpr ⟨he,ht⟩)]
      simp [mono,hne]
    exact ⟨fun _ => 0,fun _ ht => (h ⟨_,ht⟩).elim⟩

def cost (n k j : ℕ) : ℂ := (↑((n-j).choose (k-j)):ℂ)⁻¹

def Correct (n k : ℕ) (c : Mask → ℂ) :=
  ∀ T ⊆ range k, ∑ I ∈ (range k).powerset, c I*mono T I = cost n k T.card

lemma correction (n k : ℕ) : ∃ c, Correct n k c := by
  obtain ⟨c,hc⟩ := triangular (fun T => cost n k T.card) (range k)
    (range k).powerset (Finset.Subset.refl _)
  exact ⟨c,fun T ht => hc _ (mem_powerset.mpr ht)⟩

variable {c : Mask → ℂ}

lemma Correct.inside (hc : Correct n k c) (hA : A.card = k) (J : Mask) :
    ∑ I ∈ (range k).powerset, c I * mono J (chooseWithin A I) =
      if J ⊆ A then cost n k J.card else 0 := by
  by_cases h : J ⊆ A
  · obtain ⟨T,ht,he,hm⟩ := reindex h
    rw [hA] at ht hm
    rw [ite_eq_left h,← he,← hc T ht]
    exact sum_congr rfl fun I hi => by simp only [mono,hm I (mem_powerset.mp hi)]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro I hi
  have hh : I ⊆ range A.card := by rwa [hA,← mem_powerset]
  have h' : ¬J ⊆ chooseWithin A I := fun he => h (he.trans (choose_sub hh))
  simp [mono,h']

lemma Correct.basis (hc : Correct n k c) (hk : k ≤ n) (hJ : J.card ≤ k) :
    ∑ A ∈ (range n).powersetCard k, ∑ I ∈ (range k).powerset,
      c I * mono J (chooseWithin A I) = mono J (range n) := by
  rw [sum_congr rfl (fun A ha => hc.inside (mem_powersetCard.mp ha).2 J),← sum_filter,
    sum_const,nsmul_eq_mul,mono]
  split
  next h =>
    rw [card_filter_powersetCard_subset _ _ _ h hJ,card_range,cost]
    exact mul_inv_cancel₀ (by exact_mod_cast
      (Nat.choose_pos (Nat.sub_le_sub_right hk J.card)).ne')
  next h =>
    have he : {A ∈ (range n).powersetCard k | J ⊆ A} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨ha,hj⟩ := mem_filter.mp ha
      exact h (hj.trans (mem_powersetCard.mp ha).1)
    simp [he]

lemma Correct.recover (hc : Correct n k c) (hk : k ≤ n) {f : Signal} (hf : Low k f) :
    ∑ A ∈ (range n).powersetCard k, ∑ I ∈ (range k).powerset,
      c I * f (chooseWithin A I) = f (range n) := by
  induction hf with
  | basis h => exact hc.basis hk h
  | add _ _ h₁ h₂ => simp only [mul_add,sum_add_distrib,h₁,h₂]
  | scale z _ h =>
    simp_rw [mul_left_comm _ z,← mul_sum,h]

end

end TruthMines.Results.HyperDeck
