module

public import TruthMines.Results.PHPPseudoSolutions.Statement

/-!
# Interval-Sum Helpers for PHP Pseudo-Solution Conflict Trees
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PHPPseudoSolutions

open scoped BigOperators Classical

lemma sum_dite_mem_eq_sum_subtype {α M : Type} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : { x : α // x ∈ s } → M) :
    (∑ x : α, if hx : x ∈ s then f ⟨x, hx⟩ else 0) = ∑ p : { x : α // x ∈ s }, f p := by
  have h1 : (∑ x : α, if hx : x ∈ s then f ⟨x, hx⟩ else 0) =
      ∑ x ∈ s, (if hx : x ∈ s then f ⟨x, hx⟩ else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => ?_)).symm
    simp [hx]
  rw [h1]
  refine Finset.sum_bij (fun x hx => (⟨x, hx⟩ : { x : α // x ∈ s }))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => congrArg Subtype.val h)
    (fun p _ => ⟨p.1, p.2, Subtype.ext rfl⟩)
    (fun x hx => by simp [hx])

/-- Sum of `f idx` over `idx : Fin M` with `lo ≤ idx.1 < hi`, used for interval binary search. -/
def intervalFinSum {M : ℕ} {A : Type} [AddCommMonoid A] (f : Fin M → A) (lo hi : ℕ) : A :=
  ∑ idx : Fin M, if lo ≤ idx.1 ∧ idx.1 < hi then f idx else 0

lemma intervalFinSum_full {M : ℕ} {A : Type} [AddCommMonoid A] (f : Fin M → A) :
    intervalFinSum f 0 M = ∑ idx : Fin M, f idx := by
  unfold intervalFinSum
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  simp [idx.2]

lemma intervalFinSum_singleton {M : ℕ} {A : Type} [AddCommMonoid A] (f : Fin M → A)
    {lo : ℕ} (hlo : lo < M) :
    intervalFinSum f lo (lo + 1) = f ⟨lo, hlo⟩ := by
  unfold intervalFinSum
  rw [Finset.sum_eq_single ⟨lo, hlo⟩]
  · simp
  · intro idx _ hne
    have hne_val : idx.1 ≠ lo := fun h => hne (Fin.ext h)
    simp
    omega
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma intervalFinSum_split {M : ℕ} {A : Type} [AddCommMonoid A] (f : Fin M → A)
    {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    intervalFinSum f lo hi = intervalFinSum f lo mid + intervalFinSum f mid hi := by
  unfold intervalFinSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  by_cases ha : lo ≤ idx.1
  · by_cases hb : idx.1 < mid
    · have hc : idx.1 < hi := lt_of_lt_of_le hb h2
      have hd : ¬ mid ≤ idx.1 := not_le.mpr hb
      simp [ha, hb, hc, hd]
    · have hd : mid ≤ idx.1 := le_of_not_gt hb
      by_cases hc : idx.1 < hi <;> simp [ha, hb, hc, hd]
  · have hb : ¬ mid ≤ idx.1 := fun hm => ha (h1.trans hm)
    simp [ha, hb]

end TruthMines.Results.PHPPseudoSolutions
