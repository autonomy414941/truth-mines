module

public import TruthMines.Core.GroupTheory.AugmentationTransfer
public import TruthMines.Results.VandiverBernoulliGroupDeterminants.Statement

/-!
# Higher-rank full tails from an augmentation-matched rank-two witness

The group transfer and its arithmetic recurrence are shared Core results.
This file specializes the shared general-base propagation and full-tail
realization to the original rank-two witnesses by additive reindexing.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

open scoped BigOperators
open Finset Matrix TruthMines.Core.GroupTheory

/-- Inductive propagation of an augmentation-matched `C_p^2` witness (`∑ v = p^2`,
`groupDet v = p^{e₂}`) to augmentation-matched `C_p^{m + 2}` witnesses for all `m : ℕ`. -/
theorem exists_augmentation_matched_witness_higher_rank {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₂ : ℕ}
    (v₂ : ElemAbelianGroup p 2 → ℤ)
    (hsum₂ : ∑ x : ElemAbelianGroup p 2, v₂ x = (Fintype.card (ElemAbelianGroup p 2) : ℤ))
    (hdet₂ : groupDet v₂ = (p : ℤ) ^ e₂) :
    ∀ m : ℕ, ∃ v : ElemAbelianGroup p (m + 2) → ℤ,
      (∑ x : ElemAbelianGroup p (m + 2), v x = (Fintype.card (ElemAbelianGroup p (m + 2)) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ higherRankTransferExponent p e₂ m := by
  intro m
  obtain ⟨vm, hsum_m, hdet_m⟩ :=
    exists_augmentation_matched_witness_prod_elemAbelian hp hp_odd v₂ hsum₂ hdet₂ m
  rw [Nat.add_comm m 2]
  let e := elemAbelianSplitAddEquiv p 2 m
  refine ⟨vm ∘ e, ?_, ?_⟩
  · have heq : ∑ x : ElemAbelianGroup p (2 + m), (vm ∘ e) x =
        ∑ y : ElemAbelianGroup p 2 × ElemAbelianGroup p m, vm y :=
      Fintype.sum_equiv e.toEquiv (fun x => vm (e x)) vm (fun _ => rfl)
    rw [heq, hsum_m, Fintype.card_congr e.toEquiv]
  · exact (det_circulant_comp_addEquiv e vm).trans hdet_m

/-- **Universal Higher-Rank Full-Tail Realization from a Rank-2 Augmentation-Matched Witness**:
Whenever `v₂ : C_p^2 → ℤ` satisfies `∑ v₂ = p^2` and `groupDet v₂ = p^{e₂}` for an odd prime `p`,
every rank `n ≥ 3` satisfies
`p^{p^{n - 2} * e₂ + 2 * ((p^{n - 2} - 1) / (p - 1))} ℤ ⊆ S(C_p^n)`. -/
theorem higherRank_full_tail_from_rank2_witness {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₂ : ℕ}
    (v₂ : ElemAbelianGroup p 2 → ℤ)
    (hsum₂ : ∑ x : ElemAbelianGroup p 2, v₂ x = (Fintype.card (ElemAbelianGroup p 2) : ℤ))
    (hdet₂ : groupDet v₂ = (p : ℤ) ^ e₂)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    ((p : ℤ) ^ (p ^ (n - 2) * e₂ + 2 * ((p ^ (n - 2) - 1) / (p - 1))) * k) ∈
      groupDetSet (ElemAbelianGroup p n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨w, hw⟩ :=
    full_tail_prod_elemAbelian_of_witness hp hp_odd v₂ hsum₂ hdet₂ hm k
  let e := elemAbelianSplitAddEquiv p 2 m
  refine ⟨w ∘ e, ?_⟩
  have hsub : 2 + m - 2 = m := by omega
  rw [hsub]
  exact (det_circulant_comp_addEquiv e w).trans hw

end TruthMines.VandiverBernoulliGroupDeterminants
