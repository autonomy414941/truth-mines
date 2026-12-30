module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

/-!
# Comparing sums by counting below each threshold

A gain can occur at a different threshold for each row. Counting each
gain on its whole interval adds the lengths of those intervals.
-/

public section
noncomputable section

namespace TruthMines.Core.Combinatorics.ThresholdSums

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

/-- Number of entries at or below a threshold. -/
@[expose] def below (u : I → ℝ) (r : ℝ) := #{i | u i ≤ r}

private theorem sum_compare {u : I → ℝ} {v : J → ℝ}
    (hc : Fintype.card I = Fintype.card J)
    (h : ∀ r, below v r ≤ below u r) :
    ∑ i, u i ≤ ∑ j, v j := by
  let t (j : J) := univ.filter fun i => u i ≤ v j
  have hh (s : Finset J) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with e | hs
    · simp [e]
    obtain ⟨j,hj,hmax⟩ := s.exists_max_image v hs
    refine le_trans ?_ ((h (v j)).trans ?_)
    · exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hmax i hi⟩
    · exact card_le_card (subset_biUnion_of_mem t hj)
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc.symm⟩)
  rw [← e.sum_comp u]
  exact sum_le_sum fun i _ => (mem_filter.mp (hf i)).2

private theorem below_copies (D : ℕ) (u : J → ℝ) (v : I → ℝ) (r : ℝ) :
    below (Sum.elim (fun p : Fin D × J => u p.2) v) r = D * below u r + below v r := by
  simp only [below, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr]
  change (∑ _ : Fin D, ∑ j : J, if u j ≤ r then 1 else 0) + _ = _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- The extra count at r is measured in units of 1/D. -/
theorem total_gain (D : ℕ) (b e : J → ℝ) (u : I → ℝ) (a c : ℝ)
    (h : ∀ r, D * below e r + #{i | u i - a ≤ r ∧ r < u i - c} ≤ D * below b r) :
    Fintype.card I * (a-c) ≤ D * ((∑ j, e j) - ∑ j, b j) := by
  let x := Sum.elim (fun p : Fin D × J => b p.2) (fun i => u i - c)
  let y := Sum.elim (fun p : Fin D × J => e p.2) (fun i => u i - a)
  have he (r : ℝ) : below y r ≤ below x r := by
    unfold y x
    rw [below_copies, below_copies]
    have hc : below (fun i => u i - a) r ≤
        #{i | u i - a ≤ r ∧ r < u i - c} + below (fun i => u i - c) r := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro i hi
      obtain ⟨hi, ha⟩ := mem_filter.mp hi
      rcases lt_or_ge r (u i - c) with hl | hl
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, ha, hl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, hl⟩)
    have ht := h r
    omega
  have hs := sum_compare rfl he
  simp only [x, y, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sub_distrib] at hs
  linarith

end TruthMines.Core.Combinatorics.ThresholdSums
