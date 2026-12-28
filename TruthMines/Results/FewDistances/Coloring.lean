module

public import TruthMines.Results.FewDistances.Gaps

/-!
# A square-root bound on the number of coordinates

Color scales in increasing order. The color chosen at t, numbered from
zero, need be no larger than the number of forbidden earlier scales.
The sum of these budgets is linear in the number of distances, so only
a square-root number of distinct colors can occur.
-/

@[expose] public section

namespace TruthMines.FewDistances

open Finset
noncomputable section

private theorem greedy (F : ℝ → Finset ℝ) (T : Finset ℝ) :
    ∃ c : ℝ → ℕ, (∀ t ∈ T, c t ≤ #(F t)) ∧
      ∀ s ∈ T, ∀ t ∈ T, s < t → c s = c t → s ∉ F t := by
  induction T using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x T hi ih =>
    obtain ⟨c, hc, ok⟩ := ih
    obtain ⟨i, hi', hm⟩ := exists_mem_notMem_of_card_lt_card
      (show #((F x).image c) < #(range (#(F x) + 1)) by
        rw [card_range]
        exact Nat.lt_succ_of_le card_image_le)
    let f (z : ℝ) := if z = x then i else c z
    have fx : f x = i := ite_eq_left rfl
    have ft (z) (hz : z ∈ T) : f z = c z := ite_eq_right (hi z hz).ne
    refine ⟨f, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · rw [fx]
        exact Nat.le_of_lt_succ (mem_range.mp hi')
      · rw [ft t ht]
        exact hc t ht
    · intro s hs t ht hst he
      rcases mem_insert.mp ht with rfl | ht
      · have hs' := (mem_insert.mp hs).resolve_left hst.ne
        rw [ft s hs', fx] at he
        exact fun h => hm (mem_image.mpr ⟨s, h, he⟩)
      · have hs' := (mem_insert.mp hs).resolve_left (hst.trans (hi t ht)).ne
        rw [ft s hs', ft t ht] at he
        exact ok s hs' t ht hst he

private theorem sum_colors (c : ℝ → ℕ) (T : Finset ℝ) :
    ∑ i ∈ T.image c, i ≤ ∑ t ∈ T, c t := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [image_insert, sum_insert hx]
    by_cases h : c x ∈ T.image c
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      omega

private theorem distinct_cost (A : Finset ℕ) :
    #A * #A ≤ 2 * ∑ i ∈ A, i + #A := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert n A hi ih =>
    have hn : n ∉ A := fun h => (hi n h).false
    have hcard : #A ≤ n := by
      rw [← card_range n]
      exact card_le_card fun m hm => mem_range.mpr (hi m hm)
    rw [card_insert_of_notMem hn, sum_insert hn]
    nlinarith

theorem Scales.colors {K : ℝ} {D T : Finset ℝ} (a : Scales K D T) (hK : 2 ≤ K)
    {k : ℕ} (hk : #D ≤ k) :
    ∃ c : ℝ → ℕ, #(T.image c) ≤ (12*k).sqrt + 1 ∧
      ∀ s ∈ T, ∀ t ∈ T, s < t → c s = c t → s ∉ forbidden K D T t := by
  obtain ⟨c, hc, ok⟩ := greedy (forbidden K D T) T
  have cost : ∑ t ∈ T, c t ≤ 6 * k := by
    calc
      _ ≤ ∑ t ∈ T, (2 + #(near K D t) * 2) :=
        sum_le_sum fun t ht => (hc t ht).trans (a.forbidden_card hK t)
      _ = #T * 2 + (∑ t ∈ T, #(near K D t)) * 2 := by
        rw [sum_add_distrib, sum_const, ← sum_mul, smul_eq_mul]
      _ ≤ 6 * k := by have := a.total_near hK; have := card_le_card a.subset; omega
  refine ⟨c, ?_, ok⟩
  have lower := distinct_cost (T.image c)
  have upper := (sum_colors c T).trans cost
  by_contra! h
  have power := Nat.lt_succ_sqrt (12*k)
  have h₀ : (12*k).sqrt + 1 + 1 ≤ #(T.image c) := by omega
  have h₁ := Nat.mul_le_mul_left ((12*k).sqrt + 1) h.le
  have h₂ := Nat.mul_le_mul_right #(T.image c) h₀
  nlinarith

end
end TruthMines.FewDistances
