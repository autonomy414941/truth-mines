module

public import TruthMines.Results.MetricTSPOneTwoGap.ChainTours

/-!
# Metric Closed-Walk Shortcutting

Proves that under any `IsMetric c` on `Fin n` (`3 ≤ n`), every nonempty spanning vertex list
`W : List (Fin n)` (`∀ u : Fin n, u ∈ W`) shortcuts to a Hamiltonian cycle `w` in
`(⊤ : SimpleGraph (Fin n))` of cost at most the closed-chain cost
`closedChainCost c W = chainCost c W + c s(W.getLast, W.head)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- Closed-chain edge cost `chainCost c W + c s(W.getLast, W.head)`. -/
noncomputable def closedChainCost {n : ℕ} (c : Sym2 (Fin n) → ℝ)
    (W : List (Fin n)) (hW : W ≠ []) : ℝ :=
  chainCost c W + c s(W.getLast hW, W.head hW)

/-- Open-chain edge list matching `chainCost`. -/
def openChainEdges {n : ℕ} : List (Fin n) → List (Sym2 (Fin n))
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: openChainEdges (b :: rest)

/-- Decomposition of any non-`Nodup` list `W` as `L₁ ++ y :: L₂` with `L₁ ≠ []` and
`y ∈ L₁ ++ L₂`. -/
private lemma exists_dup_split_nonempty_left {α : Type*} :
    ∀ (W : List α), ¬ W.Nodup →
      ∃ (L₁ L₂ : List α) (y : α), L₁ ≠ [] ∧ y ∈ L₁ ++ L₂ ∧ W = L₁ ++ y :: L₂
  | [], h => absurd List.nodup_nil h
  | h :: tl, hnot => by
    rw [List.nodup_cons] at hnot
    by_cases hmem : h ∈ tl
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
      refine ⟨h :: A, B, h, List.cons_ne_nil h A, List.mem_cons_self, ?_⟩
      simp
    · have htl_not : ¬ tl.Nodup := fun hnd => hnot ⟨hmem, hnd⟩
      obtain ⟨A, B, y, hAne, hy, rfl⟩ := exists_dup_split_nonempty_left tl htl_not
      refine ⟨h :: A, B, y, List.cons_ne_nil h A, List.mem_cons_of_mem h hy, ?_⟩
      simp

/-- **Metric Closed-Walk Shortcutting Theorem**:
For `3 ≤ n`, every metric `IsMetric c` on `Fin n`, and every nonempty spanning vertex list
`W : List (Fin n)` (`∀ u : Fin n, u ∈ W`), there exists a Hamiltonian cycle `w` in
`(⊤ : SimpleGraph (Fin n))` satisfying `tourCost c w ≤ closedChainCost c W hW`. -/
theorem exists_hamiltonianCycle_le_closedChainCost {n : ℕ} (hn : 3 ≤ n)
    {c : Sym2 (Fin n) → ℝ} (hc : IsMetric c) :
    ∀ (m : ℕ) (W : List (Fin n)) (_hLen : W.length ≤ m) (hW : W ≠ [])
      (_hSpan : ∀ u : Fin n, u ∈ W),
      ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
        w.IsHamiltonianCycle ∧ tourCost c w ≤ closedChainCost c W hW
  | m, W, hLen, hW, hSpan => by
    classical
    by_cases hNodup : W.Nodup
    · have hUniv : W.toFinset = Finset.univ := by
        ext u
        simp [hSpan u]
      have hExactLen : W.length = n := by
        have hc1 : W.toFinset.card = W.length := List.toFinset_card_of_nodup hNodup
        rw [hUniv, Finset.card_univ, Fintype.card_fin] at hc1
        exact hc1.symm
      obtain ⟨v, w, hw, hcost⟩ := exists_hamiltonianCycle_of_nodup_list hn W hNodup hExactLen
      exact ⟨v, w, hw, le_of_eq (hcost c)⟩
    · cases m with
      | zero =>
        have hnil : W = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLen)
        exact absurd hnil hW
      | succ m' =>
        obtain ⟨L₁, L₂, y, hL₁, hy, hWeq⟩ := exists_dup_split_nonempty_left W hNodup
        let W' := L₁ ++ L₂
        have hW'_ne : W' ≠ [] := List.append_ne_nil_of_left_ne_nil hL₁ L₂
        have hW'_len : W'.length ≤ m' := by
          have hl : W.length = W'.length + 1 := by
            simp [hWeq, W']
            omega
          omega
        have hW'_span : ∀ u : Fin n, u ∈ W' := by
          intro u
          have hu := hSpan u
          rw [hWeq] at hu
          simp only [List.mem_append, List.mem_cons] at hu
          rcases hu with h1 | rfl | h2
          · exact List.mem_append_left L₂ h1
          · exact hy
          · exact List.mem_append_right L₁ h2
        obtain ⟨v, w, hw, ih_le⟩ :=
          exists_hamiltonianCycle_le_closedChainCost hn hc m' W' hW'_len hW'_ne hW'_span
        refine ⟨v, w, hw, le_trans ih_le ?_⟩
        have hShort : closedChainCost c W' hW'_ne ≤ closedChainCost c W hW := by
          subst hWeq
          dsimp only [closedChainCost, W']
          have hhd_eq1 : (L₁ ++ L₂).head hW'_ne = L₁.head hL₁ :=
            head_append_left L₁ L₂ hL₁
          have hhd_eq2 : (L₁ ++ y :: L₂).head hW = L₁.head hL₁ :=
            head_append_left L₁ (y :: L₂) hL₁
          rw [hhd_eq1, hhd_eq2]
          cases L₂ with
          | nil =>
            have hlt_eq1 : (L₁ ++ []).getLast hW'_ne = L₁.getLast hL₁ := by simp
            have hlt_eq2 : (L₁ ++ [y]).getLast hW = y :=
              getLast_append_right L₁ [y] (List.cons_ne_nil y [])
            rw [hlt_eq1, hlt_eq2, List.append_nil,
              chainCost_append_cons c L₁ hL₁ y []]
            simp only [chainCost, add_zero]
            have htri := hc.2 (L₁.getLast hL₁) y (L₁.head hL₁)
            linarith
          | cons z rest =>
            have hz_ne : z :: rest ≠ [] := List.cons_ne_nil z rest
            have hyz_ne : y :: z :: rest ≠ [] := List.cons_ne_nil y (z :: rest)
            have hlt_eq1 : (L₁ ++ z :: rest).getLast hW'_ne = (z :: rest).getLast hz_ne :=
              getLast_append_right L₁ (z :: rest) hz_ne
            have hlt_eq2 : (L₁ ++ y :: z :: rest).getLast hW = (z :: rest).getLast hz_ne := by
              rw [getLast_append_right L₁ (y :: z :: rest) hyz_ne, List.getLast_cons hz_ne]
            rw [hlt_eq1, hlt_eq2,
              chainCost_append_cons c L₁ hL₁ z rest,
              chainCost_append_cons c L₁ hL₁ y (z :: rest)]
            simp only [chainCost]
            have htri := hc.2 (L₁.getLast hL₁) y z
            linarith
        exact hShort

end TruthMines.Results.MetricTSPOneTwoGap
