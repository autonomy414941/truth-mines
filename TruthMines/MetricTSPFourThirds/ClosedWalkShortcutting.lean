import TruthMines.MetricTSPFourThirds.ChainTours

/-!
# Metric Closed-Walk Shortcutting and Uniform `9`-Walk `4/3`-Domination

Proves without requiring `c s(u, u) = 0` that under any `IsMetric c` on `Fin n` (`3 ≤ n`):
1. Every nonempty spanning vertex list `W : List (Fin n)` (`∀ u : Fin n, u ∈ W`) shortcuts to a
   Hamiltonian cycle `w` in `(⊤ : SimpleGraph (Fin n))` of cost at most the closed-chain cost
   `closedChainCost c W = chainCost c W + c s(W.getLast, W.head)`.
2. Every `9`-tuple of loopless spanning closed vertex lists `W : Fin 9 → List (Fin n)` whose
   cumulative off-diagonal edge multiplicity is at most `12 * x e` on every `e ∈ edgeFinset n`
   yields, for every `IsMetric c`, a Hamiltonian cycle `w` with
   `tourCost c w ≤ (4 / 3) * lpCost c x`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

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

lemma chainCost_eq_map_openChainEdges {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    ∀ (L : List (Fin n)), chainCost c L = ((openChainEdges L).map c).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp [chainCost, openChainEdges, chainCost_eq_map_openChainEdges c (b :: rest)]

/-- Number of times an unordered edge `e` is traversed by the closed vertex chain `W`. -/
def closedChainEdgeCount {n : ℕ} (W : List (Fin n)) (hW : W ≠ []) (e : Sym2 (Fin n)) : ℕ :=
  (s(W.getLast hW, W.head hW) :: openChainEdges W).count e

lemma closedChainCost_eq_sum_edgeFinset_of_loopless {n : ℕ} (c : Sym2 (Fin n) → ℝ)
    (W : List (Fin n)) (hW : W ≠ [])
    (hLoop : ∀ e ∈ s(W.getLast hW, W.head hW) :: openChainEdges W, e ∈ edgeFinset n) :
    closedChainCost c W hW =
      ∑ e ∈ edgeFinset n, c e * (closedChainEdgeCount W hW e : ℝ) := by
  dsimp [closedChainCost, closedChainEdgeCount]
  rw [chainCost_eq_map_openChainEdges]
  have h1 := list_map_sum_eq_finset_count c (edgeFinset n)
    (s(W.getLast hW, W.head hW) :: openChainEdges W) hLoop
  simp only [List.map_cons, List.sum_cons] at h1
  linarith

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

/-- **Uniform `9`-Eulerian Closed-Walk `4/3`-Domination Theorem**:
If `x : Sym2 (Fin n) → ℝ` (`3 ≤ n`) is covered by `9` loopless spanning closed vertex chains
`W : Fin 9 → List (Fin n)` whose cumulative edge multiplicity satisfies
`∑ r : Fin 9, (closedChainEdgeCount (W r) (hW r) e : ℝ) ≤ 12 * x e` on every `e ∈ edgeFinset n`,
then for every metric `IsMetric c` on `Fin n`, there exists a Hamiltonian cycle `w` in
`(⊤ : SimpleGraph (Fin n))` satisfying `tourCost c w ≤ (4 / 3) * lpCost c x`. -/
theorem exists_hamiltonianCycle_four_thirds_of_nine_closedWalks {n : ℕ} (hn : 3 ≤ n)
    (x : Sym2 (Fin n) → ℝ)
    (W : Fin 9 → List (Fin n)) (hW : ∀ r : Fin 9, W r ≠ [])
    (hSpan : ∀ (r : Fin 9) (u : Fin n), u ∈ W r)
    (hLoop : ∀ (r : Fin 9) e,
      e ∈ s((W r).getLast (hW r), (W r).head (hW r)) :: openChainEdges (W r) →
        e ∈ edgeFinset n)
    (hLoad : ∀ e ∈ edgeFinset n,
      (∑ r : Fin 9, (closedChainEdgeCount (W r) (hW r) e : ℝ)) ≤ 12 * x e)
    (c : Sym2 (Fin n) → ℝ) (hc : IsMetric c) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ((4 : ℝ) / 3) * lpCost c x := by
  choose v w hw hle using fun r : Fin 9 =>
    exists_hamiltonianCycle_le_closedChainCost hn hc (W r).length (W r) le_rfl (hW r) (hSpan r)
  let α : Fin 9 → ℝ := fun _ => (1 : ℝ) / 9
  -- Alternatively, deduce directly or via weighted average of the 9 shortcutted tours:
  have hSumTours :
      (∑ r : Fin 9, tourCost c (w r)) ≤ 12 * lpCost c x := by
    calc
      (∑ r : Fin 9, tourCost c (w r))
          ≤ ∑ r : Fin 9, closedChainCost c (W r) (hW r) :=
            Finset.sum_le_sum fun r _ => hle r
      _ = ∑ r : Fin 9, ∑ e ∈ edgeFinset n, c e * (closedChainEdgeCount (W r) (hW r) e : ℝ) := by
            refine Finset.sum_congr rfl fun r _ =>
              closedChainCost_eq_sum_edgeFinset_of_loopless c (W r) (hW r) (hLoop r)
      _ = ∑ e ∈ edgeFinset n, c e * (∑ r : Fin 9, (closedChainEdgeCount (W r) (hW r) e : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ edgeFinset n, c e * (12 * x e) := by
            refine Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_left (hLoad e he) (hc.1 e)
      _ = 12 * lpCost c x := by
            dsimp [lpCost]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
  by_contra hNo
  simp only [not_exists, not_and, not_le] at hNo
  have hgt : ∀ r : Fin 9, ((4 : ℝ) / 3) * lpCost c x < tourCost c (w r) :=
    fun r => hNo (v r) (w r) (hw r)
  have hne9 : (Finset.univ : Finset (Fin 9)).Nonempty := ⟨0, mem_univ 0⟩
  have hSumGt := Finset.sum_lt_sum_of_nonempty hne9 (fun r _ => hgt r)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumGt
  linarith

end TruthMines.MetricTSPFourThirds
