module

public import TruthMines.Results.MetricTSPOneTwoGap.OneTwoRerouting

/-!
# Tour Shortcutting and Inductive LP Cost-Range Reduction for `(1,2)`-TSP

Proves that any Hamiltonian cycle `w'` on the extended `(1,2)`-TSP instance `(n + 1, extCost c)`
shortcuts to a Hamiltonian cycle `w` on `(n, c)` of no greater cost, and concludes by induction
on `⌊lpCost c x⌋₊ - n` that every `(1,2)`-TSP Subtour-LP point `(n, c, x)` (`3 ≤ n`) reduces to
an instance `(N, c', x')` (`n ≤ N`) with `(N : ℝ) ≤ lpCost c' x' < (N : ℝ) + 1`, exact cost
preservation `lpCost c' x' = lpCost c x`, and tour-cost pullback.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset SimpleGraph

lemma walk_edges_sum_eq_chainCost_support {m : ℕ} (c : Sym2 (Fin m) → ℝ) :
    ∀ {a b : Fin m} (p : (⊤ : SimpleGraph (Fin m)).Walk a b),
      (p.edges.map c).sum = chainCost c p.support
  | _, _, Walk.nil => by simp [chainCost]
  | _, _, Walk.cons _ Walk.nil => by simp [chainCost]
  | _, _, Walk.cons _ (Walk.cons h₂ r) => by
    have ih := walk_edges_sum_eq_chainCost_support c (Walk.cons h₂ r)
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, Walk.support_cons] at ih ⊢
    rw [chainCost, ih]

lemma walk_support_head {m : ℕ} {a b : Fin m} (p : (⊤ : SimpleGraph (Fin m)).Walk a b) :
    p.support.head (Walk.support_ne_nil p) = a := by
  cases p <;> rfl

lemma walk_support_getLast {m : ℕ} {a b : Fin m} :
    ∀ (p : (⊤ : SimpleGraph (Fin m)).Walk a b),
      p.support.getLast (Walk.support_ne_nil p) = b
  | Walk.nil => rfl
  | Walk.cons _ q => by
    have hne : q.support ≠ [] := Walk.support_ne_nil q
    simp only [Walk.support_cons, List.getLast_cons hne]
    exact walk_support_getLast q

/-- Deleting any single vertex `y` from `L₁ ++ y :: L₂` (with `L₁ ++ L₂ ≠ []`) never increases
`closedChainCost` under a metric `c`. -/
lemma closedChainCost_delete_le {m : ℕ} {c : Sym2 (Fin m) → ℝ} (hc : IsMetric c)
    (L₁ L₂ : List (Fin m)) (y : Fin m) (hne : L₁ ++ L₂ ≠ []) :
    closedChainCost c (L₁ ++ L₂) hne ≤
      closedChainCost c (L₁ ++ y :: L₂) (by intro h; simp at h) := by
  have hW : L₁ ++ y :: L₂ ≠ [] := by intro h; simp at h
  cases L₁ with
  | nil =>
    simp only [List.nil_append] at hne ⊢
    cases L₂ with
    | nil => exact absurd rfl hne
    | cons z tl =>
      dsimp only [closedChainCost]
      have hztl : z :: tl ≠ [] := List.cons_ne_nil z tl
      have hhd1 : (z :: tl).head hne = z := rfl
      have hhd2 : (y :: z :: tl).head hW = y := rfl
      have hlt2 : (y :: z :: tl).getLast hW = (z :: tl).getLast hztl :=
        List.getLast_cons hztl
      have hlt1 : (z :: tl).getLast hne = (z :: tl).getLast hztl := rfl
      rw [hhd1, hhd2, hlt1, hlt2]
      simp only [chainCost]
      have htri := hc.2 ((z :: tl).getLast hztl) y z
      have hsymm : c s(y, z) = c s(z, y) := by rw [Sym2.eq_swap]
      linarith
  | cons a tl =>
    have hL₁ : a :: tl ≠ [] := List.cons_ne_nil a tl
    dsimp only [closedChainCost]
    have hhd1 : ((a :: tl) ++ L₂).head hne = (a :: tl).head hL₁ :=
      head_append_left (a :: tl) L₂ hL₁
    have hhd2 : ((a :: tl) ++ y :: L₂).head hW = (a :: tl).head hL₁ :=
      head_append_left (a :: tl) (y :: L₂) hL₁
    rw [hhd1, hhd2]
    cases L₂ with
    | nil =>
      have hlt1 : ((a :: tl) ++ []).getLast hne = (a :: tl).getLast hL₁ := by simp
      have hlt2 : ((a :: tl) ++ [y]).getLast hW = y :=
        getLast_append_right (a :: tl) [y] (List.cons_ne_nil y [])
      rw [hlt1, hlt2, List.append_nil, chainCost_append_cons c (a :: tl) hL₁ y []]
      simp only [chainCost, add_zero]
      linarith [hc.2 ((a :: tl).getLast hL₁) y ((a :: tl).head hL₁)]
    | cons z rest =>
      have hz_ne : z :: rest ≠ [] := List.cons_ne_nil z rest
      have hyz_ne : y :: z :: rest ≠ [] := List.cons_ne_nil y (z :: rest)
      have hlt1 : ((a :: tl) ++ z :: rest).getLast hne = (z :: rest).getLast hz_ne :=
        getLast_append_right (a :: tl) (z :: rest) hz_ne
      have hlt2 : ((a :: tl) ++ y :: z :: rest).getLast hW = (z :: rest).getLast hz_ne := by
        rw [getLast_append_right (a :: tl) (y :: z :: rest) hyz_ne, List.getLast_cons hz_ne]
      rw [hlt1, hlt2,
        chainCost_append_cons c (a :: tl) hL₁ z rest,
        chainCost_append_cons c (a :: tl) hL₁ y (z :: rest)]
      simp only [chainCost]
      linarith [hc.2 ((a :: tl).getLast hL₁) y z]
/-- Removing all occurrences of `Fin.last n` from a list covering every `u.castSucc` produces a
list `W : List (Fin n)` covering `Fin n` with `closedChainCost c W ≤ closedChainCost (extCost c) L`. -/
def dropLastVert {n : ℕ} : List (Fin (n + 1)) → List (Fin n) :=
  List.filterMap (Fin.lastCases none some)

lemma map_castSucc_dropLastVert_of_not_mem {n : ℕ} :
    ∀ (L : List (Fin (n + 1))), Fin.last n ∉ L → (dropLastVert L).map Fin.castSucc = L
  | [], _ => rfl
  | a :: tl, hnot => by
    have ha : a ≠ Fin.last n := fun h => hnot (h ▸ List.mem_cons_self)
    have htl : Fin.last n ∉ tl := fun h => hnot (List.mem_cons_of_mem a h)
    revert ha
    refine Fin.lastCases ?_ (fun u => ?_) a
    · intro h; exact absurd rfl h
    · intro _
      have ih := map_castSucc_dropLastVert_of_not_mem tl htl
      dsimp [dropLastVert] at ih ⊢
      simp [ih]

lemma chainCost_map_castSucc {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    ∀ (W : List (Fin n)), chainCost (extCost c) (W.map Fin.castSucc) = chainCost c W
  | [] => rfl
  | [_] => rfl
  | u :: v :: tl => by
    have ih := chainCost_map_castSucc c (v :: tl)
    simp only [List.map_cons] at ih ⊢
    rw [chainCost, chainCost, extCost_castSucc_castSucc, ih]

lemma closedChainCost_map_castSucc {n : ℕ} (c : Sym2 (Fin n) → ℝ)
    (W : List (Fin n)) (hW : W ≠ []) :
    closedChainCost (extCost c) (W.map Fin.castSucc) (by simpa using hW) =
      closedChainCost c W hW := by
  dsimp [closedChainCost]
  rw [chainCost_map_castSucc, List.getLast_map, List.head_map, extCost_castSucc_castSucc]

lemma exists_dropLast_closedChainCost_le {n : ℕ} (hn : 3 ≤ n) {c : Sym2 (Fin n) → ℝ}
    (hc : IsOneTwoMetric c) :
    ∀ (m : ℕ) (L : List (Fin (n + 1))) (_hLen : L.length ≤ m) (hL : L ≠ [])
      (_hSpan : ∀ u : Fin n, u.castSucc ∈ L),
      ∃ (W : List (Fin n)) (hW : W ≠ []),
        (∀ u : Fin n, u ∈ W) ∧
        closedChainCost c W hW ≤ closedChainCost (extCost c) L hL
  | m, L, hLen, hL, hSpan => by
    by_cases hmem : Fin.last n ∈ L
    · cases m with
      | zero => exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLen)) hL
      | succ m' =>
        obtain ⟨L₁, L₂, hEq⟩ := List.append_of_mem hmem
        let L' := L₁ ++ L₂
        have hSpan' : ∀ u : Fin n, u.castSucc ∈ L' := by
          intro u
          have hu := hSpan u
          rw [hEq] at hu
          simp only [List.mem_append, List.mem_cons] at hu
          rcases hu with h1 | h2 | h3
          · exact List.mem_append_left L₂ h1
          · exact absurd h2 (Fin.castSucc_ne_last u)
          · exact List.mem_append_right L₁ h3
        have hL' : L' ≠ [] := by
          intro hnil
          have hu := hSpan' ⟨0, by omega⟩
          rw [hnil] at hu
          simp at hu
        have hLen' : L'.length ≤ m' := by
          have hl : L.length = L'.length + 1 := by simp [hEq, L']; omega
          omega
        obtain ⟨W, hW, hWSpan, ih⟩ :=
          exists_dropLast_closedChainCost_le hn hc m' L' hLen' hL' hSpan'
        refine ⟨W, hW, hWSpan, le_trans ih ?_⟩
        subst hEq
        exact closedChainCost_delete_le (isOneTwoMetric_extCost hc).isMetric L₁ L₂ (Fin.last n) hL'
    · let W := dropLastVert L
      have hmap : W.map Fin.castSucc = L := map_castSucc_dropLastVert_of_not_mem L hmem
      have hW : W ≠ [] := by
        intro hnil
        rw [hnil] at hmap
        exact hL hmap.symm
      have hWSpan : ∀ u : Fin n, u ∈ W := by
        intro u
        have hu := hSpan u
        rw [← hmap, List.mem_map] at hu
        rcases hu with ⟨w, hw, hwEq⟩
        exact (Fin.castSucc_injective n hwEq) ▸ hw
      refine ⟨W, hW, hWSpan, ?_⟩
      have hcost := closedChainCost_map_castSucc c W hW
      have hEqCost :
          closedChainCost (extCost c) (W.map Fin.castSucc) (by simpa using hW) =
            closedChainCost (extCost c) L hL := by
        congr 1
      linarith

/-- Any Hamiltonian cycle on `(n + 1, extCost c)` shortcuts to a Hamiltonian cycle on `(n, c)` of
no greater cost. -/
theorem shortcut_hamiltonianCycle_extCost {n : ℕ} (hn : 3 ≤ n) {c : Sym2 (Fin n) → ℝ}
    (hc : IsOneTwoMetric c) {v' : Fin (n + 1)}
    (w' : (⊤ : SimpleGraph (Fin (n + 1))).Walk v' v') (hw' : w'.IsHamiltonianCycle) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ tourCost (extCost c) w' := by
  let L := w'.support
  have hL : L ≠ [] := Walk.support_ne_nil w'
  have hSpan : ∀ u : Fin n, u.castSucc ∈ L := fun u => hw'.mem_support u.castSucc
  obtain ⟨W, hW, hWSpan, hWle⟩ :=
    exists_dropLast_closedChainCost_le hn hc L.length L le_rfl hL hSpan
  obtain ⟨v, w, hw, hTourLe⟩ :=
    exists_hamiltonianCycle_le_closedChainCost hn hc.isMetric W.length W le_rfl hW hWSpan
  refine ⟨v, w, hw, le_trans hTourLe (le_trans hWle ?_)⟩
  dsimp [closedChainCost, tourCost, L]
  rw [walk_edges_sum_eq_chainCost_support, walk_support_getLast, walk_support_head,
    (isOneTwoMetric_extCost hc).1 v']
  linarith

private theorem exists_reduced_oneTwo_subtourLP_aux :
    ∀ (k : ℕ) {n : ℕ} (_hn : 3 ≤ n) {c x : Sym2 (Fin n) → ℝ}
      (_hc : IsOneTwoMetric c) (_hx : x ∈ subtourLP n)
      (_hk : lpCost c x < (n : ℝ) + ((k + 1 : ℕ) : ℝ)),
      ∃ (N : ℕ) (_hN : 3 ≤ N) (c' x' : Sym2 (Fin N) → ℝ),
        IsOneTwoMetric c' ∧ x' ∈ subtourLP N ∧
        lpCost c' x' = lpCost c x ∧
        (N : ℝ) ≤ lpCost c' x' ∧ lpCost c' x' < (N : ℝ) + 1 ∧
        (∀ {v' : Fin N} (w' : (⊤ : SimpleGraph (Fin N)).Walk v' v'),
          w'.IsHamiltonianCycle →
            ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
              w.IsHamiltonianCycle ∧ tourCost c w ≤ tourCost c' w')
  | k, n, hn, c, x, hc, hx, hk => by
    have hge_n : (n : ℝ) ≤ lpCost c x := natCast_le_lpCost_of_oneTwoMetric hc hx
    by_cases hlt : lpCost c x < (n : ℝ) + 1
    · exact ⟨n, hn, c, x, hc, hx, rfl, hge_n, hlt, fun w' hw' => ⟨_, w', hw', le_rfl⟩⟩
    · have hge1 : (n : ℝ) + 1 ≤ lpCost c x := not_lt.mp hlt
      cases k with
      | zero =>
        push_cast at hk
        linarith
      | succ k' =>
        have hStep := extWeight_mem_subtourLP_and_lpCost hc hx hge1
        let c₁ := extCost c
        let x₁ := extWeight x (rerouteDelta c x)
        have hc₁ : IsOneTwoMetric c₁ := isOneTwoMetric_extCost hc
        have hx₁ : x₁ ∈ subtourLP (n + 1) := hStep.1
        have hcost₁ : lpCost c₁ x₁ = lpCost c x := hStep.2
        have hk' : lpCost c₁ x₁ < ((n + 1 : ℕ) : ℝ) + ((k' + 1 : ℕ) : ℝ) := by
          rw [hcost₁]
          push_cast at hk ⊢
          linarith
        obtain ⟨N, hN, c', x', hc', hx', hcost', hlo', hhi', hpull'⟩ :=
          exists_reduced_oneTwo_subtourLP_aux k' (by omega : 3 ≤ n + 1) hc₁ hx₁ hk'
        refine ⟨N, hN, c', x', hc', hx', hcost'.trans hcost₁, hlo', hhi', ?_⟩
        intro v' w' hw'
        obtain ⟨v₁, w₁, hw₁, hle₁⟩ := hpull' w' hw'
        obtain ⟨v, w, hw, hle⟩ := shortcut_hamiltonianCycle_extCost hn hc w₁ hw₁
        exact ⟨v, w, hw, le_trans hle hle₁⟩

/-- **Universal-Vertex Inductive Reduction (QSWvZ Lemma 4.2)**:
Every `(1,2)`-TSP Subtour-LP instance `(n, c, x)` (`3 ≤ n`) reduces to `(N, c', x')` with
`3 ≤ N`, `IsOneTwoMetric c'`, `x' ∈ subtourLP N`, `lpCost c' x' = lpCost c x`,
`(N : ℝ) ≤ lpCost c' x' < (N : ℝ) + 1`, and metric tour pullback to `(n, c)`. -/
theorem exists_reduced_oneTwo_subtourLP {n : ℕ} (hn : 3 ≤ n) {c x : Sym2 (Fin n) → ℝ}
    (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) :
    ∃ (N : ℕ) (_hN : 3 ≤ N) (c' x' : Sym2 (Fin N) → ℝ),
      IsOneTwoMetric c' ∧ x' ∈ subtourLP N ∧
      lpCost c' x' = lpCost c x ∧
      (N : ℝ) ≤ lpCost c' x' ∧ lpCost c' x' < (N : ℝ) + 1 ∧
      (∀ {v' : Fin N} (w' : (⊤ : SimpleGraph (Fin N)).Walk v' v'),
        w'.IsHamiltonianCycle →
          ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
            w.IsHamiltonianCycle ∧ tourCost c w ≤ tourCost c' w') := by
  have hbound : lpCost c x < (n : ℝ) + (((costTwoEdges c).card + 1 : ℕ) : ℝ) := by
    rw [lpCost_eq_add_costTwoSum hc hx]
    have hle : costTwoSum c x ≤ ((costTwoEdges c).card : ℝ) := by
      dsimp [costTwoSum]
      have h1 : ∀ e ∈ costTwoEdges c, x e ≤ (1 : ℝ) := by
        intro e he
        classical
        exact edge_le_one_of_mem_subtourLP hn hx (Finset.mem_filter.mp he).1
      calc
        (∑ e ∈ costTwoEdges c, x e) ≤ ∑ _e ∈ costTwoEdges c, (1 : ℝ) :=
          Finset.sum_le_sum h1
        _ = ((costTwoEdges c).card : ℝ) := by simp
    push_cast
    linarith
  exact exists_reduced_oneTwo_subtourLP_aux (costTwoEdges c).card hn hc hx hbound

end TruthMines.Results.MetricTSPOneTwoGap
