import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import TruthMines.DiagonalRamseyFiveFive.CirculantAndPaleyBarriers

/-!
# McKay–Radziszowski Neighborhood Excess Identity, $N = 49$ Extremal Pinning, and Angeltveit–McKay $N = 46$ Excess-Partition Theory

This module formalizes the double-counting and subgraph-excess architecture governing the upper
bounds on $R(5, 5)$ from McKay & Radziszowski (*J. Graph Theory* **19**(3) (1995), 309–322;
*J. Combin. Theory Ser. B* **69**(2) (1997), 193–209) through Angeltveit & McKay (*J. Graph Theory*
**89**(1) (2018), 5–13; *J. Graph Theory* **112**(3) (2026), 198–208, `arXiv:2409.15709v2`):

1. **Unconditional Neighborhood Excess Identity (`twice_neighborhood_excess_sum_eq_zero` &
   `even_order_neighborhood_excess_sum_eq_zero`)**:
   - For every $n$-vertex simple graph `F : SymGraph n`, double-counting edge-vertex incidences via
     the pointwise cancellation $(1 - a)(1 - b) - a b = 1 - a - b$ yields the exact division-free
     identity
     $$\sum_{v \in V(F)} \bigl(2 e(F_v^-) - 2 e(F_v^+) - d(v)(n - 2 d(v))\bigr) = 0,$$
     and for every even order $n = 2 k$,
     $$\sum_{v \in V(F)} \bigl(e(F_v^-) - e(F_v^+) - d(v)(k - d(v))\bigr) = 0.$$
2. **McKay–Radziszowski $N = 49$ Extremal Pinning (`mckay_radziszowski_fortyNine_extremal_pinning`)**:
   - Whereas Greenwood–Gleason parity stops at $R(5, 5) \le 25 + 25 = 50$ (since $49 \times 24$ is
     even), combining `RamseyHolds 4 5 25` with the $24$-vertex $(4, 5)$-Ramsey-free edge cap
     $E(4, 5, 24) \le 132$ forces every vertex $v$ of any $(5, 5)$-Ramsey-free $49$-vertex graph to
     satisfy $d(v) = 24$, $e(F_v^+) = 132$, $e(F_v^-) = 144$, and $e(\overline{F_v^-}) = 132$.
3. **Angeltveit–McKay $N = 46$ Self-Dual Excess Balance, Equation (5.3), and Adjacent Excess Pair
   Theorem (`fortySix_self_dual_excess_balance`, `angeltveit_mckay_alpha_add_beta_bound`,
   `exists_adjacent_excess_pair_fortySix`)**:
   - Under `RamseyHolds 4 5 25`, every vertex of a $(5, 5)$-Ramsey-free $46$-vertex graph has degree
     in $\{21, 22, 23, 24\}$, and the shifted local slack `fortySixPosSlack` satisfies the exact
     self-dual balance $(-\sum_v \operatorname{slack}(F, v)) + (-\sum_v \operatorname{slack}(\overline{F}, v)) = 46$.
   - Partitioning positive-excess vertices into $E = E_1 \cup E_2 \cup E_3$ with weight
     $\alpha(F) = 5 |E_1| + 2 |E_2| + |E_3|$ and $\beta(F) = \alpha(\overline{F})$ yields
     Angeltveit–McKay Equation (5.3)
     $$\alpha(F) + \beta(F) \ge 46 + \max(n_{21} - \bar{m}_1, 0) + \max(\bar{n}_{21} - m_1, 0),$$
     forcing $\max(\alpha(F), \beta(F)) \ge 23 \ge 21$ and guaranteeing an adjacent excess pair
     either inside $F[E]$ or inside $\overline{F}[\bar{E}]$.
-/

set_option autoImplicit false

namespace TruthMines.DiagonalRamseyFiveFive

/-! ## Section A: Neighborhood Edge Counts, Complement Duality, and Induced Subgraph Bridge -/

/-- Number of edges of `F` with both endpoints in `F.neighbors v` ($e(F_v^+)$). -/
def neighborEdges {n : ℕ} (F : SymGraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ F.adj v p.1 = true ∧ F.adj v p.2 = true ∧ F.adj p.1 p.2 = true)).card

/-- Number of edges of `F` with both endpoints in `F.nonNeighbors v` ($e(F_v^-)$). -/
def nonNeighborEdges {n : ℕ} (F : SymGraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ (p.1 ≠ v ∧ F.adj v p.1 = false) ∧
      (p.2 ≠ v ∧ F.adj v p.2 = false) ∧ F.adj p.1 p.2 = true)).card

/-- The neighborhood of `v` in `F.compl` coincides with `F.nonNeighbors v`. -/
theorem compl_neighbors_eq_nonNeighbors {n : ℕ} (F : SymGraph n) (v : Fin n) :
    F.compl.neighbors v = F.nonNeighbors v := by
  ext u
  simp only [SymGraph.neighbors, SymGraph.nonNeighbors, SymGraph.compl, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hEq : v = u
  · subst hEq; simp
  · have huv : u ≠ v := Ne.symm hEq
    simp [hEq, huv]

/-- General double-counting identity expressing twice the undirected edge count inside any vertex
predicate `P` as an ordered double sum over `Fin n`. -/
theorem two_mul_filtered_edges_eq_ordered_sum {n : ℕ} (F : SymGraph n)
    (P : Fin n → Prop) [DecidablePred P] :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true)).card =
      ∑ x : Fin n, ∑ y : Fin n,
        (if P x ∧ P y ∧ F.adj x y = true then 1 else 0) := by
  have hUnivProd :
      (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext ⟨u, v⟩; simp
  have hProd :
      (∑ x : Fin n, ∑ y : Fin n,
        (if P x ∧ P y ∧ F.adj x y = true then 1 else 0)) =
      ∑ p : Fin n × Fin n,
        (if P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true then 1 else 0) := by
    rw [hUnivProd, Finset.sum_product]
  rw [hProd]
  have hSplit :
      ∀ p : Fin n × Fin n,
        (if P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true then (1 : ℕ) else 0) =
          (if p.1 < p.2 ∧ P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true then 1 else 0) +
          (if p.2 < p.1 ∧ P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true then 1 else 0) := by
    rintro ⟨u, v⟩
    by_cases hCond : P u ∧ P v ∧ F.adj u v = true
    · rcases hCond with ⟨hPu, hPv, hAdj⟩
      have hNe : u ≠ v := by
        intro hEq; subst hEq
        rw [F.loopless u] at hAdj; contradiction
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · have hNotGt : ¬ v < u := Nat.not_lt.mpr (le_of_lt hLt)
        simp [hPu, hPv, hAdj, hLt, hNotGt]
      · have hNotLt : ¬ u < v := Nat.not_lt.mpr (le_of_lt hGt)
        simp [hPu, hPv, hAdj, hGt, hNotLt]
    · have hFalse : (P u ∧ P v ∧ F.adj u v = true) = False := propext ⟨hCond, False.elim⟩
      simp [hFalse]
  simp_rw [hSplit, Finset.sum_add_distrib]
  have hSwap :
      (∑ p : Fin n × Fin n,
        if p.2 < p.1 ∧ P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true then 1 else 0) =
      ∑ p : Fin n × Fin n,
        if p.1 < p.2 ∧ P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true then 1 else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hLt : p.1 < p.2 <;> by_cases hP1 : P p.1 <;> by_cases hP2 : P p.2 <;>
      simp [hLt, hP1, hP2, F.symm p.2 p.1]
  rw [hSwap, ← Nat.two_mul]
  congr 1
  exact finset_card_filter_eq_sum Finset.univ
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ P p.1 ∧ P p.2 ∧ F.adj p.1 p.2 = true)

theorem two_mul_neighborEdges_eq_sum {n : ℕ} (F : SymGraph n) (v : Fin n) :
    2 * neighborEdges F v =
      ∑ x : Fin n, ∑ y : Fin n,
        (if F.adj v x = true ∧ F.adj v y = true ∧ F.adj x y = true then 1 else 0) :=
  two_mul_filtered_edges_eq_ordered_sum F (fun u => F.adj v u = true)

theorem two_mul_nonNeighborEdges_eq_sum {n : ℕ} (F : SymGraph n) (v : Fin n) :
    2 * nonNeighborEdges F v =
      ∑ x : Fin n, ∑ y : Fin n,
        (if (x ≠ v ∧ F.adj v x = false) ∧ (y ≠ v ∧ F.adj v y = false) ∧
            F.adj x y = true then 1 else 0) :=
  two_mul_filtered_edges_eq_ordered_sum F (fun u => u ≠ v ∧ F.adj v u = false)

/-- Partition of unordered pairs inside `F.nonNeighbors v` into edges of `F` (`nonNeighborEdges F v`)
and edges of `F.compl` (`neighborEdges F.compl v`):
`2 * (e(F_v^-) + e(F̄_v^-)) = |N̄(v)| * (|N̄(v)| - 1)`. -/
theorem two_mul_nonNeighborEdges_add_compl_neighborEdges {n : ℕ} (F : SymGraph n) (v : Fin n) :
    2 * (nonNeighborEdges F v + neighborEdges F.compl v) =
      (F.nonNeighbors v).card * ((F.nonNeighbors v).card - 1) := by
  rw [Nat.mul_add, two_mul_nonNeighborEdges_eq_sum, two_mul_neighborEdges_eq_sum,
      ← Finset.sum_add_distrib]
  have hInner :
      ∀ x : Fin n,
        (∑ y : Fin n,
          (if (x ≠ v ∧ F.adj v x = false) ∧ (y ≠ v ∧ F.adj v y = false) ∧
              F.adj x y = true then 1 else 0)) +
        (∑ y : Fin n,
          (if F.compl.adj v x = true ∧ F.compl.adj v y = true ∧
              F.compl.adj x y = true then 1 else 0)) =
        ∑ y : Fin n,
          (if x ∈ F.nonNeighbors v ∧ y ∈ F.nonNeighbors v ∧ x ≠ y then 1 else 0) := by
    intro x
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [SymGraph.nonNeighbors, SymGraph.compl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxv : x = v
    · subst hxv; simp
    · have hvx : v ≠ x := Ne.symm hxv
      by_cases hyv : y = v
      · subst hyv; simp [hvx]
      · have hvy : v ≠ y := Ne.symm hyv
        by_cases hxy : x = y
        · subst hxy; simp [F.loopless x]
        · simp only [hxv, hvx, hyv, hvy, hxy, ne_eq, not_false_eq_true, true_and, ↓reduceIte,
            Bool.not_eq_true']
          cases F.adj v x <;> cases F.adj v y <;> cases F.adj x y <;> simp
  simp_rw [hInner]
  have hRow :
      ∀ x : Fin n,
        (∑ y : Fin n, if x ∈ F.nonNeighbors v ∧ y ∈ F.nonNeighbors v ∧ x ≠ y then 1 else 0) =
          if x ∈ F.nonNeighbors v then (F.nonNeighbors v).card - 1 else 0 := by
    intro x
    by_cases hx : x ∈ F.nonNeighbors v
    · simp only [hx, true_and, ↓reduceIte]
      have hErase :
          (F.nonNeighbors v).erase x =
            Finset.univ.filter (fun y : Fin n => y ∈ F.nonNeighbors v ∧ x ≠ y) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hCard := finset_card_filter_eq_sum Finset.univ
        (fun y : Fin n => y ∈ F.nonNeighbors v ∧ x ≠ y)
      rw [← hErase, Finset.card_erase_of_mem hx] at hCard
      exact hCard.symm
    · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hRow, ← Finset.sum_filter]
  have hFilterU : Finset.univ.filter (fun x : Fin n => x ∈ F.nonNeighbors v) = F.nonNeighbors v := by
    ext x; simp
  rw [hFilterU, Finset.sum_const]; simp

/-- The edge count of the induced `SymGraph` on `F.neighbors v` agrees with `neighborEdges F v`. -/
theorem induce_finEmb_neighbors_edgeCount {n m : ℕ} (F : SymGraph n) (v : Fin n)
    (hCard : (F.neighbors v).card = m) :
    (F.induce (finEmbOfLeCard (F.neighbors v) (le_of_eq hCard.symm))).edgeCount =
      neighborEdges F v := by
  let U := F.neighbors v
  let emb := finEmbOfLeCard U (le_of_eq hCard.symm)
  have hImgSub : Finset.univ.map emb ⊆ U := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact finEmbOfLeCard_mem U (le_of_eq hCard.symm) i
  have hImgEq : Finset.univ.map emb = U := by
    apply Finset.eq_of_subset_of_card_le hImgSub
    dsimp [U]
    simp [hCard]
  have hLhs :=
    two_mul_filtered_edges_eq_ordered_sum (F.induce emb) (fun _ : Fin m => True)
  have hEdgeDef :
      (Finset.univ.filter (fun p : Fin m × Fin m =>
        p.1 < p.2 ∧ True ∧ True ∧ (F.induce emb).adj p.1 p.2 = true)).card =
      (F.induce emb).edgeCount := by
    unfold SymGraph.edgeCount
    apply congrArg Finset.card
    ext p
    simp
  rw [hEdgeDef] at hLhs
  have hMapSum :
      (∑ i : Fin m, ∑ j : Fin m,
        (if True ∧ True ∧ (F.induce emb).adj i j = true then 1 else 0)) =
      ∑ x ∈ U, ∑ y ∈ U, (if F.adj x y = true then 1 else 0) := by
    rw [← hImgEq, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [SymGraph.induce]
  rw [hMapSum] at hLhs
  have hRhs := two_mul_neighborEdges_eq_sum F v
  have hFilterEq :
      (∑ x ∈ U, ∑ y ∈ U, (if F.adj x y = true then 1 else 0)) =
      ∑ x : Fin n, ∑ y : Fin n,
        (if F.adj v x = true ∧ F.adj v y = true ∧ F.adj x y = true then 1 else 0) := by
    have hU : U = Finset.univ.filter (fun u : Fin n => F.adj v u = true) := rfl
    rw [hU, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hvx : F.adj v x = true
    · simp only [hvx, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hvy : F.adj v y = true <;> simp [hvy]
    · simp only [hvx, Bool.false_eq_true, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro y _
      simp
  rw [hFilterEq, ← hRhs] at hLhs
  dsimp [emb, U] at hLhs
  omega

/-- Ramsey-freeness inherited by any `m`-vertex induced subgraph of `F.neighbors v`. -/
theorem isRamseyFree_induce_neighbors {n m s t : ℕ} {F : SymGraph n} {v : Fin n}
    (hFree : IsRamseyFree F (s + 1) (t + 1)) (hm : m ≤ (F.neighbors v).card) :
    IsRamseyFree (F.induce (finEmbOfLeCard (F.neighbors v) hm)) s (t + 1) := by
  refine ⟨fun hCl => hFree.1 (hasClique_succ_of_neighbors hm hCl),
          fun hIn => hFree.2 (hasIndep_of_induce _ hIn)⟩

/-! ## Section B: Unconditional McKay–Radziszowski–Angeltveit Neighborhood Excess Identity -/

/-- Pointwise quadratic-cancellation identity $(1 - a)(1 - b) - a b = 1 - a - b$ along any edge
`F.adj x y = true`, valid for every vertex `v : Fin n` (including `v = x` and `v = y`). -/
theorem edge_vertex_indicator_diff_identity {n : ℕ} (F : SymGraph n)
    {x y : Fin n} (hxy : F.adj x y = true) (v : Fin n) :
    ((if (x ≠ v ∧ F.adj v x = false) ∧ (y ≠ v ∧ F.adj v y = false) then (1 : ℤ) else 0) -
     (if F.adj v x = true ∧ F.adj v y = true then (1 : ℤ) else 0)) =
    (1 : ℤ) - (if F.adj x v = true then 1 else 0) - (if F.adj y v = true then 1 else 0) := by
  by_cases hvx : v = x
  · subst hvx
    have hyx : F.adj y v = true := by rw [F.symm]; exact hxy
    simp [F.loopless v, hyx]
  · have hxv : x ≠ v := Ne.symm hvx
    by_cases hvy : v = y
    · subst hvy
      simp [F.loopless v, hxy]
    · have hyv : y ≠ v := Ne.symm hvy
      rw [F.symm v x, F.symm v y]
      cases F.adj x v <;> cases F.adj y v <;> simp [hxv, hyv]

/-- Helper casting `|F.neighbors u|` to an indicator sum over `ℤ`. -/
theorem neighbors_card_int_eq_sum {n : ℕ} (F : SymGraph n) (u : Fin n) :
    ((F.neighbors u).card : ℤ) =
      ∑ w : Fin n, (if F.adj u w = true then (1 : ℤ) else 0) := by
  have hNat := finset_card_filter_eq_sum (Finset.univ : Finset (Fin n)) (fun w => F.adj u w = true)
  have hCast : ((F.neighbors u).card : ℤ) =
      ((∑ w : Fin n, if F.adj u w = true then 1 else 0 : ℕ) : ℤ) :=
    congrArg Nat.cast hNat
  push_cast at hCast
  exact hCast

/-- **Unconditional McKay–Radziszowski Neighborhood Excess Identity**
(McKay & Radziszowski 1997; Angeltveit & McKay `arXiv:2409.15709v2`, Eq. 1.2):
For every $n$-vertex simple graph `F : SymGraph n`,
$$\sum_{v \in \operatorname{Fin} n}
  \bigl(2 e(F_v^-) - 2 e(F_v^+) - d(v)(n - 2 d(v))\bigr) = 0.$$ -/
theorem twice_neighborhood_excess_sum_eq_zero {n : ℕ} (F : SymGraph n) :
    ∑ v : Fin n,
      (2 * (nonNeighborEdges F v : ℤ) -
       2 * (neighborEdges F v : ℤ) -
       ((F.neighbors v).card : ℤ) * ((n : ℤ) - 2 * ((F.neighbors v).card : ℤ))) = 0 := by
  have hPosCast : ∀ v : Fin n,
      2 * (neighborEdges F v : ℤ) =
        ∑ x : Fin n, ∑ y : Fin n,
          (if F.adj v x = true ∧ F.adj v y = true ∧ F.adj x y = true then (1 : ℤ) else 0) := by
    intro v
    have hNat := congrArg (Nat.cast (R := ℤ)) (two_mul_neighborEdges_eq_sum F v)
    push_cast at hNat
    exact hNat
  have hNegCast : ∀ v : Fin n,
      2 * (nonNeighborEdges F v : ℤ) =
        ∑ x : Fin n, ∑ y : Fin n,
          (if (x ≠ v ∧ F.adj v x = false) ∧ (y ≠ v ∧ F.adj v y = false) ∧
              F.adj x y = true then (1 : ℤ) else 0) := by
    intro v
    have hNat := congrArg (Nat.cast (R := ℤ)) (two_mul_nonNeighborEdges_eq_sum F v)
    push_cast at hNat
    exact hNat
  suffices hMain :
      (∑ v : Fin n, (2 * (nonNeighborEdges F v : ℤ) - 2 * (neighborEdges F v : ℤ))) =
      ∑ v : Fin n, ((F.neighbors v).card : ℤ) * ((n : ℤ) - 2 * ((F.neighbors v).card : ℤ)) by
    rw [Finset.sum_sub_distrib, hMain, sub_self]
  have hDiff :
      (∑ v : Fin n, (2 * (nonNeighborEdges F v : ℤ) - 2 * (neighborEdges F v : ℤ))) =
      ∑ v : Fin n, ∑ x : Fin n, ∑ y : Fin n,
        (if F.adj x y = true then
          ((if (x ≠ v ∧ F.adj v x = false) ∧ (y ≠ v ∧ F.adj v y = false) then (1 : ℤ) else 0) -
           (if F.adj v x = true ∧ F.adj v y = true then (1 : ℤ) else 0))
         else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hNegCast v, hPosCast v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : F.adj x y = true <;> simp [hxy]
  rw [hDiff, Finset.sum_comm]
  have hSwap2 :
      (∑ x : Fin n, ∑ v : Fin n, ∑ y : Fin n,
        (if F.adj x y = true then
          ((if (x ≠ v ∧ F.adj v x = false) ∧ (y ≠ v ∧ F.adj v y = false) then (1 : ℤ) else 0) -
           (if F.adj v x = true ∧ F.adj v y = true then (1 : ℤ) else 0))
         else 0)) =
      ∑ x : Fin n, ∑ y : Fin n,
        (if F.adj x y = true then
          ((n : ℤ) - ((F.neighbors x).card : ℤ) - ((F.neighbors y).card : ℤ))
         else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : F.adj x y = true
    · simp only [hxy, ↓reduceIte]
      have hInner :
          (∑ v : Fin n,
            ((if (x ≠ v ∧ F.adj v x = false) ∧ (y ≠ v ∧ F.adj v y = false) then (1 : ℤ) else 0) -
             (if F.adj v x = true ∧ F.adj v y = true then (1 : ℤ) else 0))) =
          ∑ v : Fin n,
            ((1 : ℤ) - (if F.adj x v = true then 1 else 0) -
              (if F.adj y v = true then 1 else 0)) :=
        Finset.sum_congr rfl fun v _ => edge_vertex_indicator_diff_identity F hxy v
      rw [hInner, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [← neighbors_card_int_eq_sum F x, ← neighbors_card_int_eq_sum F y]
      simp
    · simp [hxy]
  rw [hSwap2]
  have hSplitXY :
      (∑ x : Fin n, ∑ y : Fin n,
        (if F.adj x y = true then
          ((n : ℤ) - ((F.neighbors x).card : ℤ) - ((F.neighbors y).card : ℤ))
         else 0)) =
      (∑ x : Fin n, ∑ y : Fin n,
        if F.adj x y = true then ((n : ℤ) - ((F.neighbors x).card : ℤ)) else 0) -
      (∑ x : Fin n, ∑ y : Fin n,
        if F.adj x y = true then ((F.neighbors y).card : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : F.adj x y = true <;> simp [hxy, sub_sub]
  rw [hSplitXY]
  have hTerm1 :
      (∑ x : Fin n, ∑ y : Fin n,
        if F.adj x y = true then ((n : ℤ) - ((F.neighbors x).card : ℤ)) else 0) =
      ∑ x : Fin n, ((F.neighbors x).card : ℤ) * ((n : ℤ) - ((F.neighbors x).card : ℤ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hFactor :
        (∑ y : Fin n,
          if F.adj x y = true then ((n : ℤ) - ((F.neighbors x).card : ℤ)) else 0) =
        (∑ y : Fin n, if F.adj x y = true then (1 : ℤ) else 0) *
          ((n : ℤ) - ((F.neighbors x).card : ℤ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : F.adj x y = true <;> simp [hxy]
    rw [hFactor, ← neighbors_card_int_eq_sum F x]
  have hTerm2 :
      (∑ x : Fin n, ∑ y : Fin n,
        if F.adj x y = true then ((F.neighbors y).card : ℤ) else 0) =
      ∑ y : Fin n, ((F.neighbors y).card : ℤ) * ((F.neighbors y).card : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hFactor :
        (∑ x : Fin n, if F.adj x y = true then ((F.neighbors y).card : ℤ) else 0) =
        (∑ x : Fin n, if F.adj y x = true then (1 : ℤ) else 0) * ((F.neighbors y).card : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [F.symm x y]
      by_cases hyx : F.adj y x = true <;> simp [hyx]
    rw [hFactor, ← neighbors_card_int_eq_sum F y]
  rw [hTerm1, hTerm2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **Division-Free Even-Order Neighborhood Excess Identity** ($n = 2 k$):
For every $(2 k)$-vertex simple graph `F : SymGraph (2 * k)`,
$$\sum_{v \in \operatorname{Fin} (2 k)}
  \bigl(e(F_v^-) - e(F_v^+) - d(v)(k - d(v))\bigr) = 0.$$ -/
theorem even_order_neighborhood_excess_sum_eq_zero {k : ℕ} (F : SymGraph (2 * k)) :
    ∑ v : Fin (2 * k),
      ((nonNeighborEdges F v : ℤ) -
       (neighborEdges F v : ℤ) -
       ((F.neighbors v).card : ℤ) * ((k : ℤ) - ((F.neighbors v).card : ℤ))) = 0 := by
  have hTwice := twice_neighborhood_excess_sum_eq_zero F
  have hScale :
      2 * (∑ v : Fin (2 * k),
        ((nonNeighborEdges F v : ℤ) -
         (neighborEdges F v : ℤ) -
         ((F.neighbors v).card : ℤ) * ((k : ℤ) - ((F.neighbors v).card : ℤ)))) =
      ∑ v : Fin (2 * k),
        (2 * (nonNeighborEdges F v : ℤ) -
         2 * (neighborEdges F v : ℤ) -
         ((F.neighbors v).card : ℤ) * (((2 * k : ℕ) : ℤ) - 2 * ((F.neighbors v).card : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast
    ring
  rw [hTwice] at hScale
  omega

/-! ## Section C: Degree Window Under $R(4, 5) \le 25$ and McKay–Radziszowski $N = 49$ Pinning -/

/-- Under `RamseyHolds 4 5 25`, every vertex of a $(5, 5)$-Ramsey-free graph on $n \ge 25$ vertices
has degree in $[n - 25, 24]$ and non-degree in $[n - 25, 24]$. -/
theorem degree_window_of_ramseyFree_five_five {n : ℕ} (hn : 25 ≤ n)
    (hFourFive : RamseyHolds 4 5 25)
    {F : SymGraph n} (hFree : IsRamseyFree F 5 5) (v : Fin n) :
    n - 25 ≤ (F.neighbors v).card ∧ (F.neighbors v).card ≤ 24 ∧
    n - 25 ≤ (F.nonNeighbors v).card ∧ (F.nonNeighbors v).card ≤ 24 := by
  have hPart := neighbors_card_add_nonNeighbors_card_add_one F v
  have hDegLe : (F.neighbors v).card ≤ 24 := by
    by_contra hNot
    have hGe : 25 ≤ (F.neighbors v).card := by omega
    rcases hFourFive (F.induce (finEmbOfLeCard (F.neighbors v) hGe)) with hCl | hIn
    · exact hFree.1 (hasClique_succ_of_neighbors hGe hCl)
    · exact hFree.2 (hasIndep_of_induce _ hIn)
  have hFiveFour : RamseyHolds 5 4 25 := (ramseyHolds_comm 4 5 25).mp hFourFive
  have hNonDegLe : (F.nonNeighbors v).card ≤ 24 := by
    by_contra hNot
    have hGe : 25 ≤ (F.nonNeighbors v).card := by omega
    rcases hFiveFour (F.induce (finEmbOfLeCard (F.nonNeighbors v) hGe)) with hCl | hIn
    · exact hFree.1 (hasClique_of_induce _ hCl)
    · exact hFree.2 (hasIndep_succ_of_nonNeighbors hGe hIn)
  omega

/-- Elementary finite-sum vanishing lemma over `ℤ`: a sum of non-negative integers vanishes only if
every summand vanishes. -/
theorem int_sum_nonneg_of_forall {α : Type} (s : Finset α) (g : α → ℤ)
    (hNonneg : ∀ x ∈ s, 0 ≤ g x) : 0 ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      have ha0 : 0 ≤ g a := hNonneg a (Finset.mem_insert_self a s')
      have hs0 : 0 ≤ ∑ x ∈ s', g x :=
        ih (fun x hx => hNonneg x (Finset.mem_insert_of_mem hx))
      omega

theorem eq_zero_of_univ_sum_nonneg_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    (g : α → ℤ) (hNonneg : ∀ x : α, 0 ≤ g x) (hZero : ∑ x : α, g x = 0) (x : α) :
    g x = 0 := by
  have hSplit := Finset.add_sum_erase (Finset.univ : Finset α) g (Finset.mem_univ x)
  rw [hZero] at hSplit
  have hRest : 0 ≤ ∑ y ∈ (Finset.univ : Finset α).erase x, g y :=
    int_sum_nonneg_of_forall _ g (fun y _ => hNonneg y)
  have hx0 : 0 ≤ g x := hNonneg x
  omega

/-- **McKay–Radziszowski $N = 49$ Extremal Pinning Theorem** (*J. Combin. Theory Ser. B* **69**
(1997), 193–209):
Under $R(4, 5) \le 25$ (`RamseyHolds 4 5 25`) and the $24$-vertex $(4, 5)$-Ramsey-free edge bound
$E(4, 5, 24) \le 132$, every vertex $v$ of any $(5, 5)$-Ramsey-free graph `F : SymGraph 49` is
pinned to the unique extremal neighborhood profile
$$d(v) = 24, \quad |N̄(v)| = 24, \quad e(F_v^+) = 132, \quad e(F_v^-) = 144, \quad e(\overline{F_v^-}) = 132.$$ -/
theorem mckay_radziszowski_fortyNine_extremal_pinning
    (hFourFive : RamseyHolds 4 5 25)
    (hEdgeCapTwentyFour : ∀ H : SymGraph 24, IsRamseyFree H 4 5 → H.edgeCount ≤ 132)
    {F : SymGraph 49} (hFree : IsRamseyFree F 5 5) (v : Fin 49) :
    (F.neighbors v).card = 24 ∧
      (F.nonNeighbors v).card = 24 ∧
      neighborEdges F v = 132 ∧
      nonNeighborEdges F v = 144 ∧
      neighborEdges F.compl v = 132 := by
  have hLocal : ∀ u : Fin 49,
      (F.neighbors u).card = 24 ∧
        (F.nonNeighbors u).card = 24 ∧
        neighborEdges F u ≤ 132 ∧
        neighborEdges F.compl u ≤ 132 ∧
        nonNeighborEdges F u + neighborEdges F.compl u = 276 := by
    intro u
    have hWin := degree_window_of_ramseyFree_five_five (by decide : 25 ≤ 49) hFourFive hFree u
    have hDeg : (F.neighbors u).card = 24 := by omega
    have hNonDeg : (F.nonNeighbors u).card = 24 := by omega
    have hPosLe : neighborEdges F u ≤ 132 := by
      rw [← induce_finEmb_neighbors_edgeCount F u hDeg]
      exact hEdgeCapTwentyFour _ (isRamseyFree_induce_neighbors hFree (le_of_eq hDeg.symm))
    have hComplDeg : (F.compl.neighbors u).card = 24 := by
      rw [compl_neighbors_eq_nonNeighbors]; exact hNonDeg
    have hFreeCompl : IsRamseyFree F.compl 5 5 := isRamseyFree_compl_symm hFree
    have hNegComplLe : neighborEdges F.compl u ≤ 132 := by
      rw [← induce_finEmb_neighbors_edgeCount F.compl u hComplDeg]
      exact hEdgeCapTwentyFour _ (isRamseyFree_induce_neighbors hFreeCompl (le_of_eq hComplDeg.symm))
    have hPairSum := two_mul_nonNeighborEdges_add_compl_neighborEdges F u
    rw [hNonDeg] at hPairSum
    exact ⟨hDeg, hNonDeg, hPosLe, hNegComplLe, by omega⟩
  let term : Fin 49 → ℤ := fun u =>
    2 * (nonNeighborEdges F u : ℤ) - 2 * (neighborEdges F u : ℤ) -
      ((F.neighbors u).card : ℤ) * ((49 : ℤ) - 2 * ((F.neighbors u).card : ℤ))
  have hTermNonneg : ∀ u : Fin 49, 0 ≤ term u := by
    intro u
    obtain ⟨hDeg, _, hPosLe, hNegComplLe, hSum⟩ := hLocal u
    dsimp [term]
    rw [hDeg]
    omega
  have hTermZero : term v = 0 :=
    eq_zero_of_univ_sum_nonneg_eq_zero term hTermNonneg
      (twice_neighborhood_excess_sum_eq_zero F) v
  obtain ⟨hDeg, hNonDeg, hPosLe, hNegComplLe, hSum⟩ := hLocal v
  dsimp [term] at hTermZero
  rw [hDeg] at hTermZero
  refine ⟨hDeg, hNonDeg, by omega, by omega, by omega⟩

/-! ## Section D: Angeltveit–McKay $N = 46$ Self-Dual Excess Balance and Equation (5.3) -/

/-- Shifted positive-neighborhood slack at vertex `v` of `F : SymGraph 46`
(Angeltveit & McKay `arXiv:2409.15709v2`, Section 3):
$127 - e(F_v^+)$ at $d = 24$, $118 - e(F_v^+)$ at $d = 23$, $112 - e(F_v^+)$ at $d = 22$, and
$106 - e(F_v^+)$ at $d = 21$. -/
def fortySixPosSlack (F : SymGraph 46) (v : Fin 46) : ℤ :=
  let d := (F.neighbors v).card
  if d = 24 then 127 - (neighborEdges F v : ℤ)
  else if d = 23 then 118 - (neighborEdges F v : ℤ)
  else if d = 22 then 112 - (neighborEdges F v : ℤ)
  else 106 - (neighborEdges F v : ℤ)

/-- **Angeltveit–McKay $N = 46$ Self-Dual Excess Balance** (`arXiv:2409.15709v2`, Section 3):
Under `RamseyHolds 4 5 25`, every vertex of any $(5, 5)$-Ramsey-free `F : SymGraph 46` has degree in
$\{21, 22, 23, 24\}$, satisfies the pointwise self-dual decomposition
$$\operatorname{slack}(\overline{F}, v) + \operatorname{slack}(F, v) + 1
  = e(F_v^-) - e(F_v^+) - d(v)(23 - d(v)),$$
and obeys the global balance
$$\Bigl(-\sum_{v \in \operatorname{Fin} 46} \operatorname{slack}(F, v)\Bigr) +
  \Bigl(-\sum_{v \in \operatorname{Fin} 46} \operatorname{slack}(\overline{F}, v)\Bigr) = 46.$$ -/
theorem fortySix_self_dual_excess_balance
    (hFourFive : RamseyHolds 4 5 25)
    {F : SymGraph 46} (hFree : IsRamseyFree F 5 5) :
    (∀ v : Fin 46, 21 ≤ (F.neighbors v).card ∧ (F.neighbors v).card ≤ 24) ∧
    (∀ v : Fin 46,
      fortySixPosSlack F.compl v + fortySixPosSlack F v + 1 =
        (nonNeighborEdges F v : ℤ) - (neighborEdges F v : ℤ) -
          ((F.neighbors v).card : ℤ) * (23 - ((F.neighbors v).card : ℤ))) ∧
    ((- ∑ v : Fin 46, fortySixPosSlack F v) +
     (- ∑ v : Fin 46, fortySixPosSlack F.compl v) = 46) := by
  have hDegRange : ∀ v : Fin 46, 21 ≤ (F.neighbors v).card ∧ (F.neighbors v).card ≤ 24 := by
    intro v
    have hWin := degree_window_of_ramseyFree_five_five (by decide : 25 ≤ 46) hFourFive hFree v
    omega
  have hPointwise : ∀ v : Fin 46,
      fortySixPosSlack F.compl v + fortySixPosSlack F v + 1 =
        (nonNeighborEdges F v : ℤ) - (neighborEdges F v : ℤ) -
          ((F.neighbors v).card : ℤ) * (23 - ((F.neighbors v).card : ℤ)) := by
    intro v
    have hDR := hDegRange v
    have hPart := neighbors_card_add_nonNeighbors_card_add_one F v
    have hComplCard : (F.compl.neighbors v).card = (F.nonNeighbors v).card := by
      rw [compl_neighbors_eq_nonNeighbors]
    have hPair := two_mul_nonNeighborEdges_add_compl_neighborEdges F v
    unfold fortySixPosSlack
    rw [hComplCard]
    have hCases :
        (F.neighbors v).card = 21 ∨ (F.neighbors v).card = 22 ∨
        (F.neighbors v).card = 23 ∨ (F.neighbors v).card = 24 := by omega
    rcases hCases with hD | hD | hD | hD
    · have hND : (F.nonNeighbors v).card = 24 := by omega
      rw [hND] at hPair
      dsimp only
      rw [hD, hND]
      simp; omega
    · have hND : (F.nonNeighbors v).card = 23 := by omega
      rw [hND] at hPair
      dsimp only
      rw [hD, hND]
      simp; omega
    · have hND : (F.nonNeighbors v).card = 22 := by omega
      rw [hND] at hPair
      dsimp only
      rw [hD, hND]
      simp; omega
    · have hND : (F.nonNeighbors v).card = 21 := by omega
      rw [hND] at hPair
      dsimp only
      rw [hD, hND]
      simp; omega
  refine ⟨hDegRange, hPointwise, ?_⟩
  have hEven := even_order_neighborhood_excess_sum_eq_zero (k := 23) F
  have hSumEq :
      (∑ v : Fin 46, (fortySixPosSlack F.compl v + fortySixPosSlack F v + 1)) = 0 := by
    have hCongr :
        (∑ v : Fin 46, (fortySixPosSlack F.compl v + fortySixPosSlack F v + 1)) =
        ∑ v : Fin 46,
          ((nonNeighborEdges F v : ℤ) - (neighborEdges F v : ℤ) -
            ((F.neighbors v).card : ℤ) * (23 - ((F.neighbors v).card : ℤ))) :=
      Finset.sum_congr rfl fun v _ => hPointwise v
    rw [hCongr]
    exact hEven
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hSumEq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hSumEq
  omega

/-- Heavy positive-excess tier $E_1(F) = \{v \mid d(v) = 24 \land e(F_v^+) \ge 128\}$. -/
def excessTierHeavy (F : SymGraph 46) : Finset (Fin 46) :=
  Finset.univ.filter (fun v => (F.neighbors v).card = 24 ∧ 128 ≤ neighborEdges F v)

/-- Medium positive-excess tier $E_2(F) = \{v \mid d(v) = 23 \land e(F_v^+) \ge 119\}$. -/
def excessTierMedium (F : SymGraph 46) : Finset (Fin 46) :=
  Finset.univ.filter (fun v => (F.neighbors v).card = 23 ∧ 119 ≤ neighborEdges F v)

/-- Light positive-excess tier
$E_3(F) = \{v \mid (d(v) = 22 \land e(F_v^+) \ge 113) \lor (d(v) = 21 \land e(F_v^+) \ge 107)\}$. -/
def excessTierLight (F : SymGraph 46) : Finset (Fin 46) :=
  Finset.univ.filter (fun v =>
    ((F.neighbors v).card = 22 ∧ 113 ≤ neighborEdges F v) ∨
    ((F.neighbors v).card = 21 ∧ 107 ≤ neighborEdges F v))

/-- Combined positive-excess vertex set $E(F) = E_1(F) \cup E_2(F) \cup E_3(F)$. -/
def excessVertices (F : SymGraph 46) : Finset (Fin 46) :=
  excessTierHeavy F ∪ excessTierMedium F ∪ excessTierLight F

/-- Angeltveit–McKay excess weight $\alpha(F) = 5 |E_1(F)| + 2 |E_2(F)| + |E_3(F)|$
(so $\beta(F) = \alpha(\overline{F})$). -/
def excessWeightAlpha (F : SymGraph 46) : ℕ :=
  5 * (excessTierHeavy F).card + 2 * (excessTierMedium F).card + (excessTierLight F).card

/-- Vertices of degree $21$ in `F : SymGraph 46` ($n_{21} = |\operatorname{degreeTwentyOneVertices} F|$). -/
def degreeTwentyOneVertices (F : SymGraph 46) : Finset (Fin 46) :=
  Finset.univ.filter (fun v => (F.neighbors v).card = 21)

/-- Local neighborhood edge caps established in Lemmas 3.1–3.2 of Angeltveit & McKay
(`arXiv:2409.15709v2`) for $(5, 5)$-Ramsey-free $46$-vertex graphs:
$e^+ \le 132$ with $e^+ \ne 127$ at $d = 24$, $e^+ \le 120$ at $d = 23$, $e^+ \le 113$ at $d = 22$,
and $e^+ \le 107$ at $d = 21$. -/
def SatisfiesAngeltveitMcKayLocalCaps (H : SymGraph 46) : Prop :=
  ∀ v : Fin 46,
    ((H.neighbors v).card = 24 → neighborEdges H v ≤ 132 ∧ neighborEdges H v ≠ 127) ∧
    ((H.neighbors v).card = 23 → neighborEdges H v ≤ 120) ∧
    ((H.neighbors v).card = 22 → neighborEdges H v ≤ 113) ∧
    ((H.neighbors v).card = 21 → neighborEdges H v ≤ 107)

/-- Exact disjoint-union cardinality `|E(F)| = |E_1(F)| + |E_2(F)| + |E_3(F)|` and linear cap
`excessWeightAlpha F ≤ 5 * (excessVertices F).card`. -/
theorem excessVertices_card_and_alpha_le (F : SymGraph 46) :
    (excessVertices F).card =
      (excessTierHeavy F).card + (excessTierMedium F).card + (excessTierLight F).card ∧
    excessWeightAlpha F ≤ 5 * (excessVertices F).card := by
  have hDisj12 : Disjoint (excessTierHeavy F) (excessTierMedium F) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [excessTierHeavy, excessTierMedium, Finset.mem_filter] at hv1 hv2
    omega
  have hDisj12_3 : Disjoint (excessTierHeavy F ∪ excessTierMedium F) (excessTierLight F) := by
    rw [Finset.disjoint_left]
    intro v hv12 hv3
    simp only [Finset.mem_union, excessTierHeavy, excessTierMedium, excessTierLight,
      Finset.mem_filter] at hv12 hv3
    rcases hv12 with hv1 | hv2 <;> rcases hv3.2 with h22 | h21 <;> omega
  have hCard :
      (excessVertices F).card =
        (excessTierHeavy F).card + (excessTierMedium F).card + (excessTierLight F).card := by
    unfold excessVertices
    rw [Finset.card_union_of_disjoint hDisj12_3, Finset.card_union_of_disjoint hDisj12]
  refine ⟨hCard, ?_⟩
  unfold excessWeightAlpha
  omega

/-- Half-side excess bound `- ∑_v slack(H, v) ≤ α(H) - max(n₂₁(H̄) - |E₁(H)|, 0)`. -/
theorem neg_sum_fortySixPosSlack_le
    (hFourFive : RamseyHolds 4 5 25)
    {H : SymGraph 46} (hFree : IsRamseyFree H 5 5)
    (hCaps : SatisfiesAngeltveitMcKayLocalCaps H) :
    (- ∑ v : Fin 46, fortySixPosSlack H v) ≤
      (excessWeightAlpha H : ℤ) -
        (((degreeTwentyOneVertices H.compl).card - (excessTierHeavy H).card : ℕ) : ℤ) := by
  let degTwentyFour : Finset (Fin 46) :=
    Finset.univ.filter (fun v => (H.neighbors v).card = 24)
  have hDegEqCompl21 : degTwentyFour = degreeTwentyOneVertices H.compl := by
    ext v
    simp only [degTwentyFour, degreeTwentyOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    have hPart := neighbors_card_add_nonNeighbors_card_add_one H v
    rw [compl_neighbors_eq_nonNeighbors]
    omega
  have hSubHeavy : excessTierHeavy H ⊆ degTwentyFour := by
    intro v hv
    simp only [excessTierHeavy, degTwentyFour, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1⟩
  let deficit : Finset (Fin 46) := degTwentyFour \ excessTierHeavy H
  have hDeficitCard :
      deficit.card = (degreeTwentyOneVertices H.compl).card - (excessTierHeavy H).card := by
    dsimp [deficit]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubHeavy, hDegEqCompl21]
  have hPointwise : ∀ v : Fin 46,
      (- fortySixPosSlack H v) ≤
        (if v ∈ excessTierHeavy H then (5 : ℤ) else 0) +
        (if v ∈ excessTierMedium H then (2 : ℤ) else 0) +
        (if v ∈ excessTierLight H then (1 : ℤ) else 0) -
        (if v ∈ deficit then (1 : ℤ) else 0) := by
    intro v
    have hWin := degree_window_of_ramseyFree_five_five (by decide : 25 ≤ 46) hFourFive hFree v
    obtain ⟨hC24, hC23, hC22, hC21⟩ := hCaps v
    unfold fortySixPosSlack
    have hCases :
        (H.neighbors v).card = 21 ∨ (H.neighbors v).card = 22 ∨
        (H.neighbors v).card = 23 ∨ (H.neighbors v).card = 24 := by omega
    rcases hCases with hD | hD | hD | hD
    · have hCap := hC21 hD
      by_cases hGe : 107 ≤ neighborEdges H v
      · have hL : v ∈ excessTierLight H := by simp [excessTierLight, hD, hGe]
        have hNotH : v ∉ excessTierHeavy H := by simp [excessTierHeavy, hD]
        have hNotM : v ∉ excessTierMedium H := by simp [excessTierMedium, hD]
        have hNotDef : v ∉ deficit := by simp [deficit, degTwentyFour, hD]
        simp [hD, hL, hNotH, hNotM, hNotDef]; omega
      · have hNotL : v ∉ excessTierLight H := by simp [excessTierLight, hD]; omega
        have hNotH : v ∉ excessTierHeavy H := by simp [excessTierHeavy, hD]
        have hNotM : v ∉ excessTierMedium H := by simp [excessTierMedium, hD]
        have hNotDef : v ∉ deficit := by simp [deficit, degTwentyFour, hD]
        simp [hD, hNotL, hNotH, hNotM, hNotDef]; omega
    · have hCap := hC22 hD
      by_cases hGe : 113 ≤ neighborEdges H v
      · have hL : v ∈ excessTierLight H := by simp [excessTierLight, hD, hGe]
        have hNotH : v ∉ excessTierHeavy H := by simp [excessTierHeavy, hD]
        have hNotM : v ∉ excessTierMedium H := by simp [excessTierMedium, hD]
        have hNotDef : v ∉ deficit := by simp [deficit, degTwentyFour, hD]
        simp [hD, hL, hNotH, hNotM, hNotDef]; omega
      · have hNotL : v ∉ excessTierLight H := by simp [excessTierLight, hD]; omega
        have hNotH : v ∉ excessTierHeavy H := by simp [excessTierHeavy, hD]
        have hNotM : v ∉ excessTierMedium H := by simp [excessTierMedium, hD]
        have hNotDef : v ∉ deficit := by simp [deficit, degTwentyFour, hD]
        simp [hD, hNotL, hNotH, hNotM, hNotDef]; omega
    · have hCap := hC23 hD
      by_cases hGe : 119 ≤ neighborEdges H v
      · have hM : v ∈ excessTierMedium H := by simp [excessTierMedium, hD, hGe]
        have hNotH : v ∉ excessTierHeavy H := by simp [excessTierHeavy, hD]
        have hNotL : v ∉ excessTierLight H := by simp [excessTierLight, hD]
        have hNotDef : v ∉ deficit := by simp [deficit, degTwentyFour, hD]
        simp [hD, hM, hNotH, hNotL, hNotDef]; omega
      · have hNotM : v ∉ excessTierMedium H := by simp [excessTierMedium, hD]; omega
        have hNotH : v ∉ excessTierHeavy H := by simp [excessTierHeavy, hD]
        have hNotL : v ∉ excessTierLight H := by simp [excessTierLight, hD]
        have hNotDef : v ∉ deficit := by simp [deficit, degTwentyFour, hD]
        simp [hD, hNotM, hNotH, hNotL, hNotDef]; omega
    · obtain ⟨hCap, hNe127⟩ := hC24 hD
      by_cases hGe : 128 ≤ neighborEdges H v
      · have hHv : v ∈ excessTierHeavy H := by simp [excessTierHeavy, hD, hGe]
        have hNotM : v ∉ excessTierMedium H := by simp [excessTierMedium, hD]
        have hNotL : v ∉ excessTierLight H := by simp [excessTierLight, hD]
        have hNotDef : v ∉ deficit := by simp [deficit, hHv]
        simp [hD, hHv, hNotM, hNotL, hNotDef]; omega
      · have hNotH : v ∉ excessTierHeavy H := by simp [excessTierHeavy, hD]; omega
        have hNotM : v ∉ excessTierMedium H := by simp [excessTierMedium, hD]
        have hNotL : v ∉ excessTierLight H := by simp [excessTierLight, hD]
        have hInDef : v ∈ deficit := by simp [deficit, degTwentyFour, hD, hNotH]
        simp [hD, hNotH, hNotM, hNotL, hInDef]; omega
  have hSumDiffNonneg :
      0 ≤ ∑ v : Fin 46,
        (((if v ∈ excessTierHeavy H then (5 : ℤ) else 0) +
          (if v ∈ excessTierMedium H then (2 : ℤ) else 0) +
          (if v ∈ excessTierLight H then (1 : ℤ) else 0) -
          (if v ∈ deficit then (1 : ℤ) else 0)) -
         (- fortySixPosSlack H v)) :=
    int_sum_nonneg_of_forall Finset.univ _ (fun v _ => by
      have := hPointwise v; omega)
  have hIndSum : ∀ (S : Finset (Fin 46)) (c : ℤ),
      (∑ v : Fin 46, if v ∈ S then c else 0) = c * (S.card : ℤ) := by
    intro S c
    rw [← Finset.sum_filter]
    have hEq : Finset.univ.filter (fun v : Fin 46 => v ∈ S) = S := by ext v; simp
    rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      hIndSum (excessTierHeavy H) 5, hIndSum (excessTierMedium H) 2,
      hIndSum (excessTierLight H) 1, hIndSum deficit 1, hDeficitCard] at hSumDiffNonneg
  unfold excessWeightAlpha
  push_cast
  omega

/-- **Angeltveit–McKay Equation (5.3)** (`arXiv:2409.15709v2`, Section 5):
For any $(5, 5)$-Ramsey-free $46$-vertex graph `F` whose positive and negative neighborhoods satisfy
the Lemmas 3.1–3.2 local caps,
$$46 + (n_{21}(F) - |\bar{E}_1|) + (n_{21}(\overline{F}) - |E_1|) \le \alpha(F) + \alpha(\overline{F}),$$
where subtraction in `ℕ` denotes truncated subtraction $\max(a - b, 0)$. -/
theorem angeltveit_mckay_alpha_add_beta_bound
    (hFourFive : RamseyHolds 4 5 25)
    {F : SymGraph 46} (hFree : IsRamseyFree F 5 5)
    (hCapsPos : SatisfiesAngeltveitMcKayLocalCaps F)
    (hCapsNeg : SatisfiesAngeltveitMcKayLocalCaps F.compl) :
    46 + ((degreeTwentyOneVertices F).card - (excessTierHeavy F.compl).card) +
      ((degreeTwentyOneVertices F.compl).card - (excessTierHeavy F).card) ≤
    excessWeightAlpha F + excessWeightAlpha F.compl := by
  have hBal := (fortySix_self_dual_excess_balance hFourFive hFree).2.2
  have hPos := neg_sum_fortySixPosSlack_le hFourFive hFree hCapsPos
  have hFreeCompl : IsRamseyFree F.compl 5 5 := isRamseyFree_compl_symm hFree
  have hNeg := neg_sum_fortySixPosSlack_le hFourFive hFreeCompl hCapsNeg
  have hComplComplDeg21 : degreeTwentyOneVertices F.compl.compl = degreeTwentyOneVertices F := by
    ext v
    simp only [degreeTwentyOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    have hEqAdj : F.compl.compl = F := by
      cases F with
      | mk adj symm loopless =>
          dsimp [SymGraph.compl]
          congr 1
          funext x y
          by_cases h : x = y
          · subst h; simp [loopless x]
          · simp [h]
    rw [hEqAdj]
  rw [hComplComplDeg21] at hNeg
  omega

/-- Whenever $\alpha(H) \ge 21$ on a $(5, 5)$-Ramsey-free $46$-vertex graph `H`, the excess vertex
set `excessVertices H` has cardinality at least $5$ and therefore contains at least one internal
edge of `H`. -/
theorem exists_edge_in_excessVertices_of_twentyOne_le_alpha
    {H : SymGraph 46} (hFree : IsRamseyFree H 5 5)
    (hAlpha : 21 ≤ excessWeightAlpha H) :
    ∃ u ∈ excessVertices H, ∃ v ∈ excessVertices H, u ≠ v ∧ H.adj u v = true := by
  have hAlphaCap := (excessVertices_card_and_alpha_le H).2
  have hCardGeFive : 5 ≤ (excessVertices H).card := by omega
  let emb := finEmbOfLeCard (excessVertices H) hCardGeFive
  let S : Finset (Fin 46) := Finset.univ.map emb
  have hSCard : S.card = 5 := by simp [S]
  have hSSub : S ⊆ excessVertices H := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact finEmbOfLeCard_mem (excessVertices H) hCardGeFive i
  by_contra hNoEdge
  apply hFree.2
  rw [hasIndep_iff]
  refine ⟨S, hSCard, fun u hu v hv hNe => ?_⟩
  cases hAdj : H.adj u v
  · rfl
  · exfalso
    exact hNoEdge ⟨u, hSSub hu, v, hSSub hv, hNe, hAdj⟩

/-- **Angeltveit–McKay Adjacent Excess Pair Theorem** (`arXiv:2409.15709v2`, Section 5):
In every $(5, 5)$-Ramsey-free $46$-vertex graph `F` satisfying the Lemmas 3.1–3.2 local neighborhood
caps, $F[E]$ and $\overline{F}[\bar{E}]$ cannot both be independent sets: either `excessVertices F`
contains an edge of `F`, or `excessVertices F.compl` contains a non-edge of `F` (an edge of
`F.compl`). -/
theorem exists_adjacent_excess_pair_fortySix
    (hFourFive : RamseyHolds 4 5 25)
    {F : SymGraph 46} (hFree : IsRamseyFree F 5 5)
    (hCapsPos : SatisfiesAngeltveitMcKayLocalCaps F)
    (hCapsNeg : SatisfiesAngeltveitMcKayLocalCaps F.compl) :
    (∃ u ∈ excessVertices F, ∃ v ∈ excessVertices F, u ≠ v ∧ F.adj u v = true) ∨
    (∃ u ∈ excessVertices F.compl, ∃ v ∈ excessVertices F.compl, u ≠ v ∧ F.compl.adj u v = true) := by
  have hSumGe := angeltveit_mckay_alpha_add_beta_bound hFourFive hFree hCapsPos hCapsNeg
  by_cases hLeft : 21 ≤ excessWeightAlpha F
  · exact Or.inl (exists_edge_in_excessVertices_of_twentyOne_le_alpha hFree hLeft)
  · have hRight : 21 ≤ excessWeightAlpha F.compl := by omega
    exact Or.inr
      (exists_edge_in_excessVertices_of_twentyOne_le_alpha (isRamseyFree_compl_symm hFree) hRight)

end TruthMines.DiagonalRamseyFiveFive
