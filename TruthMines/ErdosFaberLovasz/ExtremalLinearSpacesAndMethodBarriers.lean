import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TruthMines.ErdosFaberLovasz.DescendingDegreeAndGapRestrictedColoring

/-!
# Extremal Linear Spaces, Fractional-vs-Integral Gaps, and Algebraic Method Barriers

Formalizes the extremal linear-space families achieving `χ'(H) = n` alongside four rigorous method
barriers explaining why fractional LP relaxations, line-graph degree bounds, `(n - 1)`-colorability
strengthenings, and prime-order Combinatorial Nullstellensatz polynomials cannot close the finite
gap of the **Erdős–Faber–Lovász Conjecture**:

1. **Fractional Multi-Fold Edge-Coloring & LP Weak/Strong Duality**: General rational matching-dual
   lower bound `(fold : ℚ) * ∑_{e ∈ E(H)} w(e) ≤ totalColors` for every multi-fold edge-coloring.
2. **Kirchweger–Peitl–Szeider Odd-Order Deficit Extremality (*SAT 2023*, Theorem 18)**: Any linear
   space on odd `n ≥ 3` vertices whose `(≥ 3)`-edges satisfy
   `∑_{e : |e| ≥ 3} (|e|(|e| - 2) + 1) + 2 ≤ n` is not `(n - 1)`-edge-colorable.
3. **Single-Block Linear Spaces `H_{n, k}`**:
   - **Opposite-Parity Extremality (*SAT 2023*, Theorem 22)**: For all `2 ≤ k ≤ n` with
     `n % 2 ≠ k % 2`, `H_{n, k}` is not `(n - 1)`-edge-colorable, while for all even `n = 2t`
     (`t ≥ 1`), `H_{2t, k}` is `2t`-edge-colorable (`χ'(H_{2t, 2s+1}) = 2t`).
   - **Line-Graph Quadratic-Overshoot Barrier**: In `H_{n, ⌊n/2⌋}`, the block edge has exact
     line-graph degree `⌊n/2⌋ * (n - ⌊n/2⌋)`, exceeding `n` for all `n ≥ 5` and growing as
     `⌊n² / 4⌋`, so Vizing/Brooks bounds `Δ(L(H)) + 1` overshoot `n` quadratically.
   - **Constant-Gap Fractional-vs-Integral Linear-Space Family (`H_{2t, 2t-3}`, `t ≥ 3`)**: For
     every `t ≥ 3`, `H_{2t, 2t-3}` has exact integral chromatic index `χ'(H_{2t, 2t-3}) = 2t` and
     exact fractional chromatic index `χ'_f(H_{2t, 2t-3}) = 2t - 2/3 = (6t - 2) / 3 = (2t - 1) + 1/3`
     (certified by a closed-form `3`-fold `(6t - 2)`-coloring and matching LP dual witness),
     establishing a constant additive integrality gap of `2/3` across infinitely many `n`-chromatic
     linear spaces (with `⌈χ'_f(H_{2t, 2t-3})⌉ = 2t`).
4. **Order-Seven Disjoint-Triples Extremality (`H_{7, 3 ≁ 3}`, *SAT 2023*, Theorem 20)**:
   Beyond the Theorem 18 threshold (`n ≥ 11`), `H_{7, 3 ≁ 3}` satisfies `χ'(H_{7, 3 ≁ 3}) = 7`.
5. **Janzer–Nagy Combinatorial Nullstellensatz Orientation & Composite-Order Fermat Barrier (2021)**:
   Proof of Janzer–Nagy Claim 3.1 (every tree multigraph of multiplicity `m` realizes every bounded
   in-degree sequence summing to `k * m`), paired with the exact equivalence proving that the
   Fermat non-zero indicator `x^{n - 1} = 1` over `ZMod n` (`2 ≤ n`) holds if and only if `n` is
   prime.
-/

namespace TruthMines.ErdosFaberLovasz

open scoped BigOperators

namespace LinearHypergraph

/-! ## Matchings, Multi-Fold Fractional Colorings, and LP Duality -/

/-- A subcollection `M ⊆ E(H)` is a **matching** in `H` if its distinct edges are pairwise
vertex-disjoint. -/
def IsMatching {n : ℕ} (H : LinearHypergraph n) (M : Finset (Finset (Fin n))) : Prop :=
  M ⊆ H.edges ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- Vertex-packing inequality for a matching: `∑_{e ∈ M} |e| ≤ n`. -/
theorem matching_sum_card_le {n : ℕ} (H : LinearHypergraph n)
    {M : Finset (Finset (Fin n))} (hM : H.IsMatching M) :
    (∑ e ∈ M, e.card) ≤ n := by
  have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro e he f hf hef
    exact hM.2 e he f hf hef
  calc
    (∑ e ∈ M, e.card) = (M.biUnion id).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- Every color class of a proper `k`-edge-coloring of `H` is a matching in `H`. -/
theorem colorClass_isMatching {n k : ℕ} (H : LinearHypergraph n)
    {c : Finset (Fin n) → Fin k} (hc : H.IsProperEdgeColoring k c) (col : Fin k) :
    H.IsMatching (H.edges.filter (fun e => c e = col)) := by
  refine ⟨Finset.filter_subset _ H.edges, ?_⟩
  intro e he f hf hef
  rw [Finset.mem_filter] at he hf
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact hc e he.1 f hf.1 hef (Finset.nonempty_of_ne_empty hne) (he.2.trans hf.2.symm)

/-- A **`fold`-fold `totalColors`-edge-coloring** of `H` is a family of `totalColors` matchings in
`H` such that every edge `e ∈ E(H)` belongs to at least `fold` matchings. -/
def IsMultifoldEdgeColoring {n : ℕ} (H : LinearHypergraph n) (fold totalColors : ℕ)
    (schedule : Fin totalColors → Finset (Finset (Fin n))) : Prop :=
  (∀ c : Fin totalColors, H.IsMatching (schedule c)) ∧
    (∀ e ∈ H.edges, fold ≤ (Finset.univ.filter (fun c : Fin totalColors => e ∈ schedule c)).card)

/-- Existence of a `fold`-fold `totalColors`-edge-coloring (`1 ≤ fold`, certifying
`χ'_f(H) ≤ totalColors / fold`). -/
def IsFractionalColorable {n : ℕ} (H : LinearHypergraph n) (fold totalColors : ℕ) : Prop :=
  1 ≤ fold ∧ ∃ schedule, H.IsMultifoldEdgeColoring fold totalColors schedule

/-- **Fractional Matching LP Weak Duality**: if `w : Finset (Fin n) → ℚ` assigns non-negative
weights on `E(H)` such that every matching `M` has total weight `∑_{e ∈ M} w(e) ≤ 1`, then every
`fold`-fold `totalColors`-edge-coloring satisfies `(fold : ℚ) * ∑_{e ∈ E(H)} w(e) ≤ totalColors`. -/
theorem fractional_dual_lower_bound {n fold totalColors : ℕ} (H : LinearHypergraph n)
    {schedule : Fin totalColors → Finset (Finset (Fin n))}
    (hsched : H.IsMultifoldEdgeColoring fold totalColors schedule)
    (w : Finset (Fin n) → ℚ)
    (hw_nonneg : ∀ e ∈ H.edges, 0 ≤ w e)
    (hw_match : ∀ M : Finset (Finset (Fin n)), H.IsMatching M → (∑ e ∈ M, w e) ≤ 1) :
    (fold : ℚ) * (∑ e ∈ H.edges, w e) ≤ (totalColors : ℚ) := by
  calc
    (fold : ℚ) * (∑ e ∈ H.edges, w e)
      = ∑ e ∈ H.edges, (fold : ℚ) * w e := by rw [Finset.mul_sum]
    _ ≤ ∑ e ∈ H.edges,
          ((Finset.univ.filter (fun c : Fin totalColors => e ∈ schedule c)).card : ℚ) * w e := by
      refine Finset.sum_le_sum fun e he => ?_
      have hcov : (fold : ℚ) ≤
          ((Finset.univ.filter (fun c : Fin totalColors => e ∈ schedule c)).card : ℚ) := by
        exact_mod_cast hsched.2 e he
      exact mul_le_mul_of_nonneg_right hcov (hw_nonneg e he)
    _ = ∑ e ∈ H.edges, ∑ c : Fin totalColors, (if e ∈ schedule c then w e else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ c : Fin totalColors, ∑ e ∈ H.edges, (if e ∈ schedule c then w e else 0) :=
      Finset.sum_comm
    _ = ∑ c : Fin totalColors, ∑ e ∈ schedule c, w e := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hsched.1 c).1 h, h⟩⟩
    _ ≤ ∑ _c : Fin totalColors, (1 : ℚ) := by
      refine Finset.sum_le_sum fun c _ => hw_match (schedule c) (hsched.1 c)
    _ = (totalColors : ℚ) := by simp

/-! ## Kirchweger–Peitl–Szeider Odd-Order Deficit Extremality (*SAT 2023*, Theorem 18) -/

/-- **Kirchweger–Peitl–Szeider Odd-Order Extremality Barrier (*SAT 2023*, Theorem 18)**: in any
linear space `H` on odd `n ≥ 3` vertices, if the edges of cardinality at least `3` satisfy
`∑_{e : |e| ≥ 3} (|e| * (|e| - 2) + 1) + 2 ≤ n`, then `H` is not `(n - 1)`-edge-colorable. -/
theorem not_isEdgeColorable_pred_of_odd_large_deficit {n : ℕ} (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    (H : LinearHypergraph n) (hls : H.IsLinearSpace)
    (hdeficit :
      (∑ e ∈ H.edges.filter (fun e => 3 ≤ e.card), (e.card * (e.card - 2) + 1)) + 2 ≤ n) :
    ¬ H.IsEdgeColorable (n - 1) := by
  rintro ⟨c, hc⟩
  let large := H.edges.filter (fun e => 3 ≤ e.card)
  let M : Fin (n - 1) → Finset (Finset (Fin n)) :=
    fun col => H.edges.filter (fun e => c e = col)
  have hM_cap : ∀ col : Fin (n - 1),
      2 * (∑ e ∈ M col, e.card.choose 2) ≤
        (n - 1) + ∑ e ∈ (M col).filter (fun e => 3 ≤ e.card), (e.card * (e.card - 2) + 1) := by
    intro col
    let ML := (M col).filter (fun e => 3 ≤ e.card)
    let MT := (M col).filter (fun e => ¬ 3 ≤ e.card)
    have hMunion : M col = ML ∪ MT := by
      ext e
      simp only [ML, MT, Finset.mem_union, Finset.mem_filter]
      by_cases h3 : 3 ≤ e.card <;> simp [h3]
    have hMdisj : Disjoint ML MT := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [ML, MT, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hmatch := H.colorClass_isMatching hc col
    have hpack : (∑ e ∈ ML, e.card) + 2 * MT.card ≤ n := by
      have h1 : (∑ e ∈ M col, e.card) ≤ n := H.matching_sum_card_le hmatch
      rw [hMunion, Finset.sum_union hMdisj] at h1
      have hMT_card : (∑ e ∈ MT, e.card) = 2 * MT.card := by
        calc
          (∑ e ∈ MT, e.card) = ∑ _e ∈ MT, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [MT, M, Finset.mem_filter] at he
            have hge2 : 2 ≤ e.card := H.card_ge_two e he.1.1
            omega
          _ = 2 * MT.card := by simp [Nat.mul_comm]
      omega
    have hchoose_MT : (∑ e ∈ MT, e.card.choose 2) = MT.card := by
      calc
        (∑ e ∈ MT, e.card.choose 2) = ∑ _e ∈ MT, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          simp only [MT, M, Finset.mem_filter] at he
          have hge2 : 2 ≤ e.card := H.card_ge_two e he.1.1
          have heq2 : e.card = 2 := by omega
          rw [heq2]
          decide
        _ = MT.card := by simp
    have htwo_choose_ML :
        2 * (∑ e ∈ ML, e.card.choose 2) =
          (∑ e ∈ ML, e.card) + ∑ e ∈ ML, e.card * (e.card - 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have h3 : 3 ≤ e.card := (Finset.mem_filter.mp he).2
      rw [Nat.choose_two_right]
      let a := e.card - 3
      have ha : e.card = a + 3 := by omega
      have ha1 : e.card - 1 = a + 2 := by omega
      have ha2 : e.card - 2 = a + 1 := by omega
      have hmul_even : 2 * ((e.card * (e.card - 1)) / 2) = e.card * (e.card - 1) := by
        apply Nat.mul_div_cancel'
        rw [ha1, ha]
        rcases Nat.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
        · refine ⟨(q + 1) * (2 * q + 3), ?_⟩; nlinarith
        · refine ⟨(2 * q + 4) * (q + 1) + (q + 2), ?_⟩; nlinarith
      rw [hmul_even, ha1, ha2, ha]
      ring
    have hsplit_choose :
        2 * (∑ e ∈ M col, e.card.choose 2) =
          2 * (∑ e ∈ ML, e.card.choose 2) + 2 * MT.card := by
      conv_lhs => rw [hMunion, Finset.sum_union hMdisj, Nat.mul_add, hchoose_MT]
    by_cases hMLne : ML.Nonempty
    · have hMLpos : 1 ≤ ML.card := Finset.card_pos.mpr hMLne
      have hsum_add_one :
          (∑ e ∈ ML, (e.card * (e.card - 2) + 1)) =
            (∑ e ∈ ML, e.card * (e.card - 2)) + ML.card := by
        rw [Finset.sum_add_distrib]
        simp
      change 2 * (∑ e ∈ M col, e.card.choose 2) ≤
        (n - 1) + ∑ e ∈ ML, (e.card * (e.card - 2) + 1)
      rw [hsplit_choose, htwo_choose_ML, hsum_add_one]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hMLne
      change 2 * (∑ e ∈ M col, e.card.choose 2) ≤
        (n - 1) + ∑ e ∈ ML, (e.card * (e.card - 2) + 1)
      rw [hsplit_choose, hMLne]
      simp only [Finset.sum_empty, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rw [hMLne, Finset.sum_empty, Nat.zero_add] at hpack
      omega
  have hsum_all_choose :
      (∑ col : Fin (n - 1), 2 * (∑ e ∈ M col, e.card.choose 2)) = n * (n - 1) := by
    rw [← Finset.mul_sum]
    have hpart : (∑ col : Fin (n - 1), ∑ e ∈ M col, e.card.choose 2) =
        ∑ e ∈ H.edges, e.card.choose 2 := by
      calc
        (∑ col : Fin (n - 1), ∑ e ∈ M col, e.card.choose 2)
          = ∑ col : Fin (n - 1), ∑ e ∈ H.edges, (if c e = col then e.card.choose 2 else 0) := by
            refine Finset.sum_congr rfl fun col _ => ?_
            rw [Finset.sum_filter]
        _ = ∑ e ∈ H.edges, ∑ col : Fin (n - 1), (if c e = col then e.card.choose 2 else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ H.edges, e.card.choose 2 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp
    rw [hpart, H.sum_choose_two_eq_of_isLinearSpace hls, Nat.choose_two_right]
    let q := (n - 1) / 2
    have hq : n = 2 * q + 1 := by omega
    have hq1 : n - 1 = 2 * q := by omega
    rw [hq1, hq]
    have hdiv : ((2 * q + 1) * (2 * q)) / 2 = (2 * q + 1) * q := by
      have : (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv]
    ring
  have hsum_large_part :
      (∑ col : Fin (n - 1),
        ∑ e ∈ (M col).filter (fun e => 3 ≤ e.card), (e.card * (e.card - 2) + 1)) =
        ∑ e ∈ large, (e.card * (e.card - 2) + 1) := by
    calc
      (∑ col : Fin (n - 1),
        ∑ e ∈ (M col).filter (fun e => 3 ≤ e.card), (e.card * (e.card - 2) + 1))
        = ∑ col : Fin (n - 1), ∑ e ∈ large,
            (if c e = col then e.card * (e.card - 2) + 1 else 0) := by
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp only [M, large, Finset.mem_filter]
          tauto
      _ = ∑ e ∈ large, ∑ col : Fin (n - 1),
            (if c e = col then e.card * (e.card - 2) + 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ large, (e.card * (e.card - 2) + 1) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp
  have htotal_le :
      n * (n - 1) ≤ (n - 1) * (n - 1) + ∑ e ∈ large, (e.card * (e.card - 2) + 1) := by
    calc
      n * (n - 1) = ∑ col : Fin (n - 1), 2 * (∑ e ∈ M col, e.card.choose 2) :=
        hsum_all_choose.symm
      _ ≤ ∑ col : Fin (n - 1),
            ((n - 1) +
              ∑ e ∈ (M col).filter (fun e => 3 ≤ e.card), (e.card * (e.card - 2) + 1)) :=
        Finset.sum_le_sum fun col _ => hM_cap col
      _ = (∑ _col : Fin (n - 1), (n - 1)) +
            ∑ col : Fin (n - 1),
              ∑ e ∈ (M col).filter (fun e => 3 ≤ e.card), (e.card * (e.card - 2) + 1) :=
        Finset.sum_add_distrib
      _ = (n - 1) * (n - 1) + ∑ e ∈ large, (e.card * (e.card - 2) + 1) := by
        rw [hsum_large_part]
        simp
  have hn_diff : n * (n - 1) = (n - 1) * (n - 1) + (n - 1) := by
    let m := n - 1
    have : n = m + 1 := by omega
    change n * m = m * m + m
    rw [this]
    ring
  dsimp [large] at htotal_le
  omega

end LinearHypergraph

/-! ## Single-Block Linear Spaces `H_{n, k}`, Opposite-Parity Extremality, and Quadratic Degree Barrier -/

/-- The canonical `k`-vertex block `{0, 1, ..., k - 1}` inside `Fin n`. -/
def singleBlockEdge (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < k)

theorem singleBlockEdge_card {n k : ℕ} (hkn : k ≤ n) :
    (singleBlockEdge n k).card = k := by
  let emb : Fin k ↪ Fin n :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩,
     fun i j hij => Fin.ext ((Fin.mk.injEq _ _ _ _).mp hij)⟩
  have heq : singleBlockEdge n k = (Finset.univ : Finset (Fin k)).map emb := by
    ext x
    simp only [singleBlockEdge, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · intro hlt
      exact ⟨⟨x.val, hlt⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The **single-block linear space** `H_{n, k}` (`2 ≤ k ≤ n`): consists of the single `k`-edge
`singleBlockEdge n k` together with all `2`-edges not contained in `singleBlockEdge n k`. -/
def singleBlockLinearSpace (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : LinearHypergraph n :=
  linearSpaceCompletionOfEdges {singleBlockEdge n k}
    (by
      intro e he
      rw [Finset.mem_singleton.mp he, singleBlockEdge_card hkn]
      exact hk)
    (by
      intro e he f hf hef
      rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hf] at hef
      exact False.elim (hef rfl))

theorem singleBlockLinearSpace_isLinearSpace (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (singleBlockLinearSpace n k hk hkn).IsLinearSpace :=
  isLinearSpace_linearSpaceCompletionOfEdges _ _ _

theorem singleBlockEdge_mem_singleBlockLinearSpace (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    singleBlockEdge n k ∈ (singleBlockLinearSpace n k hk hkn).edges :=
  subset_linearSpaceCompletionOfEdges _ _ _ (Finset.mem_singleton_self _)

/-- Classification of edges in `singleBlockLinearSpace n k`: every edge other than
`singleBlockEdge n k` is a `2`-element pair not contained in `singleBlockEdge n k`. -/
theorem mem_singleBlockLinearSpace_iff {n k : ℕ} {hk : 2 ≤ k} {hkn : k ≤ n}
    {e : Finset (Fin n)} :
    e ∈ (singleBlockLinearSpace n k hk hkn).edges ↔
      e = singleBlockEdge n k ∨ (e.card = 2 ∧ ¬ e ⊆ singleBlockEdge n k) := by
  simp only [singleBlockLinearSpace, linearSpaceCompletionOfEdges, uncoveredPairs,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, exists_eq_left]

/-- **Opposite-Parity Extremality of `H_{n, k}` (Kirchweger–Peitl–Szeider, *SAT 2023*, Theorem 22)**:
for every `2 ≤ k ≤ n` with `n % 2 ≠ k % 2`, `H_{n, k}` is not `(n - 1)`-edge-colorable. -/
theorem singleBlockLinearSpace_not_isEdgeColorable_pred_of_parity_ne {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hpar : n % 2 ≠ k % 2) :
    ¬ (singleBlockLinearSpace n k hk hkn).IsEdgeColorable (n - 1) := by
  have hk_lt_n : k < n := lt_of_le_of_ne hkn (fun hEq => hpar (hEq ▸ rfl))
  let H := singleBlockLinearSpace n k hk hkn
  let A := singleBlockEdge n k
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => k ≤ x.val)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, singleBlockEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  have hAB_union : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, singleBlockEdge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge x.val k
  have hB_card : B.card = n - k := by
    have hsum : A.card + B.card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    rw [singleBlockEdge_card hkn, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hdeg_B : ∀ b ∈ B, H.vertexDegree b = n - 1 := by
    intro b hb
    have hb_notA : b ∉ A := Finset.disjoint_right.mp hAB_disj hb
    have hbij : H.edges.filter (fun e => b ∈ e) =
        ((Finset.univ : Finset (Fin n)).erase b).image (fun y => ({b, y} : Finset (Fin n))) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨heH, hbe⟩
        rcases mem_singleBlockLinearSpace_iff.mp heH with rfl | ⟨he2, _⟩
        · exact False.elim (hb_notA hbe)
        · have herase : (e.erase b).card = 1 := by rw [Finset.card_erase_of_mem hbe, he2]
          rcases Finset.card_eq_one.mp herase with ⟨y, hy⟩
          have hy_ne : y ≠ b := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
          refine ⟨y, hy_ne, ?_⟩
          rw [← Finset.insert_erase hbe, hy]
      · rintro ⟨y, hy_ne, rfl⟩
        refine ⟨mem_singleBlockLinearSpace_iff.mpr (Or.inr ⟨Finset.card_pair hy_ne.symm, ?_⟩),
          Finset.mem_insert_self b {y}⟩
        intro hsub
        exact hb_notA (hsub (Finset.mem_insert_self b {y}))
    unfold LinearHypergraph.vertexDegree
    rw [hbij]
    have hinj : Set.InjOn (fun y : Fin n => ({b, y} : Finset (Fin n)))
        (((Finset.univ : Finset (Fin n)).erase b) : Set (Fin n)) := by
      intro y1 hy1 y2 hy2 hEq
      dsimp at hEq
      have hy2Mem : y2 ∈ ({b, y1} : Finset (Fin n)) := by
        rw [hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y2)
      rcases Finset.mem_insert.mp hy2Mem with rfl | hy2'
      · exact False.elim ((Finset.ne_of_mem_erase hy2) rfl)
      · exact (Finset.mem_singleton.mp hy2').symm
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ b)]
    simp
  rintro ⟨c, hc⟩
  let colA : Fin (n - 1) := c A
  have hA_mem : A ∈ H.edges := singleBlockEdge_mem_singleBlockLinearSpace n k hk hkn
  let MA := (H.edges.filter (fun e => c e = colA)).erase A
  have hMA_sub_B : ∀ e ∈ MA, e ⊆ B ∧ e.card = 2 := by
    intro e he
    rw [Finset.mem_erase, Finset.mem_filter] at he
    rcases mem_singleBlockLinearSpace_iff.mp he.2.1 with hEq | ⟨he2, _⟩
    · exact False.elim (he.1 hEq)
    · refine ⟨?_, he2⟩
      intro x hxe
      by_contra hx_notB
      have hxA : x ∈ A := by
        have hmem : x ∈ A ∪ B := hAB_union ▸ Finset.mem_univ x
        exact (Finset.mem_union.mp hmem).resolve_right hx_notB
      exact hc e he.2.1 A hA_mem he.1 ⟨x, Finset.mem_inter.mpr ⟨hxe, hxA⟩⟩ he.2.2
  have hMA_disj : (MA : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro e he f hf hef
    have hm := H.colorClass_isMatching hc colA
    exact hm.2 e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf) hef
  have hMA_cover : MA.biUnion id = B := by
    ext b
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨e, heMA, hbe⟩
      exact (hMA_sub_B e heMA).1 hbe
    · intro hbB
      let incB := H.edges.filter (fun e => b ∈ e)
      have hinc_inj : Set.InjOn c (incB : Set (Finset (Fin n))) := by
        intro e he f hf hEq
        by_contra hef
        rw [Finset.mem_coe, Finset.mem_filter] at he hf
        exact hc e he.1 f hf.1 hef ⟨b, Finset.mem_inter.mpr ⟨he.2, hf.2⟩⟩ hEq
      have himg_card : (incB.image c).card = (Finset.univ : Finset (Fin (n - 1))).card := by
        rw [Finset.card_image_of_injOn hinc_inj, Finset.card_univ, Fintype.card_fin]
        exact hdeg_B b hbB
      have himg_eq : incB.image c = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
      have hcolMem : colA ∈ incB.image c := himg_eq ▸ Finset.mem_univ colA
      rcases Finset.mem_image.mp hcolMem with ⟨e, heInc, hce⟩
      rw [Finset.mem_filter] at heInc
      have he_ne_A : e ≠ A := by
        intro hEq
        subst hEq
        exact Finset.disjoint_right.mp hAB_disj hbB heInc.2
      exact ⟨e, Finset.mem_erase.mpr ⟨he_ne_A, Finset.mem_filter.mpr ⟨heInc.1, hce⟩⟩, heInc.2⟩
  have hB_even : B.card = 2 * MA.card := by
    calc
      B.card = (MA.biUnion id).card := by rw [hMA_cover]
      _ = ∑ e ∈ MA, e.card := Finset.card_biUnion hMA_disj
      _ = ∑ _e ∈ MA, 2 := Finset.sum_congr rfl fun e he => (hMA_sub_B e he).2
      _ = 2 * MA.card := by simp [Nat.mul_comm]
  rw [hB_card] at hB_even
  omega

/-- Every even-order single-block linear space `H_{2t, k}` (`1 ≤ t`, `2 ≤ k ≤ 2t`) is
`(2t)`-edge-colorable: all `2`-edges inherit the `(2t - 1)`-coloring of `K_{2t}`, while the block
`singleBlockEdge (2t) k` receives the reserved `(2t)`-th color. -/
theorem singleBlockLinearSpace_even_isEdgeColorable {t k : ℕ} (ht : 1 ≤ t)
    (hk : 2 ≤ k) (hkn : k ≤ 2 * t) :
    (singleBlockLinearSpace (2 * t) k hk hkn).IsEdgeColorable (2 * t) := by
  by_cases hk2 : k = 2
  · subst hk2
    have hsub : (singleBlockLinearSpace (2 * t) 2 hk hkn).edges ⊆
        (completeTwoGraph (2 * t)).edges := by
      intro e he
      rw [completeTwoGraph, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ e, ?_⟩
      rcases mem_singleBlockLinearSpace_iff.mp he with rfl | ⟨he2, _⟩
      · exact singleBlockEdge_card hkn
      · exact he2
    exact LinearHypergraph.isEdgeColorable_mono
      ⟨(completeTwoGraph_even_isEdgeColorable_pred ht).choose,
       fun e he f hf hef hinter =>
         (completeTwoGraph_even_isEdgeColorable_pred ht).choose_spec
           e (hsub he) f (hsub hf) hef hinter⟩
      (by omega)
  · rcases completeTwoGraph_even_isEdgeColorable_pred ht with ⟨cTwo, hcTwo⟩
    let A := singleBlockEdge (2 * t) k
    let col : Finset (Fin (2 * t)) → Fin (2 * t) := fun e =>
      if e = A then ⟨2 * t - 1, by omega⟩
      else ⟨(cTwo e).val, by have := (cTwo e).isLt; omega⟩
    refine ⟨col, ?_⟩
    intro e he f hf hef hinter
    by_cases heA : e = A <;> by_cases hfA : f = A
    · exact False.elim (hef (heA.trans hfA.symm))
    · simp only [col, heA, hfA, ↓reduceIte]
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      have hlt := (cTwo f).isLt
      omega
    · simp only [col, heA, hfA, ↓reduceIte]
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      have hlt := (cTwo e).isLt
      omega
    · simp only [col, heA, hfA, ↓reduceIte]
      rcases mem_singleBlockLinearSpace_iff.mp he with hEq | ⟨he2, _⟩
      · exact False.elim (heA hEq)
      · rcases mem_singleBlockLinearSpace_iff.mp hf with hEq | ⟨hf2, _⟩
        · exact False.elim (hfA hEq)
        · have heK : e ∈ (completeTwoGraph (2 * t)).edges := by
            simp [completeTwoGraph, Finset.mem_powersetCard, he2]
          have hfK : f ∈ (completeTwoGraph (2 * t)).edges := by
            simp [completeTwoGraph, Finset.mem_powersetCard, hf2]
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp at hv
          exact hcTwo e heK f hfK hef hinter (Fin.ext hv)

/-- Exact line-graph degree of the `k`-block in `H_{n, k}` (`3 ≤ k ≤ n`): `singleBlockEdge n k`
intersects `k * (n - k)` cross `2`-edges. -/
theorem singleBlockLinearSpace_lineDegree_eq {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    (singleBlockLinearSpace n k (by omega) hkn).lineDegree (singleBlockEdge n k) =
      k * (n - k) := by
  let H := singleBlockLinearSpace n k (by omega) hkn
  let A := singleBlockEdge n k
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => k ≤ x.val)
  have hA_card : A.card = k := singleBlockEdge_card hkn
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hxA' : x.val < k := (Finset.mem_filter.mp hxA).2
    have hxB' : k ≤ x.val := (Finset.mem_filter.mp hxB).2
    omega
  have hAB_union : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, singleBlockEdge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge x.val k
  have hB_card : B.card = n - k := by
    have hsum : A.card + B.card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    rw [hA_card, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  apply le_antisymm
  · have hle := H.lineDegree_le_card_mul_compl
      (singleBlockEdge_mem_singleBlockLinearSpace n k (by omega) hkn)
    simpa [A, hA_card] using hle
  · let pairMap : Fin n × Fin n → Finset (Fin n) := fun p => {p.1, p.2}
    have himg_sub : (A ×ˢ B).image pairMap ⊆ H.lineNeighbors A := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_product] at hab
      have hab_ne : a ≠ b := fun hEq => Finset.disjoint_left.mp hAB_disj hab.1 (hEq ▸ hab.2)
      have hb_notA : b ∉ A := Finset.disjoint_right.mp hAB_disj hab.2
      have hcard2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab_ne
      have hneA : ({a, b} : Finset (Fin n)) ≠ A := by
        intro hEq
        rw [← hEq, hcard2] at hA_card
        omega
      have heH : ({a, b} : Finset (Fin n)) ∈ H.edges := by
        apply mem_singleBlockLinearSpace_iff.mpr
        refine Or.inr ⟨hcard2, ?_⟩
        intro hsub
        exact hb_notA (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      exact Finset.mem_filter.mpr ⟨heH, hneA,
        ⟨a, Finset.mem_inter.mpr ⟨hab.1, Finset.mem_insert_self a {b}⟩⟩⟩
    have hinj : Set.InjOn pairMap (((A ×ˢ B : Finset (Fin n × Fin n))) : Set (Fin n × Fin n)) := by
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
      have h1' : a1 ∈ A ∧ b1 ∈ B := Finset.mem_product.mp h1
      have h2' : a2 ∈ A ∧ b2 ∈ B := Finset.mem_product.mp h2
      dsimp [pairMap] at hEq
      have ha1Mem : a1 ∈ ({a2, b2} : Finset (Fin n)) := by
        rw [← hEq]
        exact Finset.mem_insert_self a1 {b1}
      have hb1Mem : b1 ∈ ({a2, b2} : Finset (Fin n)) := by
        rw [← hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
      have haEq : a1 = a2 := by
        rcases Finset.mem_insert.mp ha1Mem with rfl | ha1b2
        · rfl
        · rw [Finset.mem_singleton.mp ha1b2] at h1'
          exact False.elim (Finset.disjoint_left.mp hAB_disj h1'.1 h2'.2)
      have hbEq : b1 = b2 := by
        rcases Finset.mem_insert.mp hb1Mem with hb1a2 | hb1b2
        · rw [hb1a2] at h1'
          exact False.elim (Finset.disjoint_right.mp hAB_disj h1'.2 h2'.1)
        · exact Finset.mem_singleton.mp hb1b2
      exact Prod.ext haEq hbEq
    calc
      k * (n - k) = (A ×ˢ B).card := by rw [Finset.card_product, hA_card, hB_card]
      _ = ((A ×ˢ B).image pairMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ H.lineDegree A := Finset.card_le_card himg_sub

/-- **Line-Graph Maximum-Degree Quadratic-Overshoot Barrier**: for every `6 ≤ n`, the balanced
single-block linear space `H_{n, n / 2}` contains an edge of line-graph degree `(n / 2) * (n - n / 2)`,
satisfying both `n < deg_{L(H)}(A)` and `n² ≤ 4 * deg_{L(H)}(A) + 1`, so generic Vizing/Brooks
line-graph coloring bounds `Δ(L(H)) + 1` overshoot the Erdős–Faber–Lovász target `n` quadratically. -/
theorem singleBlockLinearSpace_lineDegree_quadratic_barrier {n : ℕ} (hn6 : 6 ≤ n) :
    let hk3 : 3 ≤ n / 2 := by omega
    let hkn : n / 2 ≤ n := Nat.div_le_self n 2
    let H := singleBlockLinearSpace n (n / 2) (by omega) hkn
    let A := singleBlockEdge n (n / 2)
    n < H.lineDegree A ∧ n * n ≤ 4 * H.lineDegree A + 1 := by
  have hk3 : 3 ≤ n / 2 := by omega
  have hkn : n / 2 ≤ n := Nat.div_le_self n 2
  dsimp only
  rw [singleBlockLinearSpace_lineDegree_eq hk3 hkn]
  let q := n / 2
  let r := n % 2
  have hdiv : n = 2 * q + r := by
    have h := Nat.div_add_mod n 2
    omega
  have hr : r = 0 ∨ r = 1 := by omega
  have hq : 3 ≤ q := hk3
  have hsub : n - n / 2 = q + r := by omega
  have hq_def : n / 2 = q := rfl
  rw [hq_def, hsub]
  rcases hr with hr0 | hr1
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-! ## Infinite Fractional-vs-Integral Linear-Space Barrier (`H_{2t, 2t-3}`, `t ≥ 3`) -/

/-- The extremal even-order single-block linear space `H_{2t, 2t-3}` (`3 ≤ t`), whose block has odd
size `2t - 3` and whose complement `B` is a `3`-vertex triangle. -/
def evenBlockMinusThreeSpace (t : ℕ) (ht : 3 ≤ t) : LinearHypergraph (2 * t) :=
  singleBlockLinearSpace (2 * t) (2 * t - 3) (by omega) (by omega)

/-- Exact integral chromatic index of `H_{2t, 2t-3}` (`3 ≤ t`): `χ'(H_{2t, 2t-3}) = 2t`. -/
theorem evenBlockMinusThree_integral_extremality {t : ℕ} (ht : 3 ≤ t) :
    (evenBlockMinusThreeSpace t ht).IsEdgeColorable (2 * t) ∧
      ¬ (evenBlockMinusThreeSpace t ht).IsEdgeColorable (2 * t - 1) := by
  refine ⟨singleBlockLinearSpace_even_isEdgeColorable (by omega) (by omega) (by omega), ?_⟩
  exact singleBlockLinearSpace_not_isEdgeColorable_pred_of_parity_ne
    (by omega) (by omega) (by omega)

/-- **Exact Fractional Dual Lower Bound on `H_{2t, 2t-3}` (`3 ≤ t`)**: every `fold`-fold
`totalColors`-edge-coloring of `H_{2t, 2t-3}` satisfies `(6t - 2) * fold ≤ 3 * totalColors`,
certifying `χ'_f(H_{2t, 2t-3}) ≥ 2t - 2/3 = (6t - 2) / 3`. -/
theorem evenBlockMinusThree_fractional_dual_lower_bound {t fold totalColors : ℕ} (ht : 3 ≤ t)
    {schedule : Fin totalColors → Finset (Finset (Fin (2 * t)))}
    (hsched : (evenBlockMinusThreeSpace t ht).IsMultifoldEdgeColoring fold totalColors schedule) :
    (6 * t - 2) * fold ≤ 3 * totalColors := by
  let m := 2 * t - 3
  let H := evenBlockMinusThreeSpace t ht
  let A := singleBlockEdge (2 * t) m
  let bZero : Fin (2 * t) := ⟨m, by omega⟩
  let bOne : Fin (2 * t) := ⟨m + 1, by omega⟩
  let bTwo : Fin (2 * t) := ⟨m + 2, by omega⟩
  let B : Finset (Fin (2 * t)) := {bZero, bOne, bTwo}
  have hb01 : bZero ≠ bOne := fun h => by have := congrArg Fin.val h; dsimp [bZero, bOne] at this; omega
  have hb02 : bZero ≠ bTwo := fun h => by have := congrArg Fin.val h; dsimp [bZero, bTwo] at this; omega
  have hb12 : bOne ≠ bTwo := fun h => by have := congrArg Fin.val h; dsimp [bOne, bTwo] at this; omega
  have hB_eq : B = Finset.univ.filter (fun x : Fin (2 * t) => m ≤ x.val) := by
    ext x
    simp only [B, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · change m ≤ m; omega
      · change m ≤ m + 1; omega
      · change m ≤ m + 2; omega
    · intro hge
      have hxlt : x.val < 2 * t := x.isLt
      have hcases : x.val = m ∨ x.val = m + 1 ∨ x.val = m + 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h2))
  have hB_card : B.card = 3 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem (by simp [hb01, hb02]), Finset.card_pair hb12]
  have hAB_disj : Disjoint A B := by
    rw [hB_eq, Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, singleBlockEdge, Finset.mem_filter] at hxA hxB
    omega
  have hAB_union : A ∪ B = Finset.univ := by
    rw [hB_eq]
    ext x
    simp only [A, singleBlockEdge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge x.val m
  let w : Finset (Fin (2 * t)) → ℚ := fun e =>
    if e = A then (1 : ℚ) / 3 else ((e ∩ B).card : ℚ) / 3
  have hw_nonneg : ∀ e ∈ H.edges, 0 ≤ w e := by
    intro e _
    dsimp [w]
    split_ifs
    · norm_num
    · positivity
  have hw_match : ∀ M : Finset (Finset (Fin (2 * t))), H.IsMatching M → (∑ e ∈ M, w e) ≤ 1 := by
    intro M hM
    have hdisj_interB : ∀ (S : Finset (Finset (Fin (2 * t)))), S ⊆ M →
        (∑ e ∈ S, (e ∩ B).card) ≤ 3 := by
      intro S hSM
      have hpdisj : (S : Set (Finset (Fin (2 * t)))).PairwiseDisjoint (fun e => e ∩ B) := by
        intro e he f hf hef
        change Disjoint (e ∩ B) (f ∩ B)
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (hM.2 e (hSM he) f (hSM hf) hef)
      have hsubB : S.biUnion (fun e => e ∩ B) ⊆ B := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨e, _, hxe⟩
        exact (Finset.mem_inter.mp hxe).2
      calc
        (∑ e ∈ S, (e ∩ B).card) = (S.biUnion (fun e => e ∩ B)).card :=
          (Finset.card_biUnion hpdisj).symm
        _ ≤ B.card := Finset.card_le_card hsubB
        _ = 3 := hB_card
    by_cases hAM : A ∈ M
    · have hrest_sub : ∀ e ∈ M.erase A, e ⊆ B ∧ e.card = 2 := by
        intro e he
        have heM : e ∈ M := Finset.mem_of_mem_erase he
        have he_ne_A : e ≠ A := Finset.ne_of_mem_erase he
        have heH : e ∈ H.edges := hM.1 heM
        rcases mem_singleBlockLinearSpace_iff.mp heH with hEq | ⟨he2, _⟩
        · exact False.elim (he_ne_A hEq)
        · refine ⟨?_, he2⟩
          intro x hxe
          have hx_notA : x ∉ A := Finset.disjoint_left.mp (hM.2 e heM A hAM he_ne_A) hxe
          have hxU : x ∈ A ∪ B := hAB_union ▸ Finset.mem_univ x
          exact (Finset.mem_union.mp hxU).resolve_left hx_notA
      have hrest_sum_even : (∑ e ∈ M.erase A, (e ∩ B).card) = 2 * (M.erase A).card := by
        calc
          (∑ e ∈ M.erase A, (e ∩ B).card) = ∑ _e ∈ M.erase A, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hr := hrest_sub e he
            rw [Finset.inter_eq_left.mpr hr.1, hr.2]
          _ = 2 * (M.erase A).card := by simp [Nat.mul_comm]
      have hrest_le3 : (∑ e ∈ M.erase A, (e ∩ B).card) ≤ 3 :=
        hdisj_interB (M.erase A) (Finset.erase_subset A M)
      have hrest_le2 : (∑ e ∈ M.erase A, (e ∩ B).card) ≤ 2 := by omega
      have hsum_split : (∑ e ∈ M, w e) =
          (1 : ℚ) / 3 + ((∑ e ∈ M.erase A, (e ∩ B).card : ℕ) : ℚ) / 3 := by
        rw [← Finset.add_sum_erase M w hAM]
        have hwA : w A = (1 : ℚ) / 3 := by simp [w]
        have hwRest : (∑ e ∈ M.erase A, w e) =
            ((∑ e ∈ M.erase A, (e ∩ B).card : ℕ) : ℚ) / 3 := by
          calc
            (∑ e ∈ M.erase A, w e) = ∑ e ∈ M.erase A, ((e ∩ B).card : ℚ) / 3 := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hne : e ≠ A := Finset.ne_of_mem_erase he
              simp [w, hne]
            _ = (∑ e ∈ M.erase A, ((e ∩ B).card : ℚ)) / 3 := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
            _ = ((∑ e ∈ M.erase A, (e ∩ B).card : ℕ) : ℚ) / 3 := by push_cast; rfl
        rw [hwA, hwRest]
      rw [hsum_split]
      have hcast2 : ((∑ e ∈ M.erase A, (e ∩ B).card : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hrest_le2
      linarith
    · have hwNoA : (∑ e ∈ M, w e) = ((∑ e ∈ M, (e ∩ B).card : ℕ) : ℚ) / 3 := by
        calc
          (∑ e ∈ M, w e) = ∑ e ∈ M, ((e ∩ B).card : ℚ) / 3 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hne : e ≠ A := fun hEq => hAM (hEq ▸ he)
            simp [w, hne]
          _ = (∑ e ∈ M, ((e ∩ B).card : ℚ)) / 3 := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
          _ = ((∑ e ∈ M, (e ∩ B).card : ℕ) : ℚ) / 3 := by push_cast; rfl
      rw [hwNoA]
      have hcast3 : ((∑ e ∈ M, (e ∩ B).card : ℕ) : ℚ) ≤ 3 := by
        exact_mod_cast hdisj_interB M Finset.Subset.rfl
      linarith
  let triEdges : Finset (Finset (Fin (2 * t))) :=
    {{bZero, bOne}, {bOne, bTwo}, {bZero, bTwo}}
  let crossEdges : Finset (Finset (Fin (2 * t))) :=
    (A ×ˢ B).image (fun p => ({p.1, p.2} : Finset (Fin (2 * t))))
  have htri_card : triEdges.card = 3 := by
    have hne1 : ({bZero, bOne} : Finset (Fin (2 * t))) ≠ {bOne, bTwo} := by
      intro hEq
      have hmem : bZero ∈ ({bOne, bTwo} : Finset (Fin (2 * t))) :=
        hEq ▸ Finset.mem_insert_self bZero {bOne}
      simp [hb01, hb02] at hmem
    have hne2 : ({bZero, bOne} : Finset (Fin (2 * t))) ≠ {bZero, bTwo} := by
      intro hEq
      have hmem : bOne ∈ ({bZero, bTwo} : Finset (Fin (2 * t))) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self bOne)
      simp [hb01.symm, hb12] at hmem
    have hne3 : ({bOne, bTwo} : Finset (Fin (2 * t))) ≠ {bZero, bTwo} := by
      intro hEq
      have hmem : bOne ∈ ({bZero, bTwo} : Finset (Fin (2 * t))) :=
        hEq ▸ Finset.mem_insert_self bOne {bTwo}
      simp [hb01.symm, hb12] at hmem
    dsimp [triEdges]
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  have hcross_inj : Set.InjOn
      (fun p : Fin (2 * t) × Fin (2 * t) => ({p.1, p.2} : Finset (Fin (2 * t))))
      (((A ×ˢ B : Finset (Fin (2 * t) × Fin (2 * t)))) : Set (Fin (2 * t) × Fin (2 * t))) := by
    rintro ⟨a1, c1⟩ h1 ⟨a2, c2⟩ h2 hEq
    have h1' : a1 ∈ A ∧ c1 ∈ B := Finset.mem_product.mp h1
    have h2' : a2 ∈ A ∧ c2 ∈ B := Finset.mem_product.mp h2
    dsimp at hEq
    have ha1Mem : a1 ∈ ({a2, c2} : Finset (Fin (2 * t))) :=
      hEq ▸ Finset.mem_insert_self a1 {c1}
    have hc1Mem : c1 ∈ ({a2, c2} : Finset (Fin (2 * t))) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c1)
    have haEq : a1 = a2 := by
      rcases Finset.mem_insert.mp ha1Mem with rfl | h'
      · rfl
      · rw [Finset.mem_singleton.mp h'] at h1'
        exact False.elim (Finset.disjoint_left.mp hAB_disj h1'.1 h2'.2)
    have hcEq : c1 = c2 := by
      rcases Finset.mem_insert.mp hc1Mem with h' | h'
      · rw [h'] at h1'
        exact False.elim (Finset.disjoint_right.mp hAB_disj h1'.2 h2'.1)
      · exact Finset.mem_singleton.mp h'
    exact Prod.ext haEq hcEq
  have hA_card : A.card = m := singleBlockEdge_card (by omega)
  have hcross_card : crossEdges.card = 3 * m := by
    dsimp [crossEdges]
    rw [Finset.card_image_of_injOn hcross_inj, Finset.card_product, hA_card, hB_card, Nat.mul_comm]
  have htri_sub : triEdges ⊆ H.edges := by
    intro e he
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine mem_singleBlockLinearSpace_iff.mpr (Or.inr ⟨Finset.card_pair hb01, ?_⟩)
      intro hsub
      exact Finset.disjoint_right.mp hAB_disj (by simp [B]) (hsub (Finset.mem_insert_self _ _))
    · refine mem_singleBlockLinearSpace_iff.mpr (Or.inr ⟨Finset.card_pair hb12, ?_⟩)
      intro hsub
      exact Finset.disjoint_right.mp hAB_disj (by simp [B]) (hsub (Finset.mem_insert_self _ _))
    · refine mem_singleBlockLinearSpace_iff.mpr (Or.inr ⟨Finset.card_pair hb02, ?_⟩)
      intro hsub
      exact Finset.disjoint_right.mp hAB_disj (by simp [B]) (hsub (Finset.mem_insert_self _ _))
  have hcross_sub : crossEdges ⊆ H.edges := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    have hab_ne : a ≠ b := fun hEq => Finset.disjoint_left.mp hAB_disj hab.1 (hEq ▸ hab.2)
    refine mem_singleBlockLinearSpace_iff.mpr (Or.inr ⟨Finset.card_pair hab_ne, ?_⟩)
    intro hsub
    exact Finset.disjoint_right.mp hAB_disj hab.2
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have htri_cross_disj : Disjoint triEdges crossEdges := by
    rw [Finset.disjoint_left]
    intro e htri hcr
    rcases Finset.mem_image.mp hcr with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    have ha_notB : a ∉ B := Finset.disjoint_left.mp hAB_disj hab.1
    have he_subB : ({a, b} : Finset (Fin (2 * t))) ⊆ B := by
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at htri
      rcases htri with hEq | hEq | hEq <;> rw [hEq] <;>
        intro z hz <;> simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz ⊢ <;> tauto
    exact ha_notB (he_subB (Finset.mem_insert_self a {b}))
  have hA_not_tri : A ∉ triEdges := by
    intro hmem
    have hcardA : A.card = m := hA_card
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hEq | hEq | hEq
    · rw [hEq, Finset.card_pair hb01] at hcardA; omega
    · rw [hEq, Finset.card_pair hb12] at hcardA; omega
    · rw [hEq, Finset.card_pair hb02] at hcardA; omega
  have hA_not_cross : A ∉ crossEdges := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, hEq⟩
    rw [Finset.mem_product] at hab
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hAB_disj hab.1 (h ▸ hab.2)
    have hcardA : A.card = m := hA_card
    rw [← hEq, Finset.card_pair hab_ne] at hcardA
    omega
  let S := insert A (triEdges ∪ crossEdges)
  have hSH : S ⊆ H.edges := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heU
    · exact singleBlockEdge_mem_singleBlockLinearSpace (2 * t) m (by omega) (by omega)
    · rcases Finset.mem_union.mp heU with h1 | h2
      · exact htri_sub h1
      · exact hcross_sub h2
  have hw_tri : ∀ e ∈ triEdges, w e = (2 : ℚ) / 3 := by
    intro e he
    have hne : e ≠ A := fun hEq => hA_not_tri (hEq ▸ he)
    have hsubB : e ⊆ B ∧ e.card = 2 := by
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by intro z hz; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
          Finset.card_pair hb01⟩
      · exact ⟨by intro z hz; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
          Finset.card_pair hb12⟩
      · exact ⟨by intro z hz; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
          Finset.card_pair hb02⟩
    simp only [w, hne, ↓reduceIte, Finset.inter_eq_left.mpr hsubB.1, hsubB.2]
    norm_num
  have hw_cross : ∀ e ∈ crossEdges, w e = (1 : ℚ) / 3 := by
    intro e he
    have hne : e ≠ A := fun hEq => hA_not_cross (hEq ▸ he)
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    have ha_notB : a ∉ B := Finset.disjoint_left.mp hAB_disj hab.1
    have hinterB : ({a, b} ∩ B : Finset (Fin (2 * t))) = {b} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ rfl | rfl, hzB⟩
        · exact False.elim (ha_notB hzB)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hab.2⟩
    simp only [w, hne, ↓reduceIte, hinterB, Finset.card_singleton]
    norm_num
  have hsum_S : (∑ e ∈ S, w e) = ((6 * t - 2 : ℕ) : ℚ) / 3 := by
    have hA_notU : A ∉ triEdges ∪ crossEdges := by
      simp [hA_not_tri, hA_not_cross]
    dsimp [S]
    rw [Finset.sum_insert hA_notU, Finset.sum_union htri_cross_disj]
    have hwA : w A = (1 : ℚ) / 3 := by simp [w]
    have hsum_tri : (∑ e ∈ triEdges, w e) = 3 * ((2 : ℚ) / 3) := by
      rw [Finset.sum_congr rfl hw_tri, Finset.sum_const, htri_card, nsmul_eq_mul]
      norm_num
    have hsum_cross : (∑ e ∈ crossEdges, w e) = ((3 * m : ℕ) : ℚ) * ((1 : ℚ) / 3) := by
      rw [Finset.sum_congr rfl hw_cross, Finset.sum_const, hcross_card, nsmul_eq_mul]
    rw [hwA, hsum_tri, hsum_cross]
    have hm_eq : 6 * t - 2 = 3 * m + 7 := by omega
    rw [hm_eq]
    push_cast
    ring
  have hsum_ge : ((6 * t - 2 : ℕ) : ℚ) / 3 ≤ ∑ e ∈ H.edges, w e := by
    rw [← hsum_S]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSH (fun e he _ => hw_nonneg e he)
  have hdual := H.fractional_dual_lower_bound hsched w hw_nonneg hw_match
  have hmul : (fold : ℚ) * (((6 * t - 2 : ℕ) : ℚ) / 3) ≤ (totalColors : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg fold)) hdual
  have hmul3 : ((6 * t - 2 : ℕ) : ℚ) * (fold : ℚ) ≤ 3 * (totalColors : ℚ) := by linarith
  exact_mod_cast hmul3

/-- Cardinality lower bound from three pairwise distinct members of a `Finset`. -/
theorem card_ge_three_of_distinct_mem {α : Type*} [DecidableEq α] {S : Finset α}
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : 3 ≤ S.card := by
  have hsub : ({x, y, z} : Finset α) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Consecutive residues `i % m`, `(i + 1) % m`, `(i + 2) % m` are pairwise distinct for `3 ≤ m`. -/
theorem mod_consecutive_triple_distinct {m : ℕ} (hm : 3 ≤ m) (i : ℕ) :
    i % m ≠ (i + 1) % m ∧ i % m ≠ (i + 2) % m ∧ (i + 1) % m ≠ (i + 2) % m := by
  have hstep : ∀ (a d : ℕ), 1 ≤ d → d < m → a % m ≠ (a + d) % m := by
    intro a d hd1 hdm hEq
    have h1 := Nat.div_add_mod a m
    have h2 := Nat.div_add_mod (a + d) m
    have hq_le : a / m ≤ (a + d) / m := Nat.div_le_div_right (by omega)
    have hq_lt : (a + d) / m < a / m + 2 := by
      by_contra hge
      have : m * (a / m + 2) ≤ m * ((a + d) / m) := Nat.mul_le_mul_left m (by omega)
      rw [Nat.mul_add] at this
      omega
    by_cases hqEq : (a + d) / m = a / m
    · rw [hqEq] at h2
      omega
    · have hqSucc : (a + d) / m = a / m + 1 := by omega
      rw [hqSucc, Nat.mul_add, Nat.mul_one] at h2
      have hmod_lt : a % m < m := Nat.mod_lt a (by omega)
      omega
  exact ⟨hstep i 1 (by omega) (by omega),
    hstep i 2 (by omega) (by omega),
    hstep (i + 1) 1 (by omega) (by omega)⟩

/-- **Exact Closed-Form `3`-Fold `(6t - 2)`-Coloring of `H_{2t, 2t-3}` (`3 ≤ t`)**: constructs
`(3m - 2)` cyclic `3`-cross-edge matchings (`m = 2t - 3`), `6` triangle-plus-cross matchings, and
`3` block-plus-triangle matchings (`6t - 2` matchings in total) covering every edge of
`H_{2t, 2t-3}` at least `3` times. -/
theorem evenBlockMinusThree_threeFold_isFractionalColorable {t : ℕ} (ht : 3 ≤ t) :
    (evenBlockMinusThreeSpace t ht).IsFractionalColorable 3 (6 * t - 2) := by
  refine ⟨by decide, ?_⟩
  let m := 2 * t - 3
  have hm3 : 3 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  let H := evenBlockMinusThreeSpace t ht
  let A := singleBlockEdge (2 * t) m
  let aVert : ∀ (r : ℕ), r < m → Fin (2 * t) := fun r hr => ⟨r, by omega⟩
  let bZero : Fin (2 * t) := ⟨m, by omega⟩
  let bOne : Fin (2 * t) := ⟨m + 1, by omega⟩
  let bTwo : Fin (2 * t) := ⟨m + 2, by omega⟩
  let cycMatch : ℕ → Finset (Finset (Fin (2 * t))) := fun i =>
    {{aVert (i % m) (Nat.mod_lt i hm_pos), bZero},
     {aVert ((i + 1) % m) (Nat.mod_lt (i + 1) hm_pos), bOne},
     {aVert ((i + 2) % m) (Nat.mod_lt (i + 2) hm_pos), bTwo}}
  let tailMatch : ℕ → Finset (Finset (Fin (2 * t)))
    | 0 => {{aVert 0 (by omega), bZero}, {bOne, bTwo}}
    | 1 => {{aVert 1 (by omega), bZero}, {bOne, bTwo}}
    | 2 => {{aVert 1 (by omega), bOne}, {bZero, bTwo}}
    | 3 => {{aVert 2 (by omega), bOne}, {bZero, bTwo}}
    | 4 => {{aVert 2 (by omega), bTwo}, {bZero, bOne}}
    | 5 => {{aVert (3 % m) (Nat.mod_lt 3 hm_pos), bTwo}, {bZero, bOne}}
    | 6 => {A, {bOne, bTwo}}
    | 7 => {A, {bZero, bTwo}}
    | _ => {A, {bZero, bOne}}
  let schedule : Fin (6 * t - 2) → Finset (Finset (Fin (2 * t))) := fun c =>
    if c.val < 3 * m - 2 then cycMatch (c.val + 2)
    else tailMatch (c.val - (3 * m - 2))
  have hpair_in_H : ∀ (u v : Fin (2 * t)), u ≠ v → (m ≤ u.val ∨ m ≤ v.val) →
      ({u, v} : Finset (Fin (2 * t))) ∈ H.edges := by
    intro u v huv houtside
    apply mem_singleBlockLinearSpace_iff.mpr
    refine Or.inr ⟨Finset.card_pair huv, ?_⟩
    intro hsub
    rcases houtside with hu | hv
    · have hmem : u ∈ A := hsub (Finset.mem_insert_self u {v})
      simp only [A, singleBlockEdge, Finset.mem_filter] at hmem
      omega
    · have hmem : v ∈ A := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      simp only [A, singleBlockEdge, Finset.mem_filter] at hmem
      omega
  have hpair_disj : ∀ {u v x y : Fin (2 * t)},
      u.val ≠ x.val → u.val ≠ y.val → v.val ≠ x.val → v.val ≠ y.val →
      Disjoint ({u, v} : Finset (Fin (2 * t))) {x, y} := by
    intro u v x y h1 h2 h3 h4
    rw [Finset.disjoint_left]
    intro z hzu hzx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu hzx
    rcases hzu with rfl | rfl <;> rcases hzx with rfl | rfl <;> exact absurd rfl ‹_›
  have htwo_pairs_matching : ∀ {u v x y : Fin (2 * t)},
      u.val ≠ v.val → x.val ≠ y.val →
      (m ≤ u.val ∨ m ≤ v.val) → (m ≤ x.val ∨ m ≤ y.val) →
      u.val ≠ x.val → u.val ≠ y.val → v.val ≠ x.val → v.val ≠ y.val →
      H.IsMatching {{u, v}, {x, y}} := by
    intro u v x y huv hxy hou hox h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hpair_in_H u v (fun h => huv (congrArg Fin.val h)) hou
      · exact hpair_in_H x y (fun h => hxy (congrArg Fin.val h)) hox
    · intro e he f hf hef
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact False.elim (hef rfl)
      · exact hpair_disj h1 h2 h3 h4
      · exact (hpair_disj h1 h2 h3 h4).symm
      · exact False.elim (hef rfl)
  have hblock_pair_matching : ∀ {x y : Fin (2 * t)},
      x.val ≠ y.val → m ≤ x.val → m ≤ y.val → H.IsMatching {A, {x, y}} := by
    intro x y hxy hx hy
    have hdisj : Disjoint A ({x, y} : Finset (Fin (2 * t))) := by
      rw [Finset.disjoint_right]
      intro z hz hza
      simp only [A, singleBlockEdge, Finset.mem_filter] at hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> omega
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact singleBlockEdge_mem_singleBlockLinearSpace (2 * t) m (by omega) (by omega)
      · exact hpair_in_H x y (fun h => hxy (congrArg Fin.val h)) (Or.inl hx)
    · intro e he f hf hef
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact False.elim (hef rfl)
      · exact hdisj
      · exact hdisj.symm
      · exact False.elim (hef rfl)
  have hcyc_matching : ∀ i : ℕ, H.IsMatching (cycMatch i) := by
    intro i
    have hdist := mod_consecutive_triple_distinct hm3 i
    let u0 := aVert (i % m) (Nat.mod_lt i hm_pos)
    let u1 := aVert ((i + 1) % m) (Nat.mod_lt (i + 1) hm_pos)
    let u2 := aVert ((i + 2) % m) (Nat.mod_lt (i + 2) hm_pos)
    have hu0 : u0.val < m := Nat.mod_lt i hm_pos
    have hu1 : u1.val < m := Nat.mod_lt (i + 1) hm_pos
    have hu2 : u2.val < m := Nat.mod_lt (i + 2) hm_pos
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [cycMatch, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hpair_in_H u0 bZero (fun h => by have := congrArg Fin.val h; dsimp [bZero] at this; omega)
          (Or.inr (by dsimp [bZero]; omega))
      · exact hpair_in_H u1 bOne (fun h => by have := congrArg Fin.val h; dsimp [bOne] at this; omega)
          (Or.inr (by dsimp [bOne]; omega))
      · exact hpair_in_H u2 bTwo (fun h => by have := congrArg Fin.val h; dsimp [bTwo] at this; omega)
          (Or.inr (by dsimp [bTwo]; omega))
    · intro e he f hf hef
      simp only [cycMatch, Finset.mem_insert, Finset.mem_singleton] at he hf
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
      · exact False.elim (hef rfl)
      · exact hpair_disj hdist.1 (by dsimp [u0, bOne]; omega) (by dsimp [bZero, u1]; omega) (by dsimp [bZero, bOne]; omega)
      · exact hpair_disj hdist.2.1 (by dsimp [u0, bTwo]; omega) (by dsimp [bZero, u2]; omega) (by dsimp [bZero, bTwo]; omega)
      · exact (hpair_disj hdist.1 (by dsimp [u0, bOne]; omega) (by dsimp [bZero, u1]; omega) (by dsimp [bZero, bOne]; omega)).symm
      · exact False.elim (hef rfl)
      · exact hpair_disj hdist.2.2 (by dsimp [u1, bTwo]; omega) (by dsimp [bOne, u2]; omega) (by dsimp [bOne, bTwo]; omega)
      · exact (hpair_disj hdist.2.1 (by dsimp [u0, bTwo]; omega) (by dsimp [bZero, u2]; omega) (by dsimp [bZero, bTwo]; omega)).symm
      · exact (hpair_disj hdist.2.2 (by dsimp [u1, bTwo]; omega) (by dsimp [bOne, u2]; omega) (by dsimp [bOne, bTwo]; omega)).symm
      · exact False.elim (hef rfl)
  have htail_matching : ∀ k : ℕ, k ≤ 8 → H.IsMatching (tailMatch k) := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact htwo_pairs_matching (by dsimp [aVert, bZero]; omega) (by dsimp [bOne, bTwo]; omega)
        (Or.inr (by dsimp [bZero]; omega)) (Or.inl (by dsimp [bOne]; omega))
        (by dsimp [aVert, bOne]; omega) (by dsimp [aVert, bTwo]; omega)
        (by dsimp [bZero, bOne]; omega) (by dsimp [bZero, bTwo]; omega)
    · exact htwo_pairs_matching (by dsimp [aVert, bZero]; omega) (by dsimp [bOne, bTwo]; omega)
        (Or.inr (by dsimp [bZero]; omega)) (Or.inl (by dsimp [bOne]; omega))
        (by dsimp [aVert, bOne]; omega) (by dsimp [aVert, bTwo]; omega)
        (by dsimp [bZero, bOne]; omega) (by dsimp [bZero, bTwo]; omega)
    · exact htwo_pairs_matching (by dsimp [aVert, bOne]; omega) (by dsimp [bZero, bTwo]; omega)
        (Or.inr (by dsimp [bOne]; omega)) (Or.inl (by dsimp [bZero]; omega))
        (by dsimp [aVert, bZero]; omega) (by dsimp [aVert, bTwo]; omega)
        (by dsimp [bOne, bZero]; omega) (by dsimp [bOne, bTwo]; omega)
    · exact htwo_pairs_matching (by dsimp [aVert, bOne]; omega) (by dsimp [bZero, bTwo]; omega)
        (Or.inr (by dsimp [bOne]; omega)) (Or.inl (by dsimp [bZero]; omega))
        (by dsimp [aVert, bZero]; omega) (by dsimp [aVert, bTwo]; omega)
        (by dsimp [bOne, bZero]; omega) (by dsimp [bOne, bTwo]; omega)
    · exact htwo_pairs_matching (by dsimp [aVert, bTwo]; omega) (by dsimp [bZero, bOne]; omega)
        (Or.inr (by dsimp [bTwo]; omega)) (Or.inl (by dsimp [bZero]; omega))
        (by dsimp [aVert, bZero]; omega) (by dsimp [aVert, bOne]; omega)
        (by dsimp [bTwo, bZero]; omega) (by dsimp [bTwo, bOne]; omega)
    · exact htwo_pairs_matching
        (by have := Nat.mod_lt 3 hm_pos; dsimp [aVert, bTwo]; omega) (by dsimp [bZero, bOne]; omega)
        (Or.inr (by dsimp [bTwo]; omega)) (Or.inl (by dsimp [bZero]; omega))
        (by have := Nat.mod_lt 3 hm_pos; dsimp [aVert, bZero]; omega)
        (by have := Nat.mod_lt 3 hm_pos; dsimp [aVert, bOne]; omega)
        (by dsimp [bTwo, bZero]; omega) (by dsimp [bTwo, bOne]; omega)
    · exact hblock_pair_matching (by dsimp [bOne, bTwo]; omega) (by dsimp [bOne]; omega) (by dsimp [bTwo]; omega)
    · exact hblock_pair_matching (by dsimp [bZero, bTwo]; omega) (by dsimp [bZero]; omega) (by dsimp [bTwo]; omega)
    · exact hblock_pair_matching (by dsimp [bZero, bOne]; omega) (by dsimp [bZero]; omega) (by dsimp [bOne]; omega)
  have hsched_tail : ∀ (idx k : ℕ) (hidx : idx < 6 * t - 2),
      idx = 3 * m - 2 + k → schedule ⟨idx, hidx⟩ = tailMatch k := by
    intro idx k hidx hEq
    have hnot : ¬ (idx < 3 * m - 2) := by omega
    have hsub : idx - (3 * m - 2) = k := by omega
    simp [schedule, hnot, hsub]
  refine ⟨schedule, ?_, ?_⟩
  · intro c
    by_cases hlt : c.val < 3 * m - 2
    · simp only [schedule, hlt, ↓reduceIte]
      exact hcyc_matching (c.val + 2)
    · simp only [schedule, hlt, ↓reduceIte]
      have hle8 : c.val - (3 * m - 2) ≤ 8 := by have := c.isLt; omega
      exact htail_matching _ hle8
  · intro e he
    have h6t : 6 * t - 2 = 3 * m + 7 := by omega
    have hwit : ∀ {edge : Finset (Fin (2 * t))} (i1 i2 i3 : ℕ)
        (h1 : i1 < 6 * t - 2) (h2 : i2 < 6 * t - 2) (h3 : i3 < 6 * t - 2),
        i1 < i2 → i2 < i3 →
        edge ∈ schedule ⟨i1, h1⟩ → edge ∈ schedule ⟨i2, h2⟩ → edge ∈ schedule ⟨i3, h3⟩ →
        3 ≤ (Finset.univ.filter (fun c : Fin (6 * t - 2) => edge ∈ schedule c)).card := by
      intro edge i1 i2 i3 h1 h2 h3 hlt12 hlt23 hm1 hm2 hm3
      exact card_ge_three_of_distinct_mem
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm3⟩)
    have hmod_add : ∀ (q k : ℕ), q < m → (k * m + q) % m = q := by
      intro q k hqm
      induction k with
      | zero => simp [Nat.mod_eq_of_lt hqm]
      | succ k ih =>
        have hstep : (k + 1) * m + q = (k * m + q) + m := by ring
        rw [hstep, Nat.add_mod_right, ih]
    rcases mem_singleBlockLinearSpace_iff.mp he with rfl | ⟨he2, hnotSubA⟩
    · apply hwit (3 * m + 4) (3 * m + 5) (3 * m + 6) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      · rw [hsched_tail (3 * m + 4) 6 _ (by omega)]; simp [tailMatch, A, m]
      · rw [hsched_tail (3 * m + 5) 7 _ (by omega)]; simp [tailMatch, A, m]
      · rw [hsched_tail (3 * m + 6) 8 _ (by omega)]; simp [tailMatch, A, m]
    · rcases Finset.card_eq_two.mp he2 with ⟨x0, y0, hxy0, rfl⟩
      have hord : ∃ u v : Fin (2 * t), u < v ∧ ({x0, y0} : Finset (Fin (2 * t))) = {u, v} := by
        rcases lt_trichotomy x0 y0 with hlt | hEq | hgt
        · exact ⟨x0, y0, hlt, rfl⟩
        · exact False.elim (hxy0 hEq)
        · exact ⟨y0, x0, hgt, Finset.pair_comm x0 y0⟩
      rcases hord with ⟨u, v, huv, hpairEq⟩
      rw [hpairEq] at hnotSubA ⊢
      have hv_ge_m : m ≤ v.val := by
        by_contra hv_lt
        apply hnotSubA
        intro z hz
        simp only [singleBlockEdge, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hz with hzu | hzv
        · have : u.val < v.val := huv
          have : z.val = u.val := congrArg Fin.val hzu
          omega
        · have : z.val = v.val := congrArg Fin.val (Finset.mem_singleton.mp hzv)
          omega
      by_cases hu_ge_m : m ≤ u.val
      · have huv_cases :
            (u = bZero ∧ v = bOne) ∨ (u = bZero ∧ v = bTwo) ∨ (u = bOne ∧ v = bTwo) := by
          have : u.val < v.val := huv
          have : v.val < 2 * t := v.isLt
          have hc : (u.val = m ∧ v.val = m + 1) ∨ (u.val = m ∧ v.val = m + 2) ∨
              (u.val = m + 1 ∧ v.val = m + 2) := by omega
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
          · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
          · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
        rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · apply hwit (3 * m + 2) (3 * m + 3) (3 * m + 6) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          · rw [hsched_tail (3 * m + 2) 4 _ (by omega)]; simp [tailMatch]
          · rw [hsched_tail (3 * m + 3) 5 _ (by omega)]; simp [tailMatch]
          · rw [hsched_tail (3 * m + 6) 8 _ (by omega)]; simp [tailMatch]
        · apply hwit (3 * m) (3 * m + 1) (3 * m + 5) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          · rw [hsched_tail (3 * m) 2 _ (by omega)]; simp [tailMatch]
          · rw [hsched_tail (3 * m + 1) 3 _ (by omega)]; simp [tailMatch]
          · rw [hsched_tail (3 * m + 5) 7 _ (by omega)]; simp [tailMatch]
        · apply hwit (3 * m - 2) (3 * m - 1) (3 * m + 4) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          · rw [hsched_tail (3 * m - 2) 0 _ (by omega)]; simp [tailMatch]
          · rw [hsched_tail (3 * m - 1) 1 _ (by omega)]; simp [tailMatch]
          · rw [hsched_tail (3 * m + 4) 6 _ (by omega)]; simp [tailMatch]
      · have hu_lt_m : u.val < m := by omega
        have hu_eq : aVert u.val hu_lt_m = u := Fin.ext rfl
        have haVert_eq : ∀ (r1 r2 : ℕ) (h1 : r1 < m) (h2 : r2 < m),
            r1 = r2 → aVert r1 h1 = aVert r2 h2 := by
          intro r1 r2 _ _ hEq
          subst hEq
          rfl
        have hmem_cyc0 : ∀ (idx r : ℕ) (hidx : idx < 6 * t - 2) (hr : r < m),
            idx < 3 * m - 2 → (idx + 2) % m = r →
            {aVert r hr, bZero} ∈ schedule ⟨idx, hidx⟩ := by
          intro idx r hidx hr hlt hmod
          simp only [schedule, hlt, ↓reduceIte, cycMatch, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (by rw [haVert_eq _ _ hr (Nat.mod_lt _ hm_pos) hmod.symm])
        have hmem_cyc1 : ∀ (idx r : ℕ) (hidx : idx < 6 * t - 2) (hr : r < m),
            idx < 3 * m - 2 → (idx + 2 + 1) % m = r →
            {aVert r hr, bOne} ∈ schedule ⟨idx, hidx⟩ := by
          intro idx r hidx hr hlt hmod
          simp only [schedule, hlt, ↓reduceIte, cycMatch, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inl (by rw [haVert_eq _ _ hr (Nat.mod_lt _ hm_pos) hmod.symm]))
        have hmem_cyc2 : ∀ (idx r : ℕ) (hidx : idx < 6 * t - 2) (hr : r < m),
            idx < 3 * m - 2 → (idx + 2 + 2) % m = r →
            {aVert r hr, bTwo} ∈ schedule ⟨idx, hidx⟩ := by
          intro idx r hidx hr hlt hmod
          simp only [schedule, hlt, ↓reduceIte, cycMatch, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (by rw [haVert_eq _ _ hr (Nat.mod_lt _ hm_pos) hmod.symm]))
        have hv_cases : v = bZero ∨ v = bOne ∨ v = bTwo := by
          have : v.val < 2 * t := v.isLt
          have hc : v.val = m ∨ v.val = m + 1 ∨ v.val = m + 2 := by omega
          rcases hc with h0 | h1 | h2
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext h2))
        rcases hv_cases with rfl | rfl | rfl
        · by_cases hu0 : u.val = 0
          · have huZ : u = aVert 0 hm_pos := Fin.ext hu0
            rw [huZ]
            apply hwit (m - 2) (2 * m - 2) (3 * m - 2) (by omega) (by omega) (by omega)
              (by omega) (by omega)
            · refine hmem_cyc0 _ 0 _ hm_pos (by omega) ?_
              have hadd : m - 2 + 2 = 1 * m + 0 := by omega
              rw [hadd, hmod_add 0 1 (by omega)]
            · refine hmem_cyc0 _ 0 _ hm_pos (by omega) ?_
              have hadd : 2 * m - 2 + 2 = 2 * m + 0 := by omega
              rw [hadd, hmod_add 0 2 (by omega)]
            · rw [hsched_tail (3 * m - 2) 0 _ (by omega)]; simp [tailMatch]
          · by_cases hu1 : u.val = 1
            · have h1lt : 1 < m := by omega
              have huO : u = aVert 1 h1lt := Fin.ext hu1
              rw [huO]
              apply hwit (m - 1) (2 * m - 1) (3 * m - 1) (by omega) (by omega) (by omega)
                (by omega) (by omega)
              · refine hmem_cyc0 _ 1 _ h1lt (by omega) ?_
                have hadd : m - 1 + 2 = 1 * m + 1 := by omega
                rw [hadd, hmod_add 1 1 (by omega)]
              · refine hmem_cyc0 _ 1 _ h1lt (by omega) ?_
                have hadd : 2 * m - 1 + 2 = 2 * m + 1 := by omega
                rw [hadd, hmod_add 1 2 (by omega)]
              · rw [hsched_tail (3 * m - 1) 1 _ (by omega)]; simp [tailMatch]
            · have hu2 : 2 ≤ u.val := by omega
              rw [← hu_eq]
              apply hwit (u.val - 2) (m + u.val - 2) (2 * m + u.val - 2)
                (by omega) (by omega) (by omega) (by omega) (by omega)
              · refine hmem_cyc0 _ u.val _ hu_lt_m (by omega) ?_
                have hadd : u.val - 2 + 2 = 0 * m + u.val := by omega
                rw [hadd, hmod_add u.val 0 hu_lt_m]
              · refine hmem_cyc0 _ u.val _ hu_lt_m (by omega) ?_
                have hadd : m + u.val - 2 + 2 = 1 * m + u.val := by omega
                rw [hadd, hmod_add u.val 1 hu_lt_m]
              · refine hmem_cyc0 _ u.val _ hu_lt_m (by omega) ?_
                have hadd : 2 * m + u.val - 2 + 2 = 2 * m + u.val := by omega
                rw [hadd, hmod_add u.val 2 hu_lt_m]
        · by_cases hu1 : u.val = 1
          · have h1lt : 1 < m := by omega
            have huO : u = aVert 1 h1lt := Fin.ext hu1
            rw [huO]
            apply hwit (m - 2) (2 * m - 2) (3 * m) (by omega) (by omega) (by omega)
              (by omega) (by omega)
            · refine hmem_cyc1 _ 1 _ h1lt (by omega) ?_
              have hadd : m - 2 + 2 + 1 = 1 * m + 1 := by omega
              rw [hadd, hmod_add 1 1 (by omega)]
            · refine hmem_cyc1 _ 1 _ h1lt (by omega) ?_
              have hadd : 2 * m - 2 + 2 + 1 = 2 * m + 1 := by omega
              rw [hadd, hmod_add 1 2 (by omega)]
            · rw [hsched_tail (3 * m) 2 _ (by omega)]; simp [tailMatch]
          · by_cases hu2 : u.val = 2
            · have h2lt : 2 < m := by omega
              have huT : u = aVert 2 h2lt := Fin.ext hu2
              rw [huT]
              apply hwit (m - 1) (2 * m - 1) (3 * m + 1) (by omega) (by omega) (by omega)
                (by omega) (by omega)
              · refine hmem_cyc1 _ 2 _ h2lt (by omega) ?_
                have hadd : m - 1 + 2 + 1 = 1 * m + 2 := by omega
                rw [hadd, hmod_add 2 1 (by omega)]
              · refine hmem_cyc1 _ 2 _ h2lt (by omega) ?_
                have hadd : 2 * m - 1 + 2 + 1 = 2 * m + 2 := by omega
                rw [hadd, hmod_add 2 2 (by omega)]
              · rw [hsched_tail (3 * m + 1) 3 _ (by omega)]; simp [tailMatch]
            · let q := if u.val = 0 then m - 1 else u.val - 1
              have hq2 : 2 ≤ q := by dsimp [q]; split_ifs <;> omega
              have hqm : q < m := by dsimp [q]; split_ifs <;> omega
              rw [← hu_eq]
              apply hwit (q - 2) (m + q - 2) (2 * m + q - 2)
                (by omega) (by omega) (by omega) (by omega) (by omega)
              · refine hmem_cyc1 _ u.val _ hu_lt_m (by omega) ?_
                by_cases hu0 : u.val = 0
                · have hadd : q - 2 + 2 + 1 = 1 * m + 0 := by dsimp [q]; simp [hu0]; omega
                  rw [hadd, hu0, hmod_add 0 1 (by omega)]
                · have hadd : q - 2 + 2 + 1 = 0 * m + u.val := by dsimp [q]; simp [hu0]; omega
                  rw [hadd, hmod_add u.val 0 hu_lt_m]
              · refine hmem_cyc1 _ u.val _ hu_lt_m (by omega) ?_
                by_cases hu0 : u.val = 0
                · have hadd : m + q - 2 + 2 + 1 = 2 * m + 0 := by dsimp [q]; simp [hu0]; omega
                  rw [hadd, hu0, hmod_add 0 2 (by omega)]
                · have hadd : m + q - 2 + 2 + 1 = 1 * m + u.val := by dsimp [q]; simp [hu0]; omega
                  rw [hadd, hmod_add u.val 1 hu_lt_m]
              · refine hmem_cyc1 _ u.val _ hu_lt_m (by omega) ?_
                by_cases hu0 : u.val = 0
                · have hadd : 2 * m + q - 2 + 2 + 1 = 3 * m + 0 := by dsimp [q]; simp [hu0]; omega
                  rw [hadd, hu0, hmod_add 0 3 (by omega)]
                · have hadd : 2 * m + q - 2 + 2 + 1 = 2 * m + u.val := by dsimp [q]; simp [hu0]; omega
                  rw [hadd, hmod_add u.val 2 hu_lt_m]
        · by_cases hu2 : u.val = 2
          · have h2lt : 2 < m := by omega
            have huT : u = aVert 2 h2lt := Fin.ext hu2
            rw [huT]
            apply hwit (m - 2) (2 * m - 2) (3 * m + 2) (by omega) (by omega) (by omega)
              (by omega) (by omega)
            · refine hmem_cyc2 _ 2 _ h2lt (by omega) ?_
              have hadd : m - 2 + 2 + 2 = 1 * m + 2 := by omega
              rw [hadd, hmod_add 2 1 (by omega)]
            · refine hmem_cyc2 _ 2 _ h2lt (by omega) ?_
              have hadd : 2 * m - 2 + 2 + 2 = 2 * m + 2 := by omega
              rw [hadd, hmod_add 2 2 (by omega)]
            · rw [hsched_tail (3 * m + 2) 4 _ (by omega)]; simp [tailMatch]
          · by_cases hu3m : u.val = 3 % m
            · have huTh : u = aVert (3 % m) (Nat.mod_lt 3 hm_pos) := Fin.ext hu3m
              rw [huTh]
              apply hwit (m - 1) (2 * m - 1) (3 * m + 3) (by omega) (by omega) (by omega)
                (by omega) (by omega)
              · refine hmem_cyc2 _ (3 % m) _ (Nat.mod_lt 3 hm_pos) (by omega) ?_
                have hadd : m - 1 + 2 + 2 = 3 + m := by omega
                rw [hadd, Nat.add_mod_right]
              · refine hmem_cyc2 _ (3 % m) _ (Nat.mod_lt 3 hm_pos) (by omega) ?_
                have hadd : 2 * m - 1 + 2 + 2 = (3 + m) + m := by omega
                rw [hadd, Nat.add_mod_right, Nat.add_mod_right]
              · rw [hsched_tail (3 * m + 3) 5 _ (by omega)]; simp [tailMatch]
            · let q := if u.val < 2 then u.val + m - 2 else u.val - 2
              have hq2 : 2 ≤ q := by
                dsimp [q]
                split_ifs with hlt2
                · by_cases hu0 : u.val = 0
                  · have hm_ne3 : m ≠ 3 := by
                      intro hmEq
                      apply hu3m
                      rw [hu0, hmEq]
                    have hm4 : 4 ≤ m := by omega
                    omega
                  · have hu1_eq : u.val = 1 := by omega
                    omega
                · have hm4_or : m = 3 ∨ 4 ≤ m := by omega
                  rcases hm4_or with hmEq3 | hmGe4
                  · omega
                  · have hmod3 : 3 % m = 3 := Nat.mod_eq_of_lt hmGe4
                    have hu_ne3 : u.val ≠ 3 := fun huEq => hu3m (huEq.trans hmod3.symm)
                    omega
              have hqm : q < m := by dsimp [q]; split_ifs <;> omega
              rw [← hu_eq]
              apply hwit (q - 2) (m + q - 2) (2 * m + q - 2)
                (by omega) (by omega) (by omega) (by omega) (by omega)
              · refine hmem_cyc2 _ u.val _ hu_lt_m (by omega) ?_
                have hsub : q - 2 + 2 + 2 = q + 2 := by omega
                by_cases hlt2 : u.val < 2
                · have hadd : q - 2 + 2 + 2 = 1 * m + u.val := by
                    rw [hsub]; dsimp [q]; simp [hlt2]; omega
                  rw [hadd, hmod_add u.val 1 hu_lt_m]
                · have hadd : q - 2 + 2 + 2 = 0 * m + u.val := by
                    rw [hsub]; dsimp [q]; simp [hlt2]; omega
                  rw [hadd, hmod_add u.val 0 hu_lt_m]
              · refine hmem_cyc2 _ u.val _ hu_lt_m (by omega) ?_
                by_cases hlt2 : u.val < 2
                · have hadd : m + q - 2 + 2 + 2 = 2 * m + u.val := by
                    dsimp [q]; simp [hlt2]; omega
                  rw [hadd, hmod_add u.val 2 hu_lt_m]
                · have hadd : m + q - 2 + 2 + 2 = 1 * m + u.val := by
                    dsimp [q]; simp [hlt2]; omega
                  rw [hadd, hmod_add u.val 1 hu_lt_m]
              · refine hmem_cyc2 _ u.val _ hu_lt_m (by omega) ?_
                by_cases hlt2 : u.val < 2
                · have hadd : 2 * m + q - 2 + 2 + 2 = 3 * m + u.val := by
                    dsimp [q]; simp [hlt2]; omega
                  rw [hadd, hmod_add u.val 3 hu_lt_m]
                · have hadd : 2 * m + q - 2 + 2 + 2 = 2 * m + u.val := by
                    dsimp [q]; simp [hlt2]; omega
                  rw [hadd, hmod_add u.val 2 hu_lt_m]

/-- **Exact Constant-Gap Fractional-vs-Integral Linear-Space Theorem**: for every `t ≥ 3`, the
linear space `H_{2t, 2t-3}` on `2t` vertices has exact integral chromatic index `2t` and exact
fractional chromatic index `(6t - 2) / 3 = 2t - 2/3 = (2t - 1) + 1/3` (ceiling `2t`, constant
additive integrality gap `2/3`). -/
theorem evenBlockMinusThree_exact_fractional_gap_barrier {t : ℕ} (ht : 3 ≤ t) :
    (evenBlockMinusThreeSpace t ht).IsEdgeColorable (2 * t) ∧
    ¬ (evenBlockMinusThreeSpace t ht).IsEdgeColorable (2 * t - 1) ∧
    (evenBlockMinusThreeSpace t ht).IsFractionalColorable 3 (6 * t - 2) ∧
    (∀ (fold totalColors : ℕ)
      (schedule : Fin totalColors → Finset (Finset (Fin (2 * t)))),
      (evenBlockMinusThreeSpace t ht).IsMultifoldEdgeColoring fold totalColors schedule →
      (6 * t - 2) * fold ≤ 3 * totalColors) :=
  ⟨(evenBlockMinusThree_integral_extremality ht).1,
   (evenBlockMinusThree_integral_extremality ht).2,
   evenBlockMinusThree_threeFold_isFractionalColorable ht,
   fun _ _ _ hsched => evenBlockMinusThree_fractional_dual_lower_bound ht hsched⟩

/-! ## Order-Seven Disjoint-Triples Extremality (`H_{7, 3 ≁ 3}`, *SAT 2023*, Theorem 20) -/

/-- First `3`-edge `{0, 1, 2}` of `H_{7, 3 ≁ 3}`. -/
def firstTripleSeven : Finset (Fin 7) := {0, 1, 2}

/-- Second disjoint `3`-edge `{3, 4, 5}` of `H_{7, 3 ≁ 3}`. -/
def secondTripleSeven : Finset (Fin 7) := {3, 4, 5}

/-- The order-seven disjoint-triples linear space `H_{7, 3 ≁ 3}` (Kirchweger–Peitl–Szeider,
*SAT 2023*, Theorem 20): two disjoint `3`-edges `{0, 1, 2}` and `{3, 4, 5}` on `Fin 7` completed
with all `15` remaining `2`-edges (`17` edges in total). -/
def disjointTriplesSeven : LinearHypergraph 7 :=
  linearSpaceCompletionOfEdges {firstTripleSeven, secondTripleSeven}
    (by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · decide
      · rw [Finset.mem_singleton.mp he']; decide)
    (by
      intro e he f hf hef
      rcases Finset.mem_insert.mp he with rfl | he' <;>
        rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact False.elim (hef rfl)
      · rw [Finset.mem_singleton.mp hf']; decide
      · rw [Finset.mem_singleton.mp he']; decide
      · rw [Finset.mem_singleton.mp he', Finset.mem_singleton.mp hf'] at hef
        exact False.elim (hef rfl))

theorem disjointTriplesSeven_isLinearSpace : disjointTriplesSeven.IsLinearSpace :=
  isLinearSpace_linearSpaceCompletionOfEdges _ _ _

/-- **Kirchweger–Peitl–Szeider Order-Seven Extremality (*SAT 2023*, Theorem 20)**: although order
`7` lies strictly below the general Theorem 18 deficit threshold (`n ≥ 11` for two `3`-edges),
`H_{7, 3 ≁ 3}` is not `6`-edge-colorable: the two color classes containing the disjoint `3`-edges
can cover at most `4` vertex pairs each (forced by degree-`6` surjectivity at vertex `6`), while
the remaining four `2`-edge matchings cover at most `3` pairs each (`4 + 4 + 3 + 3 + 3 + 3 = 20 < 21`). -/
theorem disjointTriplesSeven_not_isEdgeColorable_six :
    ¬ disjointTriplesSeven.IsEdgeColorable 6 := by
  rintro ⟨c, hc⟩
  let H := disjointTriplesSeven
  have hT1_mem : firstTripleSeven ∈ H.edges :=
    subset_linearSpaceCompletionOfEdges _ _ _ (Finset.mem_insert_self _ _)
  have hT2_mem : secondTripleSeven ∈ H.edges :=
    subset_linearSpaceCompletionOfEdges _ _ _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let apex : Fin 7 := 6
  let spoke : Fin 6 → Finset (Fin 7) := fun i => {⟨i.val, by omega⟩, apex}
  have hspoke_mem : ∀ i : Fin 6, spoke i ∈ H.edges := by
    intro i
    fin_cases i <;> decide
  have hspoke_inj : Function.Injective (fun i : Fin 6 => c (spoke i)) := by
    intro i j hij
    by_contra hne
    have hneEdge : spoke i ≠ spoke j := by
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hne rfl) | decide
    have hinter : (spoke i ∩ spoke j).Nonempty :=
      ⟨apex, Finset.mem_inter.mpr ⟨by simp [spoke], by simp [spoke]⟩⟩
    exact hc (spoke i) (hspoke_mem i) (spoke j) (hspoke_mem j) hneEdge hinter hij
  have hspoke_surj : Function.Surjective (fun i : Fin 6 => c (spoke i)) :=
    Finite.surjective_of_injective hspoke_inj
  let col1 := c firstTripleSeven
  let col2 := c secondTripleSeven
  have hcol12_ne : col1 ≠ col2 := by
    intro hEq
    rcases hspoke_surj col1 with ⟨i, hi⟩
    by_cases hilt : i.val < 3
    · have hneE : spoke i ≠ firstTripleSeven := by fin_cases i <;> decide
      have hintE : (spoke i ∩ firstTripleSeven).Nonempty := by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        all_goals simp at hilt
      exact hc (spoke i) (hspoke_mem i) firstTripleSeven hT1_mem hneE hintE hi
    · have hneE : spoke i ≠ secondTripleSeven := by fin_cases i <;> decide
      have hintE : (spoke i ∩ secondTripleSeven).Nonempty := by
        fin_cases i
        · exfalso; apply hilt; decide
        · exfalso; apply hilt; decide
        · exfalso; apply hilt; decide
        · exact ⟨3, by decide⟩
        · exact ⟨4, by decide⟩
        · exact ⟨5, by decide⟩
      exact hc (spoke i) (hspoke_mem i) secondTripleSeven hT2_mem hneE hintE (hi.trans hEq)
  let M : Fin 6 → Finset (Finset (Fin 7)) := fun col => H.edges.filter (fun e => c e = col)
  have hcap_other : ∀ col : Fin 6, col ≠ col1 → col ≠ col2 →
      (∑ e ∈ M col, e.card.choose 2) ≤ 3 := by
    intro col hne1 hne2
    have hall2 : ∀ e ∈ M col, e.card = 2 := by
      intro e he
      rw [Finset.mem_filter] at he
      by_cases he1 : e = firstTripleSeven
      · exact False.elim (hne1 (he.2.symm.trans (by rw [he1])))
      · by_cases he2 : e = secondTripleSeven
        · exact False.elim (hne2 (he.2.symm.trans (by rw [he2])))
        · exact card_eq_two_of_notMem_linearSpaceCompletionOfEdges _ _ _ he.1
            (by simp [he1, he2])
    have hpack : 2 * (M col).card ≤ 7 := by
      calc
        2 * (M col).card = ∑ _e ∈ M col, 2 := by simp [Nat.mul_comm]
        _ = ∑ e ∈ M col, e.card := (Finset.sum_congr rfl fun e he => hall2 e he).symm
        _ ≤ 7 := H.matching_sum_card_le (H.colorClass_isMatching hc col)
    calc
      (∑ e ∈ M col, e.card.choose 2) = ∑ _e ∈ M col, 1 := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hall2 e he]; decide
      _ = (M col).card := by simp
      _ ≤ 3 := by omega
  have hpair_not_sub : ∀ (T : Finset (Fin 7)),
      T ∈ ({firstTripleSeven, secondTripleSeven} : Finset (Finset (Fin 7))) →
      ∀ f ∈ H.edges, f.card = 2 → ¬ f ⊆ T := by
    intro T hT f hf hf2 hsub
    have hfNeT : f ≠ T := by
      intro hEq; subst hEq
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact absurd hf2 (by decide)
      · rw [Finset.mem_singleton.mp hT'] at hf2; exact absurd hf2 (by decide)
    have hTM : T ∈ H.edges := subset_linearSpaceCompletionOfEdges _ _ _ hT
    have hinter : (f ∩ T).card ≤ 1 := H.inter_card_le_one f hf T hTM hfNeT
    rw [Finset.inter_eq_left.mpr hsub, hf2] at hinter
    omega
  have hcap_one_or_two : ∀ (T Tother : Finset (Fin 7)),
      ({T, Tother} : Finset (Finset (Fin 7))) = {firstTripleSeven, secondTripleSeven} →
      T ∈ M (c T) → Tother ∉ M (c T) → T.card = 3 →
      (∀ x : Fin 7, x ∉ T → x ≠ apex → x ∈ Tother) →
      (∑ e ∈ M (c T), e.card.choose 2) ≤ 4 := by
    intro T Tother hsetEq hTM hTnot hTcard hcompl
    let col := c T
    let R := (M col).erase T
    rcases hspoke_surj col with ⟨i, hi⟩
    have hspoke_in_M : spoke i ∈ M col := Finset.mem_filter.mpr ⟨hspoke_mem i, hi⟩
    have hspoke_ne_T : spoke i ≠ T := by
      intro hEq
      subst hEq
      have : (spoke i).card = 2 := by fin_cases i <;> decide
      omega
    have hspoke_in_R : spoke i ∈ R := Finset.mem_erase.mpr ⟨hspoke_ne_T, hspoke_in_M⟩
    have hallR2 : ∀ f ∈ R, f.card = 2 := by
      intro f hf
      have hfM : f ∈ M col := Finset.mem_of_mem_erase hf
      have hfNeT : f ≠ T := Finset.ne_of_mem_erase hf
      have hfNeTo : f ≠ Tother := fun hEq => hTnot (hEq ▸ hfM)
      rw [Finset.mem_filter] at hfM
      have hnotPair : f ∉ ({firstTripleSeven, secondTripleSeven} : Finset (Finset (Fin 7))) := by
        rw [← hsetEq]
        simp [hfNeT, hfNeTo]
      exact card_eq_two_of_notMem_linearSpaceCompletionOfEdges _ _ _ hfM.1 hnotPair
    have hR_le_one : R.card ≤ 1 := by
      by_contra hgt1
      have hpos : 0 < (R.erase (spoke i)).card := by
        rw [Finset.card_erase_of_mem hspoke_in_R]
        omega
      rcases Finset.card_pos.mp hpos with ⟨f, hfE⟩
      have hfR : f ∈ R := Finset.mem_of_mem_erase hfE
      have hfNeSp : f ≠ spoke i := Finset.ne_of_mem_erase hfE
      have hfM : f ∈ M col := Finset.mem_of_mem_erase hfR
      have hfNeT : f ≠ T := Finset.ne_of_mem_erase hfR
      have hmatch := H.colorClass_isMatching hc col
      have hdisjT : Disjoint f T := hmatch.2 f hfM T hTM hfNeT
      have hdisjSp : Disjoint f (spoke i) := hmatch.2 f hfM (spoke i) hspoke_in_M hfNeSp
      have hfSub : f ⊆ Tother := by
        intro x hxf
        have hxNotT : x ∉ T := Finset.disjoint_left.mp hdisjT hxf
        have hxNeApex : x ≠ apex := by
          intro hEq
          subst hEq
          exact Finset.disjoint_left.mp hdisjSp hxf (by simp [spoke])
        exact hcompl x hxNotT hxNeApex
      have hToMem : Tother ∈ ({firstTripleSeven, secondTripleSeven} : Finset (Finset (Fin 7))) := by
        rw [← hsetEq]; simp
      exact hpair_not_sub Tother hToMem f (Finset.mem_filter.mp hfM).1 (hallR2 f hfR) hfSub
    rw [← Finset.add_sum_erase (M col) (fun e => e.card.choose 2) hTM, hTcard]
    have hch3 : (3 : ℕ).choose 2 = 3 := by decide
    have hsumR : (∑ e ∈ (M col).erase T, e.card.choose 2) = R.card := by
      calc
        (∑ e ∈ R, e.card.choose 2) = ∑ _e ∈ R, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [hallR2 e he]; decide
        _ = R.card := by simp
    rw [hsumR, hch3]
    omega
  have hcap1 : (∑ e ∈ M col1, e.card.choose 2) ≤ 4 :=
    hcap_one_or_two firstTripleSeven secondTripleSeven rfl
      (Finset.mem_filter.mpr ⟨hT1_mem, rfl⟩)
      (fun hm => hcol12_ne (Finset.mem_filter.mp hm).2.symm)
      (by decide)
      (by intro x; fin_cases x <;> decide)
  have hcap2 : (∑ e ∈ M col2, e.card.choose 2) ≤ 4 :=
    hcap_one_or_two secondTripleSeven firstTripleSeven (Finset.pair_comm _ _)
      (Finset.mem_filter.mpr ⟨hT2_mem, rfl⟩)
      (fun hm => hcol12_ne (Finset.mem_filter.mp hm).2)
      (by decide)
      (by intro x; fin_cases x <;> decide)
  have htotal21 : (∑ col : Fin 6, ∑ e ∈ M col, e.card.choose 2) = 21 := by
    calc
      (∑ col : Fin 6, ∑ e ∈ M col, e.card.choose 2)
        = ∑ col : Fin 6, ∑ e ∈ H.edges, (if c e = col then e.card.choose 2 else 0) := by
          refine Finset.sum_congr rfl fun col _ => by rw [Finset.sum_filter]
      _ = ∑ e ∈ H.edges, ∑ col : Fin 6, (if c e = col then e.card.choose 2 else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ H.edges, e.card.choose 2 := by
          refine Finset.sum_congr rfl fun e _ => by simp
      _ = (7 : ℕ).choose 2 := H.sum_choose_two_eq_of_isLinearSpace disjointTriplesSeven_isLinearSpace
      _ = 21 := by decide
  let restCols := ((Finset.univ : Finset (Fin 6)).erase col1).erase col2
  have hcol2_in : col2 ∈ (Finset.univ : Finset (Fin 6)).erase col1 :=
    Finset.mem_erase.mpr ⟨hcol12_ne.symm, Finset.mem_univ col2⟩
  have hrest_card : restCols.card = 4 := by
    dsimp [restCols]
    rw [Finset.card_erase_of_mem hcol2_in, Finset.card_erase_of_mem (Finset.mem_univ col1)]
    decide
  have hsum_split :
      (∑ col : Fin 6, ∑ e ∈ M col, e.card.choose 2) =
        (∑ e ∈ M col1, e.card.choose 2) +
          ((∑ e ∈ M col2, e.card.choose 2) + ∑ col ∈ restCols, ∑ e ∈ M col, e.card.choose 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ col1),
      ← Finset.add_sum_erase ((Finset.univ : Finset (Fin 6)).erase col1) _ hcol2_in]
  have hrest_le : (∑ col ∈ restCols, ∑ e ∈ M col, e.card.choose 2) ≤ 12 := by
    calc
      (∑ col ∈ restCols, ∑ e ∈ M col, e.card.choose 2) ≤ ∑ _col ∈ restCols, 3 := by
        refine Finset.sum_le_sum fun col hcol => ?_
        have hne2 : col ≠ col2 := Finset.ne_of_mem_erase hcol
        have hne1 : col ≠ col1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hcol)
        exact hcap_other col hne1 hne2
      _ = 3 * restCols.card := by simp [Nat.mul_comm]
      _ = 12 := by rw [hrest_card]
  omega

/-- Explicit proper `7`-edge-coloring of `H_{7, 3 ≁ 3}`, pinning down `χ'(H_{7, 3 ≁ 3}) = 7`. -/
theorem disjointTriplesSeven_isEdgeColorable_seven :
    disjointTriplesSeven.IsEdgeColorable 7 := by
  let pairCol : Fin 7 → Fin 7 → Fin 7 := fun u v =>
    match u.val, v.val with
    | 0, 3 | 3, 0 => 2
    | 0, 4 | 4, 0 => 3
    | 0, 5 | 5, 0 => 4
    | 0, 6 | 6, 0 => 1
    | 1, 3 | 3, 1 => 4
    | 1, 4 | 4, 1 => 5
    | 1, 5 | 5, 1 => 3
    | 1, 6 | 6, 1 => 2
    | 2, 3 | 3, 2 => 5
    | 2, 4 | 4, 2 => 2
    | 2, 5 | 5, 2 => 6
    | 2, 6 | 6, 2 => 3
    | 3, 6 | 6, 3 => 0
    | 4, 6 | 6, 4 => 4
    | 5, 6 | 6, 5 => 5
    | _, _ => 0
  let minMem : Finset (Fin 7) → Fin 7 := fun e =>
    if (0 : Fin 7) ∈ e then 0
    else if (1 : Fin 7) ∈ e then 1
    else if (2 : Fin 7) ∈ e then 2
    else if (3 : Fin 7) ∈ e then 3
    else if (4 : Fin 7) ∈ e then 4
    else if (5 : Fin 7) ∈ e then 5
    else 6
  let maxMem : Finset (Fin 7) → Fin 7 := fun e =>
    if (6 : Fin 7) ∈ e then 6
    else if (5 : Fin 7) ∈ e then 5
    else if (4 : Fin 7) ∈ e then 4
    else if (3 : Fin 7) ∈ e then 3
    else if (2 : Fin 7) ∈ e then 2
    else if (1 : Fin 7) ∈ e then 1
    else 0
  let col : Finset (Fin 7) → Fin 7 := fun e =>
    if (0 : Fin 7) ∈ e ∧ (1 : Fin 7) ∈ e ∧ (2 : Fin 7) ∈ e then 0
    else if (3 : Fin 7) ∈ e ∧ (4 : Fin 7) ∈ e ∧ (5 : Fin 7) ∈ e then 1
    else pairCol (minMem e) (maxMem e)
  let validPair : Fin 7 → Fin 7 → Prop := fun u v =>
    u < v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧ ¬ (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6)
  have hcol_first : col firstTripleSeven = 0 := by decide
  have hcol_second : col secondTripleSeven = 1 := by decide
  have hcol_pair : ∀ u v : Fin 7, validPair u v → col {u, v} = pairCol u v := by decide
  have hsub_first : ∀ u v : Fin 7, u.val < 3 → v.val < 3 →
      ({u, v} : Finset (Fin 7)) ⊆ firstTripleSeven := by decide
  have hsub_second : ∀ u v : Fin 7, 3 ≤ u.val → u.val < 6 → 3 ≤ v.val → v.val < 6 →
      ({u, v} : Finset (Fin 7)) ⊆ secondTripleSeven := by decide
  have hdisj_triples : ∀ x : Fin 7, x ∈ firstTripleSeven → x ∉ secondTripleSeven := by decide
  have hfirst_pair_ne : ∀ u v x : Fin 7, validPair u v →
      x ∈ firstTripleSeven → (x = u ∨ x = v) → pairCol u v ≠ 0 := by decide
  have hsecond_pair_ne : ∀ u v x : Fin 7, validPair u v →
      x ∈ secondTripleSeven → (x = u ∨ x = v) → pairCol u v ≠ 1 := by decide
  have hpair_pair_ne : ∀ u1 v1 u2 v2 : Fin 7, validPair u1 v1 → validPair u2 v2 →
      (u1 ≠ u2 ∨ v1 ≠ v2) → (u1 = u2 ∨ u1 = v2 ∨ v1 = u2 ∨ v1 = v2) →
      pairCol u1 v1 ≠ pairCol u2 v2 := by decide
  have hedge_decomp : ∀ e ∈ disjointTriplesSeven.edges,
      e = firstTripleSeven ∨ e = secondTripleSeven ∨
      ∃ u v : Fin 7, validPair u v ∧ e = {u, v} := by
    intro e he
    simp only [disjointTriplesSeven, linearSpaceCompletionOfEdges, uncoveredPairs,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_powersetCard] at he
    rcases he with (rfl | rfl) | ⟨⟨_, he2⟩, hnotCov⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · push Not at hnotCov
      rcases Finset.card_eq_two.mp he2 with ⟨x, y, hxy, rfl⟩
      have hord : ∃ u v : Fin 7, u < v ∧ ({x, y} : Finset (Fin 7)) = {u, v} := by
        rcases lt_trichotomy x y with hlt | hEq | hgt
        · exact ⟨x, y, hlt, rfl⟩
        · exact False.elim (hxy hEq)
        · exact ⟨y, x, hgt, Finset.pair_comm x y⟩
      rcases hord with ⟨u, v, huv, hEq⟩
      refine Or.inr (Or.inr ⟨u, v, ⟨huv, ?_, ?_⟩, hEq⟩)
      · intro ⟨hu, hv⟩
        exact hnotCov firstTripleSeven (Or.inl rfl) (hEq ▸ hsub_first u v hu hv)
      · intro ⟨hu1, hu2, hv1, hv2⟩
        exact hnotCov secondTripleSeven (Or.inr rfl) (hEq ▸ hsub_second u v hu1 hu2 hv1 hv2)
  refine ⟨col, ?_⟩
  intro e he f hf hef ⟨x, hx⟩
  rcases Finset.mem_inter.mp hx with ⟨hxe, hxf⟩
  rcases hedge_decomp e he with rfl | rfl | ⟨u1, v1, hv1, rfl⟩ <;>
    rcases hedge_decomp f hf with rfl | rfl | ⟨u2, v2, hv2, rfl⟩
  · exact False.elim (hef rfl)
  · exact False.elim (hdisj_triples x hxe hxf)
  · rw [hcol_first, hcol_pair u2 v2 hv2]
    have hxpair : x = u2 ∨ x = v2 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxf
    exact (hfirst_pair_ne u2 v2 x hv2 hxe hxpair).symm
  · exact False.elim (hdisj_triples x hxf hxe)
  · exact False.elim (hef rfl)
  · rw [hcol_second, hcol_pair u2 v2 hv2]
    have hxpair : x = u2 ∨ x = v2 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxf
    exact (hsecond_pair_ne u2 v2 x hv2 hxe hxpair).symm
  · rw [hcol_pair u1 v1 hv1, hcol_first]
    have hxpair : x = u1 ∨ x = v1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxe
    exact hfirst_pair_ne u1 v1 x hv1 hxf hxpair
  · rw [hcol_pair u1 v1 hv1, hcol_second]
    have hxpair : x = u1 ∨ x = v1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxe
    exact hsecond_pair_ne u1 v1 x hv1 hxf hxpair
  · rw [hcol_pair u1 v1 hv1, hcol_pair u2 v2 hv2]
    have hne_uv : u1 ≠ u2 ∨ v1 ≠ v2 := by
      by_contra hnot
      push Not at hnot
      exact hef (by rw [hnot.1, hnot.2])
    have hx1 : x = u1 ∨ x = v1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxe
    have hx2 : x = u2 ∨ x = v2 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hxf
    have hshare : u1 = u2 ∨ u1 = v2 ∨ v1 = u2 ∨ v1 = v2 := by
      rcases hx1 with rfl | rfl <;> rcases hx2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
    exact hpair_pair_ne u1 v1 u2 v2 hv1 hv2 hne_uv hshare

/-! ## Janzer–Nagy Combinatorial Nullstellensatz Orientation & Composite Fermat Barrier -/

/-- Resultant vertex in-degrees on a `(k + 1)`-vertex tree multigraph of edge multiplicity `mult`
given by leaf-attachment parents `parent : ∀ i : Fin k, Fin (i.val + 1)` and edge orientation splits
`orient : Fin k → ℕ` (`orient i` parallel copies directed into leaf `i.val + 1`, and
`mult - orient i` directed into `parent i`). -/
def treeEliminationInDegree :
    ∀ (k : ℕ), ℕ → (∀ i : Fin k, Fin (i.val + 1)) → (Fin k → ℕ) → Fin (k + 1) → ℕ
  | 0, _, _, _, _ => 0
  | k + 1, mult, parent, orient, v =>
      let prev := fun u : Fin (k + 1) =>
        treeEliminationInDegree k mult
          (fun i : Fin k => parent i.castSucc)
          (fun i : Fin k => orient i.castSucc) u
      let leafIdx : Fin (k + 1) := Fin.last k
      let par : Fin (k + 1) := parent leafIdx
      if hlast : v.val = k + 1 then orient leafIdx
      else
        let vPrev : Fin (k + 1) := ⟨v.val, by have := v.isLt; omega⟩
        prev vPrev + (if vPrev = par then mult - orient leafIdx else 0)

/-- **Janzer–Nagy Tree-Multigraph In-Degree Realization Theorem (2021, Claim 3.1)**: every finite
tree on `k + 1` vertices whose edges have multiplicity `mult` admits an orientation realizing every
target in-degree sequence `alpha : Fin (k + 1) → ℕ` satisfying `∀ v, alpha v ≤ mult` and
`∑ v, alpha v = k * mult`. -/
theorem treeMultigraph_indegree_realizable (k mult : ℕ)
    (parent : ∀ i : Fin k, Fin (i.val + 1))
    (alpha : Fin (k + 1) → ℕ)
    (hbound : ∀ v : Fin (k + 1), alpha v ≤ mult)
    (hsum : (∑ v : Fin (k + 1), alpha v) = k * mult) :
    ∃ orient : Fin k → ℕ,
      (∀ i : Fin k, orient i ≤ mult) ∧
      (∀ v : Fin (k + 1), treeEliminationInDegree k mult parent orient v = alpha v) := by
  induction k with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro v
    have hv0 : v = 0 := Fin.ext (by have := v.isLt; omega)
    subst hv0
    have h0 : alpha 0 = 0 := by simpa using hsum
    simp [treeEliminationInDegree, h0]
  | succ k ih =>
    let leafV : Fin (k + 2) := Fin.last (k + 1)
    let leafE : Fin (k + 1) := Fin.last k
    let par : Fin (k + 1) := parent leafE
    have hsum_cast :
        (∑ u : Fin (k + 1), alpha u.castSucc) + alpha leafV = (k + 1) * mult := by
      simpa [leafV, Fin.sum_univ_castSucc] using hsum
    have hother_le :
        (∑ u ∈ (Finset.univ : Finset (Fin (k + 1))).erase par, alpha u.castSucc) ≤ k * mult := by
      calc
        (∑ u ∈ (Finset.univ : Finset (Fin (k + 1))).erase par, alpha u.castSucc)
          ≤ ∑ _u ∈ (Finset.univ : Finset (Fin (k + 1))).erase par, mult :=
            Finset.sum_le_sum fun u _ => hbound u.castSucc
        _ = ((Finset.univ : Finset (Fin (k + 1))).erase par).card * mult := by simp
        _ = k * mult := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ par), Finset.card_univ, Fintype.card_fin]
          simp
    have hpar_split :
        alpha par.castSucc +
          (∑ u ∈ (Finset.univ : Finset (Fin (k + 1))).erase par, alpha u.castSucc) =
          ∑ u : Fin (k + 1), alpha u.castSucc :=
      Finset.add_sum_erase Finset.univ (fun u : Fin (k + 1) => alpha u.castSucc)
        (Finset.mem_univ par)
    have hpair_ge_mult : mult ≤ alpha par.castSucc + alpha leafV := by
      have : (k + 1) * mult = k * mult + mult := by ring
      omega
    have hleaf_le : alpha leafV ≤ mult := hbound leafV
    have hpar_le : alpha par.castSucc ≤ mult := hbound par.castSucc
    let alphaPrev : Fin (k + 1) → ℕ := fun u =>
      if u = par then alpha par.castSucc - (mult - alpha leafV) else alpha u.castSucc
    have hboundPrev : ∀ u : Fin (k + 1), alphaPrev u ≤ mult := by
      intro u
      dsimp [alphaPrev]
      split_ifs
      · omega
      · exact hbound u.castSucc
    have hsumPrev : (∑ u : Fin (k + 1), alphaPrev u) = k * mult := by
      rw [← Finset.add_sum_erase Finset.univ alphaPrev (Finset.mem_univ par)]
      have hparVal : alphaPrev par = alpha par.castSucc - (mult - alpha leafV) := by
        simp [alphaPrev]
      have hrestEq :
          (∑ u ∈ (Finset.univ : Finset (Fin (k + 1))).erase par, alphaPrev u) =
            ∑ u ∈ (Finset.univ : Finset (Fin (k + 1))).erase par, alpha u.castSucc := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u ≠ par := Finset.ne_of_mem_erase hu
        simp [alphaPrev, hne]
      rw [hparVal, hrestEq]
      have : (k + 1) * mult = k * mult + mult := by ring
      omega
    rcases ih (fun i : Fin k => parent i.castSucc) alphaPrev hboundPrev hsumPrev with
      ⟨orientPrev, horientPrevLe, horientPrevEq⟩
    let orient : Fin (k + 1) → ℕ := fun i =>
      if hi : i.val < k then orientPrev ⟨i.val, hi⟩ else alpha leafV
    have horient_cast : (fun i : Fin k => orient i.castSucc) = orientPrev := by
      funext i
      simp [orient, i.isLt]
    have horient_last : orient leafE = alpha leafV := by
      simp [orient, leafE]
    refine ⟨orient, ?_, ?_⟩
    · intro i
      dsimp [orient]
      split_ifs with hi
      · exact horientPrevLe ⟨i.val, hi⟩
      · exact hleaf_le
    · intro v
      by_cases hvLast : v.val = k + 1
      · have hvEq : v = leafV := Fin.ext hvLast
        unfold treeEliminationInDegree
        simp only [hvLast, ↓reduceDIte]
        rw [← hvEq] at horient_last
        exact horient_last
      · let vPrev : Fin (k + 1) := ⟨v.val, by have := v.isLt; omega⟩
        have hvCast : vPrev.castSucc = v := Fin.ext rfl
        unfold treeEliminationInDegree
        simp only [hvLast, ↓reduceDIte]
        change treeEliminationInDegree k mult (fun i : Fin k => parent i.castSucc)
          (fun i : Fin k => orient i.castSucc) vPrev +
          (if vPrev = par then mult - orient leafE else 0) = alpha v
        rw [horient_cast, horientPrevEq vPrev, horient_last]
        dsimp [alphaPrev]
        by_cases hvPar : vPrev = par
        · have hvParCast : par.castSucc = v := hvPar ▸ hvCast
          simp only [hvPar, ↓reduceIte]
          rw [hvParCast] at hpar_le hpair_ge_mult ⊢
          omega
        · simp [hvPar, hvCast]

/-- **Janzer–Nagy Composite-Order Fermat-Polynomial Barrier (2021, §2.2)**: for `2 ≤ n`, the Fermat
non-zero edge-disjointness indicator `x^{n - 1} = 1` over `ZMod n` holds for all `x ≠ 0` if and
only if `n` is prime, obstructing the polynomial `P₁(x)` of Janzer and Nagy at every composite
order (including `n = 14, 15, 16, 18, 20, ...`). -/
theorem zmod_fermat_indicator_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : ZMod n, x ≠ 0 → x ^ (n - 1) = 1) ↔ Nat.Prime n := by
  constructor
  · intro hfermat
    by_contra hnotPrime
    let p := n.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_gt1 : 1 < p := hp_prime.one_lt
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    have hp_lt : p < n := lt_of_le_of_ne hp_le (fun hEq => hnotPrime (hEq ▸ hp_prime))
    have : NeZero n := ⟨by omega⟩
    let x : ZMod n := (p : ZMod n)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hdvd_p : n ∣ p := (ZMod.natCast_eq_zero_iff p n).mp hx0
      have hle_np : n ≤ p := Nat.le_of_dvd (by omega) hdvd_p
      omega
    have hpow := hfermat x hx_ne
    have hcast_pow : ((p ^ (n - 1) : ℕ) : ZMod n) = (1 : ℕ) := by
      simpa [x] using hpow
    have hmod_eq : (p ^ (n - 1)) % n = 1 % n :=
      (ZMod.natCast_eq_natCast_iff' (p ^ (n - 1)) 1 n).mp hcast_pow
    have h1_mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1_mod] at hmod_eq
    have hp_dvd_pow : p ∣ p ^ (n - 1) := dvd_pow_self p (by omega)
    have hp_dvd_mod : p ∣ (p ^ (n - 1)) % n := by
      have hdiv := Nat.div_add_mod (p ^ (n - 1)) n
      rcases hp_dvd with ⟨k, hk⟩
      rcases hp_dvd_pow with ⟨m, hm⟩
      refine ⟨m - k * ((p ^ (n - 1)) / n), ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have hle_mul : p * (k * ((p ^ (n - 1)) / n)) ≤ p * m := by
        have : p * (k * ((p ^ (n - 1)) / n)) = n * ((p ^ (n - 1)) / n) := by rw [hk]; ring
        rw [this, ← hm]
        exact Nat.mul_div_le (p ^ (n - 1)) n
      have hprod : p * (k * ((p ^ (n - 1)) / n)) = n * ((p ^ (n - 1)) / n) := by rw [hk]; ring
      omega
    rw [hmod_eq] at hp_dvd_mod
    have hp_le1 : p ≤ 1 := Nat.le_of_dvd (by decide) hp_dvd_mod
    omega
  · intro hprime x hx
    have : Fact (Nat.Prime n) := ⟨hprime⟩
    exact ZMod.pow_card_sub_one_eq_one hx

end TruthMines.ErdosFaberLovasz
