import TruthMines.MetricTSPFourThirds.ChainTours
import TruthMines.MetricTSPFourThirds.TriangularPrismSubtourLP

/-!
# Explicit Hamiltonian-Tour Upper Bound on Subdivided Triangular Prisms `𝓕₃(n)`

Constructs for every unequal spoke-length triple `(L₀, L₁, L₂)` (`1 ≤ L₀, L₁, L₂`) an explicit
family of `(L₀ + 2) + (L₁ + 2) + (L₂ + 2)` shortcutted Hamiltonian cycles (`Walk A_k` and
`Walk D_k(t)`) on `Fin (prism3Vertices L₀ L₁ L₂)` and proves that for every metric `IsMetric c`,
at least one cycle in the family has cost at most
`prism3GapRatio L₀ L₁ L₂ * lpCost c (prism3Point L₀ L₁ L₂)`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

/-! ### Section 1: Column Segments and the `(L_k + 2)` Shortcutted Tours per Column -/

/-- Contiguous downward vertex list `(i, a), (i, a + 1), …, (i, a + m)` on column `i ∈ Fin 3`. -/
def prism3Seg (L₀ L₁ L₂ : ℕ) (i : Fin 3) (a m : ℕ)
    (h : a + m ≤ prism3Len L₀ L₁ L₂ i) : List (Fin (prism3Vertices L₀ L₁ L₂)) :=
  (List.finRange (m + 1)).map (fun d => prism3Node L₀ L₁ L₂ i (a + d.1) (by have := d.2; omega))

lemma prism3Seg_ne_nil {L₀ L₁ L₂ : ℕ} (i : Fin 3) (a m : ℕ)
    (h : a + m ≤ prism3Len L₀ L₁ L₂ i) : prism3Seg L₀ L₁ L₂ i a m h ≠ [] := by
  intro heq
  have hl := congrArg List.length heq
  simp [prism3Seg] at hl

lemma prism3Seg_length {L₀ L₁ L₂ : ℕ} (i : Fin 3) (a m : ℕ)
    (h : a + m ≤ prism3Len L₀ L₁ L₂ i) :
    (prism3Seg L₀ L₁ L₂ i a m h).length = m + 1 := by
  simp [prism3Seg]

lemma prism3Seg_head (L₀ L₁ L₂ : ℕ) (i : Fin 3) (a m : ℕ)
    (h : a + m ≤ prism3Len L₀ L₁ L₂ i) :
    (prism3Seg L₀ L₁ L₂ i a m h).head (prism3Seg_ne_nil i a m h) =
      prism3Node L₀ L₁ L₂ i a (by omega) := by
  rw [List.head_eq_getElem]
  simp [prism3Seg]

lemma prism3Seg_getLast (L₀ L₁ L₂ : ℕ) (i : Fin 3) (a m : ℕ)
    (h : a + m ≤ prism3Len L₀ L₁ L₂ i) :
    (prism3Seg L₀ L₁ L₂ i a m h).getLast (prism3Seg_ne_nil i a m h) =
      prism3Node L₀ L₁ L₂ i (a + m) h := by
  rw [List.getLast_eq_getElem]
  simp [prism3Seg]

lemma mem_prism3Seg_iff {L₀ L₁ L₂ : ℕ} (i : Fin 3) (a m : ℕ)
    (h : a + m ≤ prism3Len L₀ L₁ L₂ i) (v : Fin (prism3Vertices L₀ L₁ L₂)) :
    v ∈ prism3Seg L₀ L₁ L₂ i a m h ↔
      ∃ (d : ℕ) (hd : d ≤ m), v = prism3Node L₀ L₁ L₂ i (a + d) (by omega) := by
  simp only [prism3Seg, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.1, Nat.le_of_lt_succ d.2, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨d, Nat.lt_succ_of_le hd⟩, rfl⟩

lemma prism3Seg_nodup {L₀ L₁ L₂ : ℕ} (i : Fin 3) (a m : ℕ)
    (h : a + m ≤ prism3Len L₀ L₁ L₂ i) :
    (prism3Seg L₀ L₁ L₂ i a m h).Nodup := by
  dsimp only [prism3Seg]
  refine List.Nodup.map ?_ (List.nodup_finRange (m + 1))
  intro x y hxy
  have hv := (prism3Node_inj hxy).2
  exact Fin.ext (by omega)

private lemma prism3Node_congr {L₀ L₁ L₂ : ℕ} (i : Fin 3) {s₁ s₂ : ℕ}
    (h₁ : s₁ ≤ prism3Len L₀ L₁ L₂ i) (h₂ : s₂ ≤ prism3Len L₀ L₁ L₂ i) (heq : s₁ = s₂) :
    prism3Node L₀ L₁ L₂ i s₁ h₁ = prism3Node L₀ L₁ L₂ i s₂ h₂ := by
  subst heq
  rfl

lemma prism3Seg_split {L₀ L₁ L₂ : ℕ} (i : Fin 3) (t : Fin (prism3Len L₀ L₁ L₂ i)) :
    prism3Seg L₀ L₁ L₂ i 0 (prism3Len L₀ L₁ L₂ i) (by omega) =
      prism3Seg L₀ L₁ L₂ i 0 t.1 (by have := t.2; omega) ++
        prism3Seg L₀ L₁ L₂ i (t.1 + 1) (prism3Len L₀ L₁ L₂ i - (t.1 + 1))
          (by have := t.2; omega) := by
  refine List.ext_getElem ?_ fun r hr1 hr2 => ?_
  · simp [prism3Seg]; have := t.2; omega
  · by_cases hlt : r < t.1 + 1
    · rw [List.getElem_append_left (by simp [prism3Seg]; omega)]
      simp [prism3Seg]
    · rw [List.getElem_append_right (by simp [prism3Seg]; omega)]
      simp only [prism3Seg, List.length_map, List.length_finRange, List.getElem_map,
        List.getElem_finRange, Fin.val_cast]
      exact prism3Node_congr i _ _ (by omega)

/-- Total spoke cost of column `i ∈ Fin 3`. -/
noncomputable def spokeColCost {L₀ L₁ L₂ : ℕ}
    (c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ) (i : Fin 3) : ℝ :=
  ∑ s : Fin (prism3Len L₀ L₁ L₂ i), c (prism3SpokeMap L₀ L₁ L₂ i s)

lemma chainCost_prism3Seg_full {L₀ L₁ L₂ : ℕ}
    (c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ) (i : Fin 3) :
    chainCost c (prism3Seg L₀ L₁ L₂ i 0 (prism3Len L₀ L₁ L₂ i) (by omega)) =
      spokeColCost c i := by
  rw [chainCost_eq_sum_finRange]
  dsimp only [spokeColCost]
  rw [← list_sum_map_finRange]
  have hlen : (prism3Seg L₀ L₁ L₂ i 0 (prism3Len L₀ L₁ L₂ i) (by omega)).length - 1 =
      prism3Len L₀ L₁ L₂ i := by simp [prism3Seg]
  refine congrArg List.sum (List.ext_getElem (by simp [hlen]) fun r hr1 hr2 => ?_)
  simp [prism3Seg, prism3SpokeMap]

lemma chainCost_prism3Seg_split {L₀ L₁ L₂ : ℕ}
    (c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ) (i : Fin 3)
    (t : Fin (prism3Len L₀ L₁ L₂ i)) :
    chainCost c (prism3Seg L₀ L₁ L₂ i 0 t.1 (by have := t.2; omega)) +
      c (prism3SpokeMap L₀ L₁ L₂ i t) +
      chainCost c (prism3Seg L₀ L₁ L₂ i (t.1 + 1) (prism3Len L₀ L₁ L₂ i - (t.1 + 1))
        (by have := t.2; omega)) =
    spokeColCost c i := by
  rw [← chainCost_prism3Seg_full c i, prism3Seg_split i t]
  set seg1 := prism3Seg L₀ L₁ L₂ i 0 t.1 (by have := t.2; omega)
  set seg2 := prism3Seg L₀ L₁ L₂ i (t.1 + 1) (prism3Len L₀ L₁ L₂ i - (t.1 + 1))
    (by have := t.2; omega)
  have hne1 : seg1 ≠ [] := prism3Seg_ne_nil _ _ _ _
  have hne2 : seg2 ≠ [] := prism3Seg_ne_nil _ _ _ _
  rw [chainCost_append c seg1 seg2 hne1 hne2]
  have hlast1 : seg1.getLast hne1 = prism3Node L₀ L₁ L₂ i t.1 (le_of_lt t.2) := by
    simpa [seg1] using prism3Seg_getLast L₀ L₁ L₂ i 0 t.1 (by have := t.2; omega)
  have hhead2 : seg2.head hne2 = prism3Node L₀ L₁ L₂ i (t.1 + 1) t.2 := by
    simpa [seg2] using prism3Seg_head L₀ L₁ L₂ i (t.1 + 1) (prism3Len L₀ L₁ L₂ i - (t.1 + 1))
      (by have := t.2; omega)
  rw [hlast1, hhead2]
  rfl

private lemma prism3RimMap_false (L₀ L₁ L₂ : ℕ) (i : Fin 3) :
    prism3RimMap L₀ L₁ L₂ (i, false) =
      s(prism3Top L₀ L₁ L₂ i, prism3Top L₀ L₁ L₂ (nextCol3 i)) := rfl

private lemma prism3RimMap_true (L₀ L₁ L₂ : ℕ) (i : Fin 3) :
    prism3RimMap L₀ L₁ L₂ (i, true) =
      s(prism3Bot L₀ L₁ L₂ i, prism3Bot L₀ L₁ L₂ (nextCol3 i)) := rfl

private lemma sum_fin3_cycle (f : Fin 3 → ℝ) (k : Fin 3) :
    ∑ i : Fin 3, f i = f k + f (nextCol3 k) + f (nextCol3 (nextCol3 k)) := by
  rw [sum_fin3]
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · change f 0 + f 1 + f 2 = f 0 + f 1 + f 2; ring
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0; ring
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1; ring
  · omega

private lemma nodup_append_of_disjoint {α : Type*} {M₁ M₂ : List α}
    (h₁ : M₁.Nodup) (h₂ : M₂.Nodup) (hd : List.Disjoint M₁ M₂) :
    (M₁ ++ M₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun _ ha _ hb hab => hd ha (hab ▸ hb)⟩

private lemma three_cols_distinct (k : Fin 3) :
    k ≠ nextCol3 k ∧ nextCol3 k ≠ nextCol3 (nextCol3 k) ∧ k ≠ nextCol3 (nextCol3 k) := by
  fin_cases k <;> decide

private lemma sum_three_col_lengths (L₀ L₁ L₂ : ℕ) (k : Fin 3) :
    (prism3Len L₀ L₁ L₂ k + 1) + (prism3Len L₀ L₁ L₂ (nextCol3 k) + 1) +
      (prism3Len L₀ L₁ L₂ (nextCol3 (nextCol3 k)) + 1) = prism3Vertices L₀ L₁ L₂ := by
  fin_cases k <;> dsimp [prism3Len, prism3Vertices, nextCol3] <;> omega

private lemma disjoint_diff_cols {L₀ L₁ L₂ : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {a₁ m₁ a₂ m₂ : ℕ} {h₁ : a₁ + m₁ ≤ prism3Len L₀ L₁ L₂ i}
    {h₂ : a₂ + m₂ ≤ prism3Len L₀ L₁ L₂ j}
    {M₁ M₂ : List (Fin (prism3Vertices L₀ L₁ L₂))}
    (hsub1 : ∀ x ∈ M₁, x ∈ prism3Seg L₀ L₁ L₂ i a₁ m₁ h₁)
    (hsub2 : ∀ x ∈ M₂, x ∈ prism3Seg L₀ L₁ L₂ j a₂ m₂ h₂) :
    List.Disjoint M₁ M₂ := by
  intro v hv1 hv2
  rcases (mem_prism3Seg_iff i a₁ m₁ h₁ v).mp (hsub1 v hv1) with ⟨d₁, _, heq1⟩
  rcases (mem_prism3Seg_iff j a₂ m₂ h₂ v).mp (hsub2 v hv2) with ⟨d₂, _, heq2⟩
  exact hij (prism3Node_inj (heq1.symm.trans heq2)).1

/-- Existence of the two `Walk A_k` shortcutted Hamiltonian cycles (`top` and `bot`) for column `k`:
their combined cost is at most
`4 * spokeColCost c k + 2 * spokeColCost c (nextCol3 k) + 2 * spokeColCost c (nextCol3 (nextCol3 k))
  + ∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)`. -/
lemma exists_walkA_pair {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    {c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ} (hc : IsMetric c) (k : Fin 3) :
    ∃ (v₁ : Fin (prism3Vertices L₀ L₁ L₂))
      (w₁ : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v₁ v₁)
      (v₂ : Fin (prism3Vertices L₀ L₁ L₂))
      (w₂ : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v₂ v₂),
      w₁.IsHamiltonianCycle ∧ w₂.IsHamiltonianCycle ∧
      tourCost c w₁ + tourCost c w₂ ≤
        4 * spokeColCost c k + 2 * spokeColCost c (nextCol3 k) +
          2 * spokeColCost c (nextCol3 (nextCol3 k)) +
          ∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p) := by
  have hn : 3 ≤ prism3Vertices L₀ L₁ L₂ := by dsimp [prism3Vertices]; omega
  let i₁ := nextCol3 k
  let i₂ := nextCol3 i₁
  have ⟨hne01, hne12, hne02⟩ := three_cols_distinct k
  have hnext2 : nextCol3 i₂ = k := by fin_cases k <;> rfl
  let fk := prism3Seg L₀ L₁ L₂ k 0 (prism3Len L₀ L₁ L₂ k) (by omega)
  let f1 := prism3Seg L₀ L₁ L₂ i₁ 0 (prism3Len L₀ L₁ L₂ i₁) (by omega)
  let f2 := prism3Seg L₀ L₁ L₂ i₂ 0 (prism3Len L₀ L₁ L₂ i₂) (by omega)
  have hfk_ne : fk ≠ [] := prism3Seg_ne_nil _ _ _ _
  have hf1_ne : f1 ≠ [] := prism3Seg_ne_nil _ _ _ _
  have hf2_ne : f2 ≠ [] := prism3Seg_ne_nil _ _ _ _
  -- Walk A_top: fk.reverse ++ (f1 ++ f2.reverse)
  let Ltop := fk.reverse ++ (f1 ++ f2.reverse)
  have hLtop_nodup : Ltop.Nodup := by
    refine nodup_append_of_disjoint (List.nodup_reverse.mpr (prism3Seg_nodup _ _ _ _))
      (nodup_append_of_disjoint (prism3Seg_nodup _ _ _ _)
        (List.nodup_reverse.mpr (prism3Seg_nodup _ _ _ _))
        (disjoint_diff_cols hne12 (fun _ h => h) (fun _ h => List.mem_reverse.mp h))) ?_
    exact List.disjoint_append_right.mpr
      ⟨disjoint_diff_cols hne01 (fun _ h => List.mem_reverse.mp h) (fun _ h => h),
       disjoint_diff_cols hne02 (fun _ h => List.mem_reverse.mp h) (fun _ h => List.mem_reverse.mp h)⟩
  have hLtop_len : Ltop.length = prism3Vertices L₀ L₁ L₂ := by
    simp only [Ltop, List.length_append, List.length_reverse, fk, f1, f2, prism3Seg_length,
      ← add_assoc]
    exact sum_three_col_lengths L₀ L₁ L₂ k
  obtain ⟨v₁, w₁, hw₁_ham, hw₁_cost⟩ :=
    exists_hamiltonianCycle_of_nodup_list hn Ltop hLtop_nodup hLtop_len
  -- Walk A_bot: fk ++ (f1.reverse ++ f2)
  let Lbot := fk ++ (f1.reverse ++ f2)
  have hLbot_nodup : Lbot.Nodup := by
    refine nodup_append_of_disjoint (prism3Seg_nodup _ _ _ _)
      (nodup_append_of_disjoint (List.nodup_reverse.mpr (prism3Seg_nodup _ _ _ _))
        (prism3Seg_nodup _ _ _ _)
        (disjoint_diff_cols hne12 (fun _ h => List.mem_reverse.mp h) (fun _ h => h))) ?_
    exact List.disjoint_append_right.mpr
      ⟨disjoint_diff_cols hne01 (fun _ h => h) (fun _ h => List.mem_reverse.mp h),
       disjoint_diff_cols hne02 (fun _ h => h) (fun _ h => h)⟩
  have hLbot_len : Lbot.length = prism3Vertices L₀ L₁ L₂ := by
    simp only [Lbot, List.length_append, List.length_reverse, fk, f1, f2, prism3Seg_length,
      ← add_assoc]
    exact sum_three_col_lengths L₀ L₁ L₂ k
  obtain ⟨v₂, w₂, hw₂_ham, hw₂_cost⟩ :=
    exists_hamiltonianCycle_of_nodup_list hn Lbot hLbot_nodup hLbot_len
  refine ⟨v₁, w₁, v₂, w₂, hw₁_ham, hw₂_ham, ?_⟩
  have hfk_hd : fk.head hfk_ne = prism3Top L₀ L₁ L₂ k := by
    simpa [fk, prism3Top] using prism3Seg_head L₀ L₁ L₂ k 0 (prism3Len L₀ L₁ L₂ k) (by omega)
  have hfk_lt : fk.getLast hfk_ne = prism3Bot L₀ L₁ L₂ k := by
    simpa [fk, prism3Bot] using prism3Seg_getLast L₀ L₁ L₂ k 0 (prism3Len L₀ L₁ L₂ k) (by omega)
  have hf1_hd : f1.head hf1_ne = prism3Top L₀ L₁ L₂ i₁ := by
    simpa [f1, prism3Top] using prism3Seg_head L₀ L₁ L₂ i₁ 0 (prism3Len L₀ L₁ L₂ i₁) (by omega)
  have hf1_lt : f1.getLast hf1_ne = prism3Bot L₀ L₁ L₂ i₁ := by
    simpa [f1, prism3Bot] using prism3Seg_getLast L₀ L₁ L₂ i₁ 0 (prism3Len L₀ L₁ L₂ i₁) (by omega)
  have hf2_hd : f2.head hf2_ne = prism3Top L₀ L₁ L₂ i₂ := by
    simpa [f2, prism3Top] using prism3Seg_head L₀ L₁ L₂ i₂ 0 (prism3Len L₀ L₁ L₂ i₂) (by omega)
  have hf2_lt : f2.getLast hf2_ne = prism3Bot L₀ L₁ L₂ i₂ := by
    simpa [f2, prism3Bot] using prism3Seg_getLast L₀ L₁ L₂ i₂ 0 (prism3Len L₀ L₁ L₂ i₂) (by omega)
  -- Bound tourCost c w₁
  have hw₁_le :
      tourCost c w₁ ≤
        2 * spokeColCost c k + spokeColCost c i₁ + spokeColCost c i₂ +
          c (prism3RimMap L₀ L₁ L₂ (k, false)) +
          c (prism3RimMap L₀ L₁ L₂ (i₁, true)) +
          c (prism3RimMap L₀ L₁ L₂ (i₂, false)) := by
    rw [hw₁_cost c]
    have hfk_rev_ne : fk.reverse ≠ [] := by simp [hfk_ne]
    have hf2_rev_ne : f2.reverse ≠ [] := by simp [hf2_ne]
    have h12_ne : f1 ++ f2.reverse ≠ [] := List.append_ne_nil_of_left_ne_nil hf1_ne f2.reverse
    have hLtop_ne : Ltop ≠ [] := List.append_ne_nil_of_left_ne_nil hfk_rev_ne (f1 ++ f2.reverse)
    have hchain1 :
        chainCost c Ltop =
          spokeColCost c k + c (prism3RimMap L₀ L₁ L₂ (k, false)) +
            spokeColCost c i₁ + c (prism3RimMap L₀ L₁ L₂ (i₁, true)) + spokeColCost c i₂ := by
      dsimp only [Ltop]
      rw [chainCost_append c fk.reverse (f1 ++ f2.reverse) hfk_rev_ne h12_ne,
        chainCost_append c f1 f2.reverse hf1_ne hf2_rev_ne,
        chainCost_reverse, chainCost_reverse,
        chainCost_prism3Seg_full, chainCost_prism3Seg_full, chainCost_prism3Seg_full]
      have hl1 : fk.reverse.getLast hfk_rev_ne = prism3Top L₀ L₁ L₂ k := by
        rw [List.getLast_reverse]; exact hfk_hd
      have hh12 : (f1 ++ f2.reverse).head h12_ne = prism3Top L₀ L₁ L₂ i₁ := by
        rw [head_append_left f1 f2.reverse hf1_ne]; exact hf1_hd
      have hh2 : f2.reverse.head hf2_rev_ne = prism3Bot L₀ L₁ L₂ i₂ := by
        rw [List.head_reverse]; exact hf2_lt
      rw [hl1, hh12, hf1_lt, hh2, prism3RimMap_false, prism3RimMap_true]
      dsimp only [i₁, i₂]
      ring
    have hclose1 :
        c s(Ltop.getLast hLtop_ne, Ltop.head hLtop_ne) ≤
          spokeColCost c k + c (prism3RimMap L₀ L₁ L₂ (i₂, false)) := by
      have hlt_top : Ltop.getLast hLtop_ne = prism3Top L₀ L₁ L₂ i₂ := by
        dsimp only [Ltop]
        rw [getLast_append_right fk.reverse (f1 ++ f2.reverse) h12_ne,
          getLast_append_right f1 f2.reverse hf2_rev_ne, List.getLast_reverse]
        exact hf2_hd
      have hhd_top : Ltop.head hLtop_ne = prism3Bot L₀ L₁ L₂ k := by
        dsimp only [Ltop]
        rw [head_append_left fk.reverse (f1 ++ f2.reverse) hfk_rev_ne, List.head_reverse]
        exact hfk_lt
      rw [hlt_top, hhd_top, Sym2.eq_swap, ← hfk_lt]
      have htri := dist_getLast_le_chainCost_add hc fk hfk_ne (prism3Top L₀ L₁ L₂ i₂)
      rw [chainCost_prism3Seg_full, hfk_hd] at htri
      have hrim2 : s(prism3Top L₀ L₁ L₂ k, prism3Top L₀ L₁ L₂ i₂) =
          prism3RimMap L₀ L₁ L₂ (i₂, false) := by
        rw [prism3RimMap_false, hnext2, Sym2.eq_swap]
      linarith [htri, le_of_eq (congrArg c hrim2)]
    linarith
  -- Bound tourCost c w₂
  have hw₂_le :
      tourCost c w₂ ≤
        2 * spokeColCost c k + spokeColCost c i₁ + spokeColCost c i₂ +
          c (prism3RimMap L₀ L₁ L₂ (k, true)) +
          c (prism3RimMap L₀ L₁ L₂ (i₁, false)) +
          c (prism3RimMap L₀ L₁ L₂ (i₂, true)) := by
    rw [hw₂_cost c]
    have hf1_rev_ne : f1.reverse ≠ [] := by simp [hf1_ne]
    have h12_ne : f1.reverse ++ f2 ≠ [] := List.append_ne_nil_of_left_ne_nil hf1_rev_ne f2
    have hLbot_ne : Lbot ≠ [] := List.append_ne_nil_of_left_ne_nil hfk_ne (f1.reverse ++ f2)
    have hchain2 :
        chainCost c Lbot =
          spokeColCost c k + c (prism3RimMap L₀ L₁ L₂ (k, true)) +
            spokeColCost c i₁ + c (prism3RimMap L₀ L₁ L₂ (i₁, false)) + spokeColCost c i₂ := by
      dsimp only [Lbot]
      rw [chainCost_append c fk (f1.reverse ++ f2) hfk_ne h12_ne,
        chainCost_append c f1.reverse f2 hf1_rev_ne hf2_ne,
        chainCost_reverse,
        chainCost_prism3Seg_full, chainCost_prism3Seg_full, chainCost_prism3Seg_full]
      have hh12 : (f1.reverse ++ f2).head h12_ne = prism3Bot L₀ L₁ L₂ i₁ := by
        rw [head_append_left f1.reverse f2 hf1_rev_ne, List.head_reverse]; exact hf1_lt
      have hl1 : f1.reverse.getLast hf1_rev_ne = prism3Top L₀ L₁ L₂ i₁ := by
        rw [List.getLast_reverse]; exact hf1_hd
      rw [hfk_lt, hh12, hl1, hf2_hd, prism3RimMap_true, prism3RimMap_false]
      dsimp only [i₁, i₂]
      ring
    have hclose2 :
        c s(Lbot.getLast hLbot_ne, Lbot.head hLbot_ne) ≤
          spokeColCost c k + c (prism3RimMap L₀ L₁ L₂ (i₂, true)) := by
      have hlt_bot : Lbot.getLast hLbot_ne = prism3Bot L₀ L₁ L₂ i₂ := by
        dsimp only [Lbot]
        rw [getLast_append_right fk (f1.reverse ++ f2) h12_ne,
          getLast_append_right f1.reverse f2 hf2_ne]
        exact hf2_lt
      have hhd_bot : Lbot.head hLbot_ne = prism3Top L₀ L₁ L₂ k := by
        dsimp only [Lbot]
        rw [head_append_left fk (f1.reverse ++ f2) hfk_ne]
        exact hfk_hd
      rw [hlt_bot, hhd_bot, ← hfk_hd]
      have htri := dist_head_le_chainCost_add hc fk hfk_ne (prism3Bot L₀ L₁ L₂ i₂)
      rw [chainCost_prism3Seg_full, hfk_lt] at htri
      have hrim2 : s(prism3Bot L₀ L₁ L₂ i₂, prism3Bot L₀ L₁ L₂ k) =
          prism3RimMap L₀ L₁ L₂ (i₂, true) := by
        rw [prism3RimMap_true, hnext2]
      linarith [htri, le_of_eq (congrArg c hrim2)]
    linarith
  have hrim_all :
      (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) =
        c (prism3RimMap L₀ L₁ L₂ (k, false)) + c (prism3RimMap L₀ L₁ L₂ (i₁, false)) +
        c (prism3RimMap L₀ L₁ L₂ (i₂, false)) + c (prism3RimMap L₀ L₁ L₂ (k, true)) +
        c (prism3RimMap L₀ L₁ L₂ (i₁, true)) + c (prism3RimMap L₀ L₁ L₂ (i₂, true)) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool,
      sum_fin3_cycle (fun i => c (prism3RimMap L₀ L₁ L₂ (i, true))) k,
      sum_fin3_cycle (fun i => c (prism3RimMap L₀ L₁ L₂ (i, false))) k]
    dsimp only [i₁, i₂]
    ring
  linarith

/-- Existence of the `Walk D_k(t)` shortcutted Hamiltonian cycle omitting spoke edge `t ∈ Fin L_k`:
its cost is at most
`2 * spokeColCost c k - 2 * c (prism3SpokeMap L₀ L₁ L₂ k t) + spokeColCost c (nextCol3 k)
  + spokeColCost c (nextCol3 (nextCol3 k))
  + c (prism3RimMap L₀ L₁ L₂ (k, false)) + c (prism3RimMap L₀ L₁ L₂ (k, true))
  + c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), false))
  + c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), true))`. -/
lemma exists_walkD {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    {c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ} (hc : IsMetric c)
    (k : Fin 3) (t : Fin (prism3Len L₀ L₁ L₂ k)) :
    ∃ (v : Fin (prism3Vertices L₀ L₁ L₂))
      (w : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v v),
      w.IsHamiltonianCycle ∧
      tourCost c w ≤
        2 * spokeColCost c k - 2 * c (prism3SpokeMap L₀ L₁ L₂ k t) +
          spokeColCost c (nextCol3 k) + spokeColCost c (nextCol3 (nextCol3 k)) +
          c (prism3RimMap L₀ L₁ L₂ (k, false)) + c (prism3RimMap L₀ L₁ L₂ (k, true)) +
          c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), false)) +
          c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), true)) := by
  have hn : 3 ≤ prism3Vertices L₀ L₁ L₂ := by dsimp [prism3Vertices]; omega
  let i₁ := nextCol3 k
  let i₂ := nextCol3 i₁
  have ⟨hne01, hne12, hne02⟩ := three_cols_distinct k
  have hnext2 : nextCol3 i₂ = k := by fin_cases k <;> rfl
  have ht_lt : t.1 < prism3Len L₀ L₁ L₂ k := t.2
  let sTop := prism3Seg L₀ L₁ L₂ k 0 t.1 (by omega)
  let sBot := prism3Seg L₀ L₁ L₂ k (t.1 + 1) (prism3Len L₀ L₁ L₂ k - (t.1 + 1)) (by omega)
  let f1 := prism3Seg L₀ L₁ L₂ i₁ 0 (prism3Len L₀ L₁ L₂ i₁) (by omega)
  let f2 := prism3Seg L₀ L₁ L₂ i₂ 0 (prism3Len L₀ L₁ L₂ i₂) (by omega)
  have hsT_ne : sTop ≠ [] := prism3Seg_ne_nil _ _ _ _
  have hsB_ne : sBot ≠ [] := prism3Seg_ne_nil _ _ _ _
  have hf1_ne : f1 ≠ [] := prism3Seg_ne_nil _ _ _ _
  have hf2_ne : f2 ≠ [] := prism3Seg_ne_nil _ _ _ _
  -- Walk D_k(t): sTop ++ (f1 ++ (sBot.reverse ++ f2.reverse))
  let LD := sTop ++ (f1 ++ (sBot.reverse ++ f2.reverse))
  have hdisj_TB : List.Disjoint sTop sBot.reverse := by
    intro v hv1 hv2
    rcases (mem_prism3Seg_iff k 0 t.1 (by omega) v).mp hv1 with ⟨d₁, hd₁, heq1⟩
    rcases (mem_prism3Seg_iff k (t.1 + 1) _ _ v).mp (List.mem_reverse.mp hv2) with ⟨d₂, _, heq2⟩
    have hs := (prism3Node_inj (heq1.symm.trans heq2)).2
    omega
  have hLD_nodup : LD.Nodup := by
    have hn34 : (sBot.reverse ++ f2.reverse).Nodup :=
      nodup_append_of_disjoint (List.nodup_reverse.mpr (prism3Seg_nodup _ _ _ _))
        (List.nodup_reverse.mpr (prism3Seg_nodup _ _ _ _))
        (disjoint_diff_cols hne02 (fun _ h => List.mem_reverse.mp h) (fun _ h => List.mem_reverse.mp h))
    have hn234 : (f1 ++ (sBot.reverse ++ f2.reverse)).Nodup :=
      nodup_append_of_disjoint (prism3Seg_nodup _ _ _ _) hn34
        (List.disjoint_append_right.mpr
          ⟨(disjoint_diff_cols hne01 (fun _ h => List.mem_reverse.mp h) (fun _ h => h)).symm,
           disjoint_diff_cols hne12 (fun _ h => h) (fun _ h => List.mem_reverse.mp h)⟩)
    refine nodup_append_of_disjoint (prism3Seg_nodup _ _ _ _) hn234 ?_
    refine List.disjoint_append_right.mpr
      ⟨disjoint_diff_cols hne01 (fun _ h => h) (fun _ h => h),
       List.disjoint_append_right.mpr
        ⟨hdisj_TB,
         disjoint_diff_cols hne02 (fun _ h => h) (fun _ h => List.mem_reverse.mp h)⟩⟩
  have hLD_len : LD.length = prism3Vertices L₀ L₁ L₂ := by
    have hsum_k : (t.1 + 1) + (prism3Len L₀ L₁ L₂ k - (t.1 + 1) + 1) =
        prism3Len L₀ L₁ L₂ k + 1 := by omega
    have h3 := sum_three_col_lengths L₀ L₁ L₂ k
    simp only [LD, List.length_append, List.length_reverse, sTop, sBot, f1, f2, prism3Seg_length]
    dsimp only [i₁, i₂]
    omega
  obtain ⟨v, w, hw_ham, hw_cost⟩ :=
    exists_hamiltonianCycle_of_nodup_list hn LD hLD_nodup hLD_len
  refine ⟨v, w, hw_ham, ?_⟩
  rw [hw_cost c]
  have hsB_rev_ne : sBot.reverse ≠ [] := by simp [hsB_ne]
  have hf2_rev_ne : f2.reverse ≠ [] := by simp [hf2_ne]
  have h34_ne : sBot.reverse ++ f2.reverse ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hsB_rev_ne f2.reverse
  have h234_ne : f1 ++ (sBot.reverse ++ f2.reverse) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hf1_ne (sBot.reverse ++ f2.reverse)
  have hLD_ne : LD ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hsT_ne (f1 ++ (sBot.reverse ++ f2.reverse))
  have heq_idx : (t.1 + 1) + (prism3Len L₀ L₁ L₂ k - (t.1 + 1)) = prism3Len L₀ L₁ L₂ k := by
    omega
  have hchainD :
      chainCost c LD =
        chainCost c sTop + c s(sTop.getLast hsT_ne, prism3Top L₀ L₁ L₂ i₁) +
          spokeColCost c i₁ + c (prism3RimMap L₀ L₁ L₂ (k, true)) +
          chainCost c sBot + c s(sBot.head hsB_ne, prism3Bot L₀ L₁ L₂ i₂) +
          spokeColCost c i₂ := by
    dsimp only [LD]
    rw [chainCost_append c sTop (f1 ++ (sBot.reverse ++ f2.reverse)) hsT_ne h234_ne,
      chainCost_append c f1 (sBot.reverse ++ f2.reverse) hf1_ne h34_ne,
      chainCost_append c sBot.reverse f2.reverse hsB_rev_ne hf2_rev_ne,
      chainCost_reverse, chainCost_reverse,
      chainCost_prism3Seg_full, chainCost_prism3Seg_full]
    have hh234 : (f1 ++ (sBot.reverse ++ f2.reverse)).head h234_ne = prism3Top L₀ L₁ L₂ i₁ := by
      rw [head_append_left f1 (sBot.reverse ++ f2.reverse) hf1_ne]
      simpa [f1, prism3Top] using prism3Seg_head L₀ L₁ L₂ i₁ 0 (prism3Len L₀ L₁ L₂ i₁) (by omega)
    have hlf1 : f1.getLast hf1_ne = prism3Bot L₀ L₁ L₂ i₁ := by
      simpa [f1, prism3Bot] using
        prism3Seg_getLast L₀ L₁ L₂ i₁ 0 (prism3Len L₀ L₁ L₂ i₁) (by omega)
    have hh34 : (sBot.reverse ++ f2.reverse).head h34_ne = prism3Bot L₀ L₁ L₂ k := by
      rw [head_append_left sBot.reverse f2.reverse hsB_rev_ne, List.head_reverse]
      have hltB := prism3Seg_getLast L₀ L₁ L₂ k (t.1 + 1)
        (prism3Len L₀ L₁ L₂ k - (t.1 + 1)) (by omega)
      simpa [sBot, prism3Bot, heq_idx] using hltB
    have hlB : sBot.reverse.getLast hsB_rev_ne = sBot.head hsB_ne :=
      List.getLast_reverse hsB_rev_ne
    have hh4 : f2.reverse.head hf2_rev_ne = prism3Bot L₀ L₁ L₂ i₂ := by
      rw [List.head_reverse]
      simpa [f2, prism3Bot] using
        prism3Seg_getLast L₀ L₁ L₂ i₂ 0 (prism3Len L₀ L₁ L₂ i₂) (by omega)
    rw [hh234, hlf1, hh34, hlB, hh4]
    have hrim_kb : s(prism3Bot L₀ L₁ L₂ i₁, prism3Bot L₀ L₁ L₂ k) =
        prism3RimMap L₀ L₁ L₂ (k, true) := by
      rw [prism3RimMap_true]; exact Sym2.eq_swap
    rw [hrim_kb]; ring
  have hsc1 :
      c s(sTop.getLast hsT_ne, prism3Top L₀ L₁ L₂ i₁) ≤
        chainCost c sTop + c (prism3RimMap L₀ L₁ L₂ (k, false)) := by
    have htri := dist_getLast_le_chainCost_add hc sTop hsT_ne (prism3Top L₀ L₁ L₂ i₁)
    have hhdT : sTop.head hsT_ne = prism3Top L₀ L₁ L₂ k := by
      simpa [sTop, prism3Top] using prism3Seg_head L₀ L₁ L₂ k 0 t.1 (by omega)
    rw [hhdT] at htri
    exact htri
  have hsc2 :
      c s(sBot.head hsB_ne, prism3Bot L₀ L₁ L₂ i₂) ≤
        chainCost c sBot + c (prism3RimMap L₀ L₁ L₂ (i₂, true)) := by
    rw [Sym2.eq_swap]
    have htri := dist_head_le_chainCost_add hc sBot hsB_ne (prism3Bot L₀ L₁ L₂ i₂)
    have hltB : sBot.getLast hsB_ne = prism3Bot L₀ L₁ L₂ k := by
      have h := prism3Seg_getLast L₀ L₁ L₂ k (t.1 + 1)
        (prism3Len L₀ L₁ L₂ k - (t.1 + 1)) (by omega)
      simpa [sBot, prism3Bot, heq_idx] using h
    rw [hltB] at htri
    have hrim : s(prism3Bot L₀ L₁ L₂ i₂, prism3Bot L₀ L₁ L₂ k) =
        prism3RimMap L₀ L₁ L₂ (i₂, true) := by
      rw [prism3RimMap_true, hnext2]
    rwa [hrim] at htri
  have hcloseD :
      c s(LD.getLast hLD_ne, LD.head hLD_ne) =
        c (prism3RimMap L₀ L₁ L₂ (i₂, false)) := by
    have hlt : LD.getLast hLD_ne = prism3Top L₀ L₁ L₂ i₂ := by
      dsimp only [LD]
      rw [getLast_append_right sTop (f1 ++ (sBot.reverse ++ f2.reverse)) h234_ne,
        getLast_append_right f1 (sBot.reverse ++ f2.reverse) h34_ne,
        getLast_append_right sBot.reverse f2.reverse hf2_rev_ne,
        List.getLast_reverse]
      simpa [f2, prism3Top] using prism3Seg_head L₀ L₁ L₂ i₂ 0 (prism3Len L₀ L₁ L₂ i₂) (by omega)
    have hhd : LD.head hLD_ne = prism3Top L₀ L₁ L₂ k := by
      dsimp only [LD]
      rw [head_append_left sTop (f1 ++ (sBot.reverse ++ f2.reverse)) hsT_ne]
      simpa [sTop, prism3Top] using prism3Seg_head L₀ L₁ L₂ k 0 t.1 (by omega)
    rw [hlt, hhd, prism3RimMap_false, hnext2]
  have hsplit_k := chainCost_prism3Seg_split c k t
  change chainCost c sTop + c (prism3SpokeMap L₀ L₁ L₂ k t) + chainCost c sBot =
    spokeColCost c k at hsplit_k
  linarith

/-! ### Section 2: Exact Primal Integrality-Gap Upper Bound on `𝓕₃(n)` -/

private lemma exists_col_tour_weighted {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    {c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ} (hc : IsMetric c) (k : Fin 3) :
    let Lk : ℝ := (prism3Len L₀ L₁ L₂ k : ℝ)
    let pk : ℝ := (1 : ℝ) / Lk
    let i₁ := nextCol3 k
    let i₂ := nextCol3 i₁
    ∃ (v : Fin (prism3Vertices L₀ L₁ L₂))
      (w : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v v),
      w.IsHamiltonianCycle ∧
      (1 + 2 * pk) * tourCost c w ≤
        (2 + 2 * pk) * spokeColCost c k +
          (1 + 2 * pk) * spokeColCost c i₁ +
          (1 + 2 * pk) * spokeColCost c i₂ +
          (1 + pk) * (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
          (c (prism3RimMap L₀ L₁ L₂ (i₁, false)) + c (prism3RimMap L₀ L₁ L₂ (i₁, true))) := by
  dsimp only
  have hLk_nat : 1 ≤ prism3Len L₀ L₁ L₂ k := by
    fin_cases k <;> dsimp [prism3Len] <;> omega
  have hLk_pos : (0 : ℝ) < (prism3Len L₀ L₁ L₂ k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpk_pos : (0 : ℝ) < (1 : ℝ) / (prism3Len L₀ L₁ L₂ k : ℝ) := div_pos one_pos hLk_pos
  have hLk_mul : (prism3Len L₀ L₁ L₂ k : ℝ) * ((1 : ℝ) / (prism3Len L₀ L₁ L₂ k : ℝ)) = 1 :=
    mul_one_div_cancel (ne_of_gt hLk_pos)
  obtain ⟨vA1, wA1, vA2, wA2, hwA1, hwA2, hA_sum⟩ := exists_walkA_pair h₀ h₁ h₂ hc k
  choose vD wD hwD hD_le using fun t : Fin (prism3Len L₀ L₁ L₂ k) => exists_walkD h₀ h₁ h₂ hc k t
  have hD_sum :
      (∑ t : Fin (prism3Len L₀ L₁ L₂ k), tourCost c (wD t)) ≤
        (prism3Len L₀ L₁ L₂ k : ℝ) *
          (2 * spokeColCost c k + spokeColCost c (nextCol3 k) +
            spokeColCost c (nextCol3 (nextCol3 k)) +
            (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
            (c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, false)) +
             c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, true)))) -
        2 * spokeColCost c k := by
    have hrim_split :
        c (prism3RimMap L₀ L₁ L₂ (k, false)) + c (prism3RimMap L₀ L₁ L₂ (k, true)) +
          c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), false)) +
          c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), true)) =
        (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
          (c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, false)) +
           c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, true))) := by
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool,
        sum_fin3_cycle (fun i => c (prism3RimMap L₀ L₁ L₂ (i, true))) k,
        sum_fin3_cycle (fun i => c (prism3RimMap L₀ L₁ L₂ (i, false))) k]
      ring
    have hle := Finset.sum_le_sum (s := Finset.univ)
      fun (t : Fin (prism3Len L₀ L₁ L₂ k)) _ => hD_le t
    have hrhs :
        (∑ t : Fin (prism3Len L₀ L₁ L₂ k),
          (2 * spokeColCost c k - 2 * c (prism3SpokeMap L₀ L₁ L₂ k t) +
            spokeColCost c (nextCol3 k) + spokeColCost c (nextCol3 (nextCol3 k)) +
            c (prism3RimMap L₀ L₁ L₂ (k, false)) + c (prism3RimMap L₀ L₁ L₂ (k, true)) +
            c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), false)) +
            c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), true)))) =
        (prism3Len L₀ L₁ L₂ k : ℝ) *
          (2 * spokeColCost c k + spokeColCost c (nextCol3 k) +
            spokeColCost c (nextCol3 (nextCol3 k)) +
            (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
            (c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, false)) +
             c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, true)))) -
        2 * spokeColCost c k := by
      have hcongr :
          (∑ t : Fin (prism3Len L₀ L₁ L₂ k),
            (2 * spokeColCost c k - 2 * c (prism3SpokeMap L₀ L₁ L₂ k t) +
              spokeColCost c (nextCol3 k) + spokeColCost c (nextCol3 (nextCol3 k)) +
              c (prism3RimMap L₀ L₁ L₂ (k, false)) + c (prism3RimMap L₀ L₁ L₂ (k, true)) +
              c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), false)) +
              c (prism3RimMap L₀ L₁ L₂ (nextCol3 (nextCol3 k), true)))) =
          (∑ _t : Fin (prism3Len L₀ L₁ L₂ k),
            (2 * spokeColCost c k + spokeColCost c (nextCol3 k) +
              spokeColCost c (nextCol3 (nextCol3 k)) +
              (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
              (c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, false)) +
               c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, true))))) -
          2 * ∑ t : Fin (prism3Len L₀ L₁ L₂ k), c (prism3SpokeMap L₀ L₁ L₂ k t) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        linarith
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    linarith
  set pk : ℝ := (1 : ℝ) / (prism3Len L₀ L₁ L₂ k : ℝ)
  set RHS : ℝ :=
    (2 + 2 * pk) * spokeColCost c k +
      (1 + 2 * pk) * spokeColCost c (nextCol3 k) +
      (1 + 2 * pk) * spokeColCost c (nextCol3 (nextCol3 k)) +
      (1 + pk) * (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
      (c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, false)) +
       c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, true)))
  have hComb :
      pk * (tourCost c wA1 + tourCost c wA2 + ∑ t : Fin (prism3Len L₀ L₁ L₂ k), tourCost c (wD t)) ≤
        RHS := by
    have h1 := mul_le_mul_of_nonneg_left hA_sum (le_of_lt hpk_pos)
    have h2 := mul_le_mul_of_nonneg_left hD_sum (le_of_lt hpk_pos)
    have halg :
        pk * (4 * spokeColCost c k + 2 * spokeColCost c (nextCol3 k) +
          2 * spokeColCost c (nextCol3 (nextCol3 k)) +
          ∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) +
        pk * ((prism3Len L₀ L₁ L₂ k : ℝ) *
          (2 * spokeColCost c k + spokeColCost c (nextCol3 k) +
            spokeColCost c (nextCol3 (nextCol3 k)) +
            (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
            (c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, false)) +
             c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, true)))) -
          2 * spokeColCost c k) = RHS := by
      have hmul' : pk * (prism3Len L₀ L₁ L₂ k : ℝ) = 1 := by
        rw [mul_comm]; exact hLk_mul
      calc
        _ = (pk * (prism3Len L₀ L₁ L₂ k : ℝ)) *
              (2 * spokeColCost c k + spokeColCost c (nextCol3 k) +
                spokeColCost c (nextCol3 (nextCol3 k)) +
                (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) -
                (c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, false)) +
                 c (prism3RimMap L₀ L₁ L₂ (nextCol3 k, true)))) +
            pk * (2 * spokeColCost c k + 2 * spokeColCost c (nextCol3 k) +
              2 * spokeColCost c (nextCol3 (nextCol3 k)) +
              ∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) := by ring
        _ = RHS := by rw [hmul']; dsimp only [RHS]; ring
    linarith
  by_contra hNo
  simp only [not_exists, not_and, not_le] at hNo
  have hgtA1 : RHS < (1 + 2 * pk) * tourCost c wA1 := hNo vA1 wA1 hwA1
  have hgtA2 : RHS < (1 + 2 * pk) * tourCost c wA2 := hNo vA2 wA2 hwA2
  have hgtD : ∀ t : Fin (prism3Len L₀ L₁ L₂ k), RHS < (1 + 2 * pk) * tourCost c (wD t) :=
    fun t => hNo (vD t) (wD t) (hwD t)
  have hsumD_gt :
      (prism3Len L₀ L₁ L₂ k : ℝ) * RHS <
        (1 + 2 * pk) * ∑ t : Fin (prism3Len L₀ L₁ L₂ k), tourCost c (wD t) := by
    have hne_fin : (Finset.univ : Finset (Fin (prism3Len L₀ L₁ L₂ k))).Nonempty :=
      ⟨⟨0, by omega⟩, mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne_fin (fun t _ => hgtD t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hlt
    exact hlt
  have h12_pos : (0 : ℝ) < 1 + 2 * pk := by linarith
  have hmul_comb := mul_le_mul_of_nonneg_left hComb (le_of_lt h12_pos)
  have hgt_all :
      (2 * pk + pk * (prism3Len L₀ L₁ L₂ k : ℝ)) * RHS <
        (1 + 2 * pk) * (pk * (tourCost c wA1 + tourCost c wA2 +
          ∑ t : Fin (prism3Len L₀ L₁ L₂ k), tourCost c (wD t))) := by
    have hA1' := mul_lt_mul_of_pos_left hgtA1 hpk_pos
    have hA2' := mul_lt_mul_of_pos_left hgtA2 hpk_pos
    have hD' := mul_lt_mul_of_pos_left hsumD_gt hpk_pos
    linarith
  have hcoeff : 2 * pk + pk * (prism3Len L₀ L₁ L₂ k : ℝ) = 1 + 2 * pk := by
    have : pk * (prism3Len L₀ L₁ L₂ k : ℝ) = 1 := by rw [mul_comm]; exact hLk_mul
    linarith
  rw [hcoeff] at hgt_all
  linarith

/-- **Primal Upper Bound on `𝓕₃(n)`**:
For all unequal spoke lengths `L₀, L₁, L₂ ≥ 1` and every metric `IsMetric c` on
`Fin (prism3Vertices L₀ L₁ L₂)`, there exists a Hamiltonian cycle `w` with
`tourCost c w ≤ prism3GapRatio L₀ L₁ L₂ * lpCost c (prism3Point L₀ L₁ L₂)`. -/
theorem exists_hamiltonianCycle_le_prism3GapRatio {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ) (hc : IsMetric c) :
    ∃ (v : Fin (prism3Vertices L₀ L₁ L₂))
      (w : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v v),
      w.IsHamiltonianCycle ∧
      tourCost c w ≤ prism3GapRatio L₀ L₁ L₂ * lpCost c (prism3Point L₀ L₁ L₂) := by
  obtain ⟨v₀, w₀, hw₀, hle₀⟩ := exists_col_tour_weighted h₀ h₁ h₂ hc 0
  obtain ⟨v₁, w₁, hw₁, hle₁⟩ := exists_col_tour_weighted h₀ h₁ h₂ hc 1
  obtain ⟨v₂, w₂, hw₂, hle₂⟩ := exists_col_tour_weighted h₀ h₁ h₂ hc 2
  dsimp only [prism3Len, nextCol3] at hle₀ hle₁ hle₂
  set p₀ : ℝ := (1 : ℝ) / (L₀ : ℝ)
  set p₁ : ℝ := (1 : ℝ) / (L₁ : ℝ)
  set p₂ : ℝ := (1 : ℝ) / (L₂ : ℝ)
  set S : ℝ := p₀ + p₁ + p₂
  have hp₀ : 0 < p₀ := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₁ : 0 < p₁ := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₂ : 0 < p₂ := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have h3S_pos : 0 < 3 + 2 * S := by dsimp [S]; linarith
  have hLP :
      lpCost c (prism3Point L₀ L₁ L₂) =
        spokeColCost c 0 + spokeColCost c 1 + spokeColCost c 2 +
          (1 / 2 : ℝ) * (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) := by
    rw [lpCost_prism3Point h₀ h₁ h₂ c, sum_fin3]
    dsimp only [spokeColCost]
  have hRim6 :
      (∑ p : Fin 3 × Bool, c (prism3RimMap L₀ L₁ L₂ p)) =
        (c (prism3RimMap L₀ L₁ L₂ (1, false)) + c (prism3RimMap L₀ L₁ L₂ (1, true))) +
        (c (prism3RimMap L₀ L₁ L₂ (2, false)) + c (prism3RimMap L₀ L₁ L₂ (2, true))) +
        (c (prism3RimMap L₀ L₁ L₂ (0, false)) + c (prism3RimMap L₀ L₁ L₂ (0, true))) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool, sum_fin3, sum_fin3]
    ring
  have hTotal :
      (1 + 2 * p₀) * tourCost c w₀ + (1 + 2 * p₁) * tourCost c w₁ +
        (1 + 2 * p₂) * tourCost c w₂ ≤
      (4 + 2 * S) * lpCost c (prism3Point L₀ L₁ L₂) := by
    have hsum := add_le_add (add_le_add hle₀ hle₁) hle₂
    rw [hLP]
    dsimp only [S]
    linarith
  have hGapEq :
      (3 + 2 * S) * (prism3GapRatio L₀ L₁ L₂ * lpCost c (prism3Point L₀ L₁ L₂)) =
        (4 + 2 * S) * lpCost c (prism3Point L₀ L₁ L₂) := by
    have hdiv : prism3GapRatio L₀ L₁ L₂ = (4 + 2 * S) / (3 + 2 * S) := by
      dsimp only [prism3GapRatio, S, p₀, p₁, p₂]
    rw [hdiv, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt h3S_pos)]
  by_contra hNo
  simp only [not_exists, not_and, not_le] at hNo
  have hg₀ := mul_lt_mul_of_pos_left (hNo v₀ w₀ hw₀) (by linarith : 0 < 1 + 2 * p₀)
  have hg₁ := mul_lt_mul_of_pos_left (hNo v₁ w₁ hw₁) (by linarith : 0 < 1 + 2 * p₁)
  have hg₂ := mul_lt_mul_of_pos_left (hNo v₂ w₂ hw₂) (by linarith : 0 < 1 + 2 * p₂)
  have hsum_gt :
      (3 + 2 * S) * (prism3GapRatio L₀ L₁ L₂ * lpCost c (prism3Point L₀ L₁ L₂)) <
        (1 + 2 * p₀) * tourCost c w₀ + (1 + 2 * p₁) * tourCost c w₁ +
          (1 + 2 * p₂) * tourCost c w₂ := by
    dsimp only [S]; linarith
  linarith

end TruthMines.MetricTSPFourThirds
