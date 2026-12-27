module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparsificationLeaf

/-! Uniform quantitative set-family sparsification. For every fixed
width and positive exponential rate the actual weak-sunflower tree
has at most that many leaves, each of bounded occurrence. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical Topology
open Finset Real Filter

/-- Select the flower thresholds and the auxiliary weight simultaneously.
The square choice a=u² gives an explicit O(1/u) exponential rate. -/
theorem exists_small_sparsification_rate (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 1 < a ∧ ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧
      2 * z * introBudget a k + (k : ℝ) / a * (-Real.log z) < ε := by
  let e : ℕ := 2 ^ k - 1
  let C : ℝ := 2 + (k : ℝ) * (2 + 6 * e)
  obtain ⟨u, hu⟩ := exists_nat_gt (max 2 (C / ε))
  have hu2 : 2 < (u : ℝ) := (le_max_left _ _).trans_lt hu
  have hu0 : 0 < (u : ℝ) := by linarith
  have huN : 2 < u := by exact_mod_cast hu2
  let a := u ^ 2
  let D := introBudget a k
  let z : ℝ := 1 / ((a : ℝ) * D)
  have ha : 1 < a := by dsimp [a]; nlinarith
  have hD : 0 < (D : ℝ) := by exact_mod_cast introBudget_pos a k
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have haU : (a : ℝ) = (u : ℝ) ^ 2 := by simp [a]
  have hD1 : 1 ≤ (D : ℝ) := by
    exact_mod_cast (introBudget_pos a k : 1 ≤ D)
  have ha1 : 1 ≤ (a : ℝ) := by exact_mod_cast ha.le
  have hz : 0 < z := by unfold z; positivity
  refine ⟨a, ha, z, hz, ?_, ?_⟩
  · unfold z
    apply (div_le_iff₀ (mul_pos ha0 hD)).mpr
    simpa using (mul_le_mul ha1 hD1 (by norm_num : (0:ℝ) ≤ 1) ha0.le)
  have hdz : 2 * z * D = 2 / (a : ℝ) := by
    unfold z
    field_simp
  have hlogD : Real.log D = (e : ℝ) * Real.log (1 + 4 * (a : ℝ)) := by
    dsimp [D, e]
    rw [introBudget_eq_pow]
    push_cast
    rw [Real.log_pow]
  have hlogz : -Real.log z = Real.log (a : ℝ) +
      (e : ℝ) * Real.log (1 + 4 * (a : ℝ)) := by
    unfold z
    rw [Real.log_div one_ne_zero (mul_ne_zero ha0.ne' hD.ne'), Real.log_one,
      zero_sub, neg_neg, Real.log_mul ha0.ne' hD.ne', hlogD]
  have hloga : Real.log a ≤ 2 * (u : ℝ) := by
    rw [haU, Real.log_pow]
    push_cast
    linarith [Real.log_le_self hu0.le]
  have hlogb : Real.log (1 + 4 * (a : ℝ)) ≤ 6 * (u : ℝ) := by
    have hh : 1 + 4 * (a : ℝ) ≤ (3 * (u : ℝ)) ^ 2 := by rw [haU]; nlinarith
    calc
      _ ≤ Real.log ((3 * (u : ℝ)) ^ 2) := Real.log_le_log (by positivity) hh
      _ ≤ 6 * (u : ℝ) := by
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_le_self (show 0 ≤ 3 * (u : ℝ) by positivity)]
  have hlog : -Real.log z ≤ (2 + 6 * (e : ℝ)) * (u : ℝ) := by
    rw [hlogz]
    have h := mul_le_mul_of_nonneg_left hlogb (show 0 ≤ (e : ℝ) by positivity)
    linarith
  have hC : C / (u : ℝ) < ε := by
    apply (div_lt_iff₀ hu0).mpr
    have hh := (le_max_right (2 : ℝ) (C / ε)).trans_lt hu
    have h' := (div_lt_iff₀ hε).mp hh
    linarith
  rw [hdz]
  calc
    _ ≤ 2 / (a : ℝ) + (k : ℝ) / a * ((2 + 6 * (e : ℝ)) * (u : ℝ)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ (k : ℝ) / (a : ℝ) by positivity))
    _ ≤ C / (u : ℝ) := by
      rw [haU]
      have h1 : 2 / (u : ℝ) ^ 2 ≤ 2 / (u : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hu0 (by nlinarith)
      have he : (k : ℝ) / (u : ℝ) ^ 2 * ((2 + 6 * (e : ℝ)) * (u : ℝ)) =
          (k : ℝ) * (2 + 6 * (e : ℝ)) / (u : ℝ) := by field_simp
      rw [he]
      dsimp [C]
      rw [add_div]
      exact add_le_add h1 (le_refl _)
    _ < _ := hC

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- Every leaf is bounded occurrence, with the total bound depending
only on the width and the thresholds. -/
theorem leaf_occurrence_bound {a k : ℕ} (ha : 1 < a) (F : ClauseFamily X)
    (hw : ∀ p ∈ F, p.card ≤ k) (hn : ∀ p ∈ F, p.Nonempty)
    (hNF : ¬Nonempty (Flower F (thresholdFor a))) :
    ∀ x : X, (F.filter fun p => x ∈ p).card ≤
      ∑ l ∈ Icc 1 k, thresholdFor a (l - 1) := by
  intro x
  let B := F.filter fun p => x ∈ p
  have hsize (p : Finset X) (hp : p ∈ B) : p.card ∈ Icc 1 k := by
    exact mem_Icc.mpr ⟨(hn p (mem_filter.mp hp).1).card_pos, hw p (mem_filter.mp hp).1⟩
  have he : B.card = ∑ l ∈ Icc 1 k, load F l x := by
    have hh := sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 k)
      hsize (fun _ => (1 : ℕ))
    simpa [B, load, Finset.filter_filter, and_comm] using hh.symm
  change B.card ≤ _
  rw [he]
  apply sum_le_sum
  intro l hl
  exact (load_le_of_no_flower hNF (by simpa [thresholdFor, introBudget] using ha)
    l (mem_Icc.mp hl).1 x).le

/-- The actual set-family form of the Impagliazzo–Paturi–Zane
sparsification theorem, with arbitrary prescribed positive exponential
rate. An empty clause can be handled separately as an unsatisfiable
input, so all clauses here are nonempty. -/
theorem sparsification (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X], ∀ F : ClauseFamily X,
      (∀ p ∈ F, p.card ≤ k) → (∀ p ∈ F, p.Nonempty) →
      ∃ L : List (ClauseFamily X),
        (L.length : ℝ) ≤ Real.exp (ε * Fintype.card X) ∧
        (∀ G ∈ L, (∀ p ∈ G, p.card ≤ k) ∧
          (∀ x : X, (G.filter fun p => x ∈ p).card ≤ C)) ∧
        ∀ s : Finset X, Covers F s ↔ ∃ G ∈ L, Covers G s := by
  obtain ⟨a, ha, z, hz, hz1, hr⟩ := exists_small_sparsification_rate k ε hε
  refine ⟨∑ l ∈ Icc 1 k, thresholdFor a (l - 1), ?_⟩
  intro X _ _ F hw hn
  let T := makeTree (thresholdFor a) (thresholdFor_pos (Nat.zero_lt_of_lt ha)) (prune F) (prune_antichain _)
  refine ⟨T.leaves.map Prod.snd, ?_, ?_, ?_⟩
  · rw [List.length_map]
    refine (T.initial_card_le_exp ha F hw hn z hz hz1).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left hr.le (by positivity)
  · intro G hG
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hG
    obtain ⟨A, hA, hNF⟩ := T.history_of_leaf ha (history_initial _ F k hw hn) hl
    exact ⟨hA.width, leaf_occurrence_bound ha l.2 hA.width hA.noEmpty hNF⟩
  · intro s
    rw [← covers_prune_iff, T.covers_leaf_iff]
    simp only [List.mem_map]
    constructor
    · rintro ⟨l, hl, hs⟩
      exact ⟨l.2, ⟨l, hl, rfl⟩, hs⟩
    · rintro ⟨G, ⟨l, hl, rfl⟩, hs⟩
      exact ⟨l, hl, hs⟩


/-- The same theorem for arbitrary clause families, including those
with an empty clause. Such an input has no satisfying assignment so
it can be represented by the empty list of leaves. -/
theorem sparsification_all (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X], ∀ F : ClauseFamily X,
      (∀ p ∈ F, p.card ≤ k) →
      ∃ L : List (ClauseFamily X),
        (L.length : ℝ) ≤ Real.exp (ε * Fintype.card X) ∧
        (∀ G ∈ L, (∀ p ∈ G, p.card ≤ k) ∧
          (∀ x : X, (G.filter fun p => x ∈ p).card ≤ C)) ∧
        ∀ s : Finset X, Covers F s ↔ ∃ G ∈ L, Covers G s := by
  obtain ⟨C, h⟩ := sparsification k ε hε
  refine ⟨C, ?_⟩
  intro X _ _ F hw
  by_cases hn : ∀ p ∈ F, p.Nonempty
  · exact h X F hw hn
  · push Not at hn
    obtain ⟨c, hc, he⟩ := hn
    refine ⟨[], by simp; positivity, by simp, fun s => ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    intro hs
    obtain ⟨x, hx, _⟩ := hs c hc
    rw [he] at hx
    simp at hx


/-- A family of nonempty clauses with uniformly bounded point
occurrence has at most C times the universe size many clauses. -/
theorem card_le_of_occurrence (F : ClauseFamily X) (C : ℕ)
    (hn : ∀ p ∈ F, p.Nonempty)
    (hC : ∀ x : X, (F.filter fun p => x ∈ p).card ≤ C) :
    F.card ≤ C * Fintype.card X := by
  classical
  have hsub : F ⊆ univ.biUnion (fun x : X => F.filter fun p => x ∈ p) := by
    intro p hp
    obtain ⟨x, hx⟩ := hn p hp
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨hp, hx⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x : X, (F.filter fun p => x ∈ p).card := card_biUnion_le
    _ ≤ ∑ _ : X, C := sum_le_sum fun x _ => hC x
    _ = _ := by simp [Nat.mul_comm]

/-- IPZ Theorem 1, in its structural set-family form: restrictions of
the original input, exact disjunction of covers, and linear-size as
well as bounded-occurrence leaves. No input type, universe size,
assignment, or clause family enters the constants. The rate is in
natural exponential units (replace ε by ε log 2 for base two). -/
theorem ipz_sparsification (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X], ∀ F : ClauseFamily X,
      (∀ p ∈ F, p.card ≤ k) →
      ∃ L : List (ClauseFamily X),
        (L.length : ℝ) ≤ Real.exp (ε * Fintype.card X) ∧
        (∀ G ∈ L, IsRestriction F G ∧ G.card ≤ C * Fintype.card X ∧
          (∀ p ∈ G, p.card ≤ k) ∧
          (∀ x : X, (G.filter fun p => x ∈ p).card ≤ C)) ∧
        ∀ s : Finset X, Covers F s ↔ ∃ G ∈ L, Covers G s := by
  obtain ⟨a, ha, z, hz, hz1, hr⟩ := exists_small_sparsification_rate k ε hε
  let C := ∑ l ∈ Icc 1 k, thresholdFor a (l - 1)
  refine ⟨C, ?_⟩
  intro X _ _ F hw
  by_cases hn : ∀ p ∈ F, p.Nonempty
  · let T := makeTree (thresholdFor a) (thresholdFor_pos (Nat.zero_lt_of_lt ha)) (prune F) (prune_antichain _)
    refine ⟨T.leaves.map Prod.snd, ?_, ?_, ?_⟩
    · rw [List.length_map]
      refine (T.initial_card_le_exp ha F hw hn z hz hz1).trans (Real.exp_le_exp.mpr ?_)
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hr.le (by positivity)
    · intro G hG
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hG
      obtain ⟨A, hA, hNF⟩ := T.history_of_leaf ha (history_initial _ F k hw hn) hl
      have hC := leaf_occurrence_bound ha l.2 hA.width hA.noEmpty hNF
      exact ⟨(prune_restriction F).trans (T.restriction_of_leaf hl),
        card_le_of_occurrence l.2 C hA.noEmpty hC, hA.width, hC⟩
    · intro s
      rw [← covers_prune_iff, T.covers_leaf_iff]
      simp only [List.mem_map]
      constructor
      · rintro ⟨l, hl, hs⟩
        exact ⟨l.2, ⟨l, hl, rfl⟩, hs⟩
      · rintro ⟨G, ⟨l, hl, rfl⟩, hs⟩
        exact ⟨l, hl, hs⟩
  · push Not at hn
    obtain ⟨c, hc, he⟩ := hn
    refine ⟨[], by simp; positivity, by simp, fun s => ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    intro hs
    obtain ⟨x, hx, _⟩ := hs c hc
    rw [he] at hx
    simp at hx

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

