import TruthMines.TutteFiveFlowConjecture.CubicPetersenRing

/-!
# `1`-Factor Cut Classification and Universal `unit_dominance` / `oddZero_dominance` Obstruction on `petersenGraph`

Proves two universal obstruction theorems on the `10`-vertex `3`-regular Petersen graph
`petersenGraph` via its `6` `1`-factors:

1. `petersenGraph_no_fourFlow_satisfies_unit_dominance`:
   **no** integer `4`-flow `g` on `petersenGraph` (minimal or non-minimal) satisfies
   `unit_dominance` (`∀ S, z(S) ≤ c₁(S)`).
2. `petersenGraph_no_oneZero_fourFlow_satisfies_oddZero_dominance`:
   for **every** `1`-zero (minimal) integer `4`-flow `g` on `petersenGraph`, there exists a cut `S`
   with `z(S) = 1` and `c₁(S) = 0` (so `oddZero_dominance` fails across *all* minimal `4`-flows).

Proof idea: if `z({v}) ≤ c₁({v})` holds at all `10` vertices `v : Fin 10`, local degree-`3`
integer `4`-flow conservation forces `{e : Fin 15 | g e % 2 = 0}` to be a `1`-factor of
`petersenGraph`. Every `1`-factor of `petersenGraph` is one of its `6` `5`-spoke edge cuts
`cutEdges petersenGraph (petMatchCuts j)`, on which `c₁ = 0` and `z = |zeroEdges g| ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private def valOfFin7 (x : Fin 7) : ℤ := (x.1 : ℤ) - 3

private lemma fin7_of_abs_lt_four {n : ℤ} (h : |n| < 4) :
    ∃ x : Fin 7, valOfFin7 x = n := by
  rw [abs_lt] at h
  have h1 : 0 ≤ n + 3 := by omega
  have h2 : (n + 3).toNat < 7 := by omega
  refine ⟨⟨(n + 3).toNat, h2⟩, ?_⟩
  dsimp [valOfFin7]
  omega

private lemma cubic_even_count_one_in1_out2 :
    ∀ a b c : Fin 7,
      valOfFin7 a = valOfFin7 b + valOfFin7 c →
      (if valOfFin7 a = 0 then 1 else 0) +
        (if valOfFin7 b = 0 then 1 else 0) +
        (if valOfFin7 c = 0 then 1 else 0) ≤
      (if |valOfFin7 a| = 1 then 1 else 0) +
        (if |valOfFin7 b| = 1 then 1 else 0) +
        (if |valOfFin7 c| = 1 then 1 else 0) →
      (if valOfFin7 a % 2 = 0 then 1 else 0) +
        (if valOfFin7 b % 2 = 0 then 1 else 0) +
        (if valOfFin7 c % 2 = 0 then 1 else 0) = (1 : ℕ) := by
  decide

private lemma cubic_even_count_one_in2_out1 :
    ∀ a b c : Fin 7,
      valOfFin7 a + valOfFin7 b = valOfFin7 c →
      (if valOfFin7 a = 0 then 1 else 0) +
        (if valOfFin7 b = 0 then 1 else 0) +
        (if valOfFin7 c = 0 then 1 else 0) ≤
      (if |valOfFin7 a| = 1 then 1 else 0) +
        (if |valOfFin7 b| = 1 then 1 else 0) +
        (if |valOfFin7 c| = 1 then 1 else 0) →
      (if valOfFin7 a % 2 = 0 then 1 else 0) +
        (if valOfFin7 b % 2 = 0 then 1 else 0) +
        (if valOfFin7 c % 2 = 0 then 1 else 0) = (1 : ℕ) := by
  decide

private def petMatchCuts : Fin 6 → Finset (Fin 10)
  | 0 => {0, 1, 2, 3, 4}
  | 1 => {0, 1, 2, 5, 7}
  | 2 => {0, 3, 4, 5, 8}
  | 3 => {1, 2, 3, 6, 8}
  | 4 => {0, 1, 5, 6, 8}
  | 5 => {2, 3, 5, 7, 8}

private def petB2N (b : Bool) : ℕ := if b then 1 else 0

private lemma petersen_oneFactor_six_cuts_bool :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      !(b0 && b4) → !(b0 && b1) → !(b1 && b2) → !(b2 && b3) → !(b3 && b4) →
      let b10 := !(b0 || b4)
      let b11 := !(b0 || b1)
      let b12 := !(b1 || b2)
      let b13 := !(b2 || b3)
      let b14 := !(b3 || b4)
      !(b5 && b10) → !(b5 && b12) →
      let b9 := !(b5 || b10)
      let b6 := !(b5 || b12)
      !(b9 && b13) → !(b6 && b14) →
      let b8 := !(b9 || b13)
      let b7 := !(b6 || b14)
      petB2N b7 + petB2N b8 + petB2N b11 = 1 →
      ∃ j : Fin 6,
        ∀ e : Fin 15,
          (match e with
           | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4
           | 5 => b5 | 6 => b6 | 7 => b7 | 8 => b8 | 9 => b9
           | 10 => b10 | 11 => b11 | 12 => b12 | 13 => b13 | 14 => b14) =
          decide (e ∈ cutEdges petersenGraph (petMatchCuts j)) := by
  decide

private lemma card_triple_filter_eq {α : Type} [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (P : α → Prop) [DecidablePred P] :
    (({a, b, c} : Finset α).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;>
    simp [ha, hb, hc, hab, hac, hbc]

private lemma singleton_cutEdges_petersenGraph (v : Fin 10) :
    cutEdges petersenGraph {v} = incidentEdges petersenGraph v := by
  ext e
  rw [mem_cutEdges_iff, incidentEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, CrossesCut, Finset.mem_singleton]
  have hne := isLoopless_petersenGraph e
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inr ⟨hne, rfl⟩
    · exact Or.inl ⟨rfl, hne.symm⟩

private lemma evenFlow_eq_petMatchCut_of_singleton_le
    {g : Fin 15 → ℤ} (hg : IsIntFourFlow petersenGraph g)
    (hsingle : ∀ v : Fin 10,
      (cutEdges petersenGraph {v} ∩ zeroEdges g).card ≤
        (cutAbsFiber (cutEdges petersenGraph {v}) g 1).card) :
    ∃ j : Fin 6,
      Finset.univ.filter (fun e : Fin 15 => g e % 2 = 0) =
        cutEdges petersenGraph (petMatchCuts j) := by
  let M : Finset (Fin 15) := Finset.univ.filter (fun e => g e % 2 = 0)
  have hdegM : ∀ v : Fin 10, (incidentEdges petersenGraph v ∩ M).card = 1 := by
    intro v
    have hsv := hsingle v
    rw [singleton_cutEdges_petersenGraph] at hsv
    have hrew_z : ∀ S : Finset (Fin 15), S ∩ zeroEdges g = S.filter (fun e => g e = 0) := by
      intro S; ext e; simp [zeroEdges]
    have hrew_m : ∀ S : Finset (Fin 15), S ∩ M = S.filter (fun e => g e % 2 = 0) := by
      intro S; ext e; simp [M]
    rw [hrew_z] at hsv
    rw [hrew_m]
    have hcheck_in1_out2 : ∀ (e_in e_o1 e_o2 : Fin 15),
        e_in ≠ e_o1 → e_in ≠ e_o2 → e_o1 ≠ e_o2 →
        Finset.univ.filter (fun e => petersenGraph.dst e = v) = {e_in} →
        Finset.univ.filter (fun e => petersenGraph.src e = v) = {e_o1, e_o2} →
        incidentEdges petersenGraph v = {e_in, e_o1, e_o2} →
        ((incidentEdges petersenGraph v).filter (fun e => g e % 2 = 0)).card = 1 := by
      intro e1 e2 e3 h12 h13 h23 hdst hsrc hinc
      have hcons := hg.1 v
      rw [hdst, hsrc, Finset.sum_singleton, Finset.sum_pair h23] at hcons
      rcases fin7_of_abs_lt_four (hg.2 e1) with ⟨a, ha⟩
      rcases fin7_of_abs_lt_four (hg.2 e2) with ⟨b, hb⟩
      rcases fin7_of_abs_lt_four (hg.2 e3) with ⟨c, hc⟩
      rw [hinc, card_triple_filter_eq h12 h13 h23] at hsv ⊢
      dsimp [cutAbsFiber] at hsv
      rw [card_triple_filter_eq h12 h13 h23] at hsv
      rw [← ha, ← hb, ← hc] at hcons hsv ⊢
      exact cubic_even_count_one_in1_out2 a b c hcons hsv
    have hcheck_in2_out1 : ∀ (e_i1 e_i2 e_out : Fin 15),
        e_i1 ≠ e_i2 → e_i1 ≠ e_out → e_i2 ≠ e_out →
        Finset.univ.filter (fun e => petersenGraph.dst e = v) = {e_i1, e_i2} →
        Finset.univ.filter (fun e => petersenGraph.src e = v) = {e_out} →
        incidentEdges petersenGraph v = {e_i1, e_i2, e_out} →
        ((incidentEdges petersenGraph v).filter (fun e => g e % 2 = 0)).card = 1 := by
      intro e1 e2 e3 h12 h13 h23 hdst hsrc hinc
      have hcons := hg.1 v
      rw [hdst, hsrc, Finset.sum_pair h12, Finset.sum_singleton] at hcons
      rcases fin7_of_abs_lt_four (hg.2 e1) with ⟨a, ha⟩
      rcases fin7_of_abs_lt_four (hg.2 e2) with ⟨b, hb⟩
      rcases fin7_of_abs_lt_four (hg.2 e3) with ⟨c, hc⟩
      rw [hinc, card_triple_filter_eq h12 h13 h23] at hsv ⊢
      dsimp [cutAbsFiber] at hsv
      rw [card_triple_filter_eq h12 h13 h23] at hsv
      rw [← ha, ← hb, ← hc] at hcons hsv ⊢
      exact cubic_even_count_one_in2_out1 a b c hcons hsv
    fin_cases v
    · exact hcheck_in1_out2 4 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in1_out2 0 1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in1_out2 1 2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in1_out2 2 3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in1_out2 3 4 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in2_out1 9 10 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in2_out1 7 11 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in2_out1 5 12 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in2_out1 8 13 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hcheck_in2_out1 6 14 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let b : Fin 15 → Bool := fun e => decide (e ∈ M)
  have htriple_sum : ∀ (v : Fin 10) (e1 e2 e3 : Fin 15),
      e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
      incidentEdges petersenGraph v = {e1, e2, e3} →
      petB2N (b e1) + petB2N (b e2) + petB2N (b e3) = 1 := by
    intro v e1 e2 e3 h12 h13 h23 hinc
    have hv := hdegM v
    have hrew : incidentEdges petersenGraph v ∩ M =
        (incidentEdges petersenGraph v).filter (fun e => e ∈ M) := by
      ext e; simp
    rw [hrew, hinc, card_triple_filter_eq h12 h13 h23] at hv
    simpa [petB2N, b] using hv
  have hv0 := htriple_sum 0 0 4 10 (by decide) (by decide) (by decide) (by decide)
  have hv1 := htriple_sum 1 0 1 11 (by decide) (by decide) (by decide) (by decide)
  have hv2 := htriple_sum 2 1 2 12 (by decide) (by decide) (by decide) (by decide)
  have hv3 := htriple_sum 3 2 3 13 (by decide) (by decide) (by decide) (by decide)
  have hv4 := htriple_sum 4 3 4 14 (by decide) (by decide) (by decide) (by decide)
  have hv5 := htriple_sum 5 5 9 10 (by decide) (by decide) (by decide) (by decide)
  have hv6 := htriple_sum 6 7 8 11 (by decide) (by decide) (by decide) (by decide)
  have hv7 := htriple_sum 7 5 6 12 (by decide) (by decide) (by decide) (by decide)
  have hv8 := htriple_sum 8 8 9 13 (by decide) (by decide) (by decide) (by decide)
  have hv9 := htriple_sum 9 6 7 14 (by decide) (by decide) (by decide) (by decide)
  have hbool_forced : ∀ x y z : Bool, petB2N x + petB2N y + petB2N z = 1 →
      (!(x && y) = true ∧ z = !(x || y)) := by
    decide
  rcases hbool_forced (b 0) (b 4) (b 10) hv0 with ⟨hn04, hb10⟩
  rcases hbool_forced (b 0) (b 1) (b 11) hv1 with ⟨hn01, hb11⟩
  rcases hbool_forced (b 1) (b 2) (b 12) hv2 with ⟨hn12, hb12⟩
  rcases hbool_forced (b 2) (b 3) (b 13) hv3 with ⟨hn23, hb13⟩
  rcases hbool_forced (b 3) (b 4) (b 14) hv4 with ⟨hn34, hb14⟩
  have hv5' : petB2N (b 5) + petB2N (b 10) + petB2N (b 9) = 1 := by omega
  rcases hbool_forced (b 5) (b 10) (b 9) hv5' with ⟨hn5_10, hb9⟩
  have hv7' : petB2N (b 5) + petB2N (b 12) + petB2N (b 6) = 1 := by omega
  rcases hbool_forced (b 5) (b 12) (b 6) hv7' with ⟨hn5_12, hb6⟩
  have hv8' : petB2N (b 9) + petB2N (b 13) + petB2N (b 8) = 1 := by omega
  rcases hbool_forced (b 9) (b 13) (b 8) hv8' with ⟨hn9_13, hb8⟩
  have hv9' : petB2N (b 6) + petB2N (b 14) + petB2N (b 7) = 1 := by omega
  rcases hbool_forced (b 6) (b 14) (b 7) hv9' with ⟨hn6_14, hb7⟩
  rw [hb10] at hn5_10 hb9
  rw [hb12] at hn5_12 hb6
  rw [hb9, hb13] at hn9_13 hb8
  rw [hb6, hb14] at hn6_14 hb7
  rw [hb7, hb8, hb11] at hv6
  rcases petersen_oneFactor_six_cuts_bool (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
    hn04 hn01 hn12 hn23 hn34 hn5_10 hn5_12 hn9_13 hn6_14 hv6 with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  ext e
  have hmem_iff : e ∈ M ↔ b e = true := by simp [b]
  rw [hmem_iff]
  have hje := hj e
  fin_cases e
  · dsimp at hje ⊢; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb6] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb7] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb8] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb9] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb10] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb11] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb12] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb13] at hje; rw [hje, decide_eq_true_eq]
  · dsimp at hje ⊢; rw [← hb14] at hje; rw [hje, decide_eq_true_eq]

/-- **Universal Failure of `unit_dominance` on `petersenGraph`**:
no integer `4`-flow `g` on `petersenGraph` (minimal or non-minimal) satisfies
`∀ S, (cutEdges petersenGraph S ∩ zeroEdges g).card ≤ (cutAbsFiber (cutEdges petersenGraph S) g 1).card`. -/
theorem petersenGraph_no_fourFlow_satisfies_unit_dominance
    (g : Fin 15 → ℤ) (hg : IsIntFourFlow petersenGraph g) :
    ¬ (∀ S : Finset (Fin 10),
        (cutEdges petersenGraph S ∩ zeroEdges g).card ≤
          (cutAbsFiber (cutEdges petersenGraph S) g 1).card) := by
  intro hall
  rcases evenFlow_eq_petMatchCut_of_singleton_le hg (fun v => hall {v}) with ⟨j, hj⟩
  have hSj := hall (petMatchCuts j)
  have hc1_zero : cutAbsFiber (cutEdges petersenGraph (petMatchCuts j)) g 1 = ∅ := by
    rw [← hj, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heven, habs1⟩
    have hmod0 : g e % 2 = 0 := (Finset.mem_filter.mp heven).2
    rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | hm1 <;> omega
  have hz_eq : cutEdges petersenGraph (petMatchCuts j) ∩ zeroEdges g = zeroEdges g := by
    rw [← hj, Finset.inter_eq_right]
    intro e he
    have hz0 : g e = 0 := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [hz0]⟩
  have hz_pos : 1 ≤ (zeroEdges g).card := one_le_card_zeroEdges_petersenGraph hg
  rw [hz_eq, hc1_zero, Finset.card_empty] at hSj
  omega

/-- **Universal `1`-Zero Witness Cut on `petersenGraph`**:
for every `1`-zero (minimal) integer `4`-flow `g` on `petersenGraph`, there exists a cut `S`
with `(cutEdges petersenGraph S ∩ zeroEdges g).card = 1` and
`(cutAbsFiber (cutEdges petersenGraph S) g 1).card = 0`. -/
theorem petersenGraph_exists_cut_oneZero_noUnit
    (g : Fin 15 → ℤ) (hg : IsIntFourFlow petersenGraph g)
    (h1z : (zeroEdges g).card = 1) :
    ∃ S : Finset (Fin 10),
      (cutEdges petersenGraph S ∩ zeroEdges g).card = 1 ∧
      (cutAbsFiber (cutEdges petersenGraph S) g 1).card = 0 := by
  by_cases hsingle : ∀ v : Fin 10,
      (cutEdges petersenGraph {v} ∩ zeroEdges g).card ≤
        (cutAbsFiber (cutEdges petersenGraph {v}) g 1).card
  · rcases evenFlow_eq_petMatchCut_of_singleton_le hg hsingle with ⟨j, hj⟩
    refine ⟨petMatchCuts j, ?_, ?_⟩
    · have hz_eq : cutEdges petersenGraph (petMatchCuts j) ∩ zeroEdges g = zeroEdges g := by
        rw [← hj, Finset.inter_eq_right]
        intro e he
        have hz0 : g e = 0 := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [hz0]⟩
      rw [hz_eq, h1z]
    · rw [Finset.card_eq_zero, ← hj, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heven, habs1⟩
      have hmod0 : g e % 2 = 0 := (Finset.mem_filter.mp heven).2
      rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | hm1 <;> omega
  · by_contra hno
    apply hsingle
    intro v
    have hz_le1 : (cutEdges petersenGraph {v} ∩ zeroEdges g).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans h1z.le
    by_cases hz0 : (cutEdges petersenGraph {v} ∩ zeroEdges g).card = 0
    · omega
    · have hz1 : (cutEdges petersenGraph {v} ∩ zeroEdges g).card = 1 := by omega
      by_cases hc0 : (cutAbsFiber (cutEdges petersenGraph {v}) g 1).card = 0
      · exact False.elim (hno ⟨{v}, hz1, hc0⟩)
      · omega

end TruthMines.TutteFiveFlowConjecture
