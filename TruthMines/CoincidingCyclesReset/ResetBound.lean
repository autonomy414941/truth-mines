import TruthMines.CoincidingCyclesReset.CircularExtension
import TruthMines.CoincidingCyclesReset.PairRouting

/-!
# Quadratic Reset Threshold Bound for Synchronizing Automata with Coinciding Cycles

Combining the `4 n - 9` unordered-pair routing bound for proper coinciding-cycle systems
(`PairRouting.lean`) with the `2 n^2 + 5 - 6 n` circular extension bound (`CircularExtension.lean`)
establishes that every synchronizing `n`-state automaton with coinciding cycles (`n ≥ 2`,
Volkov `arXiv:2508.15655`, Item D5) satisfies

`rt(A) ≤ 4 (n - 2)^2 + 1 = 4 n^2 + 17 - 16 n`,

strictly improving Ruszil's `6 n^2 - 11 n - 1` upper bound (DLT 2023, Theorem 2) for all `n ≥ 3`
and matching the exact value `1` at `n = 2`. An explicit infinite witness family on `Fin n`
(`n ≥ 3`) certifies non-vacuity of the proper coinciding-cycles hypotheses.
-/

namespace TruthMines.CoincidingCyclesReset

open Finset TruthMines.Core.Automata

section ProperCompression

private lemma card_image_step_lt_of_merge {Q α : Type*} [DecidableEq Q]
    (A : Automaton Q α) (S : Finset Q) (c : α)
    {r₀ s₀ : Q} (hrS : r₀ ∈ S) (hsS : s₀ ∈ S) (hne : r₀ ≠ s₀)
    (hMerge : A.step r₀ c = A.step s₀ c) :
    (A.image S [c]).card ≤ S.card - 1 := by
  have hSub : A.image S [c] ⊆ A.image (S.erase s₀) [c] := by
    intro y hy
    rcases (A.mem_image).mp hy with ⟨x, hxS, rfl⟩
    by_cases hxs : x = s₀
    · subst hxs
      refine (A.mem_image).mpr ⟨r₀, Finset.mem_erase.mpr ⟨hne, hrS⟩, ?_⟩
      simpa using hMerge
    · exact (A.mem_image).mpr ⟨x, Finset.mem_erase.mpr ⟨hxs, hxS⟩, rfl⟩
  calc
    (A.image S [c]).card ≤ (A.image (S.erase s₀) [c]).card := Finset.card_le_card hSub
    _ ≤ (S.erase s₀).card := A.card_image_le _ _
    _ = S.card - 1 := Finset.card_erase_of_mem hsS

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Proper Coinciding-Cycles Reset Threshold Bound (`4 (n - 2)^2 + 1`)**:
For every synchronizing `n`-state DFA `A` (`n ≥ 3`) with a coinciding-cycle subalphabet `Γ` of
proper cycles (`|movedSet A a| < n` for all `a ∈ Γ`), `A.resetThreshold ≤ 4 (n - 2)^2 + 1`. -/
theorem proper_coincidingCycles_resetThreshold_le (A : Automaton Q α) (Γ : Set α)
    (hSync : A.IsSynchronizing) (hCC : HasCoincidingCycles A Γ)
    (hCard : 3 ≤ Fintype.card Q)
    (hProper : ∀ a ∈ Γ, (movedSet A a).card < Fintype.card Q) :
    A.resetThreshold ≤ 4 * (Fintype.card Q - 2) ^ 2 + 1 := by
  rcases A.exists_letter_merging_pair hSync (by omega) with ⟨c, r₀, s₀, hrs, hMerge⟩
  have compress_step : ∀ (S : Finset Q), 2 ≤ S.card →
      ∃ u : List α, u.length ≤ 4 * Fintype.card Q - 8 ∧ (A.image S u).card ≤ S.card - 1 := by
    intro S hS
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨p, hpS, q, hqS, hpq⟩
    rcases exists_pair_routing_word A Γ hCC hCard hProper hpq hrs with ⟨v, _, hvLen, hvImg⟩
    refine ⟨v ++ [c], ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · rw [Automaton.image_append]
      have hPairSub : ({r₀, s₀} : Finset Q) ⊆ A.image S v := by
        rw [← hvImg]
        exact A.image_subset_image (Finset.insert_subset_iff.mpr ⟨hpS,
          Finset.singleton_subset_iff.mpr hqS⟩) v
      have hrIn : r₀ ∈ A.image S v := hPairSub (by simp)
      have hsIn : s₀ ∈ A.image S v := hPairSub (by simp)
      have hDrop := card_image_step_lt_of_merge A (A.image S v) c hrIn hsIn hrs hMerge
      have hLeV : (A.image S v).card ≤ S.card := A.card_image_le S v
      omega
  have compress_loop : ∀ (rem : ℕ) (w : List α),
      (A.image Finset.univ w).card - 1 ≤ rem →
      ∃ wFull : List α,
        wFull.length ≤ w.length + rem * (4 * Fintype.card Q - 8) ∧
        (A.image Finset.univ wFull).card ≤ 1 := by
    intro rem
    induction rem with
    | zero =>
        intro w hRem
        exact ⟨w, by simp, by omega⟩
    | succ rem ih =>
        intro w hRem
        by_cases hDone : (A.image Finset.univ w).card ≤ 1
        · exact ⟨w, by omega, hDone⟩
        · rcases compress_step (A.image Finset.univ w) (by omega) with ⟨u, huLen, huDrop⟩
          rw [← Automaton.image_append] at huDrop
          rcases ih (w ++ u) (by omega) with ⟨wFull, hwLen, hwDone⟩
          refine ⟨wFull, ?_, hwDone⟩
          rw [List.length_append] at hwLen
          have hMul :
              (rem + 1) * (4 * Fintype.card Q - 8) =
                rem * (4 * Fintype.card Q - 8) + (4 * Fintype.card Q - 8) := by
            rw [Nat.succ_mul]
          omega
  have hFirstDrop : (A.image Finset.univ [c]).card ≤ Fintype.card Q - 1 := by
    have hD := card_image_step_lt_of_merge A Finset.univ c
      (Finset.mem_univ r₀) (Finset.mem_univ s₀) hrs hMerge
    simpa using hD
  rcases compress_loop (Fintype.card Q - 2) [c] (by omega) with ⟨wReset, hwLen, hwCard⟩
  have hRt := A.resetThreshold_le_of_card_image_le_one hwCard
  have hFact :
      1 + (Fintype.card Q - 2) * (4 * Fintype.card Q - 8) =
        4 * (Fintype.card Q - 2) ^ 2 + 1 := by
    have h4 : 4 * Fintype.card Q - 8 = 4 * (Fintype.card Q - 2) := by omega
    rw [h4]
    ring
  simp only [List.length_singleton] at hwLen
  exact hRt.trans (hwLen.trans (le_of_eq hFact))

end ProperCompression

section MainResetTheorem

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

lemma four_sq_sub_eq_poly {n : ℕ} (hn : 2 ≤ n) :
    4 * (n - 2) ^ 2 + 1 = 4 * n ^ 2 + 17 - 16 * n := by
  have hEqM : n = (n - 2) + 2 := by omega
  set m := n - 2
  rw [hEqM]
  have hGe : 16 * (m + 2) ≤ 4 * (m + 2) ^ 2 + 17 := by nlinarith
  have hPoly : (4 * m ^ 2 + 1) + 16 * (m + 2) = 4 * (m + 2) ^ 2 + 17 := by ring
  omega

/-- **Main Quadratic Reset Threshold Bound for Automata with Coinciding Cycles**:
Every synchronizing `n`-state automaton `A` (`n ≥ 2`) with a coinciding-cycle subalphabet `Γ`
(`Volkov, arXiv:2508.15655, Item D5`) satisfies
`A.resetThreshold ≤ 4 n^2 + 17 - 16 n = 4 (n - 2)^2 + 1`. -/
theorem resetThreshold_le_coincidingCycles (A : Automaton Q α) (Γ : Set α)
    (hSync : A.IsSynchronizing) (hCC : HasCoincidingCycles A Γ)
    (hTwo : 2 ≤ Fintype.card Q) :
    A.resetThreshold ≤ 4 * (Fintype.card Q) ^ 2 + 17 - 16 * Fintype.card Q := by
  rw [← four_sq_sub_eq_poly hTwo]
  by_cases hCirc : ∃ a ∈ Γ, (movedSet A a).card = Fintype.card Q
  · rcases hCirc with ⟨a, ha, hFull⟩
    have hCircBound := circular_resetThreshold_le A hSync (hCC.singleCycle a ha) hFull
    have hCompare :
        2 * (Fintype.card Q) ^ 2 + 5 - 6 * Fintype.card Q ≤
          4 * (Fintype.card Q - 2) ^ 2 + 1 := by
      have hEqM : Fintype.card Q = (Fintype.card Q - 2) + 2 := by omega
      set m := Fintype.card Q - 2
      rw [hEqM]
      have hGe : 6 * (m + 2) ≤ 2 * (m + 2) ^ 2 + 5 := by nlinarith
      have hPoly : 2 * (m + 2) ^ 2 + 5 = (2 * m ^ 2 + 2 * m + 1) + 6 * (m + 2) := by ring
      have hLe : 2 * m ^ 2 + 2 * m + 1 ≤ 4 * m ^ 2 + 1 := by
        by_cases hm0 : m = 0
        · rw [hm0]; decide
        · have hm1 : 1 ≤ m := by omega
          have hSq : m ≤ m ^ 2 := by
            calc m = m * 1 := (Nat.mul_one m).symm
              _ ≤ m * m := Nat.mul_le_mul_left m hm1
              _ = m ^ 2 := (sq m).symm
          omega
      omega
    exact hCircBound.trans hCompare
  · have hProper : ∀ a ∈ Γ, (movedSet A a).card < Fintype.card Q := by
      intro a ha
      have hLe : (movedSet A a).card ≤ Fintype.card Q := Finset.card_le_univ _
      have hNe : (movedSet A a).card ≠ Fintype.card Q := fun hEq => hCirc ⟨a, ha, hEq⟩
      omega
    have hThree : 3 ≤ Fintype.card Q := by
      rcases Finset.one_lt_card.mp (by simp; omega : 1 < (Finset.univ : Finset Q).card)
        with ⟨p, _, q, _, hpq⟩
      rcases hCC.stronglyConnected p q with ⟨w, hw, hEval⟩
      cases w with
      | nil => exact False.elim (hpq hEval)
      | cons a rest =>
          have ha : a ∈ Γ := hw a List.mem_cons_self
          have h2 := (hCC.singleCycle a ha).two_le
          have hLt := hProper a ha
          omega
    exact proper_coincidingCycles_resetThreshold_le A Γ hSync hCC hThree hProper

/-- Variant deriving `2 ≤ Fintype.card Q` directly from `Γ.Nonempty` (in particular covering
Volkov's `|Γ| > 1` convention without an explicit state-count hypothesis). -/
theorem resetThreshold_le_coincidingCycles_of_nonempty (A : Automaton Q α) (Γ : Set α)
    (hSync : A.IsSynchronizing) (hCC : HasCoincidingCycles A Γ) (hΓ : Γ.Nonempty) :
    A.resetThreshold ≤ 4 * (Fintype.card Q) ^ 2 + 17 - 16 * Fintype.card Q := by
  rcases hΓ with ⟨a, ha⟩
  have hTwo : 2 ≤ Fintype.card Q :=
    (hCC.singleCycle a ha).two_le.trans (Finset.card_le_univ _)
  exact resetThreshold_le_coincidingCycles A Γ hSync hCC hTwo

/-- For every `n ≥ 3`, `4 n^2 + 17 - 16 n` strictly improves Ruszil's bound `6 n^2 - 11 n - 1`
(DLT 2023, Theorem 2; Volkov `arXiv:2508.15655`, Item D5). -/
theorem coincidingCycles_bound_lt_ruszil {n : ℕ} (hn : 3 ≤ n) :
    4 * n ^ 2 + 17 - 16 * n < 6 * n ^ 2 - 11 * n - 1 := by
  have hEqM : n = (n - 3) + 3 := by omega
  set m := n - 3
  rw [hEqM]
  have h1 : 16 * (m + 3) ≤ 4 * (m + 3) ^ 2 + 17 := by nlinarith
  have h2 : 11 * (m + 3) + 1 ≤ 6 * (m + 3) ^ 2 := by nlinarith
  have hL : (4 * m ^ 2 + 8 * m + 5) + 16 * (m + 3) = 4 * (m + 3) ^ 2 + 17 := by ring
  have hR : (6 * m ^ 2 + 25 * m + 20) + 11 * (m + 3) + 1 = 6 * (m + 3) ^ 2 := by ring
  have hStrict : 4 * m ^ 2 + 8 * m + 5 < 6 * m ^ 2 + 25 * m + 20 := by nlinarith
  omega

end MainResetTheorem

section WitnessFamily

private def wL0 : Fin 3 := ⟨0, by decide⟩
private def wL1 : Fin 3 := ⟨1, by decide⟩
private def wL2 : Fin 3 := ⟨2, by decide⟩
private def wS0 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩
private def wS1 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩

/-- Explicit 3-letter synchronizing automaton on `Fin n` (`n ≥ 3`) with proper coinciding cycles
`0 = (0 1)` and `1 = (1 2 … n - 1)` sharing `{1}`, and singular letter `2` mapping `1 ↦ 0` while
fixing `Fin n \ {1}`. -/
def twoCycleWitnessAutomaton (n : ℕ) (hn : 3 ≤ n) : Automaton (Fin n) (Fin 3) where
  step q a :=
    if a.val = 0 then
      if q.val = 0 then wS1 hn
      else if q.val = 1 then wS0 hn
      else q
    else if a.val = 1 then
      if q.val = 0 then q
      else if hLt : q.val + 1 < n then ⟨q.val + 1, hLt⟩
      else wS1 hn
    else
      if q.val = 1 then wS0 hn else q

private lemma twoCycleWitnessAutomaton_movedSet_zero {n : ℕ} (hn : 3 ≤ n) :
    movedSet (twoCycleWitnessAutomaton n hn) wL0 = ({wS0 hn, wS1 hn} : Finset (Fin n)) := by
  ext q
  rw [mem_movedSet, Finset.mem_insert, Finset.mem_singleton]
  change (if q.val = 0 then wS1 hn else if q.val = 1 then wS0 hn else q) ≠ q ↔
    q = wS0 hn ∨ q = wS1 hn
  by_cases h0 : q.val = 0
  · have hq : q = wS0 hn := Fin.ext h0
    simp only [h0, ↓reduceIte]
    constructor
    · intro _; exact Or.inl hq
    · intro _; rw [hq]; intro hEq; have : (1 : ℕ) = 0 := congrArg Fin.val hEq; omega
  · simp only [h0, ↓reduceIte]
    have hNe0 : q ≠ wS0 hn := fun h => h0 (congrArg Fin.val h)
    by_cases h1 : q.val = 1
    · have hq : q = wS1 hn := Fin.ext h1
      simp only [h1, ↓reduceIte]
      constructor
      · intro _; exact Or.inr hq
      · intro _; rw [hq]; intro hEq; have : (0 : ℕ) = 1 := congrArg Fin.val hEq; omega
    · simp only [h1, ↓reduceIte]
      have hNe1 : q ≠ wS1 hn := fun h => h1 (congrArg Fin.val h)
      exact ⟨fun h => False.elim (h rfl), fun h => False.elim (h.elim hNe0 hNe1)⟩

private lemma twoCycleWitnessAutomaton_movedSet_one {n : ℕ} (hn : 3 ≤ n) :
    movedSet (twoCycleWitnessAutomaton n hn) wL1 = Finset.univ.erase (wS0 hn) := by
  ext q
  rw [mem_movedSet, Finset.mem_erase]
  change (if q.val = 0 then q else if hLt : q.val + 1 < n then ⟨q.val + 1, hLt⟩ else wS1 hn) ≠ q ↔
    q ≠ wS0 hn ∧ q ∈ Finset.univ
  by_cases h0 : q.val = 0
  · have hq : q = wS0 hn := Fin.ext h0
    simp only [h0, ↓reduceIte]
    exact ⟨fun h => False.elim (h rfl), fun h => False.elim (h.1 hq)⟩
  · simp only [h0, ↓reduceIte]
    have hNe0 : q ≠ wS0 hn := fun h => h0 (congrArg Fin.val h)
    constructor
    · intro _; exact ⟨hNe0, Finset.mem_univ q⟩
    · intro _
      split_ifs with hLt
      · intro hEq
        have hVal : q.val + 1 = q.val := congrArg Fin.val hEq
        omega
      · intro hEq
        have hVal : 1 = q.val := congrArg Fin.val hEq
        omega

private lemma twoCycleWitnessAutomaton_iter_one {n : ℕ} (hn : 3 ≤ n)
    (k : ℕ) (hk : k < n - 1) :
    iterStep (twoCycleWitnessAutomaton n hn) wL1 k (wS1 hn) =
      ⟨k + 1, by omega⟩ := by
  induction k with
  | zero => exact Fin.ext rfl
  | succ k ih =>
      rw [iterStep_succ, ih (by omega)]
      change (if k + 1 = 0 then (⟨k + 1, by omega⟩ : Fin n)
        else if hLt : (k + 1) + 1 < n then ⟨(k + 1) + 1, hLt⟩ else wS1 hn) = ⟨k + 1 + 1, by omega⟩
      have hLt : (k + 1) + 1 < n := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hLt, ↓reduceDIte]

/-- Non-vacuity witness: for every `n ≥ 3`, `twoCycleWitnessAutomaton n hn` is synchronizing and
satisfies `HasCoincidingCycles` with two proper cycles of lengths `2` and `n - 1`. -/
theorem twoCycleWitnessAutomaton_valid (n : ℕ) (hn : 3 ≤ n) :
    let A := twoCycleWitnessAutomaton n hn
    let Γ : Set (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    A.IsSynchronizing ∧
    HasCoincidingCycles A Γ ∧
    (∀ a ∈ Γ, (movedSet A a).card < Fintype.card (Fin n)) := by
  let A := twoCycleWitnessAutomaton n hn
  have hS1Ne0 : wS1 hn ≠ wS0 hn := by
    intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  have hM0 : movedSet A wL0 = {wS0 hn, wS1 hn} := twoCycleWitnessAutomaton_movedSet_zero hn
  have hM1 : movedSet A wL1 = Finset.univ.erase (wS0 hn) := twoCycleWitnessAutomaton_movedSet_one hn
  have hS0Mem0 : wS0 hn ∈ movedSet A wL0 := by
    rw [hM0]; exact Finset.mem_insert_self _ _
  have hS1Mem0 : wS1 hn ∈ movedSet A wL0 := by
    rw [hM0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hS1Mem1 : wS1 hn ∈ movedSet A wL1 := by
    rw [hM1]; exact Finset.mem_erase.mpr ⟨hS1Ne0, Finset.mem_univ _⟩
  have hCard0 : (movedSet A wL0).card = 2 := by
    rw [hM0]
    exact Finset.card_pair hS1Ne0.symm
  have hCard1 : (movedSet A wL1).card = n - 1 := by
    rw [hM1, Finset.card_erase_of_mem (Finset.mem_univ (wS0 hn)), Finset.card_univ,
      Fintype.card_fin]
  have hSingle0 : IsSingleCycle A wL0 := by
    refine ⟨by rw [hCard0], wS0 hn, hS0Mem0, ?_, ?_⟩
    · rw [hCard0, hM0]
      ext q
      simp only [mem_cycleArc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
    · rw [hCard0]; rfl
  have hSingle1 : IsSingleCycle A wL1 := by
    refine ⟨by rw [hCard1]; omega, wS1 hn, hS1Mem1, ?_, ?_⟩
    · rw [hCard1, hM1]
      ext q
      rw [mem_cycleArc, Finset.mem_erase]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [twoCycleWitnessAutomaton_iter_one hn i hi]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have hVal : i + 1 = 0 := congrArg Fin.val hEq
        omega
      · rintro ⟨hNe0, _⟩
        have hq0 : q.val ≠ 0 := fun h => hNe0 (Fin.ext h)
        have hPos : 1 ≤ q.val := Nat.pos_of_ne_zero hq0
        have hqLt : q.val < n := q.isLt
        refine ⟨q.val - 1, by omega, ?_⟩
        rw [twoCycleWitnessAutomaton_iter_one hn (q.val - 1) (by omega)]
        exact Fin.ext (by change (q.val - 1) + 1 = q.val; omega)
    · rw [hCard1]
      have hSub : n - 1 = (n - 2) + 1 := by omega
      rw [hSub, iterStep_succ, twoCycleWitnessAutomaton_iter_one hn (n - 2) (by omega)]
      change (if n - 2 + 1 = 0 then (⟨n - 2 + 1, by omega⟩ : Fin n)
        else if hLt : (n - 2 + 1) + 1 < n then ⟨(n - 2 + 1) + 1, hLt⟩ else wS1 hn) = wS1 hn
      have hNotLt : ¬ ((n - 2 + 1) + 1 < n) := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hNotLt, ↓reduceDIte]
  have hInter01 : movedSet A wL0 ∩ movedSet A wL1 = {wS1 hn} := by
    rw [hM0, hM1]
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨rfl | rfl, hNe⟩
      · exact False.elim (hNe rfl)
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hS1Ne0⟩
  have hInter10 : movedSet A wL1 ∩ movedSet A wL0 = {wS1 hn} := by
    rw [Finset.inter_comm, hInter01]
  have hSync : A.IsSynchronizing := by
    let blk : List (Fin 3) := [wL1, wL2]
    have step_blk_zero : A.eval (wS0 hn) blk = wS0 hn := rfl
    have absorb_in : ∀ (t : ℕ) (q : Fin n),
        (q = wS0 hn ∨ n - q.val ≤ t) →
        A.eval q ((List.replicate t blk).flatten) = wS0 hn := by
      intro t
      induction t with
      | zero =>
          intro q hq
          rcases hq with rfl | hLe
          · rfl
          · have hqLt : q.val < n := q.isLt
            omega
      | succ t ih =>
          intro q hq
          rw [List.replicate_succ, List.flatten_cons, Automaton.eval_append]
          rcases hq with rfl | hLe
          · rw [step_blk_zero]
            exact ih (wS0 hn) (Or.inl rfl)
          · by_cases hq0 : q.val = 0
            · have hEq : q = wS0 hn := Fin.ext hq0
              rw [hEq, step_blk_zero]
              exact ih (wS0 hn) (Or.inl rfl)
            · by_cases hTop : q.val + 1 < n
              · have hStep1 : A.step q wL1 = ⟨q.val + 1, hTop⟩ := by
                  change (if q.val = 0 then q
                    else if hLt : q.val + 1 < n then ⟨q.val + 1, hLt⟩ else wS1 hn) =
                    ⟨q.val + 1, hTop⟩
                  simp only [hq0, ↓reduceIte, hTop, ↓reduceDIte]
                have hNe1 : (⟨q.val + 1, hTop⟩ : Fin n).val ≠ 1 := by
                  change q.val + 1 ≠ 1
                  omega
                have hStep2 : A.step ⟨q.val + 1, hTop⟩ wL2 = ⟨q.val + 1, hTop⟩ := by
                  change (if (⟨q.val + 1, hTop⟩ : Fin n).val = 1 then wS0 hn
                    else ⟨q.val + 1, hTop⟩) = ⟨q.val + 1, hTop⟩
                  simp only [hNe1, ↓reduceIte]
                have hEvalBlk : A.eval q blk = ⟨q.val + 1, hTop⟩ := by
                  change A.step (A.step q wL1) wL2 = ⟨q.val + 1, hTop⟩
                  rw [hStep1, hStep2]
                rw [hEvalBlk]
                exact ih ⟨q.val + 1, hTop⟩ (Or.inr (by change n - (q.val + 1) ≤ t; omega))
              · have hStep1 : A.step q wL1 = wS1 hn := by
                  change (if q.val = 0 then q
                    else if hLt : q.val + 1 < n then ⟨q.val + 1, hLt⟩ else wS1 hn) = wS1 hn
                  simp only [hq0, ↓reduceIte, hTop, ↓reduceDIte]
                have hStep2 : A.step (wS1 hn) wL2 = wS0 hn := rfl
                have hEvalBlk : A.eval q blk = wS0 hn := by
                  change A.step (A.step q wL1) wL2 = wS0 hn
                  rw [hStep1, hStep2]
                rw [hEvalBlk]
                exact ih (wS0 hn) (Or.inl rfl)
    refine ⟨(List.replicate (n - 1) blk).flatten, wS0 hn, fun q => ?_⟩
    by_cases hq0 : q.val = 0
    · exact absorb_in (n - 1) q (Or.inl (Fin.ext hq0))
    · have hqPos : 1 ≤ q.val := Nat.pos_of_ne_zero hq0
      exact absorb_in (n - 1) q (Or.inr (by omega))
  have hCC : HasCoincidingCycles A ({wL0, wL1} : Set (Fin 3)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases ha with rfl | rfl
      · exact hSingle0
      · exact hSingle1
    · intro a ha b hb hPos
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rw [Finset.inter_self]
        refine ⟨⟨wS0 hn, hS0Mem0, (hSingle0.cycleArc_eq_movedSet hS0Mem0).symm⟩,
          ⟨wS0 hn, hS0Mem0, (hSingle0.cycleArc_eq_movedSet hS0Mem0).symm⟩⟩
      · refine ⟨⟨wS1 hn, Finset.mem_inter.mpr ⟨hS1Mem0, hS1Mem1⟩, ?_⟩,
          ⟨wS1 hn, Finset.mem_inter.mpr ⟨hS1Mem0, hS1Mem1⟩, ?_⟩⟩
        · rw [hInter01, Finset.card_singleton]; ext x; simp [cycleArc]
        · rw [hInter01, Finset.card_singleton]; ext x; simp [cycleArc]
      · refine ⟨⟨wS1 hn, Finset.mem_inter.mpr ⟨hS1Mem1, hS1Mem0⟩, ?_⟩,
          ⟨wS1 hn, Finset.mem_inter.mpr ⟨hS1Mem1, hS1Mem0⟩, ?_⟩⟩
        · rw [hInter10, Finset.card_singleton]; ext x; simp [cycleArc]
        · rw [hInter10, Finset.card_singleton]; ext x; simp [cycleArc]
      · rw [Finset.inter_self]
        refine ⟨⟨wS1 hn, hS1Mem1, (hSingle1.cycleArc_eq_movedSet hS1Mem1).symm⟩,
          ⟨wS1 hn, hS1Mem1, (hSingle1.cycleArc_eq_movedSet hS1Mem1).symm⟩⟩
    · have reach_s1 : ∀ q : Fin n, ∃ w : List (Fin 3),
          WordIn ({wL0, wL1} : Set (Fin 3)) w ∧ A.eval q w = wS1 hn ∧
          ∃ wBack : List (Fin 3), WordIn ({wL0, wL1} : Set (Fin 3)) wBack ∧
            A.eval (wS1 hn) wBack = q := by
        intro q
        by_cases hq0 : q = wS0 hn
        · subst hq0
          exact ⟨[wL0], wordIn_singleton (by simp), rfl, [wL0], wordIn_singleton (by simp), rfl⟩
        · have hqM1 : q ∈ movedSet A wL1 := by
            rw [hM1]; exact Finset.mem_erase.mpr ⟨hq0, Finset.mem_univ _⟩
          rcases hSingle1.exists_lt_iterStep_eq hqM1 hS1Mem1 with ⟨i, _, hiEq⟩
          rcases hSingle1.exists_lt_iterStep_eq hS1Mem1 hqM1 with ⟨j, _, hjEq⟩
          exact ⟨List.replicate i wL1, wordIn_replicate (by simp) i, by rw [eval_replicate, hiEq],
            List.replicate j wL1, wordIn_replicate (by simp) j, by rw [eval_replicate, hjEq]⟩
      intro src dst
      rcases reach_s1 src with ⟨w1, hw1, hEval1, _, _, _⟩
      rcases reach_s1 dst with ⟨_, _, _, w2, hw2, hEval2⟩
      exact ⟨w1 ++ w2, wordIn_append hw1 hw2, by rw [Automaton.eval_append, hEval1, hEval2]⟩
  refine ⟨hSync, hCC, ?_⟩
  intro a ha
  rw [Fintype.card_fin]
  rcases ha with rfl | rfl
  · change (movedSet A wL0).card < n; rw [hCard0]; omega
  · change (movedSet A wL1).card < n; rw [hCard1]; omega

/-- Explicit 1-Lipschitz pair potential on `Fin n` certifying the sharp `2 n - 3` unordered-pair
diameter lower bound on `twoCycleWitnessAutomaton` for all `n ≥ 5`. -/
private def witnessPairPotentialOrd (n x y : ℕ) : ℕ :=
  if x = 0 then
    if y ≤ 2 then n - 2 + y else y - 1
  else if y - x = 1 then n - 1 + x
  else if y - x = n - 2 then n - 1
  else if x = 2 ∧ y = n - 1 then 0
  else y - 2

private def witnessPairPotential (n a b : ℕ) : ℕ :=
  if a = b then 0
  else if a < b then witnessPairPotentialOrd n a b
  else witnessPairPotentialOrd n b a

private lemma witnessPairPotential_symm (n a b : ℕ) :
    witnessPairPotential n a b = witnessPairPotential n b a := by
  dsimp [witnessPairPotential]
  by_cases hEq : a = b
  · subst hEq; simp
  · have hEq' : b ≠ a := Ne.symm hEq
    simp only [hEq, hEq', ↓reduceIte]
    rcases lt_or_gt_of_ne hEq with hLt | hGt
    · have hNot : ¬ (b < a) := by omega
      simp [hLt, hNot]
    · have hNot : ¬ (a < b) := by omega
      simp [hGt, hNot]

private lemma witnessPairPotential_lt {n a b : ℕ} (h : a < b) :
    witnessPairPotential n a b = witnessPairPotentialOrd n a b := by
  have hNe : a ≠ b := Nat.ne_of_lt h
  simp [witnessPairPotential, hNe, h]

private lemma witnessPairPotential_step_ord_le {n x y : ℕ} (hn : 5 ≤ n)
    (hxy : x < y) (hy : y < n) :
    witnessPairPotential n
        (if x = 0 then 1 else if x = 1 then 0 else x)
        (if y = 0 then 1 else if y = 1 then 0 else y) ≤
      witnessPairPotentialOrd n x y + 1 ∧
    witnessPairPotential n
        (if x = 0 then 0 else if x + 1 < n then x + 1 else 1)
        (if y = 0 then 0 else if y + 1 < n then y + 1 else 1) ≤
      witnessPairPotentialOrd n x y + 1 := by
  constructor
  · by_cases hx0 : x = 0
    · by_cases hy1 : y = 1
      · subst hx0; subst hy1
        simp only [Nat.one_ne_zero, ↓reduceIte]
        rw [witnessPairPotential_symm, witnessPairPotential_lt (by omega : 0 < 1)]
        dsimp [witnessPairPotentialOrd]; omega
      · have h1y : 1 < y := by omega
        have hyNe0 : y ≠ 0 := by omega
        simp only [hx0, hy1, hyNe0, ↓reduceIte]
        rw [witnessPairPotential_lt h1y]
        dsimp [witnessPairPotentialOrd]; split_ifs <;> omega
    · by_cases hx1 : x = 1
      · have h0y : 0 < y := by omega
        have hyNe0 : y ≠ 0 := by omega
        have hyNe1 : y ≠ 1 := by omega
        simp only [hx1, hyNe0, hyNe1, Nat.one_ne_zero, ↓reduceIte]
        rw [witnessPairPotential_lt h0y]
        dsimp [witnessPairPotentialOrd]; split_ifs <;> omega
      · have hyNe0 : y ≠ 0 := by omega
        have hyNe1 : y ≠ 1 := by omega
        simp only [hx0, hx1, hyNe0, hyNe1, ↓reduceIte]
        rw [witnessPairPotential_lt hxy]
        omega
  · by_cases hx0 : x = 0
    · by_cases hyTop : y + 1 < n
      · simp only [hx0, hyTop, show y ≠ 0 by omega, ↓reduceIte,
          witnessPairPotential_lt (by omega : 0 < y + 1)]
        dsimp [witnessPairPotentialOrd]; split_ifs <;> omega
      · simp only [hx0, hyTop, show y ≠ 0 by omega, ↓reduceIte,
          witnessPairPotential_lt (by omega : 0 < 1)]
        dsimp [witnessPairPotentialOrd]; split_ifs <;> omega
    · have hxTop : x + 1 < n := by omega
      by_cases hyTop : y + 1 < n
      · simp only [hx0, hxTop, hyTop, show y ≠ 0 by omega, ↓reduceIte,
          witnessPairPotential_lt (by omega : x + 1 < y + 1)]
        dsimp [witnessPairPotentialOrd]; split_ifs <;> omega
      · simp only [hx0, hxTop, hyTop, show y ≠ 0 by omega, ↓reduceIte,
          witnessPairPotential_symm n (x + 1) 1,
          witnessPairPotential_lt (by omega : 1 < x + 1)]
        dsimp [witnessPairPotentialOrd]; split_ifs <;> omega

private lemma witnessPairPotential_step_le {n : ℕ} (hn3 : 3 ≤ n) (hn : 5 ≤ n)
    (p q : Fin n) (hpq : p ≠ q) {a : Fin 3}
    (ha : a ∈ ({wL0, wL1} : Set (Fin 3))) :
    witnessPairPotential n
        ((twoCycleWitnessAutomaton n hn3).step p a).val
        ((twoCycleWitnessAutomaton n hn3).step q a).val ≤
      witnessPairPotential n p.val q.val + 1 := by
  have hStep0Val : ∀ u : Fin n,
      ((twoCycleWitnessAutomaton n hn3).step u wL0).val =
        if u.val = 0 then 1 else if u.val = 1 then 0 else u.val := by
    intro u
    dsimp [twoCycleWitnessAutomaton, wL0, wS0, wS1]
    split_ifs <;> rfl
  have hStep1Val : ∀ u : Fin n,
      ((twoCycleWitnessAutomaton n hn3).step u wL1).val =
        if u.val = 0 then 0 else if u.val + 1 < n then u.val + 1 else 1 := by
    intro u
    dsimp [twoCycleWitnessAutomaton, wL1, wS1]
    split_ifs with h0 hLt
    · exact h0
    · rfl
    · rfl
  have hNeVal : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  rcases lt_or_gt_of_ne hNeVal with hLt | hGt
  · have hOrd := witnessPairPotential_step_ord_le hn hLt q.isLt
    rw [witnessPairPotential_lt hLt]
    rcases ha with rfl | rfl
    · rw [hStep0Val p, hStep0Val q]; exact hOrd.1
    · rw [hStep1Val p, hStep1Val q]; exact hOrd.2
  · have hOrd := witnessPairPotential_step_ord_le hn hGt p.isLt
    rw [witnessPairPotential_symm n p.val q.val, witnessPairPotential_lt hGt,
      witnessPairPotential_symm n ((twoCycleWitnessAutomaton n hn3).step p a).val _]
    rcases ha with rfl | rfl
    · rw [hStep0Val q, hStep0Val p]; exact hOrd.1
    · rw [hStep1Val q, hStep1Val p]; exact hOrd.2

private lemma witnessPairPotential_eval_le {n : ℕ} (hn3 : 3 ≤ n) (hn : 5 ≤ n)
    (p q : Fin n) (hpq : p ≠ q) {w : List (Fin 3)}
    (hw : WordIn ({wL0, wL1} : Set (Fin 3)) w) :
    witnessPairPotential n
        ((twoCycleWitnessAutomaton n hn3).eval p w).val
        ((twoCycleWitnessAutomaton n hn3).eval q w).val ≤
      witnessPairPotential n p.val q.val + w.length := by
  induction w generalizing p q with
  | nil => simp
  | cons a rest ih =>
      have ha : a ∈ ({wL0, wL1} : Set (Fin 3)) := hw a List.mem_cons_self
      have hRest : WordIn ({wL0, wL1} : Set (Fin 3)) rest :=
        fun c hc => hw c (List.mem_cons_of_mem a hc)
      have hStepLe := witnessPairPotential_step_le hn3 hn p q hpq ha
      have hSingleA : IsSingleCycle (twoCycleWitnessAutomaton n hn3) a :=
        (twoCycleWitnessAutomaton_valid n hn3).2.1.singleCycle a ha
      have hNeStep :
          (twoCycleWitnessAutomaton n hn3).step p a ≠
            (twoCycleWitnessAutomaton n hn3).step q a := by
        intro hEq
        have hIter :
            iterStep (twoCycleWitnessAutomaton n hn3) a
              ((movedSet (twoCycleWitnessAutomaton n hn3) a).card - 1)
              ((twoCycleWitnessAutomaton n hn3).step p a) =
            iterStep (twoCycleWitnessAutomaton n hn3) a
              ((movedSet (twoCycleWitnessAutomaton n hn3) a).card - 1)
              ((twoCycleWitnessAutomaton n hn3).step q a) := congrArg _ hEq
        rw [← iterStep_succ_left, ← iterStep_succ_left] at hIter
        have hm : (movedSet (twoCycleWitnessAutomaton n hn3) a).card - 1 + 1 =
            (movedSet (twoCycleWitnessAutomaton n hn3) a).card := by
          have := hSingleA.two_le; omega
        rw [hm, hSingleA.iterStep_period p, hSingleA.iterStep_period q] at hIter
        exact hpq hIter
      have hIh := ih ((twoCycleWitnessAutomaton n hn3).step p a)
        ((twoCycleWitnessAutomaton n hn3).step q a) hNeStep hRest
      simp only [Automaton.eval_cons, List.length_cons]
      omega

/-- **Sharp `2 n - 3` Lower Bound (`n ≥ 5`)**: On `twoCycleWitnessAutomaton n` (`n ≥ 5`),
every word over the coinciding-cycle subalphabet `Γ = {0, 1}` mapping `{2, n - 1}` to
`{n - 2, n - 1}` has length at least `2 n - 3`. -/
theorem twoCycleWitnessAutomaton_pair_routing_ge (n : ℕ) (hn : 5 ≤ n)
    {w : List (Fin 3)}
    (hw : WordIn ({⟨0, by decide⟩, ⟨1, by decide⟩} : Set (Fin 3)) w)
    (hImg : (twoCycleWitnessAutomaton n (by omega)).image
      ({⟨2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) w =
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n))) :
    2 * n - 3 ≤ w.length := by
  have hn3 : 3 ≤ n := by omega
  let p : Fin n := ⟨2, by omega⟩
  let q : Fin n := ⟨n - 1, by omega⟩
  let r : Fin n := ⟨n - 2, by omega⟩
  let s : Fin n := ⟨n - 1, by omega⟩
  have hpq : p ≠ q := by
    intro h; have : 2 = n - 1 := congrArg Fin.val h; omega
  have hPotLe := witnessPairPotential_eval_le hn3 hn p q hpq hw
  have hStart : witnessPairPotential n p.val q.val = 0 := by
    rw [witnessPairPotential_lt (by change 2 < n - 1; omega)]
    change witnessPairPotentialOrd n 2 (n - 1) = 0
    dsimp [witnessPairPotentialOrd]; split_ifs <;> omega
  have hGoal : witnessPairPotential n r.val s.val = 2 * n - 3 := by
    rw [witnessPairPotential_lt (by change n - 2 < n - 1; omega)]
    change witnessPairPotentialOrd n (n - 2) (n - 1) = 2 * n - 3
    dsimp [witnessPairPotentialOrd]; split_ifs <;> omega
  have hPairEq :
      ({(twoCycleWitnessAutomaton n hn3).eval p w,
        (twoCycleWitnessAutomaton n hn3).eval q w} : Finset (Fin n)) = {r, s} := by
    have hIm : (twoCycleWitnessAutomaton n hn3).image ({p, q} : Finset (Fin n)) w =
        {(twoCycleWitnessAutomaton n hn3).eval p w,
         (twoCycleWitnessAutomaton n hn3).eval q w} := by
      ext z
      simp only [Automaton.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨p, Or.inl rfl, rfl⟩
        · exact ⟨q, Or.inr rfl, rfl⟩
    exact hIm.symm.trans hImg
  have hpMem : (twoCycleWitnessAutomaton n hn3).eval p w ∈ ({r, s} : Finset (Fin n)) := by
    rw [← hPairEq]; exact Finset.mem_insert_self _ _
  have hqMem : (twoCycleWitnessAutomaton n hn3).eval q w ∈ ({r, s} : Finset (Fin n)) := by
    rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hEvalNe :
      (twoCycleWitnessAutomaton n hn3).eval p w ≠
        (twoCycleWitnessAutomaton n hn3).eval q w := by
    intro hEq
    have hCard1 :
        ({(twoCycleWitnessAutomaton n hn3).eval p w,
          (twoCycleWitnessAutomaton n hn3).eval q w} : Finset (Fin n)).card = 1 := by
      rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton]
    have hrs : r ≠ s := by
      intro h; have : n - 2 = n - 1 := congrArg Fin.val h; omega
    have hCard2 : ({r, s} : Finset (Fin n)).card = 2 := Finset.card_pair hrs
    rw [hPairEq] at hCard1
    omega
  have hEndPot :
      witnessPairPotential n
        ((twoCycleWitnessAutomaton n hn3).eval p w).val
        ((twoCycleWitnessAutomaton n hn3).eval q w).val = 2 * n - 3 := by
    rcases Finset.mem_insert.mp hpMem with hpR | hpS
    · rcases Finset.mem_insert.mp hqMem with hqR | hqS
      · exact False.elim (hEvalNe (hpR.trans hqR.symm))
      · rw [hpR, Finset.mem_singleton.mp hqS, hGoal]
    · have hpS' := Finset.mem_singleton.mp hpS
      rcases Finset.mem_insert.mp hqMem with hqR | hqS
      · rw [hpS', hqR, witnessPairPotential_symm, hGoal]
      · exact False.elim (hEvalNe (hpS'.trans (Finset.mem_singleton.mp hqS).symm))
  omega

end WitnessFamily

end TruthMines.CoincidingCyclesReset
