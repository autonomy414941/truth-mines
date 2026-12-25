module

public import TruthMines.Results.CoincidingCyclesReset.CoincidingCycles

/-!
# Constructive Pair Routing on Two Intersecting Proper Coinciding Cycles

Given two single-cycle letters `a` and `b` whose moved sets `S_a` and `S_b` overlap in a
non-empty contiguous arc `I = S_a ∩ S_b` and satisfy `S_a \ S_b ≠ ∅` and `S_b \ S_a ≠ ∅`,
every unordered pair `{p, q} ⊆ S_a ∪ S_b` (`p ≠ q`) can be routed to every unordered pair
`{r, s} ⊆ S_a ∪ S_b` (`r ≠ s`) by a word over `{a, b}` of length at most `4 M - 9`, where
`M = |S_a ∪ S_b| ≥ 3`:
1. `split_pair_le`: routes `{p, q}` to a split pair `{u, v}` with `u ∈ S_a \ S_b` and
   `v ∈ S_b \ S_a` in at most `2 M - 5` letters.
2. `from_split_pair_le`: routes any split pair `{u, v}` to `{r, s}` in at most `2 M - 4` letters.
-/

@[expose] public section

namespace TruthMines.Results.CoincidingCyclesReset

open Finset TruthMines.Core.Automata

section TwoCycleGadget

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

/-- Local configuration of two intersecting proper coinciding cycles `a` and `b`, neither moved
set containing the other. -/
structure TwoCycleSetup (A : Automaton Q α) (a b : α) where
  hCa : IsSingleCycle A a
  hCb : IsSingleCycle A b
  qa : Q
  hqa : qa ∈ movedSet A a ∩ movedSet A b
  hArcA : movedSet A a ∩ movedSet A b = cycleArc A a qa (movedSet A a ∩ movedSet A b).card
  qb : Q
  hqb : qb ∈ movedSet A a ∩ movedSet A b
  hArcB : movedSet A a ∩ movedSet A b = cycleArc A b qb (movedSet A a ∩ movedSet A b).card
  hDiffA : (movedSet A a \ movedSet A b).Nonempty
  hDiffB : (movedSet A b \ movedSet A a).Nonempty

def TwoCycleSetup.symm {a b : α} (H : TwoCycleSetup A a b) : TwoCycleSetup A b a where
  hCa := H.hCb
  hCb := H.hCa
  qa := H.qb
  hqa := by simpa [Finset.inter_comm] using H.hqb
  hArcA := by simpa [Finset.inter_comm] using H.hArcB
  qb := H.qa
  hqb := by simpa [Finset.inter_comm] using H.hqa
  hArcB := by simpa [Finset.inter_comm] using H.hArcA
  hDiffA := H.hDiffB
  hDiffB := H.hDiffA

lemma TwoCycleSetup.inter_card_pos {a b : α} (H : TwoCycleSetup A a b) :
    0 < (movedSet A a ∩ movedSet A b).card :=
  Finset.card_pos.mpr ⟨H.qa, H.hqa⟩

lemma TwoCycleSetup.sdiffA_card_pos {a b : α} (H : TwoCycleSetup A a b) :
    0 < (movedSet A a \ movedSet A b).card :=
  Finset.card_pos.mpr H.hDiffA

lemma TwoCycleSetup.sdiffB_card_pos {a b : α} (H : TwoCycleSetup A a b) :
    0 < (movedSet A b \ movedSet A a).card :=
  Finset.card_pos.mpr H.hDiffB

lemma TwoCycleSetup.card_movedSet_a {a b : α} (H : TwoCycleSetup A a b) :
    (movedSet A a).card =
      (movedSet A a \ movedSet A b).card + (movedSet A a ∩ movedSet A b).card := by
  have _ := H
  exact (Finset.card_sdiff_add_card_inter (movedSet A a) (movedSet A b)).symm

lemma TwoCycleSetup.card_movedSet_b {a b : α} (H : TwoCycleSetup A a b) :
    (movedSet A b).card =
      (movedSet A b \ movedSet A a).card + (movedSet A a ∩ movedSet A b).card := by
  have _ := H
  rw [Finset.inter_comm]
  exact (Finset.card_sdiff_add_card_inter (movedSet A b) (movedSet A a)).symm

lemma TwoCycleSetup.card_union {a b : α} (H : TwoCycleSetup A a b) :
    (movedSet A a ∪ movedSet A b).card =
      (movedSet A a \ movedSet A b).card +
        (movedSet A b \ movedSet A a).card +
        (movedSet A a ∩ movedSet A b).card := by
  have hU := Finset.card_union_add_card_inter (movedSet A a) (movedSet A b)
  have hA := H.card_movedSet_a
  have hB := H.card_movedSet_b
  omega

/-- Because `S_a ∩ S_b` is a contiguous arc `{qa, …, qa · a^{k - 1}}` of the cycle `S_a`,
the complement `S_a \ S_b` is the contiguous arc `{aStart, …, aStart · a^{ma - 1}}` starting
at `aStart = qa · a^k`. -/
lemma TwoCycleSetup.sdiff_eq_cycleArc {a b : α} (H : TwoCycleSetup A a b) :
    movedSet A a \ movedSet A b =
      cycleArc A a (iterStep A a (movedSet A a ∩ movedSet A b).card H.qa)
        (movedSet A a \ movedSet A b).card := by
  let k := (movedSet A a ∩ movedSet A b).card
  let ma := (movedSet A a \ movedSet A b).card
  have hqaA : H.qa ∈ movedSet A a := (Finset.mem_inter.mp H.hqa).1
  have hLa : (movedSet A a).card = ma + k := H.card_movedSet_a
  ext x
  simp only [Finset.mem_sdiff, mem_cycleArc]
  constructor
  · rintro ⟨hxA, hxNotB⟩
    rcases H.hCa.exists_lt_iterStep_eq hqaA hxA with ⟨t, ht, rfl⟩
    by_cases htk : t < k
    · exfalso
      have hInInter : iterStep A a t H.qa ∈ movedSet A a ∩ movedSet A b := by
        rw [H.hArcA]
        exact (mem_cycleArc A).mpr ⟨t, htk, rfl⟩
      exact hxNotB (Finset.mem_inter.mp hInInter).2
    · refine ⟨t - k, by omega, ?_⟩
      rw [← iterStep_add]
      have hAdd : t - k + k = t := by omega
      rw [hAdd]
  · rintro ⟨i, hi, rfl⟩
    rw [← iterStep_add]
    refine ⟨H.hCa.iterStep_mem_of_mem hqaA (i + k), ?_⟩
    intro hxB
    have hInInter : iterStep A a (i + k) H.qa ∈ movedSet A a ∩ movedSet A b :=
      Finset.mem_inter.mpr ⟨H.hCa.iterStep_mem_of_mem hqaA (i + k), hxB⟩
    rw [H.hArcA] at hInInter
    rcases (mem_cycleArc A).mp hInInter with ⟨j, hj, hEq⟩
    have hIdx := H.hCa.injOn_iterStep hqaA (by omega : j < (movedSet A a).card)
      (by omega : i + k < (movedSet A a).card) hEq
    omega

omit [Fintype Q] in
lemma image_pair_eq (A : Automaton Q α) (p q : Q) (w : List α) :
    A.image ({p, q} : Finset Q) w = {A.eval p w, A.eval q w} := by
  ext x
  simp [Automaton.image]

/-- Move a state `w ∈ S_a ∩ S_b` out into `S_b \ S_a` along `b` while fixing `u ∈ S_a \ S_b`,
in at most `k = |S_a ∩ S_b|` steps. -/
lemma TwoCycleSetup.exit_inter_to_sdiff {a b : α} (H : TwoCycleSetup A a b)
    {u w : Q} (hu : u ∈ movedSet A a \ movedSet A b) (hw : w ∈ movedSet A a ∩ movedSet A b) :
    ∃ v ∈ movedSet A b \ movedSet A a, ∃ word : List α,
      WordIn ({a, b} : Set α) word ∧
      word.length ≤ (movedSet A a ∩ movedSet A b).card ∧
      A.image ({u, w} : Finset Q) word = {u, v} := by
  let k := (movedSet A a ∩ movedSet A b).card
  have hwArc : w ∈ cycleArc A b H.qb k := H.hArcB ▸ hw
  rcases (mem_cycleArc A).mp hwArc with ⟨j, hj, hEqW⟩
  let f := k - j
  let v := iterStep A b k H.qb
  have hvMem : v ∈ movedSet A b \ movedSet A a := by
    have hSymmArc := H.symm.sdiff_eq_cycleArc
    have hInterEq : (movedSet A b ∩ movedSet A a).card = k := by simp [k, Finset.inter_comm]
    rw [hInterEq] at hSymmArc
    rw [hSymmArc]
    exact (mem_cycleArc A).mpr ⟨0, H.sdiffB_card_pos, rfl⟩
  refine ⟨v, hvMem, List.replicate f b,
    wordIn_replicate (by simp) f, by simp [f]; omega, ?_⟩
  rw [image_pair_eq, eval_replicate, eval_replicate]
  have huNotB : u ∉ movedSet A b := (Finset.mem_sdiff.mp hu).2
  rw [iterStep_eq_self_of_not_mem_movedSet A huNotB f]
  have hwMove : iterStep A b f w = v := by
    rw [← hEqW, ← iterStep_add]
    have hAdd : f + j = k := by omega
    rw [hAdd]
  rw [hwMove]

/-- Split two distinct states of `S_a ∩ S_b` across `(S_a \ S_b, S_a ∩ S_b)` in at most `k - 1`
steps of `a`. -/
lemma TwoCycleSetup.split_inter_pair {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a ∩ movedSet A b) (hq : q ∈ movedSet A a ∩ movedSet A b)
    (hne : p ≠ q) :
    ∃ u ∈ movedSet A a \ movedSet A b, ∃ w ∈ movedSet A a ∩ movedSet A b, ∃ e : ℕ,
      e ≤ (movedSet A a ∩ movedSet A b).card - 1 ∧
      A.image ({p, q} : Finset Q) (List.replicate e a) = {u, w} := by
  let k := (movedSet A a ∩ movedSet A b).card
  rcases (mem_cycleArc A).mp (H.hArcA ▸ hp) with ⟨ip, hip, hEqP⟩
  rcases (mem_cycleArc A).mp (H.hArcA ▸ hq) with ⟨iq, hiq, hEqQ⟩
  have hIdxNe : ip ≠ iq := by
    intro hEq; apply hne; rw [← hEqP, ← hEqQ, hEq]
  have aux : ∀ {x y : Q} {ix iy : ℕ}, ix < iy → iy < k →
      iterStep A a ix H.qa = x → iterStep A a iy H.qa = y →
      ∃ u ∈ movedSet A a \ movedSet A b, ∃ w ∈ movedSet A a ∩ movedSet A b, ∃ e : ℕ,
        e ≤ k - 1 ∧ A.image ({x, y} : Finset Q) (List.replicate e a) = {u, w} := by
    intro x y ix iy hlt hiy hx hy
    let e := k - iy
    let u := iterStep A a k H.qa
    let w := iterStep A a (e + ix) H.qa
    have huMem : u ∈ movedSet A a \ movedSet A b := by
      rw [H.sdiff_eq_cycleArc]
      exact (mem_cycleArc A).mpr ⟨0, H.sdiffA_card_pos, rfl⟩
    have hwMem : w ∈ movedSet A a ∩ movedSet A b := by
      rw [H.hArcA]
      exact (mem_cycleArc A).mpr ⟨e + ix, by omega, rfl⟩
    refine ⟨u, huMem, w, hwMem, e, by omega, ?_⟩
    rw [image_pair_eq, eval_replicate, eval_replicate, ← hx, ← hy, ← iterStep_add, ← iterStep_add]
    have hAddY : e + iy = k := by omega
    rw [hAddY]
    exact Finset.pair_comm w u
  rcases lt_or_gt_of_ne hIdxNe with hlt | hgt
  · exact aux hlt hiq hEqP hEqQ
  · rcases aux hgt hip hEqQ hEqP with ⟨u, hu, w, hw, e, he, hImg⟩
    refine ⟨u, hu, w, hw, e, he, ?_⟩
    simpa [Finset.pair_comm] using hImg

/-- Split two distinct states of `S_a \ S_b` across `(S_a \ S_b, S_a ∩ S_b)` in at most `ma - 1`
steps of `a`. -/
lemma TwoCycleSetup.split_sdiff_pair {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a \ movedSet A b) (hq : q ∈ movedSet A a \ movedSet A b)
    (hne : p ≠ q) :
    ∃ u ∈ movedSet A a \ movedSet A b, ∃ w ∈ movedSet A a ∩ movedSet A b, ∃ e : ℕ,
      e ≤ (movedSet A a \ movedSet A b).card - 1 ∧
      A.image ({p, q} : Finset Q) (List.replicate e a) = {u, w} := by
  let k := (movedSet A a ∩ movedSet A b).card
  let ma := (movedSet A a \ movedSet A b).card
  let aStart := iterStep A a k H.qa
  have hqaA : H.qa ∈ movedSet A a := (Finset.mem_inter.mp H.hqa).1
  rcases (mem_cycleArc A).mp (H.sdiff_eq_cycleArc ▸ hp) with ⟨ip, hip, hEqP⟩
  rcases (mem_cycleArc A).mp (H.sdiff_eq_cycleArc ▸ hq) with ⟨iq, hiq, hEqQ⟩
  have hIdxNe : ip ≠ iq := by
    intro hEq; apply hne; rw [← hEqP, ← hEqQ, hEq]
  have aux : ∀ {x y : Q} {ix iy : ℕ}, ix < iy → iy < ma →
      iterStep A a ix aStart = x → iterStep A a iy aStart = y →
      ∃ u ∈ movedSet A a \ movedSet A b, ∃ w ∈ movedSet A a ∩ movedSet A b, ∃ e : ℕ,
        e ≤ ma - 1 ∧ A.image ({x, y} : Finset Q) (List.replicate e a) = {u, w} := by
    intro x y ix iy hlt hiy hx hy
    let e := ma - iy
    let u := iterStep A a (e + ix) aStart
    have huMem : u ∈ movedSet A a \ movedSet A b := by
      rw [H.sdiff_eq_cycleArc]
      exact (mem_cycleArc A).mpr ⟨e + ix, by omega, rfl⟩
    refine ⟨u, huMem, H.qa, H.hqa, e, by omega, ?_⟩
    rw [image_pair_eq, eval_replicate, eval_replicate, ← hx, ← hy,
      ← iterStep_add A a e ix, ← iterStep_add A a e iy]
    have hWrap : iterStep A a (e + iy) aStart = H.qa := by
      dsimp [aStart]
      rw [← iterStep_add]
      have hLen : e + iy + k = (movedSet A a).card := by
        have hLa := H.card_movedSet_a; omega
      rw [hLen, H.hCa.iterStep_period H.qa]
    rw [hWrap]
  rcases lt_or_gt_of_ne hIdxNe with hlt | hgt
  · exact aux hlt hiq hEqP hEqQ
  · rcases aux hgt hip hEqQ hEqP with ⟨u, hu, w, hw, e, he, hImg⟩
    refine ⟨u, hu, w, hw, e, he, ?_⟩
    simpa [Finset.pair_comm] using hImg

/-- **Step 1 (`split_pair_le`)**: Any two distinct states `p ≠ q` in `S_a ∪ S_b` reach a split
pair `{u, v}` (`u ∈ S_a \ S_b`, `v ∈ S_b \ S_a`) in at most `2 M - 5` letters over `{a, b}`. -/
lemma TwoCycleSetup.split_pair_le {a b : α} (H : TwoCycleSetup A a b)
    {p q : Q} (hp : p ∈ movedSet A a ∪ movedSet A b) (hq : q ∈ movedSet A a ∪ movedSet A b)
    (hne : p ≠ q) :
    ∃ u ∈ movedSet A a \ movedSet A b, ∃ v ∈ movedSet A b \ movedSet A a, ∃ w : List α,
      WordIn ({a, b} : Set α) w ∧
      w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 5 ∧
      A.image ({p, q} : Finset Q) w = {u, v} := by
  have hM := H.card_union
  have hkPos := H.inter_card_pos
  have hmaPos := H.sdiffA_card_pos
  have hmbPos := H.sdiffB_card_pos
  have partition_mem : ∀ x ∈ movedSet A a ∪ movedSet A b,
      x ∈ movedSet A a \ movedSet A b ∨
      x ∈ movedSet A b \ movedSet A a ∨
      x ∈ movedSet A a ∩ movedSet A b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · by_cases hxB' : x ∈ movedSet A b
      · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hxA, hxB'⟩))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxB'⟩)
    · by_cases hxA' : x ∈ movedSet A a
      · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hxA', hxB⟩))
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxB, hxA'⟩))
  rcases partition_mem p hp with hpA | hpB | hpI <;>
    rcases partition_mem q hq with hqA | hqB | hqI
  · -- AA
    rcases H.split_sdiff_pair hpA hqA hne with ⟨u, hu, w₀, hw₀, e, he, hImg1⟩
    rcases H.exit_inter_to_sdiff hu hw₀ with ⟨v, hv, w₂, hw₂, hLen2, hImg2⟩
    refine ⟨u, hu, v, hv, List.replicate e a ++ w₂,
      wordIn_append (wordIn_replicate (by simp) e) hw₂, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · rw [Automaton.image_append, hImg1, hImg2]
  · -- AB
    exact ⟨p, hpA, q, hqB, [], wordIn_nil _, by simp, Automaton.image_nil A _⟩
  · -- AI
    rcases H.exit_inter_to_sdiff hpA hqI with ⟨v, hv, w, hw, hLen, hImg⟩
    exact ⟨p, hpA, v, hv, w, hw, by omega, hImg⟩
  · -- BA
    exact ⟨q, hqA, p, hpB, [], wordIn_nil _, by simp, by simp [Finset.pair_comm]⟩
  · -- BB (via H.symm)
    rcases H.symm.split_sdiff_pair hpB hqB hne with ⟨v, hv, w₀, hw₀, f, hf, hImg1⟩
    rcases H.symm.exit_inter_to_sdiff hv hw₀ with ⟨u, hu, w₂, hw₂, hLen2, hImg2⟩
    have hSetEq : ({b, a} : Set α) = {a, b} := Set.pair_comm b a
    rw [hSetEq] at hw₂
    have hInterEq : (movedSet A b ∩ movedSet A a).card = (movedSet A a ∩ movedSet A b).card := by
      rw [Finset.inter_comm]
    rw [hInterEq] at hLen2
    refine ⟨u, hu, v, hv, List.replicate f b ++ w₂,
      wordIn_append (wordIn_replicate (by simp) f) hw₂, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · rw [Automaton.image_append, hImg1, hImg2, Finset.pair_comm]
  · -- BI (via H.symm)
    have hqI' : q ∈ movedSet A b ∩ movedSet A a := by simpa [Finset.inter_comm] using hqI
    rcases H.symm.exit_inter_to_sdiff hpB hqI' with ⟨u, hu, w, hw, hLen, hImg⟩
    have hSetEq : ({b, a} : Set α) = {a, b} := Set.pair_comm b a
    rw [hSetEq] at hw
    have hInterEq : (movedSet A b ∩ movedSet A a).card = (movedSet A a ∩ movedSet A b).card := by
      rw [Finset.inter_comm]
    rw [hInterEq] at hLen
    exact ⟨u, hu, p, hpB, w, hw, by omega, by simpa [Finset.pair_comm] using hImg⟩
  · -- IA
    rcases H.exit_inter_to_sdiff hqA hpI with ⟨v, hv, w, hw, hLen, hImg⟩
    exact ⟨q, hqA, v, hv, w, hw, by omega, by simpa [Finset.pair_comm] using hImg⟩
  · -- IB
    have hpI' : p ∈ movedSet A b ∩ movedSet A a := by simpa [Finset.inter_comm] using hpI
    rcases H.symm.exit_inter_to_sdiff hqB hpI' with ⟨u, hu, w, hw, hLen, hImg⟩
    have hSetEq : ({b, a} : Set α) = {a, b} := Set.pair_comm b a
    rw [hSetEq] at hw
    have hInterEq : (movedSet A b ∩ movedSet A a).card = (movedSet A a ∩ movedSet A b).card := by
      rw [Finset.inter_comm]
    rw [hInterEq] at hLen
    exact ⟨u, hu, q, hqB, w, hw, by omega, by simpa [Finset.pair_comm] using hImg⟩
  · -- II
    rcases H.split_inter_pair hpI hqI hne with ⟨u, hu, w₀, hw₀, e, he, hImg1⟩
    rcases H.exit_inter_to_sdiff hu hw₀ with ⟨v, hv, w₂, hw₂, hLen2, hImg2⟩
    refine ⟨u, hu, v, hv, List.replicate e a ++ w₂,
      wordIn_append (wordIn_replicate (by simp) e) hw₂, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · rw [Automaton.image_append, hImg1, hImg2]

/-- Route a split pair `{u ∈ S_a \ S_b, v ∈ S_b \ S_a}` to `{r₀ ∈ S_a \ S_b, s₀ ∈ S_b}` in
at most `(|S_a| - 1) + (|S_b| - 1) = M + k - 2` steps. -/
lemma TwoCycleSetup.from_split_to_sdiff_and_other {a b : α} (H : TwoCycleSetup A a b)
    {u v r₀ s₀ : Q} (hu : u ∈ movedSet A a \ movedSet A b) (hv : v ∈ movedSet A b \ movedSet A a)
    (hr₀ : r₀ ∈ movedSet A a \ movedSet A b) (hs₀ : s₀ ∈ movedSet A b) :
    ∃ w : List α,
      WordIn ({a, b} : Set α) w ∧
      w.length ≤ (movedSet A a ∪ movedSet A b).card + (movedSet A a ∩ movedSet A b).card - 2 ∧
      A.image ({u, v} : Finset Q) w = {r₀, s₀} := by
  rcases H.hCa.exists_lt_iterStep_eq (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hr₀).1
    with ⟨e, he, hEqR⟩
  rcases H.hCb.exists_lt_iterStep_eq (Finset.mem_sdiff.mp hv).1 hs₀ with ⟨f, hf, hEqS⟩
  let w := List.replicate e a ++ List.replicate f b
  refine ⟨w, wordIn_append (wordIn_replicate (by simp) e) (wordIn_replicate (by simp) f),
    ?_, ?_⟩
  · have hM := H.card_union
    have hLa := H.card_movedSet_a
    have hLb := H.card_movedSet_b
    simp only [w, List.length_append, List.length_replicate]; omega
  · dsimp [w]
    rw [Automaton.image_append, image_pair_eq, eval_replicate, eval_replicate, hEqR,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hv).2 e,
      image_pair_eq, eval_replicate, eval_replicate,
      iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hr₀).2 f, hEqS]

/-- Route a split pair `{u ∈ S_a \ S_b, v ∈ S_b \ S_a}` to `{r, s} ⊆ S_a ∩ S_b` (`r ≠ s`) in
at most `M + k - 3 ≤ 2 M - 4` steps. -/
lemma TwoCycleSetup.from_split_to_inter_inter {a b : α} (H : TwoCycleSetup A a b)
    {u v r s : Q} (hu : u ∈ movedSet A a \ movedSet A b) (hv : v ∈ movedSet A b \ movedSet A a)
    (hr : r ∈ movedSet A a ∩ movedSet A b) (hs : s ∈ movedSet A a ∩ movedSet A b) (hne : r ≠ s) :
    ∃ w : List α,
      WordIn ({a, b} : Set α) w ∧
      w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 4 ∧
      A.image ({u, v} : Finset Q) w = {r, s} := by
  let k := (movedSet A a ∩ movedSet A b).card
  let ma := (movedSet A a \ movedSet A b).card
  let aStart := iterStep A a k H.qa
  have hqaA : H.qa ∈ movedSet A a := (Finset.mem_inter.mp H.hqa).1
  rcases (mem_cycleArc A).mp (H.sdiff_eq_cycleArc ▸ hu) with ⟨iu, hiu, hEqU⟩
  rcases (mem_cycleArc A).mp (H.hArcA ▸ hr) with ⟨ir, hir, hEqR⟩
  rcases (mem_cycleArc A).mp (H.hArcA ▸ hs) with ⟨is, his, hEqS⟩
  have hIdxNe : ir ≠ is := by
    intro hEq; apply hne; rw [← hEqR, ← hEqS, hEq]
  have aux : ∀ {x y : Q} {ix iy : ℕ}, ix < iy → iy < k →
      iterStep A a ix H.qa = x → iterStep A a iy H.qa = y →
      ∃ w : List α, WordIn ({a, b} : Set α) w ∧
        w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 4 ∧
        A.image ({u, v} : Finset Q) w = {x, y} := by
    intro x y ix iy hlt hiy hx hy
    let e₂ := ma - 1 - iu
    let aEnd := iterStep A a (ma - 1) aStart
    have haEndNotB : aEnd ∉ movedSet A b := by
      have hMem : aEnd ∈ movedSet A a \ movedSet A b := by
        rw [H.sdiff_eq_cycleArc]
        exact (mem_cycleArc A).mpr ⟨ma - 1, by have := H.sdiffA_card_pos; omega, rfl⟩
      exact (Finset.mem_sdiff.mp hMem).2
    let s₀ := iterStep A a (iy - ix - 1) H.qa
    have hs₀Mem : s₀ ∈ movedSet A a ∩ movedSet A b := by
      rw [H.hArcA]
      exact (mem_cycleArc A).mpr ⟨iy - ix - 1, by omega, rfl⟩
    rcases H.hCb.exists_lt_iterStep_eq (Finset.mem_sdiff.mp hv).1 (Finset.mem_inter.mp hs₀Mem).2
      with ⟨f₂, hf₂, hEqS₀⟩
    let e₃ := ix + 1
    let w := List.replicate e₂ a ++ List.replicate f₂ b ++ List.replicate e₃ a
    refine ⟨w, wordIn_append
      (wordIn_append (wordIn_replicate (by simp) e₂) (wordIn_replicate (by simp) f₂))
      (wordIn_replicate (by simp) e₃), ?_, ?_⟩
    · have hM := H.card_union
      have hLb := H.card_movedSet_b
      have hmbPos := H.sdiffB_card_pos
      simp only [w, List.length_append, List.length_replicate]; omega
    · dsimp [w]
      rw [Automaton.image_append, Automaton.image_append, image_pair_eq, eval_replicate,
        eval_replicate, ← hEqU, ← iterStep_add]
      have hAddU : e₂ + iu = ma - 1 := by omega
      rw [hAddU, iterStep_eq_self_of_not_mem_movedSet A (Finset.mem_sdiff.mp hv).2 e₂,
        image_pair_eq, eval_replicate, eval_replicate]
      change A.image ({iterStep A b f₂ aEnd, iterStep A b f₂ v} : Finset Q) (List.replicate e₃ a) =
        {x, y}
      rw [iterStep_eq_self_of_not_mem_movedSet A haEndNotB f₂, hEqS₀,
        image_pair_eq, eval_replicate, eval_replicate]
      have hEndToX : iterStep A a e₃ aEnd = x := by
        dsimp [aEnd, aStart, e₃]
        rw [← iterStep_add, ← iterStep_add]
        have hLa := H.card_movedSet_a
        have hmaPos := H.sdiffA_card_pos
        have hSplit : ix + 1 + (ma - 1) + k = ix + (movedSet A a).card := by omega
        rw [hSplit, iterStep_add, H.hCa.iterStep_period H.qa, hx]
      have hS₀ToY : iterStep A a e₃ s₀ = y := by
        dsimp [s₀, e₃]
        rw [← iterStep_add]
        have hSub : ix + 1 + (iy - ix - 1) = iy := by omega
        rw [hSub, hy]
      rw [hEndToX, hS₀ToY]
  rcases lt_or_gt_of_ne hIdxNe with hlt | hgt
  · exact aux hlt his hEqR hEqS
  · rcases aux hgt hir hEqS hEqR with ⟨w, hw, hLen, hImg⟩
    exact ⟨w, hw, hLen, by simpa [Finset.pair_comm] using hImg⟩

/-- Route a split pair `{u ∈ S_a \ S_b, v ∈ S_b \ S_a}` to `{r, s} ⊆ S_a \ S_b` (`r ≠ s`) in
at most `2 M - 4` steps. -/
lemma TwoCycleSetup.from_split_to_sdiff_sdiff {a b : α} (H : TwoCycleSetup A a b)
    {u v r s : Q} (hu : u ∈ movedSet A a \ movedSet A b) (hv : v ∈ movedSet A b \ movedSet A a)
    (hr : r ∈ movedSet A a \ movedSet A b) (hs : s ∈ movedSet A a \ movedSet A b) (hne : r ≠ s) :
    ∃ w : List α,
      WordIn ({a, b} : Set α) w ∧
      w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 4 ∧
      A.image ({u, v} : Finset Q) w = {r, s} := by
  let k := (movedSet A a ∩ movedSet A b).card
  let ma := (movedSet A a \ movedSet A b).card
  let aStart := iterStep A a k H.qa
  rcases (mem_cycleArc A).mp (H.sdiff_eq_cycleArc ▸ hr) with ⟨ir, hir, hEqR⟩
  rcases (mem_cycleArc A).mp (H.sdiff_eq_cycleArc ▸ hs) with ⟨is, his, hEqS⟩
  have hIdxNe : ir ≠ is := by
    intro hEq; apply hne; rw [← hEqR, ← hEqS, hEq]
  have aux : ∀ {x y : Q} {ix iy : ℕ}, ix < iy → iy < ma →
      iterStep A a ix aStart = x → iterStep A a iy aStart = y →
      ∃ w : List α, WordIn ({a, b} : Set α) w ∧
        w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 4 ∧
        A.image ({u, v} : Finset Q) w = {x, y} := by
    intro x y ix iy hlt hiy hx hy
    let r₀ := iterStep A a (iy - ix - 1) aStart
    have hr₀Mem : r₀ ∈ movedSet A a \ movedSet A b := by
      rw [H.sdiff_eq_cycleArc]
      exact (mem_cycleArc A).mpr ⟨iy - ix - 1, by omega, rfl⟩
    let iEnd := iterStep A a (k - 1) H.qa
    have hiEndMem : iEnd ∈ movedSet A b := by
      have hIn : iEnd ∈ movedSet A a ∩ movedSet A b := by
        rw [H.hArcA]
        exact (mem_cycleArc A).mpr ⟨k - 1, by have := H.inter_card_pos; omega, rfl⟩
      exact (Finset.mem_inter.mp hIn).2
    rcases H.from_split_to_sdiff_and_other hu hv hr₀Mem hiEndMem with ⟨w₁, hw₁, hLen1, hImg1⟩
    let e₃ := ix + 1
    refine ⟨w₁ ++ List.replicate e₃ a,
      wordIn_append hw₁ (wordIn_replicate (by simp) e₃), ?_, ?_⟩
    · have hM := H.card_union
      have hmbPos := H.sdiffB_card_pos
      simp only [List.length_append, List.length_replicate]; omega
    · rw [Automaton.image_append, hImg1, image_pair_eq, eval_replicate, eval_replicate]
      have hR₀ToY : iterStep A a e₃ r₀ = y := by
        dsimp [r₀, e₃]
        rw [← iterStep_add]
        have hSub : ix + 1 + (iy - ix - 1) = iy := by omega
        rw [hSub, hy]
      have hIEndToX : iterStep A a e₃ iEnd = x := by
        dsimp [iEnd, aStart, e₃]
        rw [← iterStep_add]
        have hkPos := H.inter_card_pos
        have hSub : ix + 1 + (k - 1) = ix + k := by omega
        rw [hSub, iterStep_add, hx]
      rw [hR₀ToY, hIEndToX, Finset.pair_comm]
  rcases lt_or_gt_of_ne hIdxNe with hlt | hgt
  · exact aux hlt his hEqR hEqS
  · rcases aux hgt hir hEqS hEqR with ⟨w, hw, hLen, hImg⟩
    exact ⟨w, hw, hLen, by simpa [Finset.pair_comm] using hImg⟩

/-- **Step 2 (`from_split_pair_le`)**: Any split pair `{u ∈ S_a \ S_b, v ∈ S_b \ S_a}` reaches
any target pair `{r, s} ⊆ S_a ∪ S_b` (`r ≠ s`) in at most `2 M - 4` letters over `{a, b}`. -/
lemma TwoCycleSetup.from_split_pair_le {a b : α} (H : TwoCycleSetup A a b)
    {u v r s : Q} (hu : u ∈ movedSet A a \ movedSet A b) (hv : v ∈ movedSet A b \ movedSet A a)
    (hr : r ∈ movedSet A a ∪ movedSet A b) (hs : s ∈ movedSet A a ∪ movedSet A b)
    (hne : r ≠ s) :
    ∃ w : List α,
      WordIn ({a, b} : Set α) w ∧
      w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 4 ∧
      A.image ({u, v} : Finset Q) w = {r, s} := by
  have hM := H.card_union
  have hmaPos := H.sdiffA_card_pos
  have hmbPos := H.sdiffB_card_pos
  have partition_mem : ∀ x ∈ movedSet A a ∪ movedSet A b,
      x ∈ movedSet A a \ movedSet A b ∨
      x ∈ movedSet A b \ movedSet A a ∨
      x ∈ movedSet A a ∩ movedSet A b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · by_cases hxB' : x ∈ movedSet A b
      · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hxA, hxB'⟩))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxB'⟩)
    · by_cases hxA' : x ∈ movedSet A a
      · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hxA', hxB⟩))
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxB, hxA'⟩))
  have symm_other : ∀ {r₀ s₀ : Q},
      r₀ ∈ movedSet A b \ movedSet A a → s₀ ∈ movedSet A a →
      ∃ w : List α, WordIn ({a, b} : Set α) w ∧
        w.length ≤ 2 * (movedSet A a ∪ movedSet A b).card - 4 ∧
        A.image ({u, v} : Finset Q) w = {r₀, s₀} := by
    intro r₀ s₀ hr₀ hs₀
    rcases H.symm.from_split_to_sdiff_and_other hv hu hr₀ hs₀ with ⟨w, hw, hLen, hImg⟩
    have hSetEq : ({b, a} : Set α) = {a, b} := Set.pair_comm b a
    rw [hSetEq] at hw
    have hU : movedSet A b ∪ movedSet A a = movedSet A a ∪ movedSet A b := Finset.union_comm _ _
    have hI : movedSet A b ∩ movedSet A a = movedSet A a ∩ movedSet A b := Finset.inter_comm _ _
    rw [hU, hI] at hLen
    exact ⟨w, hw, by omega, by simpa [Finset.pair_comm] using hImg⟩
  rcases partition_mem r hr with hrA | hrB | hrI <;>
    rcases partition_mem s hs with hsA | hsB | hsI
  · exact H.from_split_to_sdiff_sdiff hu hv hrA hsA hne
  · rcases H.from_split_to_sdiff_and_other hu hv hrA (Finset.mem_sdiff.mp hsB).1
      with ⟨w, hw, hLen, hImg⟩
    exact ⟨w, hw, by omega, hImg⟩
  · rcases H.from_split_to_sdiff_and_other hu hv hrA (Finset.mem_inter.mp hsI).2
      with ⟨w, hw, hLen, hImg⟩
    exact ⟨w, hw, by omega, hImg⟩
  · rcases H.from_split_to_sdiff_and_other hu hv hsA (Finset.mem_sdiff.mp hrB).1
      with ⟨w, hw, hLen, hImg⟩
    exact ⟨w, hw, by omega, by simpa [Finset.pair_comm] using hImg⟩
  · rcases H.symm.from_split_to_sdiff_sdiff hv hu hrB hsB hne with ⟨w, hw, hLen, hImg⟩
    have hSetEq : ({b, a} : Set α) = {a, b} := Set.pair_comm b a
    rw [hSetEq] at hw
    have hU : movedSet A b ∪ movedSet A a = movedSet A a ∪ movedSet A b := Finset.union_comm _ _
    rw [hU] at hLen
    exact ⟨w, hw, hLen, by simpa [Finset.pair_comm] using hImg⟩
  · exact symm_other hrB (Finset.mem_inter.mp hsI).1
  · rcases H.from_split_to_sdiff_and_other hu hv hsA (Finset.mem_inter.mp hrI).2
      with ⟨w, hw, hLen, hImg⟩
    exact ⟨w, hw, by omega, by simpa [Finset.pair_comm] using hImg⟩
  · rcases symm_other hsB (Finset.mem_inter.mp hrI).1 with ⟨w, hw, hLen, hImg⟩
    exact ⟨w, hw, hLen, by simpa [Finset.pair_comm] using hImg⟩
  · exact H.from_split_to_inter_inter hu hv hrI hsI hne

/-- **Two-Cycle Pair Routing (`4 M - 9` Bound)**: On `U = S_a ∪ S_b` of cardinality `M`,
every pair `{p, q} ⊆ U` (`p ≠ q`) reaches every pair `{r, s} ⊆ U` (`r ≠ s`) by a word over
`{a, b}` of length at most `4 M - 9`. -/
theorem TwoCycleSetup.pair_routing {a b : α} (H : TwoCycleSetup A a b)
    {p q r s : Q}
    (hp : p ∈ movedSet A a ∪ movedSet A b) (hq : q ∈ movedSet A a ∪ movedSet A b) (hpq : p ≠ q)
    (hr : r ∈ movedSet A a ∪ movedSet A b) (hs : s ∈ movedSet A a ∪ movedSet A b) (hrs : r ≠ s) :
    ∃ w : List α,
      WordIn ({a, b} : Set α) w ∧
      w.length ≤ 4 * (movedSet A a ∪ movedSet A b).card - 9 ∧
      A.image ({p, q} : Finset Q) w = {r, s} := by
  rcases H.split_pair_le hp hq hpq with ⟨u, hu, v, hv, w₁, hw₁, hLen1, hImg1⟩
  rcases H.from_split_pair_le hu hv hr hs hrs with ⟨w₂, hw₂, hLen2, hImg2⟩
  have hM := H.card_union
  have hk := H.inter_card_pos
  have hma := H.sdiffA_card_pos
  have hmb := H.sdiffB_card_pos
  refine ⟨w₁ ++ w₂, wordIn_append hw₁ hw₂, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · rw [Automaton.image_append, hImg1, hImg2]

end TwoCycleGadget

end TruthMines.Results.CoincidingCyclesReset
