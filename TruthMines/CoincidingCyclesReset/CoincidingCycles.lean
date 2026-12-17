import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate
import TruthMines.CernyCubicResetBound.AutomataAndCorank

/-!
# Automata with Coinciding Cycles and Permutation-Inversion Duality

Formalization of Volkov's Class D5 (*automata with coinciding cycles*,
M. V. Volkov, `arXiv:2508.15655`, Item D5, pp. 19–20; J. Ruszil, DLT 2023,
`doi:10.1007/978-3-031-33264-7_17`), single-cycle orbit and contiguous-arc
calculus, and closure of coinciding-cycle subalphabets under letterwise
permutation inversion.
-/

namespace TruthMines.CoincidingCyclesReset

open Finset TruthMines.CernyCubicResetBound

section CycleModel

variable {Q α : Type*} (A : Automaton Q α)

/-- Single-letter iteration `(q ↦ A.step q a)^[k] q₀`. -/
def iterStep (a : α) (k : ℕ) (q : Q) : Q :=
  (fun x => A.step x a)^[k] q

@[simp]
lemma iterStep_zero (a : α) (q : Q) : iterStep A a 0 q = q := rfl

lemma iterStep_succ (a : α) (k : ℕ) (q : Q) :
    iterStep A a (k + 1) q = A.step (iterStep A a k q) a :=
  Function.iterate_succ_apply' (fun x => A.step x a) k q

lemma iterStep_succ_left (a : α) (k : ℕ) (q : Q) :
    iterStep A a (k + 1) q = iterStep A a k (A.step q a) :=
  Function.iterate_succ_apply (fun x => A.step x a) k q

lemma iterStep_add (a : α) (j k : ℕ) (q : Q) :
    iterStep A a (j + k) q = iterStep A a j (iterStep A a k q) :=
  Function.iterate_add_apply (fun x => A.step x a) j k q

lemma eval_replicate (a : α) (k : ℕ) (q : Q) :
    A.eval q (List.replicate k a) = iterStep A a k q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, Automaton.eval_cons, ih, iterStep_succ_left]

lemma iterStep_mul_period {a : α} {m : ℕ} {q : Q}
    (hPer : iterStep A a m q = q) (t : ℕ) :
    iterStep A a (m * t) q = q := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterStep_add, ih, hPer]

lemma iterStep_mod_of_period {a : α} {m : ℕ} {q : Q} (hm : 0 < m)
    (hPer : iterStep A a m q = q) (k : ℕ) :
    iterStep A a k q = iterStep A a (k % m) q := by
  have _ := hm
  have hDiv : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
  conv_lhs => rw [hDiv]
  rw [iterStep_add, iterStep_mul_period A hPer (k / m)]

/-- A word uses only letters from `Γ`. -/
def WordIn (Γ : Set α) (w : List α) : Prop :=
  ∀ c ∈ w, c ∈ Γ

lemma wordIn_nil (Γ : Set α) : WordIn Γ [] := by
  intro _ h; cases h

lemma wordIn_singleton {Γ : Set α} {a : α} (ha : a ∈ Γ) : WordIn Γ [a] := by
  intro c hc
  rcases List.mem_singleton.mp hc with rfl
  exact ha

lemma wordIn_replicate {Γ : Set α} {a : α} (ha : a ∈ Γ) (k : ℕ) :
    WordIn Γ (List.replicate k a) := by
  intro c hc
  exact (List.eq_of_mem_replicate hc) ▸ ha

lemma wordIn_append {Γ : Set α} {u v : List α} (hu : WordIn Γ u) (hv : WordIn Γ v) :
    WordIn Γ (u ++ v) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hu c h
  · exact hv c h

lemma wordIn_reverse {Γ : Set α} {w : List α} (hw : WordIn Γ w) :
    WordIn Γ w.reverse := by
  intro c hc
  exact hw c (List.mem_reverse.mp hc)

/-- Contiguous arc `{q₀, q₀ · a, …, q₀ · a^{k - 1}}` of length `k` along `a`. -/
def cycleArc [DecidableEq Q] (a : α) (q₀ : Q) (k : ℕ) : Finset Q :=
  (Finset.range k).image (fun i => iterStep A a i q₀)

@[simp]
lemma mem_cycleArc [DecidableEq Q] {a : α} {q₀ : Q} {k : ℕ} {x : Q} :
    x ∈ cycleArc A a q₀ k ↔ ∃ i < k, iterStep A a i q₀ = x := by
  simp [cycleArc]

lemma card_cycleArc_le [DecidableEq Q] (a : α) (q₀ : Q) (k : ℕ) :
    (cycleArc A a q₀ k).card ≤ k := by
  unfold cycleArc
  exact Finset.card_image_le.trans (by simp)

/-- The moved set `S_a = {q ∈ Q | A.step q a ≠ q}` of letter `a`. -/
def movedSet [Fintype Q] [DecidableEq Q] (a : α) : Finset Q :=
  Finset.univ.filter (fun q => A.step q a ≠ q)

@[simp]
lemma mem_movedSet [Fintype Q] [DecidableEq Q] {a : α} {q : Q} :
    q ∈ movedSet A a ↔ A.step q a ≠ q := by
  simp [movedSet]

lemma step_eq_self_of_not_mem_movedSet [Fintype Q] [DecidableEq Q]
    {a : α} {q : Q} (hq : q ∉ movedSet A a) :
    A.step q a = q := by
  by_contra hNe
  exact hq ((mem_movedSet A).mpr hNe)

lemma iterStep_eq_self_of_not_mem_movedSet [Fintype Q] [DecidableEq Q]
    {a : α} {q : Q} (hq : q ∉ movedSet A a) (k : ℕ) :
    iterStep A a k q = q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterStep_succ, ih, step_eq_self_of_not_mem_movedSet A hq]

/-- `a` acts as a single cyclic permutation on its non-singleton moved set `movedSet A a`
and fixes all states outside `movedSet A a`. -/
def IsSingleCycle [Fintype Q] [DecidableEq Q] (a : α) : Prop :=
  2 ≤ (movedSet A a).card ∧
  ∃ q₀ ∈ movedSet A a,
    cycleArc A a q₀ (movedSet A a).card = movedSet A a ∧
    iterStep A a (movedSet A a).card q₀ = q₀

/-- An automaton with coinciding cycles (`Volkov, arXiv:2508.15655, Item D5`):
1. Every `a ∈ Γ` acts as a cyclic permutation on a non-singleton subset `S_a = movedSet A a`
   and fixes all states in `Q \ S_a`.
2. Whenever `a, b ∈ Γ` have `k = |S_a ∩ S_b| > 0`, `S_a ∩ S_b` is a contiguous arc of length `k`
   along `a` and a contiguous arc of length `k` along `b`.
3. The subautomaton `⟨Q, Γ⟩` is strongly connected. -/
structure HasCoincidingCycles [Fintype Q] [DecidableEq Q] (Γ : Set α) : Prop where
  singleCycle : ∀ a ∈ Γ, IsSingleCycle A a
  coincide :
    ∀ a ∈ Γ, ∀ b ∈ Γ,
      0 < (movedSet A a ∩ movedSet A b).card →
        (∃ qa ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A a qa (movedSet A a ∩ movedSet A b).card) ∧
        (∃ qb ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A b qb (movedSet A a ∩ movedSet A b).card)
  stronglyConnected :
    ∀ src dst : Q, ∃ w : List α, WordIn Γ w ∧ A.eval src w = dst

end CycleModel

section SingleCycleProperties

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

lemma IsSingleCycle.two_le {a : α} (hC : IsSingleCycle A a) :
    2 ≤ (movedSet A a).card := hC.1

lemma IsSingleCycle.card_pos {a : α} (hC : IsSingleCycle A a) :
    0 < (movedSet A a).card := by
  have h := hC.two_le; omega

lemma IsSingleCycle.iterStep_mem_of_mem {a : α} (hC : IsSingleCycle A a)
    {q : Q} (hq : q ∈ movedSet A a) (k : ℕ) :
    iterStep A a k q ∈ movedSet A a := by
  rcases hC with ⟨hTwo, q₀, _, hArc, hPer⟩
  have hm : 0 < (movedSet A a).card := by omega
  rw [← hArc] at hq ⊢
  rcases (mem_cycleArc A).mp hq with ⟨i, _, rfl⟩
  rw [← iterStep_add, iterStep_mod_of_period A hm hPer (k + i)]
  exact (mem_cycleArc A).mpr ⟨(k + i) % (movedSet A a).card, Nat.mod_lt _ hm, rfl⟩

lemma IsSingleCycle.step_mem_of_mem {a : α} (hC : IsSingleCycle A a)
    {q : Q} (hq : q ∈ movedSet A a) :
    A.step q a ∈ movedSet A a := by
  simpa [iterStep_succ] using hC.iterStep_mem_of_mem hq 1

lemma IsSingleCycle.iterStep_period {a : α} (hC : IsSingleCycle A a) (q : Q) :
    iterStep A a (movedSet A a).card q = q := by
  by_cases hq : q ∈ movedSet A a
  · rcases hC with ⟨_, q₀, _, hArc, hPer⟩
    rw [← hArc] at hq
    rcases (mem_cycleArc A).mp hq with ⟨i, _, rfl⟩
    rw [← iterStep_add, Nat.add_comm, iterStep_add, hPer]
  · exact iterStep_eq_self_of_not_mem_movedSet A hq _

lemma IsSingleCycle.iterStep_mod {a : α} (hC : IsSingleCycle A a) (k : ℕ) (q : Q) :
    iterStep A a k q = iterStep A a (k % (movedSet A a).card) q :=
  iterStep_mod_of_period A hC.card_pos (hC.iterStep_period q) k

lemma IsSingleCycle.exists_lt_iterStep_eq {a : α} (hC : IsSingleCycle A a)
    {q r : Q} (hq : q ∈ movedSet A a) (hr : r ∈ movedSet A a) :
    ∃ i < (movedSet A a).card, iterStep A a i q = r := by
  rcases hC with ⟨hTwo, q₀, _, hArc, hPer⟩
  have hm : 0 < (movedSet A a).card := by omega
  rw [← hArc] at hq hr
  rcases (mem_cycleArc A).mp hq with ⟨iq, hiq, rfl⟩
  rcases (mem_cycleArc A).mp hr with ⟨ir, hir, rfl⟩
  let shift := (ir + (movedSet A a).card - iq) % (movedSet A a).card
  refine ⟨shift, Nat.mod_lt _ hm, ?_⟩
  rw [← iterStep_add, iterStep_mod_of_period A hm hPer (shift + iq)]
  have hMod : (shift + iq) % (movedSet A a).card = ir := by
    dsimp [shift]
    rw [Nat.mod_add_mod]
    have hEq : ir + (movedSet A a).card - iq + iq = ir + (movedSet A a).card := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hir]
  rw [hMod]

lemma IsSingleCycle.cycleArc_eq_movedSet {a : α} (hC : IsSingleCycle A a)
    {q : Q} (hq : q ∈ movedSet A a) :
    cycleArc A a q (movedSet A a).card = movedSet A a := by
  ext r
  constructor
  · intro hr
    rcases (mem_cycleArc A).mp hr with ⟨i, _, rfl⟩
    exact hC.iterStep_mem_of_mem hq i
  · intro hr
    rcases hC.exists_lt_iterStep_eq hq hr with ⟨i, hi, hEq⟩
    exact (mem_cycleArc A).mpr ⟨i, hi, hEq⟩

lemma IsSingleCycle.injOn_iterStep {a : α} (hC : IsSingleCycle A a)
    {q : Q} (hq : q ∈ movedSet A a) :
    ∀ {i j : ℕ}, i < (movedSet A a).card → j < (movedSet A a).card →
      iterStep A a i q = iterStep A a j q → i = j := by
  have hCardEq :
      ((Finset.range (movedSet A a).card).image (fun i => iterStep A a i q)).card =
        (Finset.range (movedSet A a).card).card := by
    have hArc := hC.cycleArc_eq_movedSet hq
    simpa [cycleArc] using congrArg Finset.card hArc
  have hInj := Finset.card_image_iff.mp hCardEq
  intro i j hi hj hEq
  exact hInj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hEq

/-- Equivalence between `IsSingleCycle` and Volkov's subset-quantified cyclic permutation
formulation (`arXiv:2508.15655`, Item D5, condition 1). -/
lemma isSingleCycle_iff_exists_finset (A : Automaton Q α) (a : α) :
    IsSingleCycle A a ↔
      ∃ S : Finset Q, 2 ≤ S.card ∧
        (∀ q, q ∉ S → A.step q a = q) ∧
        ∃ q₀ ∈ S, cycleArc A a q₀ S.card = S ∧ iterStep A a S.card q₀ = q₀ := by
  constructor
  · intro hC
    rcases hC with ⟨hTwo, q₀, hq₀, hArc, hPer⟩
    exact ⟨movedSet A a, hTwo, fun _ hq => step_eq_self_of_not_mem_movedSet A hq,
      q₀, hq₀, hArc, hPer⟩
  · rintro ⟨S, hTwo, hFix, q₀, hq₀, hArc, hPer⟩
    have hEqS : S = movedSet A a := by
      ext q
      constructor
      · intro hq
        rw [mem_movedSet]
        intro hStepEq
        rw [← hArc] at hq
        rcases (mem_cycleArc A).mp hq with ⟨i, hi, rfl⟩
        have hNext : iterStep A a (i + 1) q₀ = iterStep A a i q₀ := by
          rw [iterStep_succ, hStepEq]
        have hm : 0 < S.card := by omega
        have hModEq : iterStep A a ((i + 1) % S.card) q₀ = iterStep A a i q₀ := by
          rw [← iterStep_mod_of_period A hm hPer (i + 1), hNext]
        have hCardImg :
            ((Finset.range S.card).image (fun t => iterStep A a t q₀)).card =
              (Finset.range S.card).card := by
          simpa [cycleArc] using congrArg Finset.card hArc
        have hInj := Finset.card_image_iff.mp hCardImg
        have hIdxEq : (i + 1) % S.card = i :=
          hInj (Finset.mem_range.mpr (Nat.mod_lt _ hm)) (Finset.mem_range.mpr hi) hModEq
        by_cases hWrap : i + 1 < S.card
        · rw [Nat.mod_eq_of_lt hWrap] at hIdxEq; omega
        · have hTop : i + 1 = S.card := by omega
          rw [hTop, Nat.mod_self] at hIdxEq; omega
      · intro hq
        by_contra hNotS
        exact ((mem_movedSet A).mp hq) (hFix q hNotS)
    subst hEqS
    exact ⟨hTwo, q₀, hq₀, hArc, hPer⟩

/-- Letterwise inverse transition automaton: for any single-cycle letter `a`, `invAutomaton`
inverts `A.step · a` constructively via `(movedSet A a).card - 1` iterations. -/
def invAutomaton (A : Automaton Q α) : Automaton Q α where
  step q a :=
    if q ∈ movedSet A a then iterStep A a ((movedSet A a).card - 1) q else q

lemma invAutomaton_step_step {a : α} (hC : IsSingleCycle A a) (q : Q) :
    (invAutomaton A).step (A.step q a) a = q := by
  dsimp [invAutomaton]
  by_cases hq : q ∈ movedSet A a
  · have hStepMem : A.step q a ∈ movedSet A a := hC.step_mem_of_mem hq
    simp only [hStepMem, ↓reduceIte, ← iterStep_succ_left]
    have hm : (movedSet A a).card - 1 + 1 = (movedSet A a).card := by
      have := hC.two_le; omega
    rw [hm, hC.iterStep_period q]
  · have hEq : A.step q a = q := step_eq_self_of_not_mem_movedSet A hq
    simp [hEq, hq]

lemma step_invAutomaton_step {a : α} (hC : IsSingleCycle A a) (q : Q) :
    A.step ((invAutomaton A).step q a) a = q := by
  dsimp [invAutomaton]
  by_cases hq : q ∈ movedSet A a
  · simp only [hq, ↓reduceIte, ← iterStep_succ]
    have hm : (movedSet A a).card - 1 + 1 = (movedSet A a).card := by
      have := hC.two_le; omega
    rw [hm, hC.iterStep_period q]
  · simp [hq, step_eq_self_of_not_mem_movedSet A hq]

lemma IsSingleCycle.bijective_step {a : α} (hC : IsSingleCycle A a) :
    Function.Bijective (fun q => A.step q a) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun q => (invAutomaton A).step q a, ?_, ?_⟩
  · exact invAutomaton_step_step hC
  · exact step_invAutomaton_step hC

lemma eval_invAutomaton_reverse {w : List α} (hw : ∀ c ∈ w, IsSingleCycle A c) (q : Q) :
    A.eval ((invAutomaton A).eval q w) w.reverse = q := by
  induction w generalizing q with
  | nil => rfl
  | cons c rest ih =>
      have hc : IsSingleCycle A c := hw c List.mem_cons_self
      have hRest : ∀ d ∈ rest, IsSingleCycle A d :=
        fun d hd => hw d (List.mem_cons_of_mem c hd)
      simp only [List.reverse_cons, Automaton.eval_cons, Automaton.eval_append]
      rw [ih hRest, Automaton.eval_nil, step_invAutomaton_step hc]

lemma invAutomaton_eval_reverse {w : List α} (hw : ∀ c ∈ w, IsSingleCycle A c) (q : Q) :
    (invAutomaton A).eval (A.eval q w) w.reverse = q := by
  induction w generalizing q with
  | nil => rfl
  | cons c rest ih =>
      have hc : IsSingleCycle A c := hw c List.mem_cons_self
      have hRest : ∀ d ∈ rest, IsSingleCycle A d :=
        fun d hd => hw d (List.mem_cons_of_mem c hd)
      simp only [List.reverse_cons, Automaton.eval_cons, Automaton.eval_append]
      rw [ih hRest, Automaton.eval_nil, invAutomaton_step_step hc]

lemma bijective_eval_of_singleCycle {w : List α} (hw : ∀ c ∈ w, IsSingleCycle A c) :
    Function.Bijective (fun q => A.eval q w) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun q => (invAutomaton A).eval q w.reverse, ?_, ?_⟩
  · exact invAutomaton_eval_reverse hw
  · intro q
    have hRev : ∀ c ∈ w.reverse, IsSingleCycle A c :=
      fun c hc => hw c (List.mem_reverse.mp hc)
    simpa using eval_invAutomaton_reverse hRev q

lemma card_image_eq_of_singleCycle (S : Finset Q) {w : List α}
    (hw : ∀ c ∈ w, IsSingleCycle A c) :
    (A.image S w).card = S.card :=
  Finset.card_image_of_injective S (bijective_eval_of_singleCycle hw).1

lemma image_invAutomaton_reverse (S : Finset Q) {w : List α}
    (hw : ∀ c ∈ w, IsSingleCycle A c) :
    A.image ((invAutomaton A).image S w) w.reverse = S := by
  ext q
  simp only [Automaton.mem_image]
  constructor
  · rintro ⟨mid, ⟨src, hSrc, rfl⟩, rfl⟩
    rwa [eval_invAutomaton_reverse hw]
  · intro hq
    exact ⟨(invAutomaton A).eval q w, ⟨q, hq, rfl⟩, eval_invAutomaton_reverse hw q⟩

lemma movedSet_invAutomaton {a : α} (hC : IsSingleCycle A a) :
    movedSet (invAutomaton A) a = movedSet A a := by
  ext q
  simp only [mem_movedSet]
  constructor
  · intro hNe
    by_contra hNot
    have hFix : (invAutomaton A).step q a = q := by simp [invAutomaton, hNot]
    exact hNe hFix
  · intro hMem hEq
    have hBack := congrArg (fun x => A.step x a) hEq
    rw [step_invAutomaton_step hC] at hBack
    exact hMem hBack.symm

lemma invAutomaton_iterStep_sub {a : α} (hC : IsSingleCycle A a) (q : Q) :
    ∀ {k i : ℕ}, i ≤ k →
      iterStep (invAutomaton A) a i (iterStep A a k q) = iterStep A a (k - i) q := by
  intro k i hik
  induction i with
  | zero => simp
  | succ i ih =>
      have hi : i ≤ k := Nat.le_of_succ_le hik
      rw [iterStep_succ, ih hi]
      have hPos : k - i = (k - (i + 1)) + 1 := by omega
      rw [hPos, iterStep_succ, invAutomaton_step_step hC]

lemma invAutomaton_cycleArc_eq {a : α} (hC : IsSingleCycle A a) (q : Q)
    {k : ℕ} (hk : 0 < k) :
    cycleArc (invAutomaton A) a (iterStep A a (k - 1) q) k = cycleArc A a q k := by
  ext x
  simp only [mem_cycleArc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hLe : i ≤ k - 1 := by omega
    rw [invAutomaton_iterStep_sub hC q hLe]
    exact ⟨k - 1 - i, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨k - 1 - j, by omega, ?_⟩
    have hLe : k - 1 - j ≤ k - 1 := by omega
    rw [invAutomaton_iterStep_sub hC q hLe]
    have hSub : k - 1 - (k - 1 - j) = j := by omega
    rw [hSub]

lemma IsSingleCycle.invAutomaton {a : α} (hC : IsSingleCycle A a) :
    IsSingleCycle (invAutomaton A) a := by
  have hMoved := movedSet_invAutomaton hC
  rcases hC with ⟨hTwo, q₀, hq₀, hArc, hPer⟩
  have hC' : IsSingleCycle A a := ⟨hTwo, q₀, hq₀, hArc, hPer⟩
  let m := (movedSet A a).card
  have hm : 0 < m := by omega
  let q₁ := iterStep A a (m - 1) q₀
  have hq₁ : q₁ ∈ movedSet A a := hC'.iterStep_mem_of_mem hq₀ (m - 1)
  refine ⟨by simpa [hMoved] using hTwo, q₁, by simpa [hMoved] using hq₁, ?_, ?_⟩
  · rw [hMoved, invAutomaton_cycleArc_eq hC' q₀ hm, hArc]
  · rw [hMoved]
    have hEq : q₁ = iterStep A a (m + (m - 1)) q₀ := by
      have hPer₁ := (hC'.iterStep_period q₁).symm
      simpa [q₁, iterStep_add] using hPer₁
    conv_lhs => rw [hEq]
    have hLe : m ≤ m + (m - 1) := by omega
    rw [invAutomaton_iterStep_sub hC' q₀ hLe]
    have hSub : m + (m - 1) - m = m - 1 := by omega
    rw [hSub]

lemma HasCoincidingCycles.invAutomaton {Γ : Set α} (hCC : HasCoincidingCycles A Γ) :
    HasCoincidingCycles (invAutomaton A) Γ := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact (hCC.singleCycle a ha).invAutomaton
  · intro a ha b hb hInterPos
    have hCa := hCC.singleCycle a ha
    have hCb := hCC.singleCycle b hb
    have hMa := movedSet_invAutomaton hCa
    have hMb := movedSet_invAutomaton hCb
    rw [hMa, hMb] at hInterPos ⊢
    rcases hCC.coincide a ha b hb hInterPos with ⟨⟨qa, _, hArcA⟩, ⟨qb, _, hArcB⟩⟩
    let k := (movedSet A a ∩ movedSet A b).card
    refine ⟨⟨iterStep A a (k - 1) qa, ?_, ?_⟩, ⟨iterStep A b (k - 1) qb, ?_, ?_⟩⟩
    · rw [hArcA]
      exact (mem_cycleArc A).mpr ⟨k - 1, by omega, rfl⟩
    · rw [invAutomaton_cycleArc_eq hCa qa hInterPos, ← hArcA]
    · rw [hArcB]
      exact (mem_cycleArc A).mpr ⟨k - 1, by omega, rfl⟩
    · rw [invAutomaton_cycleArc_eq hCb qb hInterPos, ← hArcB]
  · intro src dst
    rcases hCC.stronglyConnected dst src with ⟨w, hw, hEval⟩
    refine ⟨w.reverse, wordIn_reverse hw, ?_⟩
    have hSingle : ∀ c ∈ w, IsSingleCycle A c := fun c hc => hCC.singleCycle c (hw c hc)
    rw [← hEval, invAutomaton_eval_reverse hSingle]

end SingleCycleProperties

end TruthMines.CoincidingCyclesReset
