/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Distributed.CausalTimeAndSnapshots.HappenedBefore
public import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.CausalTimeAndSnapshots

/-!
# Mattern–Fidge Vector Clocks and Charron-Bost's Dimension Lower Bound

This module formalizes vector time and its exact dimension optimality in asynchronous
message-passing systems following Fidge (1988), Mattern (1988/1989), Charron-Bost (1991),
Lynch (*Distributed Algorithms*, Ch. 18), and Raynal (*Distributed Algorithms for
Message-Passing Systems*, Ch. 7):

* **`Execution.vectorClock`**: the Mattern–Fidge vector clock `E.Event → (P → ℕ)`, defined as
  the frontier of each event's reflexive causal past and proved identical to the operational
  recursive Mattern–Fidge clock algorithm (`vectorClockRec`, `vectorClock_eq_recursive`).
* **Exact Causality Characterization** (`happenedBefore_iff_vectorClock_lt`,
  `happenedBeforeEq_iff_vectorClock_le`, `happenedBefore_iff_self_coord_le`):
  `e ≺ e' ↔ vectorClock e < vectorClock e'` (both soundness and completeness) and Mattern's
  `O(1)` self-coordinate test.
* **Concurrency Characterization** (`concurrent_iff_vectorClock_incomparable`):
  `Concurrent e e' ↔ ¬ vectorClock e ≤ vectorClock e' ∧ ¬ vectorClock e' ≤ vectorClock e`.
* **Charron-Bost's Dimension Lower Bound Theorem (1991)** (`charronBostExecution`,
  `charronBost_crown`, `charronBost_lower_bound`, `vectorClock_dimension_tight`):
  for every `n ≥ 1`, an explicit `n`-process message-passing execution whose happened-before
  poset contains the standard `n`-crown (`a_i ≺ b_j ↔ i ≠ j` for `n ≥ 2`), proving that no
  map `Event → (Fin k → ℕ)` with `k < n` can characterize `HappenedBefore` via pointwise `<`.

## References

* C. J. Fidge, *Timestamps in Message-Passing Systems That Preserve the Partial Ordering*,
  Proceedings of the 11th Australian Computer Science Conference, 1988, pp. 56–66.
* F. Mattern, *Virtual Time and Global States of Distributed Systems*,
  in Parallel and Distributed Algorithms, North-Holland, 1989, pp. 215–226.
* B. Charron-Bost, *Concerning the Size of Logical Clocks in Distributed Systems*,
  Information Processing Letters 39(1), 1991, pp. 11–16.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 18.
* M. Raynal, *Distributed Algorithms for Message-Passing Systems*, Springer, 2013, Chapter 7.
-/

namespace Execution

variable {P : Type*} (E : Execution P)

/-! ### Mattern–Fidge Vector Clocks (Fidge 1988; Mattern 1988/1989) -/

/-- The Mattern–Fidge vector clock of event `e`: component `q` counts the number of events at
process `q` in the reflexive causal past `{x | x ⪯ e}`. -/
noncomputable def vectorClock (e : E.Event) : P → ℕ :=
  (ConsistentCut.causalPastCut E e).frontier

theorem vectorClock_le_numEvents (e : E.Event) (q : P) :
    E.vectorClock e q ≤ E.numEvents q :=
  (ConsistentCut.causalPastCut E e).frontier_le_numEvents q

/-- Fundamental coordinate characterization: `i < vectorClock e q ↔ ⟨q, i⟩ ⪯ e`. -/
theorem lt_vectorClock_iff (e : E.Event) (q : P) (i : Fin (E.numEvents q)) :
    i.val < E.vectorClock e q ↔ E.HappenedBeforeEq ⟨q, i⟩ e :=
  ((ConsistentCut.causalPastCut E e).mem_iff_lt_frontier q i).symm

/-- On its own process coordinate, `vectorClock ⟨p, k⟩ p = k + 1`. -/
theorem vectorClock_self (p : P) (k : Fin (E.numEvents p)) :
    E.vectorClock ⟨p, k⟩ p = k.val + 1 := by
  apply le_antisymm
  · by_contra hnot
    have hlt : k.val + 1 < E.vectorClock ⟨p, k⟩ p := not_le.mp hnot
    have hbound : k.val + 1 < E.numEvents p :=
      lt_of_lt_of_le hlt (E.vectorClock_le_numEvents ⟨p, k⟩ p)
    let i : Fin (E.numEvents p) := ⟨k.val + 1, hbound⟩
    have hle := (E.happenedBeforeEq_same_proc_iff p i k).mp ((E.lt_vectorClock_iff ⟨p, k⟩ p i).mp hlt)
    exact Nat.not_succ_le_self k.val hle
  · have hlt : k.val < E.vectorClock ⟨p, k⟩ p :=
      (E.lt_vectorClock_iff ⟨p, k⟩ p k).mpr (E.happenedBeforeEq_refl ⟨p, k⟩)
    omega

/-- **Exact Reflexive Causality Characterization** (Fidge 1988; Mattern 1989):
`e ⪯ e' ↔ vectorClock e ≤ vectorClock e'` (componentwise). -/
theorem happenedBeforeEq_iff_vectorClock_le (e e' : E.Event) :
    E.HappenedBeforeEq e e' ↔ E.vectorClock e ≤ E.vectorClock e' := by
  constructor
  · intro h q
    have hcut : ConsistentCut.causalPastCut E e ≤ ConsistentCut.causalPastCut E e' :=
      fun _ hx => E.happenedBeforeEq_trans hx h
    exact ConsistentCut.le_iff_frontier_le.mp hcut q
  · intro hle
    rcases e with ⟨p, k⟩
    have hk : k.val < E.vectorClock e' p := by
      have hself : E.vectorClock ⟨p, k⟩ p = k.val + 1 := E.vectorClock_self p k
      have hle_p : E.vectorClock ⟨p, k⟩ p ≤ E.vectorClock e' p := hle p
      omega
    exact (E.lt_vectorClock_iff e' p k).mp hk

theorem vectorClock_injective : Function.Injective E.vectorClock := by
  intro e₁ e₂ h
  exact E.happenedBeforeEq_antisymm
    ((E.happenedBeforeEq_iff_vectorClock_le e₁ e₂).mpr (le_of_eq h))
    ((E.happenedBeforeEq_iff_vectorClock_le e₂ e₁).mpr (le_of_eq h.symm))

/-- **Exact Causality Characterization Theorem** (Fidge 1988; Mattern 1988/1989):
`e ≺ e' ↔ vectorClock e < vectorClock e'` in the componentwise order on `P → ℕ`. -/
theorem happenedBefore_iff_vectorClock_lt (e e' : E.Event) :
    E.HappenedBefore e e' ↔ E.vectorClock e < E.vectorClock e' := by
  rw [lt_iff_le_and_ne, ← E.happenedBeforeEq_iff_vectorClock_le]
  constructor
  · intro h
    exact ⟨Or.inr h, fun heq => E.happenedBefore_ne h (E.vectorClock_injective heq)⟩
  · rintro ⟨rfl | h, hne⟩
    · exact absurd rfl hne
    · exact h

/-- **Concurrency Characterization Theorem** (Fidge 1988; Mattern 1988/1989):
two events are concurrent iff their vector timestamps are incomparable. -/
theorem concurrent_iff_vectorClock_incomparable (e e' : E.Event) :
    E.Concurrent e e' ↔ ¬ E.vectorClock e ≤ E.vectorClock e' ∧ ¬ E.vectorClock e' ≤ E.vectorClock e := by
  rw [← E.happenedBeforeEq_iff_vectorClock_le e e', ← E.happenedBeforeEq_iff_vectorClock_le e' e]
  unfold Concurrent HappenedBeforeEq
  tauto

/-- **Mattern's `O(1)` Causality Test** (Mattern 1989, §4; Raynal Ch. 7):
for distinct events `e ≠ e'`, checking `e ≺ e'` reduces to comparing the single coordinate
`e.1`: `e ≺ e' ↔ vectorClock e e.1 ≤ vectorClock e' e.1`. -/
theorem happenedBefore_iff_self_coord_le {e e' : E.Event} (hne : e ≠ e') :
    E.HappenedBefore e e' ↔ E.vectorClock e e.1 ≤ E.vectorClock e' e.1 := by
  rcases e with ⟨p, k⟩
  dsimp only
  rw [E.vectorClock_self p k]
  constructor
  · intro h
    have hle := (E.happenedBeforeEq_iff_vectorClock_le ⟨p, k⟩ e').mp (Or.inr h) p
    rw [E.vectorClock_self p k] at hle
    exact hle
  · intro hle
    have hlt : k.val < E.vectorClock e' p := by omega
    rcases (E.lt_vectorClock_iff e' p k).mp hlt with heq | hhb
    · exact absurd heq hne
    · exact hhb

/-! ### Operational Mattern–Fidge Recursive Update Equations -/

/-- Exact Mattern–Fidge recursive update rule on every coordinate `q`:
on `e`'s own process coordinate `q = e.1`, the clock increments by 1 (equaling `e.2 + 1`);
on every other coordinate `q ≠ e.1`, the clock takes the maximum of its local predecessor's
vector clock and (for receive events) the sender's vector clock. -/
theorem vectorClock_eq_update [DecidableEq P] (e : E.Event) (q : P) :
    E.vectorClock e q =
      let localPrev : ℕ :=
        if 0 < e.2.val then
          E.vectorClock ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩ q
        else 0
      let msgPrev : ℕ :=
        match E.senderOf e with
        | some s => E.vectorClock s q
        | none => 0
      if q = e.1 then max localPrev msgPrev + 1 else max localPrev msgPrev := by
  rcases e with ⟨p, k⟩
  dsimp only
  by_cases hqp : q = p
  · subst hqp
    simp only [↓reduceIte]
    rw [E.vectorClock_self q k]
    have hlocal :
        (if 0 < k.val then E.vectorClock ⟨q, ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩⟩ q else 0) = k.val := by
      split_ifs with hk
      · rw [E.vectorClock_self q ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩]
        dsimp
        omega
      · omega
    rw [hlocal]
    have hmsg :
        (match E.senderOf ⟨q, k⟩ with | some s => E.vectorClock s q | none => 0) ≤ k.val := by
      cases hs : E.senderOf ⟨q, k⟩ with
      | none => exact Nat.zero_le _
      | some s =>
        by_contra hnot
        have hlt : k.val < E.vectorClock s q := not_le.mp hnot
        have hks : E.HappenedBeforeEq ⟨q, k⟩ s := (E.lt_vectorClock_iff s q k).mp hlt
        exact E.happenedBefore_irrefl ⟨q, k⟩
          (E.happenedBefore_of_happenedBeforeEq_trans hks (E.happenedBefore_message hs))
    rw [max_eq_left hmsg]
  · simp only [hqp, ↓reduceIte]
    apply le_antisymm
    · by_contra hnot
      set rhs :=
        max (if 0 < k.val then E.vectorClock ⟨p, ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩⟩ q else 0)
            (match E.senderOf ⟨p, k⟩ with | some s => E.vectorClock s q | none => 0)
      have hlt : rhs < E.vectorClock ⟨p, k⟩ q := not_le.mp hnot
      have hbound : rhs < E.numEvents q :=
        lt_of_lt_of_le hlt (E.vectorClock_le_numEvents ⟨p, k⟩ q)
      let i : Fin (E.numEvents q) := ⟨rhs, hbound⟩
      have hpre : E.HappenedBeforeEq ⟨q, i⟩ ⟨p, k⟩ := (E.lt_vectorClock_iff ⟨p, k⟩ q i).mp hlt
      have hhb : E.HappenedBefore ⟨q, i⟩ ⟨p, k⟩ := by
        rcases hpre with heq | hhb
        · exact absurd (congrArg Sigma.fst heq) hqp
        · exact hhb
      rcases (E.happenedBefore_iff_immediate_pred ⟨q, i⟩ p k).mp hhb with ⟨hk, hloc⟩ | ⟨s, hs, hmsg⟩
      · have hi_lt : i.val < E.vectorClock ⟨p, ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩⟩ q :=
          (E.lt_vectorClock_iff _ q i).mpr hloc
        have hle : E.vectorClock ⟨p, ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩⟩ q ≤ rhs := by
          dsimp only [rhs]
          simp only [hk, ↓reduceIte]
          exact le_max_left _ _
        exact absurd hi_lt (not_lt.mpr hle)
      · have hi_lt : i.val < E.vectorClock s q := (E.lt_vectorClock_iff s q i).mpr hmsg
        have hle : E.vectorClock s q ≤ rhs := by
          dsimp only [rhs]
          rw [hs]
          exact le_max_right _ _
        exact absurd hi_lt (not_lt.mpr hle)
    · apply max_le
      · split_ifs with hk
        · have hlt : (⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩ : Fin (E.numEvents p)) < k := by
            change k.val - 1 < k.val; omega
          exact (E.happenedBeforeEq_iff_vectorClock_le _ _).mp
            (Or.inr (E.happenedBefore_local p hlt)) q
        · exact Nat.zero_le _
      · cases hs : E.senderOf ⟨p, k⟩ with
        | none => exact Nat.zero_le _
        | some s =>
          exact (E.happenedBeforeEq_iff_vectorClock_le s ⟨p, k⟩).mp
            (Or.inr (E.happenedBefore_message hs)) q

/-- Operational recursive Mattern–Fidge vector clock defined directly by well-founded recursion
along `HappenedBefore` (pointwise max of local predecessor and sender timestamps, plus `1` at
the event's own process coordinate). -/
noncomputable def vectorClockRec [Fintype P] [DecidableEq P] : E.Event → (P → ℕ) :=
  WellFounded.fix (C := fun _ => P → ℕ) E.happenedBefore_wf fun e rec q =>
    let localPrev : ℕ :=
      if hk : 0 < e.2.val then
        rec ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩
          (E.happenedBefore_local e.1 (show (⟨e.2.val - 1, _⟩ : Fin (E.numEvents e.1)) < e.2 by
            change e.2.val - 1 < e.2.val; omega)) q
      else 0
    let msgPrev : ℕ :=
      match hmsg : E.senderOf e with
      | some s => rec s (E.happenedBefore_message hmsg) q
      | none => 0
    if q = e.1 then max localPrev msgPrev + 1 else max localPrev msgPrev

/-- The causal-past frontier `vectorClock` equals the operational recursive Mattern–Fidge
clock algorithm `vectorClockRec` on every event. -/
theorem vectorClock_eq_recursive [Fintype P] [DecidableEq P] (e : E.Event) :
    E.vectorClock e = E.vectorClockRec e := by
  induction e using E.happenedBefore_wf.induction with
  | h e ih =>
    funext q
    rw [E.vectorClock_eq_update e q]
    conv_rhs => unfold vectorClockRec; rw [WellFounded.fix_eq]
    dsimp only
    have hloc :
        (if 0 < e.2.val then
          E.vectorClock ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩ q
        else 0) =
        (if hk : 0 < e.2.val then
          E.vectorClockRec ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩ q
        else 0) := by
      split_ifs with hk
      · have hlt : E.HappenedBefore ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩ e :=
          E.happenedBefore_local e.1 (show (⟨e.2.val - 1, _⟩ : Fin (E.numEvents e.1)) < e.2 by
            change e.2.val - 1 < e.2.val; omega)
        exact congrFun (ih _ hlt) q
      · rfl
    have hmsg :
        (match E.senderOf e with | some s => E.vectorClock s q | none => 0) =
        (match hmsg : E.senderOf e with
        | some s =>
          WellFounded.fix (C := fun _ => P → ℕ) E.happenedBefore_wf (fun e rec q =>
            let localPrev : ℕ :=
              if hk : 0 < e.2.val then
                rec ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩
                  (E.happenedBefore_local e.1 (show (⟨e.2.val - 1, _⟩ : Fin (E.numEvents e.1)) < e.2 by
                    change e.2.val - 1 < e.2.val; omega)) q
              else 0
            let msgPrev : ℕ :=
              match hmsg : E.senderOf e with
              | some s => rec s (E.happenedBefore_message hmsg) q
              | none => 0
            if q = e.1 then max localPrev msgPrev + 1 else max localPrev msgPrev) s q
        | none => 0) := by
      split
      · rename_i s hs
        rw [hs]
        exact congrFun (ih s (E.happenedBefore_message hs)) q
      · rename_i hs
        rw [hs]
    change (if q = e.1 then max _ _ + 1 else max _ _) =
      (if q = e.1 then max _ _ + 1 else max _ _)
    rw [hloc, hmsg]
    rfl

end Execution

/-! ### Charron-Bost's Dimension Lower Bound Theorem (1991) -/

/-- Abstract order-dimension lower bound for the standard `n`-crown (`n ≥ 2`):
if an execution contains `a, b : Fin n → E.Event` with `a i ≺ b j ↔ i ≠ j` and all `a i`
pairwise incomparable under `HappenedBefore`, then no `k`-dimensional vector timestamp
`f : E.Event → (Fin k → ℕ)` with `k < n` can characterize `HappenedBefore`. -/
theorem not_vectorClock_of_crown {P : Type*} (E : Execution P) {n k : ℕ}
    (hn : 2 ≤ n) (hk : k < n)
    (a b : Fin n → E.Event)
    (hab : ∀ i j : Fin n, E.HappenedBefore (a i) (b j) ↔ i ≠ j)
    (haa : ∀ i j : Fin n, ¬ E.HappenedBefore (a i) (a j)) :
    ¬ ∃ f : E.Event → (Fin k → ℕ),
      ∀ e e' : E.Event, E.HappenedBefore e e' ↔ f e < f e' := by
  rintro ⟨f, hf⟩
  have hnotle : ∀ i : Fin n, ∃ c : Fin k, f (b i) c < f (a i) c := by
    intro i
    have hnot : ¬ f (a i) ≤ f (b i) := by
      intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ((hab i i).mp ((hf _ _).mpr hlt)) rfl
      · let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hji : j ≠ i := by
          intro h
          have hv : (i.val + 1) % n = i.val := congrArg Fin.val h
          by_cases hlast : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have heq' : i.val + 1 = n := by omega
            rw [heq', Nat.mod_self] at hv; omega
        have hlt_jb : f (a j) < f (b i) := (hf _ _).mp ((hab j i).mpr hji)
        rw [← heq] at hlt_jb
        exact haa j i ((hf _ _).mpr hlt_jb)
    by_contra hall
    push Not at hall
    exact hnot hall
  choose c hc using hnotle
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin n) := by
    simpa using hk
  obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt c hcard
  have h_ai_bj : f (a i) (c i) ≤ f (b j) (c i) :=
    le_of_lt ((hf _ _).mp ((hab i j).mpr hij)) (c i)
  have h_aj_bi : f (a j) (c i) ≤ f (b i) (c i) :=
    le_of_lt ((hf _ _).mp ((hab j i).mpr hij.symm)) (c i)
  have h_bi_ai : f (b i) (c i) < f (a i) (c i) := hc i
  have h_bj_aj : f (b j) (c i) < f (a j) (c i) := by
    rw [hcij]; exact hc j
  omega

/-- Helper: event count per process in the `n`-process Charron-Bost execution. -/
def charronBostNumEvents (n : ℕ) : Fin n → ℕ :=
  fun _ => max 2 (2 * n - 2)

/-- Helper: send-to-receive message map for the `n`-process Charron-Bost execution.
For `n ≤ 2`, no messages are needed. For `n ≥ 3`, each process `p` sends messages at indices
`1 + t` (`0 ≤ t < n - 2`) to process `(p + 2 + t) % n` at receive index `(n - 1) + t`,
so every process receives from all other processes except its cyclic predecessor `(q - 1) % n`. -/
def charronBostSenderOf (n : ℕ) :
    EventOf (charronBostNumEvents n) → Option (EventOf (charronBostNumEvents n)) :=
  fun r =>
    if hn : 3 ≤ n then
      if hlo : n - 1 ≤ r.2.val then
        if hhi : r.2.val < 2 * n - 3 then
          let t := r.2.val - (n - 1)
          let p : Fin n := ⟨(r.1.val + n - (2 + t)) % n, Nat.mod_lt _ (by omega)⟩
          let idx : Fin (charronBostNumEvents n p) :=
            ⟨1 + t, by unfold charronBostNumEvents; omega⟩
          some ⟨p, idx⟩
        else none
      else none
    else none

/-- Explicit `n`-process asynchronous message-passing execution realizing the standard `n`-crown
(Charron-Bost 1991, §3).

For `n ≥ 2`, each process `p : Fin n` executes `2n - 2` events:
* index `0`: internal event `a_p`
* indices `1, ..., n - 2`: sends to every process other than `p` and `(p + 1) % n`
* indices `n - 1, ..., 2n - 4`: matching receives
* index `2n - 3`: internal event `b_{(p - 1) % n}`

Because all sends occur at strictly smaller local indices than all receives, every causal path
contains at most one message hop, yielding `a_i ≺ b_j ↔ i ≠ j`. -/
def charronBostExecution (n : ℕ) : Execution (Fin n) where
  numEvents := charronBostNumEvents n
  senderOf := charronBostSenderOf n
  senderOf_injective := by
    intro r₁ r₂ s h₁ h₂
    unfold charronBostSenderOf at h₁ h₂
    by_cases hn : 3 ≤ n
    · simp only [hn, ↓reduceDIte] at h₁ h₂
      by_cases hlo₁ : n - 1 ≤ r₁.2.val
      · simp only [hlo₁, ↓reduceDIte] at h₁
        by_cases hhi₁ : r₁.2.val < 2 * n - 3
        · simp only [hhi₁, ↓reduceDIte] at h₁
          by_cases hlo₂ : n - 1 ≤ r₂.2.val
          · simp only [hlo₂, ↓reduceDIte] at h₂
            by_cases hhi₂ : r₂.2.val < 2 * n - 3
            · simp only [hhi₂, ↓reduceDIte] at h₂
              simp only [Option.some.injEq] at h₁ h₂
              have heq := h₁.trans h₂.symm
              have hp : (r₁.1.val + n - (2 + (r₁.2.val - (n - 1)))) % n =
                  (r₂.1.val + n - (2 + (r₂.2.val - (n - 1)))) % n := by
                have := congrArg (fun x : EventOf (charronBostNumEvents n) => x.1.val) heq
                simpa using this
              have hidx : 1 + (r₁.2.val - (n - 1)) = 1 + (r₂.2.val - (n - 1)) := by
                have := congrArg (fun x : EventOf (charronBostNumEvents n) => x.2.val) heq
                simpa using this
              have hr2_eq : r₁.2.val = r₂.2.val := by omega
              have hr1_eq : r₁.1.val = r₂.1.val := by
                set d := 2 + (r₁.2.val - (n - 1))
                have hd : d < n := by omega
                have hp' : (r₁.1.val + (n - d)) % n = (r₂.1.val + (n - d)) % n := by
                  have h1 : r₁.1.val + n - d = r₁.1.val + (n - d) := by omega
                  have h2 : r₂.1.val + n - (2 + (r₂.2.val - (n - 1))) = r₂.1.val + (n - d) := by omega
                  rw [h1, h2] at hp
                  exact hp
                have hr1_lt : r₁.1.val < n := r₁.1.isLt
                have hr2_lt : r₂.1.val < n := r₂.1.isLt
                by_cases h1 : r₁.1.val + (n - d) < n <;> by_cases h2 : r₂.1.val + (n - d) < n
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hp'; omega
                · have h2' : r₂.1.val + (n - d) - n < n := by omega
                  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hp'
                  omega
                · have h1' : r₁.1.val + (n - d) - n < n := by omega
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2] at hp'
                  omega
                · have h1' : r₁.1.val + (n - d) - n < n := by omega
                  have h2' : r₂.1.val + (n - d) - n < n := by omega
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1',
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hp'
                  omega
              rcases r₁ with ⟨p₁, i₁⟩
              rcases r₂ with ⟨p₂, i₂⟩
              dsimp at hr1_eq hr2_eq
              have hp_eq : p₁ = p₂ := Fin.ext hr1_eq
              subst hp_eq
              congr 1
              exact Fin.ext hr2_eq
            · simp [hhi₂] at h₂
          · simp [hlo₂] at h₂
        · simp [hhi₁] at h₁
      · simp [hlo₁] at h₁
    · simp [hn] at h₁
  send_recv_disjoint := by
    intro r s h
    unfold charronBostSenderOf at h ⊢
    by_cases hn : 3 ≤ n
    · simp only [hn, ↓reduceDIte] at h ⊢
      by_cases hlo : n - 1 ≤ r.2.val
      · simp only [hlo, ↓reduceDIte] at h
        by_cases hhi : r.2.val < 2 * n - 3
        · simp only [hhi, ↓reduceDIte, Option.some.injEq] at h
          subst h
          have hnotlo : ¬ (n - 1 ≤ 1 + (r.2.val - (n - 1))) := by omega
          simp [hnotlo]
        · simp [hhi] at h
      · simp [hlo] at h
    · simp [hn] at h
  acyclic := by
    have hrank : ∀ ⦃x y : EventOf (charronBostNumEvents n)⦄,
        DirectEdge (charronBostNumEvents n) (charronBostSenderOf n) x y →
        x.2.val < y.2.val := by
      intro x y hedge
      cases hedge with
      | localStep _ _ _ hij => exact hij
      | message _ _ hs =>
        unfold charronBostSenderOf at hs
        by_cases hn : 3 ≤ n
        · simp only [hn, ↓reduceDIte] at hs
          by_cases hlo : n - 1 ≤ y.2.val
          · simp only [hlo, ↓reduceDIte] at hs
            by_cases hhi : y.2.val < 2 * n - 3
            · simp only [hhi, ↓reduceDIte] at hs
              injection hs with hs
              subst hs
              dsimp
              omega
            · simp [hhi] at hs
          · simp [hlo] at hs
        · simp [hn] at hs
    have htrans : ∀ ⦃x y : EventOf (charronBostNumEvents n)⦄,
        Relation.TransGen (DirectEdge (charronBostNumEvents n) (charronBostSenderOf n)) x y →
        x.2.val < y.2.val := by
      intro x y h
      induction h with
      | single hedge => exact hrank hedge
      | tail _ hedge ih => exact lt_trans ih (hrank hedge)
    intro e he
    exact Nat.lt_irrefl e.2.val (htrans he)

/-- Lower crown element `a_i = ⟨i, 0⟩` in `charronBostExecution n`. -/
def charronBostA (n : ℕ) (i : Fin n) : (charronBostExecution n).Event :=
  ⟨i, ⟨0, by change 0 < max 2 (2 * n - 2); omega⟩⟩

/-- Upper crown element `b_j = ⟨(j + 1) % n, 2n - 3⟩` in `charronBostExecution n` (`n ≥ 2`). -/
def charronBostB (n : ℕ) (hn : 2 ≤ n) (j : Fin n) : (charronBostExecution n).Event :=
  ⟨⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩,
   ⟨2 * n - 3, by change 2 * n - 3 < max 2 (2 * n - 2); omega⟩⟩

private theorem charronBost_index_lt {n : ℕ} {x y : (charronBostExecution n).Event}
    (h : (charronBostExecution n).HappenedBefore x y) :
    x.2.val < y.2.val := by
  have hstep : ∀ ⦃u v : (charronBostExecution n).Event⦄,
      DirectEdge (charronBostExecution n).numEvents (charronBostExecution n).senderOf u v →
      u.2.val < v.2.val := by
    intro u v hedge
    cases hedge with
    | localStep _ _ _ hij => exact hij
    | message _ _ hs =>
      change charronBostSenderOf n v = some u at hs
      unfold charronBostSenderOf at hs
      by_cases hn : 3 ≤ n
      · simp only [hn, ↓reduceDIte] at hs
        by_cases hlo : n - 1 ≤ v.2.val
        · simp only [hlo, ↓reduceDIte] at hs
          by_cases hhi : v.2.val < 2 * n - 3
          · simp only [hhi, ↓reduceDIte] at hs
            injection hs with hs
            subst hs; dsimp; omega
          · simp [hhi] at hs
        · simp [hlo] at hs
      · simp [hn] at hs
  induction h with
  | single hedge => exact hstep hedge
  | tail _ hedge ih => exact lt_trans ih (hstep hedge)

/-- **Standard `n`-Crown Theorem for `charronBostExecution n`**:
for every `n ≥ 2`, the events `a_i = charronBostA n i` and `b_j = charronBostB n hn j` form
an exact `n`-crown in `(charronBostExecution n).HappenedBefore`:
`a_i ≺ b_j ↔ i ≠ j`, while all `a_i` are pairwise incomparable and all `b_j` are pairwise
incomparable. -/
theorem charronBost_crown (n : ℕ) (hn : 2 ≤ n) :
    (∀ i j : Fin n,
      (charronBostExecution n).HappenedBefore (charronBostA n i) (charronBostB n hn j) ↔ i ≠ j) ∧
    (∀ i j : Fin n,
      ¬ (charronBostExecution n).HappenedBefore (charronBostA n i) (charronBostA n j)) ∧
    (∀ i j : Fin n,
      ¬ (charronBostExecution n).HappenedBefore (charronBostB n hn i) (charronBostB n hn j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    constructor
    · intro h rfl
      have hreach : ∀ ⦃y : (charronBostExecution n).Event⦄,
          (charronBostExecution n).HappenedBefore (charronBostA n i) y →
          y.1 = i ∨ (n - 1 ≤ y.2.val ∧ y.1.val ≠ (i.val + 1) % n) := by
        intro y hy
        induction hy with
        | @single y hedge =>
          cases hedge with
          | localStep p _ _ _ => exact Or.inl rfl
          | message _ _ hs =>
            change charronBostSenderOf n y = some (charronBostA n i) at hs
            unfold charronBostSenderOf at hs
            by_cases hn3 : 3 ≤ n
            · simp only [hn3, ↓reduceDIte] at hs
              by_cases hlo : n - 1 ≤ y.2.val
              · simp only [hlo, ↓reduceDIte] at hs
                by_cases hhi : y.2.val < 2 * n - 3
                · simp only [hhi, ↓reduceDIte] at hs
                  injection hs with hs
                  have hv := congrArg (fun x : EventOf (charronBostNumEvents n) => x.2.val) hs
                  dsimp [charronBostA] at hv
                  omega
                · simp [hhi] at hs
              · simp [hlo] at hs
            · simp [hn3] at hs
        | @tail mid y _ hedge ih =>
          cases hedge with
          | localStep p k₁ k₂ hk =>
            rcases ih with hproc | ⟨hlo, hne⟩
            · exact Or.inl hproc
            · exact Or.inr ⟨le_trans hlo (le_of_lt hk), hne⟩
          | message _ _ hs =>
            change charronBostSenderOf n y = some mid at hs
            unfold charronBostSenderOf at hs
            by_cases hn3 : 3 ≤ n
            · simp only [hn3, ↓reduceDIte] at hs
              by_cases hlo : n - 1 ≤ y.2.val
              · simp only [hlo, ↓reduceDIte] at hs
                by_cases hhi : y.2.val < 2 * n - 3
                · simp only [hhi, ↓reduceDIte] at hs
                  injection hs with hs
                  have hs_idx : mid.2.val = 1 + (y.2.val - (n - 1)) := by
                    have hv := congrArg (fun x : EventOf (charronBostNumEvents n) => x.2.val) hs
                    simpa using hv.symm
                  have hs_proc : mid.1.val = (y.1.val + n - (2 + (y.2.val - (n - 1)))) % n := by
                    have hv := congrArg (fun x : EventOf (charronBostNumEvents n) => x.1.val) hs
                    simpa using hv.symm
                  rcases ih with hproc | ⟨hlo_s, _⟩
                  · right
                    refine ⟨hlo, ?_⟩
                    intro heq
                    have hi_val : i.val = (y.1.val + n - (2 + (y.2.val - (n - 1)))) % n := by
                      rw [← hproc]; exact hs_proc
                    rw [heq] at hi_val
                    set t := y.2.val - (n - 1)
                    have ht : t < n - 2 := by omega
                    have hi_lt : i.val < n := i.isLt
                    have hmod : ((i.val + 1) % n + n - (2 + t)) % n = (i.val + (n - 1 - t)) % n := by
                      by_cases hlast : i.val + 1 < n
                      · rw [Nat.mod_eq_of_lt hlast]
                        congr 1; omega
                      · have hi_eq : i.val + 1 = n := by omega
                        rw [hi_eq, Nat.mod_self, Nat.zero_add]
                        have hsub : i.val + (n - 1 - t) = (n - 2 - t) + n := by omega
                        rw [hsub, Nat.add_mod_right]
                        congr 1; omega
                    rw [hmod] at hi_val
                    by_cases hwrap : i.val + (n - 1 - t) < n
                    · rw [Nat.mod_eq_of_lt hwrap] at hi_val; omega
                    · have hwrap' : i.val + (n - 1 - t) - n < n := by omega
                      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hwrap'] at hi_val
                      omega
                  · omega
                · simp [hhi] at hs
              · simp [hlo] at hs
            · simp [hn3] at hs
      rcases hreach h with hproc | ⟨_, hne⟩
      · have hv : (i.val + 1) % n = i.val := congrArg Fin.val hproc
        by_cases hlast : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlast] at hv; omega
        · have heq' : i.val + 1 = n := by omega
          rw [heq', Nat.mod_self] at hv; omega
      · exact hne rfl
    · intro hij
      let q : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      by_cases hqi : q = i
      · have hb : charronBostB n hn j =
            ⟨i, ⟨2 * n - 3, by change 2 * n - 3 < max 2 (2 * n - 2); omega⟩⟩ := by
          unfold charronBostB
          have hqval : (j.val + 1) % n = i.val := congrArg Fin.val hqi
          have hfin : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext hqval
          rw [hfin]
        rw [hb]
        exact (charronBostExecution n).happenedBefore_local i (by
          change 0 < 2 * n - 3; omega)
      · have hq_ne_succ : q.val ≠ (i.val + 1) % n := by
          intro hsucc
          apply hij
          apply Fin.ext
          have hmod : (j.val + 1) % n = (i.val + 1) % n := hsucc
          have hi_lt : i.val < n := i.isLt
          have hj_lt : j.val < n := j.isLt
          by_cases h1 : i.val + 1 < n <;> by_cases h2 : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · have h2' : j.val + 1 = n := by omega
            rw [Nat.mod_eq_of_lt h1, h2', Nat.mod_self] at hmod; omega
          · have h1' : i.val + 1 = n := by omega
            rw [h1', Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
          · omega
        have hq_ne_i : q.val ≠ i.val := fun h => hqi (Fin.ext h)
        let d : ℕ := (q.val + n - i.val) % n
        have hd_lt : d < n := Nat.mod_lt _ (by omega)
        have hd_ne_zero : d ≠ 0 := by
          intro hd0
          have hi_lt : i.val < n := i.isLt
          have hq_lt : q.val < n := q.isLt
          by_cases hle : i.val ≤ q.val
          · have h1 : q.val + n - i.val = (q.val - i.val) + n := by omega
            have h2 : q.val - i.val < n := by omega
            dsimp only [d] at hd0
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2] at hd0
            omega
          · have h2 : q.val + n - i.val < n := by omega
            dsimp only [d] at hd0
            rw [Nat.mod_eq_of_lt h2] at hd0
            omega
        have hd_ne_one : d ≠ 1 := by
          intro hd1
          apply hq_ne_succ
          have hi_lt : i.val < n := i.isLt
          have hq_lt : q.val < n := q.isLt
          by_cases hle : i.val ≤ q.val
          · have h1 : q.val + n - i.val = (q.val - i.val) + n := by omega
            have h2 : q.val - i.val < n := by omega
            dsimp only [d] at hd1
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2] at hd1
            have hlast : i.val + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlast]; omega
          · have h2 : q.val + n - i.val < n := by omega
            dsimp only [d] at hd1
            rw [Nat.mod_eq_of_lt h2] at hd1
            have hlast : i.val + 1 = n := by omega
            rw [hlast, Nat.mod_self]; omega
        have hn3 : 3 ≤ n := by omega
        let t : ℕ := d - 2
        have ht : t < n - 2 := by omega
        let s : (charronBostExecution n).Event :=
          ⟨i, ⟨1 + t, by change 1 + t < max 2 (2 * n - 2); omega⟩⟩
        let r : (charronBostExecution n).Event :=
          ⟨q, ⟨(n - 1) + t, by change (n - 1) + t < max 2 (2 * n - 2); omega⟩⟩
        have hmsg : (charronBostExecution n).senderOf r = some s := by
          change charronBostSenderOf n r = some s
          unfold charronBostSenderOf
          have hlo : n - 1 ≤ r.2.val := by dsimp [r]; omega
          have hhi : r.2.val < 2 * n - 3 := by dsimp [r]; omega
          simp only [hn3, hlo, hhi, ↓reduceDIte]
          congr 1
          have ht_eq : r.2.val - (n - 1) = t := by dsimp [r]; omega
          have hp_eq : (r.1.val + n - (2 + (r.2.val - (n - 1)))) % n = i.val := by
            rw [ht_eq]
            have h2t : 2 + t = d := by omega
            rw [h2t]
            change (q.val + n - d) % n = i.val
            have hi_lt : i.val < n := i.isLt
            have hq_lt : q.val < n := q.isLt
            by_cases hle : i.val ≤ q.val
            · have hd_val : d = q.val - i.val := by
                dsimp only [d]
                have h1 : q.val + n - i.val = (q.val - i.val) + n := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hd_val]
              have h1 : q.val + n - (q.val - i.val) = i.val + n := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
            · have hd_val : d = q.val + n - i.val := by
                dsimp only [d]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hd_val]
              have h1 : q.val + n - (q.val + n - i.val) = i.val := by omega
              rw [h1, Nat.mod_eq_of_lt hi_lt]
          have hfin_p : (⟨(r.1.val + n - (2 + (r.2.val - (n - 1)))) % n,
              Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext hp_eq
          refine Sigma.ext hfin_p ?_
          exact heq_of_eq (Fin.ext (by simp [s, ht_eq]))
        have h1 : (charronBostExecution n).HappenedBefore (charronBostA n i) s :=
          (charronBostExecution n).happenedBefore_local i (by change 0 < 1 + t; omega)
        have h2 : (charronBostExecution n).HappenedBefore s r :=
          (charronBostExecution n).happenedBefore_message hmsg
        have h3 : (charronBostExecution n).HappenedBefore r (charronBostB n hn j) :=
          (charronBostExecution n).happenedBefore_local q (by
            change (n - 1) + t < 2 * n - 3; omega)
        exact (charronBostExecution n).happenedBefore_trans h1
          ((charronBostExecution n).happenedBefore_trans h2 h3)
  · intro i j h
    have hlt := charronBost_index_lt h
    dsimp [charronBostA] at hlt
    omega
  · intro i j h
    have hlt := charronBost_index_lt h
    dsimp [charronBostB] at hlt
    omega

/-- **Charron-Bost's Dimension Lower Bound Theorem** (Charron-Bost 1991, Theorem 2, p. 14):
for every `n ≥ 1` and every `k < n`, no `k`-dimensional vector clock
`f : (charronBostExecution n).Event → (Fin k → ℕ)` can characterize `HappenedBefore` via
componentwise `<`. -/
theorem charronBost_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    ¬ ∃ f : (charronBostExecution n).Event → (Fin k → ℕ),
      ∀ e e' : (charronBostExecution n).Event,
        (charronBostExecution n).HappenedBefore e e' ↔ f e < f e' := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨hab, haa, _⟩ := charronBost_crown n hn2
    exact not_vectorClock_of_crown (charronBostExecution n) hn2 hk
      (charronBostA n) (charronBostB n hn2) hab haa
  · have hn1 : n = 1 := by omega
    have hk0 : k = 0 := by omega
    subst hn1; subst hk0
    rintro ⟨f, hf⟩
    let p0 : Fin 1 := ⟨0, by omega⟩
    let e₀ : (charronBostExecution 1).Event :=
      ⟨p0, ⟨0, by simp [charronBostExecution, charronBostNumEvents]⟩⟩
    let e₁ : (charronBostExecution 1).Event :=
      ⟨p0, ⟨1, by simp [charronBostExecution, charronBostNumEvents]⟩⟩
    have hlt : f e₀ < f e₁ :=
      (hf e₀ e₁).mp ((charronBostExecution 1).happenedBefore_local p0 (by change (0 : ℕ) < 1; omega))
    have heq : f e₀ = f e₁ := funext fun x => x.elim0
    exact lt_irrefl _ (heq ▸ hlt)

/-- **Tightness of Vector-Clock Dimension**:
for every `n ≥ 1`, every `n`-process execution admits an exact `n`-dimensional vector clock
(`Execution.vectorClock`), while there exists an `n`-process execution admitting no exact
`k`-dimensional vector clock for any `k < n`. -/
theorem vectorClock_dimension_tight {n : ℕ} (hn : 1 ≤ n) :
    (∀ E : Execution (Fin n), ∃ f : E.Event → (Fin n → ℕ),
      ∀ e e', E.HappenedBefore e e' ↔ f e < f e') ∧
    (∃ E : Execution (Fin n), ∀ k < n,
      ¬ ∃ f : E.Event → (Fin k → ℕ), ∀ e e', E.HappenedBefore e e' ↔ f e < f e') :=
  ⟨fun E => ⟨E.vectorClock, E.happenedBefore_iff_vectorClock_lt⟩,
   ⟨charronBostExecution n, fun _ hk => charronBost_lower_bound hn hk⟩⟩

end TruthMines.Core.Distributed.CausalTimeAndSnapshots
