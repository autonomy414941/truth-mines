/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.ByzantineAgreement

/-!
# Fischer–Lynch Synchronous Crash-Consensus Round Lower Bound (`f + 1` Rounds)

This module formalizes deterministic synchronous crash-fault message-passing consensus and proves
the tight `f + 1` round lower bound of Fischer and Lynch (IPL 1982; Lynch Ch. 6 §6.7 Theorem 6.33;
Raynal Ch. 14) via the bivalency and gradual-omission chain method of Aguilera and Toueg (IPL 1999, Theorem 1),
together with the matching `(f + 1)`-round `FloodSet` upper bound:

* **Synchronous Crash-Fault Model (`CrashSyncProtocol`, `CrashPattern`, `crashedBy`,
  `crashExecState`, `crashExecOutput`, `SolvesCrashConsensus`)**: in each round `r`, alive
  processes send `some (proto.send r q p s_q)` to all peers; processes that crash during round `r`
  deliver to an arbitrary subset `pat.delivered q` of peers and send `none` thereafter; already-
  crashed processes send `none` to all peers.
* **Bivalency & Gradual-Omission Proof (`not_solvesCrashConsensus_eq_rounds`)**: for any
  `n ≥ f + 2`, no `f`-round deterministic synchronous protocol solves `f`-crash consensus.
  * For `f = 0` (`R = 0`), a direct 2-process indistinguishability argument yields contradiction.
  * For `f ≥ 1`, we define 1-crash-per-round configurations (`CrashConfig`, `RoundCrash`,
    `stepConfig`, `execFromConfig`), prove existence of a bivalent initial configuration
    (`exists_bivalent_init`), prove the inductive bivalency-preservation step via gradual omission
    of a single crashing sender's recipients (`exists_bivalent_step`), and reach a bivalent round-
    `f` configuration, contradicting termination.
* **General Round Lower Bound (`crash_consensus_round_lower_bound`)**: any `R`-round protocol
  solving `f`-crash consensus on `n ≥ f + 2` processes satisfies `f + 1 ≤ R` (by padding any
  `R ≤ f` protocol to `f` rounds).
* **Matching Upper Bound (`floodSetProtocol`, `floodSet_solvesCrashConsensus`)**: for all `n ≥ 1`
  and `R ≥ f + 1`, binary `FloodSet` solves `f`-crash consensus via a Pigeonhole clean round.
* **Exact Tight Round Characterization (`crash_consensus_round_threshold_iff`)**: for all
  `n ≥ f + 2`, `f`-crash consensus is solvable in `R` synchronous rounds iff `f + 1 ≤ R`.

## References

* M. J. Fischer and N. A. Lynch, *A Lower Bound for the Time to Assure Interactive Consistency*,
  Information Processing Letters 14(4), 1982, pp. 183–186.
* M. K. Aguilera and S. Toueg, *A Simple Bivalency Proof that t-Resilient Consensus Requires t + 1
  Rounds*, Information Processing Letters 71(3–4), 1999, pp. 155–158.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Section 6.2.1 (`FloodSet`) and
  Section 6.7 (Theorem 6.33; Theorem 6.31 treats the 1-crash case).
* M. Raynal, *Fault-Tolerant Message-Passing Distributed Systems*, Springer, 2018, Chapter 14.
-/

/-- A deterministic `R`-round synchronous crash-fault binary consensus protocol on `n` processes.
In each round `r`, process `p` receives `Option M` from each sender `q` (`none` if `q` has crashed
and omitted its message to `p`, `some m` if `q`'s message was delivered). -/
structure CrashSyncProtocol (n R : ℕ) (S M : Type*) where
  init : Fin n → Bool → S
  send : ℕ → Fin n → Fin n → S → M
  update : ℕ → Fin n → S → (Fin n → Option M) → S
  decide : Fin n → S → Bool

/-- A synchronous crash-failure pattern on `n` processes:
* `crashRound q = none`: process `q` never crashes.
* `crashRound q = some r`: process `q` crashes during round `r`, delivering its round-`r` message
  only to recipients in `delivered q`, and sending `none` in all rounds `> r`. -/
structure CrashPattern (n : ℕ) where
  crashRound : Fin n → Option ℕ
  delivered : Fin n → Finset (Fin n)

/-- Whether sender `q` delivers its round-`r` message to recipient `p` under crash pattern `pat`. -/
def CrashPattern.delivers {n : ℕ} (pat : CrashPattern n) (r : ℕ) (q p : Fin n) : Bool :=
  match pat.crashRound q with
  | none => true
  | some r₀ =>
      if r < r₀ then true
      else if r = r₀ then decide (p ∈ pat.delivered q)
      else false

/-- Boolean indicator of whether process `q` crashes strictly before round `r`. -/
def CrashPattern.crashedBefore {n : ℕ} (pat : CrashPattern n) (r : ℕ) (q : Fin n) : Bool :=
  match pat.crashRound q with
  | none => false
  | some r₀ => decide (r₀ < r)

/-- The set of processes that crash strictly before round `r` (i.e., during rounds `0, ..., r - 1`). -/
def crashedBy {n : ℕ} (pat : CrashPattern n) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun q : Fin n => pat.crashedBefore r q = true)

theorem mem_crashedBy {n : ℕ} (pat : CrashPattern n) (r : ℕ) (q : Fin n) :
    q ∈ crashedBy pat r ↔ ∃ r₀ < r, pat.crashRound q = some r₀ := by
  rw [crashedBy, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, CrashPattern.crashedBefore]
  cases hcr : pat.crashRound q with
  | none => simp
  | some r₀ => simp

theorem crashedBy_mono {n : ℕ} (pat : CrashPattern n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    crashedBy pat r₁ ⊆ crashedBy pat r₂ := by
  intro q hq
  rw [mem_crashedBy] at hq ⊢
  rcases hq with ⟨r₀, hr₀, hcr⟩
  exact ⟨r₀, by omega, hcr⟩

/-- Global state vector after `r` synchronous rounds of `proto` under `input` and `pat`. -/
def crashExecState {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (input : Fin n → Bool) (pat : CrashPattern n) : ℕ → Fin n → S
  | 0, p => proto.init p (input p)
  | r + 1, p =>
      proto.update r p (crashExecState proto input pat r p) (fun q =>
        if pat.delivers r q p then
          some (proto.send r q p (crashExecState proto input pat r q))
        else
          none)

/-- Final binary decision of process `p` after `R` synchronous rounds. -/
def crashExecOutput {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (input : Fin n → Bool) (pat : CrashPattern n) (p : Fin n) : Bool :=
  proto.decide p (crashExecState proto input pat R p)

/-- **Synchronous `f`-Crash Binary Consensus** (Lynch §6.2.1; Aguilera–Toueg 1999; Raynal Ch. 14):
1. **Agreement**: in every execution with at most `f` crashes during the `R` rounds, all
   non-crashed processes output the same bit.
2. **Validity**: in every execution with at most `f` crashes where all processes start with the
   same input `v`, every non-crashed process outputs `v`.
(Using the weaker unanimous-all-processes validity makes the round lower bound strictly stronger,
and also matches standard crash-consensus validity.) -/
structure SolvesCrashConsensus {n R : ℕ} {S M : Type*}
    (proto : CrashSyncProtocol n R S M) (f : ℕ) : Prop where
  agreement : ∀ (input : Fin n → Bool) (pat : CrashPattern n),
    (crashedBy pat R).card ≤ f →
    ∀ p q : Fin n, p ∉ crashedBy pat R → q ∉ crashedBy pat R →
      crashExecOutput proto input pat p = crashExecOutput proto input pat q
  validity : ∀ (input : Fin n → Bool) (pat : CrashPattern n) (v : Bool),
    (crashedBy pat R).card ≤ f →
    (∀ p : Fin n, input p = v) →
    ∀ p : Fin n, p ∉ crashedBy pat R →
      crashExecOutput proto input pat p = v

/-! ### 1-Crash-Per-Round Configurations and Aguilera–Toueg Bivalency Proof -/

section Bivalency

/-- A single-round crash action crashing at most one process. -/
private inductive RoundCrash (n : ℕ) where
  | quiet : RoundCrash n
  | crash : Fin n → Finset (Fin n) → RoundCrash n

/-- Configuration after `r` rounds: local states and set of processes crashed so far. -/
@[ext]
private structure CrashConfig (n : ℕ) (S : Type*) where
  state : Fin n → S
  crashed : Finset (Fin n)

private def initConfig {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (input : Fin n → Bool) : CrashConfig n S :=
  { state := fun p => proto.init p (input p), crashed := ∅ }

private def stepConfig {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (r : ℕ) (C : CrashConfig n S) (s : RoundCrash n) : CrashConfig n S :=
  let delivTo (q p : Fin n) : Bool :=
    if q ∈ C.crashed then false
    else match s with
      | .quiet => true
      | .crash c deliv => if q = c then decide (p ∈ deliv) else true
  { state := fun p => proto.update r p (C.state p) (fun q =>
      if delivTo q p then some (proto.send r q p (C.state q)) else none)
    crashed := match s with
      | .quiet => C.crashed
      | .crash c _ => insert c C.crashed }

private def execFromConfig {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M) :
    ℕ → CrashConfig n S → List (RoundCrash n) → CrashConfig n S
  | _, C, [] => C
  | r, C, s :: rest => execFromConfig proto (r + 1) (stepConfig proto r C s) rest

private theorem execFromConfig_append {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M) :
    ∀ (r : ℕ) (C : CrashConfig n S) (xs ys : List (RoundCrash n)),
      execFromConfig proto r C (xs ++ ys) =
        execFromConfig proto (r + xs.length) (execFromConfig proto r C xs) ys
  | _, _, [], _ => by simp [execFromConfig]
  | r, C, s :: xs, ys => by
    simp only [List.cons_append, execFromConfig, List.length_cons]
    rw [execFromConfig_append proto (r + 1) (stepConfig proto r C s) xs ys]
    have hadd : r + 1 + xs.length = r + (xs.length + 1) := by omega
    rw [hadd]

private theorem card_crashed_stepConfig_le {n R : ℕ} {S M : Type*}
    (proto : CrashSyncProtocol n R S M) (r : ℕ) (C : CrashConfig n S) (s : RoundCrash n) :
    (stepConfig proto r C s).crashed.card ≤ C.crashed.card + 1 := by
  cases s with
  | quiet =>
    simp [stepConfig]
  | crash c deliv =>
    simp only [stepConfig]
    exact Finset.card_insert_le c C.crashed

private theorem card_crashed_execFromConfig_le {n R : ℕ} {S M : Type*}
    (proto : CrashSyncProtocol n R S M) :
    ∀ (r : ℕ) (C : CrashConfig n S) (steps : List (RoundCrash n)),
      (execFromConfig proto r C steps).crashed.card ≤ C.crashed.card + steps.length
  | _, _, [] => by simp [execFromConfig]
  | r, C, s :: rest => by
    simp only [execFromConfig, List.length_cons]
    have h1 := card_crashed_execFromConfig_le proto (r + 1) (stepConfig proto r C s) rest
    have h2 := card_crashed_stepConfig_le proto r C s
    omega

/-- Convert a list of 1-crash-per-round actions (starting at round `r0`) into a `CrashPattern`. -/
private def stepsToPattern {n : ℕ} : ℕ → List (RoundCrash n) → CrashPattern n
  | _, [] => { crashRound := fun _ => none, delivered := fun _ => ∅ }
  | r, .quiet :: rest => stepsToPattern (r + 1) rest
  | r, .crash c deliv :: rest =>
      let tail := stepsToPattern (r + 1) rest
      { crashRound := fun q => if q = c then some r else tail.crashRound q
        delivered := fun q => if q = c then deliv else tail.delivered q }

private theorem stepsToPattern_crashRound_ge {n : ℕ} :
    ∀ (r0 : ℕ) (steps : List (RoundCrash n)) (q : Fin n) (r : ℕ),
      (stepsToPattern r0 steps).crashRound q = some r → r0 ≤ r
  | _, [], _, _, h => by simp [stepsToPattern] at h
  | r0, .quiet :: rest, q, r, h => by
    have := stepsToPattern_crashRound_ge (r0 + 1) rest q r h
    omega
  | r0, .crash c deliv :: rest, q, r, h => by
    simp only [stepsToPattern] at h
    by_cases hqc : q = c
    · simp only [hqc, ↓reduceIte, Option.some.injEq] at h
      omega
    · simp only [hqc, ↓reduceIte] at h
      have := stepsToPattern_crashRound_ge (r0 + 1) rest q r h
      omega

private theorem execFromConfig_eq_crashExec {n R : ℕ} {S M : Type*}
    (proto : CrashSyncProtocol n R S M) (input : Fin n → Bool)
    (steps : List (RoundCrash n)) :
    ∀ (k : ℕ), k ≤ steps.length →
      (execFromConfig proto 0 (initConfig proto input) (steps.take k)).state =
        crashExecState proto input (stepsToPattern 0 steps) k ∧
      (execFromConfig proto 0 (initConfig proto input) (steps.take k)).crashed =
        crashedBy (stepsToPattern 0 steps) k := by
  have hstep_match : ∀ (r0 : ℕ) (xs : List (RoundCrash n)) (k : ℕ) (hk : k < xs.length),
      (∀ q p : Fin n, q ∉ crashedBy (stepsToPattern r0 xs) (r0 + k) →
        (stepsToPattern r0 xs).delivers (r0 + k) q p =
          (match xs[k] with
           | .quiet => true
           | .crash c deliv => if q = c then decide (p ∈ deliv) else true)) ∧
      (crashedBy (stepsToPattern r0 xs) (r0 + k + 1) =
        match xs[k] with
        | .quiet => crashedBy (stepsToPattern r0 xs) (r0 + k)
        | .crash c _ => insert c (crashedBy (stepsToPattern r0 xs) (r0 + k))) := by
    intro r0 xs
    induction xs generalizing r0 with
    | nil =>
      intro k hk; simp at hk
    | cons s rest ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        constructor
        · intro q p _
          cases s with
          | quiet =>
            simp only [CrashPattern.delivers]
            cases hcr : (stepsToPattern r0 (.quiet :: rest)).crashRound q with
            | none => rfl
            | some r₁ =>
              have hge : r0 + 1 ≤ r₁ := stepsToPattern_crashRound_ge (r0 + 1) rest q r₁ hcr
              have hlt : r0 < r₁ := by omega
              simp [hlt]
          | crash c deliv =>
            simp only [CrashPattern.delivers, stepsToPattern]
            by_cases hqc : q = c
            · simp [hqc]
            · simp only [hqc, ↓reduceIte]
              cases hcr : (stepsToPattern (r0 + 1) rest).crashRound q with
              | none => rfl
              | some r₁ =>
                have hge : r0 + 1 ≤ r₁ := stepsToPattern_crashRound_ge (r0 + 1) rest q r₁ hcr
                have hlt : r0 < r₁ := by omega
                simp [hlt]
        · ext u
          cases s with
          | quiet =>
            simp only [mem_crashedBy]
            constructor
            · rintro ⟨r₁, hr₁, hcr⟩
              have hge := stepsToPattern_crashRound_ge (r0 + 1) rest u r₁ hcr
              omega
            · rintro ⟨r₁, hr₁, hcr⟩
              have hge := stepsToPattern_crashRound_ge (r0 + 1) rest u r₁ hcr
              omega
          | crash c deliv =>
            simp only [Finset.mem_insert, mem_crashedBy, stepsToPattern]
            by_cases huc : u = c
            · subst huc
              simp only [↓reduceIte, Option.some.injEq, true_or, iff_true]
              exact ⟨r0, by omega, rfl⟩
            · simp only [huc, ↓reduceIte, false_or]
              constructor
              · rintro ⟨r₁, hr₁, hcr⟩
                have hge := stepsToPattern_crashRound_ge (r0 + 1) rest u r₁ hcr
                omega
              · rintro ⟨r₁, hr₁, hcr⟩
                have hge := stepsToPattern_crashRound_ge (r0 + 1) rest u r₁ hcr
                omega
      | succ k =>
        have hk' : k < rest.length := by
          simp only [List.length_cons] at hk
          omega
        have hih := ih (r0 + 1) k hk'
        have hadd1 : r0 + (k + 1) = r0 + 1 + k := by omega
        simp only [List.getElem_cons_succ, hadd1]
        cases s with
        | quiet =>
          exact hih
        | crash c deliv =>
          constructor
          · intro q p hqNot
            have hqc : q ≠ c := by
              intro hEq
              apply hqNot
              rw [mem_crashedBy]
              exact ⟨r0, by omega, by simp [stepsToPattern, hEq]⟩
            have hqNot' : q ∉ crashedBy (stepsToPattern (r0 + 1) rest) (r0 + 1 + k) := by
              intro hmem
              apply hqNot
              rw [mem_crashedBy] at hmem ⊢
              rcases hmem with ⟨r₁, hr₁, hcr⟩
              exact ⟨r₁, hr₁, by simp [stepsToPattern, hqc, hcr]⟩
            have hdelivEq : (stepsToPattern r0 (.crash c deliv :: rest)).delivers (r0 + 1 + k) q p =
                (stepsToPattern (r0 + 1) rest).delivers (r0 + 1 + k) q p := by
              simp [CrashPattern.delivers, stepsToPattern, hqc]
            rw [hdelivEq]
            exact hih.1 q p hqNot'
          · ext u
            have hmem := congrArg (fun S => u ∈ S) hih.2
            by_cases huc : u = c
            · subst huc
              cases rest[k] with
              | quiet =>
                simp only [mem_crashedBy, stepsToPattern, ↓reduceIte, Option.some.injEq]
                constructor <;> (intro _; exact ⟨r0, by omega, rfl⟩)
              | crash c' _ =>
                simp only [Finset.mem_insert, mem_crashedBy, stepsToPattern, ↓reduceIte,
                  Option.some.injEq]
                constructor
                · intro _; right; exact ⟨r0, by omega, rfl⟩
                · intro _; exact ⟨r0, by omega, rfl⟩
            · cases hrk : rest[k] with
              | quiet =>
                rw [hrk] at hmem
                simp only [mem_crashedBy, stepsToPattern, huc, ↓reduceIte] at hmem ⊢
                exact iff_of_eq hmem
              | crash c' deliv' =>
                rw [hrk] at hmem
                simp only [Finset.mem_insert, mem_crashedBy, stepsToPattern, huc, ↓reduceIte] at hmem ⊢
                exact iff_of_eq hmem
  intro k hk
  induction k with
  | zero =>
    have hcb : crashedBy (stepsToPattern 0 steps) 0 = ∅ := by
      ext q
      simp only [mem_crashedBy, Finset.notMem_empty, iff_false, not_exists]
      intro r₀ hr₀
      omega
    exact ⟨rfl, hcb.symm⟩
  | succ k ih =>
    have hklt : k < steps.length := by omega
    obtain ⟨ihS, ihC⟩ := ih (by omega)
    have htake : steps.take (k + 1) = steps.take k ++ [steps[k]] := List.take_succ_eq_append_getElem hklt
    rw [htake, execFromConfig_append]
    have hlen : (steps.take k).length = k := List.length_take_of_le (by omega)
    simp only [Nat.zero_add, hlen, execFromConfig]
    have hm := hstep_match 0 steps k hklt
    simp only [Nat.zero_add] at hm
    constructor
    · funext p
      rw [crashExecState]
      dsimp only [stepConfig]
      rw [ihS, ihC]
      congr 1
      funext q
      by_cases hq : q ∈ crashedBy (stepsToPattern 0 steps) k
      · simp only [hq, ↓reduceIte, Bool.false_eq_true]
        obtain ⟨r₁, hr₁, hcr⟩ := (mem_crashedBy _ _ _).1 hq
        have hdelF : (stepsToPattern 0 steps).delivers k q p = false := by
          simp only [CrashPattern.delivers, hcr]
          have h1 : ¬ (k < r₁) := by omega
          have h2 : ¬ (k = r₁) := by omega
          simp [h1, h2]
        simp [hdelF]
      · simp only [hq, ↓reduceIte]
        rw [hm.1 q p hq]
    · dsimp only [stepConfig]
      rw [ihC, hm.2]

/-- A round-`r` configuration `C` can reach decision `b` in `f - r` further 1-crash-per-round steps. -/
private def CanDecide {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (f r : ℕ) (C : CrashConfig n S) (b : Bool) : Prop :=
  ∃ steps : List (RoundCrash n),
    steps.length = f - r ∧
    ∀ p : Fin n, p ∉ (execFromConfig proto r C steps).crashed →
      proto.decide p ((execFromConfig proto r C steps).state p) = b

private def Bivalent {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (f r : ℕ) (C : CrashConfig n S) : Prop :=
  CanDecide proto f r C false ∧ CanDecide proto f r C true

private def Univalent {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (f r : ℕ) (C : CrashConfig n S) (b : Bool) : Prop :=
  CanDecide proto f r C b ∧ ¬ CanDecide proto f r C (!b)

private def ReachableAt {n R : ℕ} {S M : Type*} (proto : CrashSyncProtocol n R S M)
    (r : ℕ) (C : CrashConfig n S) : Prop :=
  ∃ (input : Fin n → Bool) (pre : List (RoundCrash n)),
    pre.length = r ∧ C = execFromConfig proto 0 (initConfig proto input) pre

private theorem reachableAt_card_crashed_le {n R : ℕ} {S M : Type*}
    {proto : CrashSyncProtocol n R S M} {r : ℕ} {C : CrashConfig n S}
    (hreach : ReachableAt proto r C) :
    C.crashed.card ≤ r := by
  rcases hreach with ⟨input, pre, hlen, rfl⟩
  have h := card_crashed_execFromConfig_le proto 0 (initConfig proto input) pre
  simp only [initConfig, Finset.card_empty, Nat.zero_add, hlen] at h
  exact h

private theorem reachableAt_step {n R : ℕ} {S M : Type*}
    {proto : CrashSyncProtocol n R S M} {r : ℕ} {C : CrashConfig n S}
    (hreach : ReachableAt proto r C) (s : RoundCrash n) :
    ReachableAt proto (r + 1) (stepConfig proto r C s) := by
  rcases hreach with ⟨input, pre, hlen, rfl⟩
  refine ⟨input, pre ++ [s], by simp [hlen], ?_⟩
  rw [execFromConfig_append]
  simp [hlen, execFromConfig]

/-- Every `(f - r)`-step 1-crash-per-round completion of a reachable round-`r` configuration
produces a valid `f`-crash execution of `proto`, so all non-crashed processes agree on a single
boolean output. -/
private theorem reachableAt_completion_decides {n f : ℕ} {S M : Type*}
    (hn : f + 2 ≤ n) (proto : CrashSyncProtocol n f S M)
    (hsol : SolvesCrashConsensus proto f)
    {r : ℕ} (hr : r ≤ f) {C : CrashConfig n S} (hreach : ReachableAt proto r C)
    (steps : List (RoundCrash n)) (hsteps : steps.length = f - r) :
    ∃ b : Bool, ∀ p : Fin n, p ∉ (execFromConfig proto r C steps).crashed →
      proto.decide p ((execFromConfig proto r C steps).state p) = b := by
  rcases hreach with ⟨input, pre, hpre, rfl⟩
  let full := pre ++ steps
  have hfullLen : full.length = f := by simp [full, hpre]; omega
  have hEq := execFromConfig_eq_crashExec proto input full f (by omega)
  have htake : full.take f = full := List.take_of_length_le (by omega)
  rw [htake] at hEq
  have hfin : execFromConfig proto r (execFromConfig proto 0 (initConfig proto input) pre) steps =
      execFromConfig proto 0 (initConfig proto input) full := by
    rw [execFromConfig_append]
    simp [hpre]
  have hcard : (crashedBy (stepsToPattern 0 full) f).card ≤ f := by
    rw [← hEq.2]
    have h := card_crashed_execFromConfig_le proto 0 (initConfig proto input) full
    simp only [initConfig, Finset.card_empty, Nat.zero_add, hfullLen] at h
    exact h
  have hlt : (crashedBy (stepsToPattern 0 full) f).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨crashExecOutput proto input (stepsToPattern 0 full) p₀, ?_⟩
  intro p hp
  rw [hfin] at hp ⊢
  rw [hEq.2] at hp
  rw [hEq.1]
  exact hsol.agreement input (stepsToPattern 0 full) hcard p p₀ hp hp₀

/-- If a single non-crashed process outputs `b` at the end of a completion of a reachable
configuration `C`, then `CanDecide proto f r C b`. -/
private theorem canDecide_of_witness {n f : ℕ} {S M : Type*}
    (hn : f + 2 ≤ n) (proto : CrashSyncProtocol n f S M)
    (hsol : SolvesCrashConsensus proto f)
    {r : ℕ} (hr : r ≤ f) {C : CrashConfig n S} (hreach : ReachableAt proto r C)
    (steps : List (RoundCrash n)) (hsteps : steps.length = f - r)
    {p : Fin n} (hp : p ∉ (execFromConfig proto r C steps).crashed) :
    CanDecide proto f r C (proto.decide p ((execFromConfig proto r C steps).state p)) := by
  obtain ⟨b, hb⟩ := reachableAt_completion_decides hn proto hsol hr hreach steps hsteps
  have hpEq := hb p hp
  rw [hpEq]
  exact ⟨steps, hsteps, hb⟩

/-- Every reachable round-`r` configuration (`r ≤ f`) is either `Bivalent` or `Univalent` for some
bit `b`. -/
private theorem univalent_of_not_bivalent {n f : ℕ} {S M : Type*}
    (hn : f + 2 ≤ n) (proto : CrashSyncProtocol n f S M)
    (hsol : SolvesCrashConsensus proto f)
    {r : ℕ} (hr : r ≤ f) {C : CrashConfig n S} (hreach : ReachableAt proto r C)
    (hnot : ¬ Bivalent proto f r C) :
    ∃ b : Bool, Univalent proto f r C b := by
  obtain ⟨b, hb⟩ := reachableAt_completion_decides hn proto hsol hr hreach
    (List.replicate (f - r) .quiet) (by simp)
  have hcan : CanDecide proto f r C b := ⟨List.replicate (f - r) .quiet, by simp, hb⟩
  refine ⟨b, hcan, fun hother => hnot ?_⟩
  cases b with
  | false => exact ⟨hcan, hother⟩
  | true => exact ⟨hother, hcan⟩

/-- If two configurations `C₁, C₂` agree on all states outside `{q}` and have the same crashed set
containing `q`, then running any number of quiet rounds preserves agreement on all states outside
`{q}`. -/
private theorem quiet_preserves_state_outside {n R : ℕ} {S M : Type*}
    (proto : CrashSyncProtocol n R S M) :
    ∀ (k r : ℕ) (C₁ C₂ : CrashConfig n S) (q : Fin n),
      C₁.crashed = C₂.crashed →
      q ∈ C₁.crashed →
      (∀ w : Fin n, w ≠ q → C₁.state w = C₂.state w) →
      (execFromConfig proto r C₁ (List.replicate k .quiet)).crashed = C₁.crashed ∧
      (execFromConfig proto r C₂ (List.replicate k .quiet)).crashed = C₁.crashed ∧
      ∀ w : Fin n, w ≠ q →
        (execFromConfig proto r C₁ (List.replicate k .quiet)).state w =
          (execFromConfig proto r C₂ (List.replicate k .quiet)).state w
  | 0, _, C₁, C₂, _, hcr, _, hst =>
    ⟨rfl, hcr.symm, hst⟩
  | k + 1, r, C₁, C₂, q, hcr, hq, hst => by
    simp only [List.replicate_succ, execFromConfig]
    have hcr' : (stepConfig proto r C₁ .quiet).crashed = (stepConfig proto r C₂ .quiet).crashed := by
      simp [stepConfig, hcr]
    have hq' : q ∈ (stepConfig proto r C₁ .quiet).crashed := by
      simp [stepConfig, hq]
    have hst' : ∀ w : Fin n, w ≠ q →
        (stepConfig proto r C₁ .quiet).state w = (stepConfig proto r C₂ .quiet).state w := by
      intro w hw
      simp only [stepConfig]
      rw [hst w hw]
      congr 1
      funext u
      by_cases hu : u = q
      · subst hu
        simp [hq, ← hcr]
      · rw [hcr, hst u hu]
    have hrec := quiet_preserves_state_outside proto k (r + 1)
      (stepConfig proto r C₁ .quiet) (stepConfig proto r C₂ .quiet) q hcr' hq' hst'
    simpa [stepConfig] using hrec

/-- **Base Case (`r = 0`)**: for `f ≥ 1` and `n ≥ f + 2`, there exists a bivalent initial
configuration. -/
private theorem exists_bivalent_init {n f : ℕ} {S M : Type*}
    (hn : f + 2 ≤ n) (hf : 1 ≤ f) (proto : CrashSyncProtocol n f S M)
    (hsol : SolvesCrashConsensus proto f) :
    ∃ input : Fin n → Bool, Bivalent proto f 0 (initConfig proto input) := by
  let inp (k : ℕ) : Fin n → Bool := fun p => decide (p.val < k)
  let qsteps : List (RoundCrash n) := List.replicate f .quiet
  by_contra hnone
  push Not at hnone
  have hreach0 : ∀ k : ℕ, ReachableAt proto 0 (initConfig proto (inp k)) :=
    fun k => ⟨inp k, [], rfl, rfl⟩
  have hval0 : Univalent proto f 0 (initConfig proto (inp 0)) false := by
    obtain ⟨b, hb⟩ := univalent_of_not_bivalent hn proto hsol (Nat.zero_le f) (hreach0 0)
      (hnone (inp 0))
    have hcanF : CanDecide proto f 0 (initConfig proto (inp 0)) false := by
      refine ⟨qsteps, by simp [qsteps], ?_⟩
      intro p hp
      have hEq := execFromConfig_eq_crashExec proto (inp 0) qsteps f (by simp [qsteps])
      have htake : qsteps.take f = qsteps := by simp [qsteps]
      rw [htake] at hEq
      have hcard : (crashedBy (stepsToPattern 0 qsteps) f).card ≤ f := by
        rw [← hEq.2]
        have h := card_crashed_execFromConfig_le proto 0 (initConfig proto (inp 0)) qsteps
        simp [initConfig, qsteps] at h
        exact h
      rw [hEq.2] at hp
      rw [hEq.1]
      exact hsol.validity (inp 0) (stepsToPattern 0 qsteps) false hcard
        (fun q => by simp [inp]) p hp
    cases b with
    | false => exact hb
    | true => exact absurd hcanF hb.2
  have hvalN : Univalent proto f 0 (initConfig proto (inp n)) true := by
    obtain ⟨b, hb⟩ := univalent_of_not_bivalent hn proto hsol (Nat.zero_le f) (hreach0 n)
      (hnone (inp n))
    have hcanT : CanDecide proto f 0 (initConfig proto (inp n)) true := by
      refine ⟨qsteps, by simp [qsteps], ?_⟩
      intro p hp
      have hEq := execFromConfig_eq_crashExec proto (inp n) qsteps f (by simp [qsteps])
      have htake : qsteps.take f = qsteps := by simp [qsteps]
      rw [htake] at hEq
      have hcard : (crashedBy (stepsToPattern 0 qsteps) f).card ≤ f := by
        rw [← hEq.2]
        have h := card_crashed_execFromConfig_le proto 0 (initConfig proto (inp n)) qsteps
        simp [initConfig, qsteps] at h
        exact h
      rw [hEq.2] at hp
      rw [hEq.1]
      exact hsol.validity (inp n) (stepsToPattern 0 qsteps) true hcard
        (fun q => by simp [inp, q.isLt]) p hp
    cases b with
    | true => exact hb
    | false => exact absurd hcanT hb.2
  have hexFlip : ∃ k < n,
      Univalent proto f 0 (initConfig proto (inp k)) false ∧
      Univalent proto f 0 (initConfig proto (inp (k + 1))) true := by
    suffices h : ∀ m ≤ n, Univalent proto f 0 (initConfig proto (inp m)) true →
        ∃ k < m, Univalent proto f 0 (initConfig proto (inp k)) false ∧
          Univalent proto f 0 (initConfig proto (inp (k + 1))) true by
      exact h n le_rfl hvalN
    intro m
    induction m with
    | zero =>
      intro _ hT
      exact absurd hval0.1 hT.2
    | succ m ih =>
      intro hm hT
      obtain ⟨b, hb⟩ := univalent_of_not_bivalent hn proto hsol (Nat.zero_le f) (hreach0 m)
        (hnone (inp m))
      cases b with
      | false =>
        exact ⟨m, Nat.lt_succ_self m, hb, hT⟩
      | true =>
        obtain ⟨k, hk, hF, hT'⟩ := ih (by omega) hb
        exact ⟨k, by omega, hF, hT'⟩
  obtain ⟨k, hk, hFk, hTk1⟩ := hexFlip
  let q : Fin n := ⟨k, hk⟩
  let steps : List (RoundCrash n) := .crash q ∅ :: List.replicate (f - 1) .quiet
  have hstepsLen : steps.length = f - 0 := by simp [steps]; omega
  let C₁ := stepConfig proto 0 (initConfig proto (inp k)) (.crash q ∅)
  let C₂ := stepConfig proto 0 (initConfig proto (inp (k + 1))) (.crash q ∅)
  have hcr : C₁.crashed = C₂.crashed := by simp [C₁, C₂, stepConfig, initConfig]
  have hqMem : q ∈ C₁.crashed := by simp [C₁, stepConfig, initConfig]
  have hst : ∀ w : Fin n, w ≠ q → C₁.state w = C₂.state w := by
    intro w hw
    have hwval : w.val ≠ k := fun h => hw (Fin.ext h)
    have hwinp : inp k w = inp (k + 1) w := by
      simp only [inp]
      by_cases hlt : w.val < k
      · have hlt2 : w.val < k + 1 := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ (w.val < k + 1) := by omega
        simp [hlt, hlt2]
    simp only [C₁, C₂, stepConfig, initConfig, hwinp]
    congr 1
    funext u
    by_cases huq : u = q
    · simp [huq]
    · have huval : u.val ≠ k := fun h => huq (Fin.ext h)
      have huinp : inp k u = inp (k + 1) u := by
        simp only [inp]
        by_cases hlt : u.val < k
        · have hlt2 : u.val < k + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ (u.val < k + 1) := by omega
          simp [hlt, hlt2]
      simp [huq, huinp]
  have hqPres := quiet_preserves_state_outside proto (f - 1) 1 C₁ C₂ q hcr hqMem hst
  have hexW : ∃ w : Fin n, w ≠ q := by
    have hlt : ({q} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨w, by simpa using hw⟩
  obtain ⟨w, hwq⟩ := hexW
  have hwNot1 : w ∉ (execFromConfig proto 0 (initConfig proto (inp k)) steps).crashed := by
    simp only [steps, execFromConfig]
    rw [hqPres.1]
    simp [C₁, stepConfig, initConfig, hwq]
  have hwNot2 : w ∉ (execFromConfig proto 0 (initConfig proto (inp (k + 1))) steps).crashed := by
    simp only [steps, execFromConfig]
    rw [hqPres.2.1]
    simp [C₁, stepConfig, initConfig, hwq]
  have hdecEq :
      proto.decide w ((execFromConfig proto 0 (initConfig proto (inp k)) steps).state w) =
        proto.decide w ((execFromConfig proto 0 (initConfig proto (inp (k + 1))) steps).state w) := by
    simp only [steps, execFromConfig]
    rw [hqPres.2.2 w hwq]
  have hcan1 := canDecide_of_witness hn proto hsol (Nat.zero_le f) (hreach0 k) steps hstepsLen hwNot1
  have hcan2 := canDecide_of_witness hn proto hsol (Nat.zero_le f) (hreach0 (k + 1)) steps hstepsLen hwNot2
  rw [← hdecEq] at hcan2
  cases hd : proto.decide w ((execFromConfig proto 0 (initConfig proto (inp k)) steps).state w) with
  | false =>
    rw [hd] at hcan2
    exact hTk1.2 hcan2
  | true =>
    rw [hd] at hcan1
    exact hFk.2 hcan1

/-- Finite-set flip lemma: if a property holds on `Finset.univ` and fails on `S`, then there exist
`S₂` and `q ∉ S₂` such that the property holds on `insert q S₂` and fails on `S₂`. -/
private theorem finset_exists_flip {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) (S : Finset α) (hU : P Finset.univ) (hS : ¬ P S) :
    ∃ (S₂ : Finset α) (q : α), q ∉ S₂ ∧ P (insert q S₂) ∧ ¬ P S₂ := by
  suffices h : ∀ k (T : Finset α), (Finset.univ \ T).card = k → ¬ P T →
      ∃ (S₂ : Finset α) (q : α), q ∉ S₂ ∧ P (insert q S₂) ∧ ¬ P S₂ by
    exact h (Finset.univ \ S).card S rfl hS
  intro k
  induction k with
  | zero =>
    intro T hcard hT
    have hEq : T = Finset.univ := by
      have hempty : Finset.univ \ T = ∅ := Finset.card_eq_zero.1 hcard
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ T := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at this
      exact Finset.notMem_empty x this
    subst hEq
    exact absurd hU hT
  | succ k ih =>
    intro T hcard hT
    have hnonempty : (Finset.univ \ T).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q, hq⟩ := hnonempty
    have hqNot : q ∉ T := (Finset.mem_sdiff.1 hq).2
    by_cases hP : P (insert q T)
    · exact ⟨T, q, hqNot, hP, hT⟩
    · have hcard' : (Finset.univ \ insert q T).card = k := by
        have hEq : Finset.univ \ insert q T = (Finset.univ \ T).erase q := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
            Finset.mem_erase]
        rw [hEq]
        have := Finset.card_erase_add_one hq
        omega
      exact ih (insert q T) hcard' hP

/-- **Aguilera–Toueg Inductive Bivalency Step (`r < f`)**:
Every reachable bivalent round-`r` configuration (`r < f`) has a 1-crash-per-round successor
`stepConfig proto r C s` that is still bivalent. -/
private theorem exists_bivalent_step {n f : ℕ} {S M : Type*}
    (hn : f + 2 ≤ n) (proto : CrashSyncProtocol n f S M)
    (hsol : SolvesCrashConsensus proto f)
    {r : ℕ} (hr : r < f) {C : CrashConfig n S}
    (hreach : ReachableAt proto r C) (hbiv : Bivalent proto f r C) :
    ∃ s : RoundCrash n, Bivalent proto f (r + 1) (stepConfig proto r C s) := by
  by_contra hnone
  push Not at hnone
  have huni : ∀ s : RoundCrash n, ∃ b : Bool, Univalent proto f (r + 1) (stepConfig proto r C s) b :=
    fun s => univalent_of_not_bivalent hn proto hsol (by omega) (reachableAt_step hreach s) (hnone s)
  obtain ⟨b, hb_ff⟩ := huni .quiet
  have hcanOther : CanDecide proto f r C (!b) := by
    cases b with
    | false => exact hbiv.2
    | true => exact hbiv.1
  rcases hcanOther with ⟨steps, hstepsLen, hstepsDec⟩
  cases steps with
  | nil =>
    simp at hstepsLen
    omega
  | cons s₀ rest =>
    have hrestLen : rest.length = f - (r + 1) := by
      simp only [List.length_cons] at hstepsLen
      omega
    have hcan_s₀ : CanDecide proto f (r + 1) (stepConfig proto r C s₀) (!b) :=
      ⟨rest, hrestLen, hstepsDec⟩
    have hs₀_not_quiet : s₀ ≠ .quiet := by
      intro hEq
      subst hEq
      exact hb_ff.2 hcan_s₀
    cases s₀ with
    | quiet => exact absurd rfl hs₀_not_quiet
    | crash p S_deliv =>
      have huni_D : Univalent proto f (r + 1) (stepConfig proto r C (.crash p S_deliv)) (!b) := by
        obtain ⟨b', hb'⟩ := huni (.crash p S_deliv)
        by_cases hbb' : b' = !b
        · subst hbb'; exact hb'
        · have hb'Eq : b' = b := by cases b <;> cases b' <;> simp_all
          subst hb'Eq
          exact absurd hcan_s₀ hb'.2
      have huni_Dall : Univalent proto f (r + 1) (stepConfig proto r C (.crash p Finset.univ)) b := by
        obtain ⟨b', hb'⟩ := huni (.crash p Finset.univ)
        have hstAll : (stepConfig proto r C (.crash p Finset.univ)).state =
            (stepConfig proto r C .quiet).state := by
          funext w
          simp only [stepConfig]
          congr 1
          funext u
          by_cases hu : u ∈ C.crashed
          · simp [hu]
          · by_cases hup : u = p <;> simp [hu, hup]
        have hsame : b' = b := by
          by_cases hlast : r + 1 = f
          · have hcard : (stepConfig proto r C (.crash p Finset.univ)).crashed.card ≤ f := by
              have h1 := card_crashed_stepConfig_le proto r C (.crash p Finset.univ)
              have h2 := reachableAt_card_crashed_le hreach
              omega
            have hlt : (stepConfig proto r C (.crash p Finset.univ)).crashed.card <
                (Finset.univ : Finset (Fin n)).card := by
              rw [Finset.card_univ, Fintype.card_fin]
              omega
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            have hw_ff : w ∉ (stepConfig proto r C .quiet).crashed := by
              simp only [stepConfig, Finset.mem_insert, not_or] at hw ⊢
              exact hw.2
            have hcan1 := canDecide_of_witness hn proto hsol (by omega)
              (reachableAt_step hreach (.crash p Finset.univ)) [] (by simp; omega)
              (by simpa [execFromConfig] using hw)
            have hcan2 := canDecide_of_witness hn proto hsol (by omega)
              (reachableAt_step hreach .quiet) [] (by simp; omega)
              (by simpa [execFromConfig] using hw_ff)
            simp only [execFromConfig, hstAll] at hcan1 hcan2
            by_contra hne
            have hb'Eq : b' = !b := by cases b <;> cases b' <;> simp_all
            subst hb'Eq
            cases hd : proto.decide w ((stepConfig proto r C .quiet).state w) with
            | false =>
              rw [hd] at hcan1 hcan2
              cases b with
              | false => exact hb'.2 hcan1
              | true => exact hb_ff.2 hcan2
            | true =>
              rw [hd] at hcan1 hcan2
              cases b with
              | false => exact hb_ff.2 hcan2
              | true => exact hb'.2 hcan1
          · have hnextEq :
                stepConfig proto (r + 1) (stepConfig proto r C .quiet) (.crash p ∅) =
                  stepConfig proto (r + 1) (stepConfig proto r C (.crash p Finset.univ)) .quiet := by
              let Cq := stepConfig proto r C .quiet
              let Ca := stepConfig proto r C (.crash p Finset.univ)
              have hstAll' : Ca.state = Cq.state := hstAll
              have hcrQ : Cq.crashed = C.crashed := rfl
              have hcrA : Ca.crashed = insert p C.crashed := rfl
              apply CrashConfig.ext
              · funext w
                change proto.update (r + 1) w (Cq.state w)
                    (fun u => if (if u ∈ Cq.crashed then false
                      else if u = p then decide (w ∈ (∅ : Finset (Fin n))) else true) = true
                      then some (proto.send (r + 1) u w (Cq.state u)) else none) =
                  proto.update (r + 1) w (Ca.state w)
                    (fun u => if (if u ∈ Ca.crashed then false else true) = true
                      then some (proto.send (r + 1) u w (Ca.state u)) else none)
                rw [hstAll', hcrQ, hcrA]
                congr 1
                funext u
                by_cases hu : u ∈ C.crashed
                · simp [hu]
                · by_cases hup : u = p <;> simp [hu, hup]
              · change insert p Cq.crashed = Ca.crashed
                rw [hcrQ, hcrA]
            let tail : List (RoundCrash n) := List.replicate (f - (r + 2)) .quiet
            let steps1 : List (RoundCrash n) := .crash p ∅ :: tail
            let steps2 : List (RoundCrash n) := .quiet :: tail
            have hlen1 : steps1.length = f - (r + 1) := by simp [steps1, tail]; omega
            have hlen2 : steps2.length = f - (r + 1) := by simp [steps2, tail]; omega
            have hexecEq :
                execFromConfig proto (r + 1) (stepConfig proto r C .quiet) steps1 =
                  execFromConfig proto (r + 1) (stepConfig proto r C (.crash p Finset.univ)) steps2 := by
              simp only [steps1, steps2, execFromConfig, hnextEq]
            obtain ⟨d, hd⟩ := reachableAt_completion_decides hn proto hsol (by omega)
              (reachableAt_step hreach .quiet) steps1 hlen1
            have hcan1 : CanDecide proto f (r + 1) (stepConfig proto r C .quiet) d :=
              ⟨steps1, hlen1, hd⟩
            have hcan2 : CanDecide proto f (r + 1) (stepConfig proto r C (.crash p Finset.univ)) d :=
              ⟨steps2, hlen2, by rw [← hexecEq]; exact hd⟩
            have hd1 : d = b := by
              by_contra hne
              have : d = !b := by cases d <;> cases b <;> simp_all
              rw [this] at hcan1
              exact hb_ff.2 hcan1
            have hd2 : d = b' := by
              by_contra hne
              have : d = !b' := by cases d <;> cases b' <;> simp_all
              rw [this] at hcan2
              exact hb'.2 hcan2
            rw [← hd2, hd1]
        subst hsame
        exact hb'
      let P : Finset (Fin n) → Prop :=
        fun T => Univalent proto f (r + 1) (stepConfig proto r C (.crash p T)) b
      have hnotS : ¬ P S_deliv := fun hP => huni_D.2 (by simpa using hP.1)
      obtain ⟨S₂, q, _, hD₁, hnotD₂⟩ := finset_exists_flip P S_deliv huni_Dall hnotS
      have hD₂ : Univalent proto f (r + 1) (stepConfig proto r C (.crash p S₂)) (!b) := by
        obtain ⟨b', hb'⟩ := huni (.crash p S₂)
        by_cases hbb' : b' = !b
        · subst hbb'; exact hb'
        · have : b' = b := by cases b <;> cases b' <;> simp_all
          subst this
          exact absurd hb' hnotD₂
      let D₁ := stepConfig proto r C (.crash p (insert q S₂))
      let D₂ := stepConfig proto r C (.crash p S₂)
      have hDcr : D₁.crashed = D₂.crashed := rfl
      have hDst : ∀ w : Fin n, w ≠ q → D₁.state w = D₂.state w := by
        intro w hw
        simp only [D₁, D₂, stepConfig]
        congr 1
        funext u
        by_cases hu : u ∈ C.crashed
        · simp [hu]
        · by_cases hup : u = p
          · simp [hup, hw]
          · simp [hu, hup]
      by_cases hlast : r + 1 = f
      · have hcard : (insert q D₁.crashed).card ≤ f + 1 := by
          have h1 := Finset.card_insert_le q D₁.crashed
          have h2 : D₁.crashed.card ≤ C.crashed.card + 1 :=
            card_crashed_stepConfig_le proto r C (.crash p (insert q S₂))
          have h3 := reachableAt_card_crashed_le hreach
          omega
        have hlt : (insert q D₁.crashed).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hwq : w ≠ q := by
          intro hEq; exact hw (Finset.mem_insert.2 (Or.inl hEq))
        have hwD₁ : w ∉ D₁.crashed := fun h => hw (Finset.mem_insert.2 (Or.inr h))
        have hwD₂ : w ∉ D₂.crashed := by rw [← hDcr]; exact hwD₁
        have hcan1 := canDecide_of_witness hn proto hsol (by omega)
          (reachableAt_step hreach (.crash p (insert q S₂))) [] (by simp; omega)
          (by simpa [execFromConfig] using hwD₁)
        have hcan2 := canDecide_of_witness hn proto hsol (by omega)
          (reachableAt_step hreach (.crash p S₂)) [] (by simp; omega)
          (by simpa [execFromConfig] using hwD₂)
        simp only [execFromConfig] at hcan1 hcan2
        rw [hDst w hwq] at hcan1
        cases hd : proto.decide w (D₂.state w) with
        | false =>
          rw [hd] at hcan1 hcan2
          cases b with
          | false => exact hD₂.2 hcan2
          | true => exact hD₁.2 hcan1
        | true =>
          rw [hd] at hcan1 hcan2
          cases b with
          | false => exact hD₁.2 hcan1
          | true => exact hD₂.2 hcan2
      · let E₁ := stepConfig proto (r + 1) D₁ (.crash q ∅)
        let E₂ := stepConfig proto (r + 1) D₂ (.crash q ∅)
        have hEcr : E₁.crashed = E₂.crashed := by simp [E₁, E₂, stepConfig, hDcr]
        have hEqMem : q ∈ E₁.crashed := by simp [E₁, stepConfig]
        have hEst : ∀ w : Fin n, w ≠ q → E₁.state w = E₂.state w := by
          intro w hw
          simp only [E₁, E₂, stepConfig]
          rw [hDst w hw]
          congr 1
          funext u
          by_cases huq : u = q
          · subst huq
            by_cases hcr : u ∈ D₁.crashed
            · simp [hcr, ← hDcr]
            · simp [hcr, ← hDcr]
          · rw [← hDcr, hDst u huq]
        have hqPres := quiet_preserves_state_outside proto (f - (r + 2)) (r + 2) E₁ E₂ q hEcr hEqMem hEst
        let steps : List (RoundCrash n) := .crash q ∅ :: List.replicate (f - (r + 2)) .quiet
        have hstepsLen : steps.length = f - (r + 1) := by simp [steps]; omega
        have hcard : E₁.crashed.card ≤ f := by
          have h1 : E₁.crashed.card ≤ D₁.crashed.card + 1 :=
            card_crashed_stepConfig_le proto (r + 1) D₁ (.crash q ∅)
          have h2 : D₁.crashed.card ≤ C.crashed.card + 1 :=
            card_crashed_stepConfig_le proto r C (.crash p (insert q S₂))
          have h3 := reachableAt_card_crashed_le hreach
          omega
        have hlt : E₁.crashed.card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hwq : w ≠ q := fun h => hw (h ▸ hEqMem)
        have hw1 : w ∉ (execFromConfig proto (r + 1) D₁ steps).crashed := by
          simp only [steps, execFromConfig]
          rw [hqPres.1]
          exact hw
        have hw2 : w ∉ (execFromConfig proto (r + 1) D₂ steps).crashed := by
          simp only [steps, execFromConfig]
          rw [hqPres.2.1]
          exact hw
        have hcan1 := canDecide_of_witness hn proto hsol (by omega)
          (reachableAt_step hreach (.crash p (insert q S₂))) steps hstepsLen hw1
        have hcan2 := canDecide_of_witness hn proto hsol (by omega)
          (reachableAt_step hreach (.crash p S₂)) steps hstepsLen hw2
        have hdecEq :
            proto.decide w ((execFromConfig proto (r + 1) D₁ steps).state w) =
              proto.decide w ((execFromConfig proto (r + 1) D₂ steps).state w) := by
          simp only [steps, execFromConfig]
          rw [hqPres.2.2 w hwq]
        rw [hdecEq] at hcan1
        cases hd : proto.decide w ((execFromConfig proto (r + 1) D₂ steps).state w) with
        | false =>
          rw [hd] at hcan1 hcan2
          cases b with
          | false => exact hD₂.2 hcan2
          | true => exact hD₁.2 hcan1
        | true =>
          rw [hd] at hcan1 hcan2
          cases b with
          | false => exact hD₁.2 hcan1
          | true => exact hD₂.2 hcan2

/-- No `f`-round deterministic synchronous protocol on `n ≥ f + 2` processes solves `f`-crash
consensus. -/
theorem not_solvesCrashConsensus_eq_rounds {n f : ℕ} {S M : Type*}
    (hn : f + 2 ≤ n) (proto : CrashSyncProtocol n f S M) :
    ¬ SolvesCrashConsensus proto f := by
  intro hsol
  by_cases hf : f = 0
  · subst hf
    let p₀ : Fin n := ⟨0, by omega⟩
    let p₁ : Fin n := ⟨1, by omega⟩
    let patNone : CrashPattern n := { crashRound := fun _ => none, delivered := fun _ => ∅ }
    have hcb : crashedBy patNone 0 = ∅ := by
      ext q
      simp only [mem_crashedBy, Finset.notMem_empty, iff_false, not_exists]
      intro r₀ hr₀
      omega
    have hcard : (crashedBy patNone 0).card ≤ 0 := by simp [hcb]
    have h0 : proto.decide p₀ (proto.init p₀ false) = false := by
      have hv := hsol.validity (fun _ => false) patNone false hcard (fun _ => rfl) p₀ (by simp [hcb])
      simpa [crashExecOutput, crashExecState] using hv
    have h1 : proto.decide p₁ (proto.init p₁ true) = true := by
      have hv := hsol.validity (fun _ => true) patNone true hcard (fun _ => rfl) p₁ (by simp [hcb])
      simpa [crashExecOutput, crashExecState] using hv
    let mix : Fin n → Bool := fun p => decide (p = p₁)
    have hne : p₀ ≠ p₁ := by
      intro h; have := congrArg Fin.val h; simp [p₀, p₁] at this
    have hag := hsol.agreement mix patNone hcard p₀ p₁ (by simp [hcb]) (by simp [hcb])
    simp only [crashExecOutput, crashExecState, mix, hne, decide_false, decide_true, h0, h1] at hag
    cases hag
  · have hf1 : 1 ≤ f := by omega
    have hbivAt : ∀ r ≤ f, ∃ C : CrashConfig n S, ReachableAt proto r C ∧ Bivalent proto f r C := by
      intro r
      induction r with
      | zero =>
        intro _
        obtain ⟨input, hbiv⟩ := exists_bivalent_init hn hf1 proto hsol
        exact ⟨initConfig proto input, ⟨input, [], rfl, rfl⟩, hbiv⟩
      | succ r ih =>
        intro hr
        obtain ⟨C, hreach, hbiv⟩ := ih (by omega)
        obtain ⟨s, hbiv'⟩ := exists_bivalent_step hn proto hsol (by omega) hreach hbiv
        exact ⟨stepConfig proto r C s, reachableAt_step hreach s, hbiv'⟩
    obtain ⟨Cf, hreachF, hbivF⟩ := hbivAt f le_rfl
    rcases hbivF with ⟨⟨sF, hsF, hdecF⟩, ⟨sT, hsT, hdecT⟩⟩
    have hsFnil : sF = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hsTnil : sT = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hsFnil hsTnil
    have hcard : Cf.crashed.card ≤ f := reachableAt_card_crashed_le hreachF
    have hlt : Cf.crashed.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hF := hdecF p (by simpa [execFromConfig] using hp)
    have hT := hdecT p (by simpa [execFromConfig] using hp)
    simp only [execFromConfig] at hF hT
    rw [hF] at hT
    cases hT

end Bivalency

/-- **Fischer–Lynch Synchronous Crash-Consensus Round Lower Bound** (Fischer & Lynch, IPL 1982;
Aguilera & Toueg, IPL 1999, Theorem 1; Lynch, *Distributed Algorithms*, Section 6.7 Theorem 6.33;
Raynal, *Fault-Tolerant Message-Passing Distributed Systems*, Chapter 14):
For any `n ≥ f + 2` processes, any `R`-round deterministic synchronous crash-fault protocol solving
`f`-crash consensus requires `f + 1 ≤ R` rounds. -/
theorem crash_consensus_round_lower_bound {n R f : ℕ} {S M : Type*}
    (hn : f + 2 ≤ n) (proto : CrashSyncProtocol n R S M)
    (hsol : SolvesCrashConsensus proto f) :
    f + 1 ≤ R := by
  by_contra hlt
  have hle : R ≤ f := by omega
  let padded : CrashSyncProtocol n f S M :=
    { init := proto.init
      send := proto.send
      update := fun r p s recv => if r < R then proto.update r p s recv else s
      decide := proto.decide }
  have hstate_le : ∀ (input : Fin n → Bool) (pat : CrashPattern n) (r : ℕ), r ≤ R →
      crashExecState padded input pat r = crashExecState proto input pat r := by
    intro input pat r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      funext p
      have hlt' : r < R := by omega
      change (if r < R then proto.update r p (crashExecState padded input pat r p)
          (fun q => if pat.delivers r q p = true then
            some (proto.send r q p (crashExecState padded input pat r q)) else none)
          else crashExecState padded input pat r p) =
        proto.update r p (crashExecState proto input pat r p)
          (fun q => if pat.delivers r q p = true then
            some (proto.send r q p (crashExecState proto input pat r q)) else none)
      simp only [hlt', ↓reduceIte, ih (by omega)]
  have hstate_ge : ∀ (input : Fin n → Bool) (pat : CrashPattern n) (d : ℕ),
      crashExecState padded input pat (R + d) = crashExecState proto input pat R := by
    intro input pat d
    induction d with
    | zero => exact hstate_le input pat R le_rfl
    | succ d ih =>
      funext p
      have hnot : ¬ (R + d < R) := by omega
      change (if R + d < R then proto.update (R + d) p (crashExecState padded input pat (R + d) p)
          (fun q => if pat.delivers (R + d) q p = true then
            some (proto.send (R + d) q p (crashExecState padded input pat (R + d) q)) else none)
          else crashExecState padded input pat (R + d) p) =
        crashExecState proto input pat R p
      simp only [hnot, ↓reduceIte]
      exact congrFun ih p
  have hpadSol : SolvesCrashConsensus padded f := by
    refine ⟨?_, ?_⟩
    · intro input pat hcard p q hp hq
      have hsub := crashedBy_mono pat hle
      have hcardR : (crashedBy pat R).card ≤ f :=
        le_trans (Finset.card_le_card hsub) hcard
      have hpR : p ∉ crashedBy pat R := fun h => hp (hsub h)
      have hqR : q ∉ crashedBy pat R := fun h => hq (hsub h)
      change padded.decide p (crashExecState padded input pat f p) =
        padded.decide q (crashExecState padded input pat f q)
      have hstf : crashExecState padded input pat f = crashExecState proto input pat R := by
        have hfeq : R + (f - R) = f := by omega
        have h := hstate_ge input pat (f - R)
        rwa [hfeq] at h
      rw [hstf]
      exact hsol.agreement input pat hcardR p q hpR hqR
    · intro input pat v hcard hunif p hp
      have hsub := crashedBy_mono pat hle
      have hcardR : (crashedBy pat R).card ≤ f :=
        le_trans (Finset.card_le_card hsub) hcard
      have hpR : p ∉ crashedBy pat R := fun h => hp (hsub h)
      change padded.decide p (crashExecState padded input pat f p) = v
      have hstf : crashExecState padded input pat f = crashExecState proto input pat R := by
        have hfeq : R + (f - R) = f := by omega
        have h := hstate_ge input pat (f - R)
        rwa [hfeq] at h
      rw [hstf]
      exact hsol.validity input pat v hcardR hunif p hpR
  exact not_solvesCrashConsensus_eq_rounds hn padded hpadSol

/-! ### Matching `(f + 1)`-Round Upper Bound (`FloodSet`) and Tight Characterization -/

/-- Binary `FloodSet` protocol (Lynch §6.2.1): in each round, each process broadcasts its current
bit and updates to `true` if either its current bit or any received bit is `true`. -/
def floodSetProtocol (n R : ℕ) : CrashSyncProtocol n R Bool Bool where
  init := fun _ v => v
  send := fun _ _ _ s => s
  update := fun _ _ s recv => decide (s = true ∨ ∃ q : Fin n, recv q = some true)
  decide := fun _ s => s

/-- **Matching Upper Bound (`FloodSet`)**: for all `n R f : ℕ` with `f + 1 ≤ R`, `floodSetProtocol`
solves `f`-crash binary consensus (via the existence of a clean round among the first `f + 1`
rounds by the Pigeonhole Principle). -/
theorem floodSet_solvesCrashConsensus {n R f : ℕ} (hR : f + 1 ≤ R) :
    SolvesCrashConsensus (floodSetProtocol n R) f := by
  have hmono : ∀ (input : Fin n → Bool) (pat : CrashPattern n) (r : ℕ) (p : Fin n),
      crashExecState (floodSetProtocol n R) input pat r p = true →
      crashExecState (floodSetProtocol n R) input pat (r + 1) p = true := by
    intro input pat r p hp
    change decide (crashExecState (floodSetProtocol n R) input pat r p = true ∨
      ∃ q : Fin n, (if pat.delivers r q p = true then
        some (crashExecState (floodSetProtocol n R) input pat r q) else none) = some true) = true
    exact decide_eq_true (Or.inl hp)
  have hfalse_stable : ∀ (input : Fin n → Bool) (pat : CrashPattern n) (r : ℕ),
      (∀ q : Fin n, q ∉ crashedBy pat r → crashExecState (floodSetProtocol n R) input pat r q = false) →
      ∀ q : Fin n, q ∉ crashedBy pat (r + 1) →
        crashExecState (floodSetProtocol n R) input pat (r + 1) q = false := by
    intro input pat r hall q hq
    have hq_prev : q ∉ crashedBy pat r := fun h => hq (crashedBy_mono pat (Nat.le_succ r) h)
    change decide (crashExecState (floodSetProtocol n R) input pat r q = true ∨
      ∃ u : Fin n, (if pat.delivers r u q = true then
        some (crashExecState (floodSetProtocol n R) input pat r u) else none) = some true) = false
    rw [decide_eq_false_iff_not]
    rintro (hself | ⟨u, hu⟩)
    · rw [hall q hq_prev] at hself
      cases hself
    · by_cases hdel : pat.delivers r u q = true
      · simp only [hdel, ↓reduceIte, Option.some.injEq] at hu
        have hu_prev : u ∉ crashedBy pat r := by
          intro hmem
          obtain ⟨r₀, hr₀, hcr⟩ := (mem_crashedBy pat r u).1 hmem
          simp only [CrashPattern.delivers, hcr] at hdel
          have h1 : ¬ (r < r₀) := by omega
          have h2 : ¬ (r = r₀) := by omega
          simp [h1, h2] at hdel
        rw [hall u hu_prev] at hu
        cases hu
      · simp [hdel] at hu
  refine ⟨?_, ?_⟩
  · intro input pat hcard p₁ p₂ hp₁ hp₂
    let crashInWindow := crashedBy pat (f + 1)
    have hwinSub : crashInWindow ⊆ crashedBy pat R := crashedBy_mono pat hR
    have hwinCard : crashInWindow.card < f + 1 := by
      have := Finset.card_le_card hwinSub
      omega
    let crashRoundFin : Fin n → Fin (f + 1) := fun q =>
      match pat.crashRound q with
      | some r₀ => if h : r₀ < f + 1 then ⟨r₀, h⟩ else ⟨0, Nat.succ_pos f⟩
      | none => ⟨0, Nat.succ_pos f⟩
    have himgLt : (crashInWindow.image crashRoundFin).card <
        (Finset.univ : Finset (Fin (f + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hwinCard
    obtain ⟨rStar, _, hrStar⟩ := Finset.exists_mem_notMem_of_card_lt_card himgLt
    have hclean : ∀ u : Fin n, pat.crashRound u ≠ some rStar.val := by
      intro u hu
      apply hrStar
      refine Finset.mem_image.2 ⟨u, ?_, ?_⟩
      · exact (mem_crashedBy pat (f + 1) u).2 ⟨rStar.val, rStar.isLt, hu⟩
      · simp [crashRoundFin, hu, rStar.isLt]
    have hsame_after : ∃ b : Bool, ∀ q : Fin n, q ∉ crashedBy pat (rStar.val + 1) →
        crashExecState (floodSetProtocol n R) input pat (rStar.val + 1) q = b := by
      by_cases hexT : ∃ u : Fin n, u ∉ crashedBy pat rStar.val ∧
          crashExecState (floodSetProtocol n R) input pat rStar.val u = true
      · refine ⟨true, ?_⟩
        rcases hexT with ⟨u, huNot, huTrue⟩
        intro q _
        have hdel : pat.delivers rStar.val u q = true := by
          simp only [CrashPattern.delivers]
          cases hcr : pat.crashRound u with
          | none => rfl
          | some r₀ =>
            have hge : rStar.val ≤ r₀ := by
              by_contra hlt
              exact huNot ((mem_crashedBy pat rStar.val u).2 ⟨r₀, by omega, hcr⟩)
            have hne : rStar.val ≠ r₀ := fun h => hclean u (by rw [hcr, h])
            have hlt : rStar.val < r₀ := by omega
            simp [hlt]
        change decide (crashExecState (floodSetProtocol n R) input pat rStar.val q = true ∨
          ∃ u' : Fin n, (if pat.delivers rStar.val u' q = true then
            some (crashExecState (floodSetProtocol n R) input pat rStar.val u') else none) =
              some true) = true
        exact decide_eq_true (Or.inr ⟨u, by simp [hdel, huTrue]⟩)
      · push Not at hexT
        refine ⟨false, ?_⟩
        apply hfalse_stable input pat rStar.val
        intro u hu
        have := hexT u hu
        cases hst : crashExecState (floodSetProtocol n R) input pat rStar.val u with
        | false => rfl
        | true => exact absurd hst this
    obtain ⟨b, hb⟩ := hsame_after
    have hprop : ∀ k, rStar.val + 1 ≤ k →
        ∀ q : Fin n, q ∉ crashedBy pat k →
          crashExecState (floodSetProtocol n R) input pat k q = b := by
      intro k hk
      induction hk with
      | refl => exact hb
      | @step k hk ih =>
        cases b with
        | true =>
          intro q hq
          exact hmono input pat k q (ih q (fun h => hq (crashedBy_mono pat (Nat.le_succ k) h)))
        | false =>
          exact hfalse_stable input pat k ih
    have hleR : rStar.val + 1 ≤ R := by omega
    change crashExecState (floodSetProtocol n R) input pat R p₁ =
      crashExecState (floodSetProtocol n R) input pat R p₂
    rw [hprop R hleR p₁ hp₁, hprop R hleR p₂ hp₂]
  · intro input pat v _ hunif p hp
    cases v with
    | true =>
      have htrue : ∀ r, crashExecState (floodSetProtocol n R) input pat r p = true := by
        intro r
        induction r with
        | zero => exact hunif p
        | succ r ih => exact hmono input pat r p ih
      exact htrue R
    | false =>
      have hfalse : ∀ r (q : Fin n), q ∉ crashedBy pat r →
          crashExecState (floodSetProtocol n R) input pat r q = false := by
        intro r
        induction r with
        | zero =>
          intro q _
          exact hunif q
        | succ r ih =>
          exact hfalse_stable input pat r ih
      exact hfalse R p hp

/-- **Exact Tight Round Complexity of Synchronous `f`-Crash Consensus**:
For any `n ≥ f + 2` processes, `f`-crash binary consensus is solvable in `R` synchronous rounds
if and only if `f + 1 ≤ R`. -/
theorem crash_consensus_round_threshold_iff {n R f : ℕ} (hn : f + 2 ≤ n) :
    (∃ (S M : Type) (proto : CrashSyncProtocol n R S M),
      SolvesCrashConsensus proto f) ↔ f + 1 ≤ R := by
  constructor
  · rintro ⟨S, M, proto, hsol⟩
    exact crash_consensus_round_lower_bound hn proto hsol
  · intro hR
    exact ⟨Bool, Bool, floodSetProtocol n R, floodSet_solvesCrashConsensus hR⟩

end TruthMines.Core.Distributed.ByzantineAgreement
