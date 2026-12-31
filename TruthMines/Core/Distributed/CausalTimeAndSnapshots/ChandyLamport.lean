/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fintype.Prod
public import TruthMines.Core.Distributed.CausalTimeAndSnapshots.HappenedBefore

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.CausalTimeAndSnapshots

/-!
# The Chandy–Lamport Distributed Snapshot Algorithm

This module formalizes asynchronous FIFO-channel message-passing transition systems and the
Chandy–Lamport (1985) distributed global snapshot algorithm following Chandy & Lamport (1985),
Lynch (*Distributed Algorithms*, Ch. 19), and Raynal (*Distributed Algorithms for
Message-Passing Systems*, Ch. 6):

* **Asynchronous FIFO-Channel Transition System** (`FIFOSystem`, `GlobalState`, `AppAction`,
  `TraceStep`, `AppStep`, `ValidTrace`, `Reachable`): non-deterministic processes communicating
  over directed FIFO channels, together with channel conservation (`ValidTrace.chan_conservation`),
  local state determination (`ValidTrace.proc_eq_last`), adjacent independent-step commutation
  (`AppStep.commute_of_ne_proc`), and causal trace equivalence (`CausallyEquiv`).
* **Induced Causal Execution** (`traceExecution`): every valid FIFO execution trace induces a
  faithful `Execution P` from `HappenedBefore.lean` whose events correspond bijectively to the
  steps of the trace.
* **Chandy–Lamport Distributed Snapshot Protocol** (`ChannelItem`, `ChanStatus`, `SnapState`,
  `SnapAction`, `SnapStep`, `SnapTrace`, `SnapComplete`, `recordedGlobalState`): marker
  initiation, marker propagation along all outgoing FIFO channels, local state recording on
  first marker or initiation, and incoming channel recording between local recording and
  incoming marker arrival.
* **Snapshot Consistency Theorem** (`chandyLamport_consistentCut`,
  `chandyLamport_channel_state_of_empty_init`): every completed Chandy–Lamport snapshot induces
  a `ConsistentCut` of the execution, every recorded receipt has its matching send recorded,
  and every recorded channel state `(p, q)` equals the exact FIFO sequence of in-transit
  messages sent before `p`'s cut and received after `q`'s cut.
* **Sandwich Reachability Theorem** (`chandyLamport_sandwich_reachability`,
  `chandyLamport_reachable_sandwich`): for any execution with a completed Chandy–Lamport
  snapshot recording global state `S*`, there exists a causally equivalent execution (via
  adjacent swaps of independent steps preserving local histories and FIFO order) starting at
  `G_init`, passing through `S*`, and ending at `G_final`.
* **Stable Property Detection Theorem** (`chandyLamport_stable_property`): for every stable
  global predicate `Q` preserved by all transitions of `sys`, `Q G_init → Q S*` and
  `Q S* → Q G_final`.

## References

* K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*, ACM Transactions on Computer Systems 3(1), 1985, pp. 63–75.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 19.
* M. Raynal, *Distributed Algorithms for Message-Passing Systems*, Springer, 2013, Chapter 6.
-/

/-! ### Asynchronous FIFO-Channel Message-Passing Transition System -/

/-- A non-deterministic asynchronous message-passing transition system over processes `P`,
local states `S`, and message alphabet `M` with directed FIFO channels. -/
structure FIFOSystem (P S M : Type*) where
  /-- Allowed internal local transitions at process `p`. -/
  internalStep : P → S → S → Prop
  /-- Allowed send transitions: process `p` sends `m` to `q` while moving from `s` to `s'`. -/
  sendStep : P → P → M → S → S → Prop
  /-- Allowed receive transitions: process `q` receives `m` from `p` while moving from `s` to `s'`. -/
  recvStep : P → P → M → S → S → Prop

/-- A global configuration of an asynchronous FIFO-channel system: local process states and
directed FIFO channel queues (messages enqueued at the back, dequeued from the front). -/
@[ext]
structure GlobalState (P S M : Type*) where
  /-- Local state of each process. -/
  proc : P → S
  /-- FIFO queue of in-transit messages on each directed channel `(p, q)`. -/
  chan : P → P → List M

/-- An application-level action in a FIFO message-passing system. -/
inductive AppAction (P M : Type*) where
  | internal (p : P)
  | send (p q : P) (m : M)
  | recv (p q : P) (m : M)

/-- The process that executes a given application action. -/
def AppAction.proc {P M : Type*} : AppAction P M → P
  | .internal p => p
  | .send p _ _ => p
  | .recv _ q _ => q

/-- A concrete application transition step recording the action and pre/post local state. -/
structure TraceStep (P S M : Type*) where
  action : AppAction P M
  src : S
  dst : S

/-- Single-step transition relation of `sys` on global configurations. -/
def AppStep {P S M : Type*} [DecidableEq P] (sys : FIFOSystem P S M)
    (G₁ : GlobalState P S M) (step : TraceStep P S M) (G₂ : GlobalState P S M) : Prop :=
  match step.action with
  | .internal p =>
      G₁.proc p = step.src ∧
      sys.internalStep p step.src step.dst ∧
      G₂ = ⟨Function.update G₁.proc p step.dst, G₁.chan⟩
  | .send p q m =>
      G₁.proc p = step.src ∧
      sys.sendStep p q m step.src step.dst ∧
      G₂ = ⟨Function.update G₁.proc p step.dst,
            fun a b => if a = p ∧ b = q then G₁.chan a b ++ [m] else G₁.chan a b⟩
  | .recv p q m =>
      ∃ rest,
        G₁.proc q = step.src ∧
        G₁.chan p q = m :: rest ∧
        sys.recvStep p q m step.src step.dst ∧
        G₂ = ⟨Function.update G₁.proc q step.dst,
              fun a b => if a = p ∧ b = q then rest else G₁.chan a b⟩

/-- A valid finite execution trace of `sys` from `G₁` to `G₂`. -/
inductive ValidTrace {P S M : Type*} [DecidableEq P] (sys : FIFOSystem P S M) :
    GlobalState P S M → List (TraceStep P S M) → GlobalState P S M → Prop
  | nil (G : GlobalState P S M) : ValidTrace sys G [] G
  | cons {G₁ G₂ G₃ : GlobalState P S M} {step : TraceStep P S M} {rest : List (TraceStep P S M)} :
      AppStep sys G₁ step G₂ → ValidTrace sys G₂ rest G₃ → ValidTrace sys G₁ (step :: rest) G₃

/-- Reachability between global states in `sys`. -/
def Reachable {P S M : Type*} [DecidableEq P] (sys : FIFOSystem P S M)
    (G₁ G₂ : GlobalState P S M) : Prop :=
  ∃ t, ValidTrace sys G₁ t G₂

/-- A global predicate `Q` is stable if it is preserved by every valid transition of `sys`
(Chandy & Lamport 1985, §1, p. 64). -/
def IsStable {P S M : Type*} [DecidableEq P] (sys : FIFOSystem P S M)
    (Q : GlobalState P S M → Prop) : Prop :=
  ∀ ⦃G₁ G₂ step⦄, AppStep sys G₁ step G₂ → Q G₁ → Q G₂

section TraceBasics

variable {P S M : Type*} [DecidableEq P] {sys : FIFOSystem P S M}

theorem ValidTrace.append {G₁ G₂ G₃ : GlobalState P S M} {t₁ t₂ : List (TraceStep P S M)}
    (h₁ : ValidTrace sys G₁ t₁ G₂) (h₂ : ValidTrace sys G₂ t₂ G₃) :
    ValidTrace sys G₁ (t₁ ++ t₂) G₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact ValidTrace.cons hstep (ih h₂)

theorem ValidTrace.split {G₁ G₃ : GlobalState P S M} {t₁ t₂ : List (TraceStep P S M)}
    (h : ValidTrace sys G₁ (t₁ ++ t₂) G₃) :
    ∃ G₂, ValidTrace sys G₁ t₁ G₂ ∧ ValidTrace sys G₂ t₂ G₃ := by
  induction t₁ generalizing G₁ with
  | nil => exact ⟨G₁, ValidTrace.nil G₁, h⟩
  | cons s rest ih =>
    cases h with
    | cons hstep hrest =>
      obtain ⟨G₂, h₁, h₂⟩ := ih hrest
      exact ⟨G₂, ValidTrace.cons hstep h₁, h₂⟩

theorem Reachable.refl (G : GlobalState P S M) : Reachable sys G G :=
  ⟨[], ValidTrace.nil G⟩

theorem Reachable.trans {G₁ G₂ G₃ : GlobalState P S M}
    (h₁ : Reachable sys G₁ G₂) (h₂ : Reachable sys G₂ G₃) : Reachable sys G₁ G₃ := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  exact ⟨t₁ ++ t₂, ht₁.append ht₂⟩

theorem IsStable.preserved_by_trace {Q : GlobalState P S M → Prop}
    (hQ : IsStable sys Q) {G₁ G₂ : GlobalState P S M} {t : List (TraceStep P S M)}
    (ht : ValidTrace sys G₁ t G₂) (h₁ : Q G₁) : Q G₂ := by
  induction ht with
  | nil _ => exact h₁
  | cons hstep _ ih => exact ih (hQ hstep h₁)

theorem IsStable.preserved_by_reachable {Q : GlobalState P S M → Prop}
    (hQ : IsStable sys Q) {G₁ G₂ : GlobalState P S M}
    (hreach : Reachable sys G₁ G₂) (h₁ : Q G₁) : Q G₂ := by
  obtain ⟨_, ht⟩ := hreach
  exact hQ.preserved_by_trace ht h₁

/-- The sequence of local steps executed by process `p` in trace `t`. -/
def localSteps (p : P) (t : List (TraceStep P S M)) : List (TraceStep P S M) :=
  t.filter (fun s => decide (s.action.proc = p))

/-- The FIFO sequence of messages sent on directed channel `(p, q)` in trace `t`. -/
def sentOn (p q : P) : List (TraceStep P S M) → List M
  | [] => []
  | s :: rest =>
    match s.action with
    | .send p' q' m => if p' = p ∧ q' = q then m :: sentOn p q rest else sentOn p q rest
    | _ => sentOn p q rest

/-- The FIFO sequence of messages received on directed channel `(p, q)` in trace `t`. -/
def recvOn (p q : P) : List (TraceStep P S M) → List M
  | [] => []
  | s :: rest =>
    match s.action with
    | .recv p' q' m => if p' = p ∧ q' = q then m :: recvOn p q rest else recvOn p q rest
    | _ => recvOn p q rest

theorem localSteps_append (p : P) (t₁ t₂ : List (TraceStep P S M)) :
    localSteps p (t₁ ++ t₂) = localSteps p t₁ ++ localSteps p t₂ :=
  List.filter_append _ _

theorem sentOn_append (p q : P) (t₁ t₂ : List (TraceStep P S M)) :
    sentOn p q (t₁ ++ t₂) = sentOn p q t₁ ++ sentOn p q t₂ := by
  induction t₁ with
  | nil => rfl
  | cons s rest ih =>
    cases h : s.action with
    | internal _ => simp [sentOn, h, ih]
    | recv _ _ _ => simp [sentOn, h, ih]
    | send p' q' m =>
      by_cases hpq : p' = p ∧ q' = q <;> simp [sentOn, h, hpq, ih]

theorem recvOn_append (p q : P) (t₁ t₂ : List (TraceStep P S M)) :
    recvOn p q (t₁ ++ t₂) = recvOn p q t₁ ++ recvOn p q t₂ := by
  induction t₁ with
  | nil => rfl
  | cons s rest ih =>
    cases h : s.action with
    | internal _ => simp [recvOn, h, ih]
    | send _ _ _ => simp [recvOn, h, ih]
    | recv p' q' m =>
      by_cases hpq : p' = p ∧ q' = q <;> simp [recvOn, h, hpq, ih]

/-- **FIFO Channel Conservation**: along any valid trace from `G₁` to `G₂`, the received messages
followed by the remaining channel queue equal the initial channel queue followed by the sent
messages. -/
theorem ValidTrace.chan_conservation {G₁ G₂ : GlobalState P S M} {t : List (TraceStep P S M)}
    (ht : ValidTrace sys G₁ t G₂) (p q : P) :
    recvOn p q t ++ G₂.chan p q = G₁.chan p q ++ sentOn p q t := by
  induction ht with
  | nil G => simp [recvOn, sentOn]
  | @cons G₁ G₂ G₃ step rest hstep _ ih =>
    cases ha : step.action with
    | internal r =>
      rw [AppStep, ha] at hstep
      rcases hstep with ⟨_, _, rfl⟩
      simpa [recvOn, sentOn, ha] using ih
    | send p' q' m =>
      rw [AppStep, ha] at hstep
      rcases hstep with ⟨_, _, rfl⟩
      by_cases hpq : p' = p ∧ q' = q
      · rcases hpq with ⟨rfl, rfl⟩
        simp only [recvOn, sentOn, ha, and_self, ↓reduceIte]
        simpa [List.append_assoc] using ih
      · have hneq : ¬ (p = p' ∧ q = q') := fun ⟨h1, h2⟩ => hpq ⟨h1.symm, h2.symm⟩
        simp only [recvOn, sentOn, ha, hpq, ↓reduceIte]
        simpa [hneq] using ih
    | recv p' q' m =>
      rw [AppStep, ha] at hstep
      rcases hstep with ⟨rem, _, hchan, _, rfl⟩
      by_cases hpq : p' = p ∧ q' = q
      · rcases hpq with ⟨rfl, rfl⟩
        simp only [recvOn, sentOn, ha, and_self, ↓reduceIte]
        rw [hchan]
        simpa using congrArg (List.cons m) ih
      · have hneq : ¬ (p = p' ∧ q = q') := fun ⟨h1, h2⟩ => hpq ⟨h1.symm, h2.symm⟩
        simp only [recvOn, sentOn, ha, hpq, ↓reduceIte]
        simpa [hneq] using ih

/-- A single step updates only its acting process's local state. -/
theorem AppStep.proc_eq {G₁ G₂ : GlobalState P S M} {step : TraceStep P S M}
    (h : AppStep sys G₁ step G₂) (p : P) :
    G₂.proc p = if step.action.proc = p then step.dst else G₁.proc p := by
  cases ha : step.action with
  | internal r =>
    rw [AppStep, ha] at h
    rcases h with ⟨_, _, rfl⟩
    by_cases hrp : r = p
    · subst hrp; simp [AppAction.proc]
    · simp [AppAction.proc, hrp, Function.update_of_ne (Ne.symm hrp)]
  | send r q m =>
    rw [AppStep, ha] at h
    rcases h with ⟨_, _, rfl⟩
    by_cases hrp : r = p
    · subst hrp; simp [AppAction.proc]
    · simp [AppAction.proc, hrp, Function.update_of_ne (Ne.symm hrp)]
  | recv r q m =>
    rw [AppStep, ha] at h
    rcases h with ⟨_, _, _, _, rfl⟩
    by_cases hqp : q = p
    · subst hqp; simp [AppAction.proc]
    · simp [AppAction.proc, hqp, Function.update_of_ne (Ne.symm hqp)]

/-- Local state after a valid trace is uniquely determined by the initial local state and the
last step executed by `p` (if any). -/
theorem ValidTrace.proc_eq_last {G₁ G₂ : GlobalState P S M} {t : List (TraceStep P S M)}
    (ht : ValidTrace sys G₁ t G₂) (p : P) :
    G₂.proc p = ((localSteps p t).getLast?.map (·.dst)).getD (G₁.proc p) := by
  induction ht with
  | nil G => simp [localSteps]
  | @cons G₁ G₂ G₃ step rest hstep _ ih =>
    rw [ih, hstep.proc_eq p]
    by_cases hp : step.action.proc = p
    · simp only [hp, ↓reduceIte, localSteps, List.filter_cons, decide_true]
      cases hfilt : rest.filter (fun s => decide (s.action.proc = p)) with
      | nil => simp
      | cons hd tl =>
        rw [List.getLast?_cons_cons]
        simp [List.getLast?_eq_some_getLast (List.cons_ne_nil hd tl)]
    · simp [hp, localSteps]

/-- **Adjacent Independent-Step Commutation Lemma** (Chandy & Lamport 1985, p. 71):
two adjacent valid steps `s₁` and `s₂` on distinct processes commute whenever `s₂` does not
dequeue the exact message that `s₁` just enqueued onto an empty channel. -/
theorem AppStep.commute_of_ne_proc {G₀ G₁ G₂ : GlobalState P S M}
    {s₁ s₂ : TraceStep P S M}
    (h₁ : AppStep sys G₀ s₁ G₁) (h₂ : AppStep sys G₁ s₂ G₂)
    (hne : s₁.action.proc ≠ s₂.action.proc)
    (hnonempty : ∀ p q m₁ m₂, s₁.action = .send p q m₁ → s₂.action = .recv p q m₂ →
      G₀.chan p q ≠ []) :
    ∃ G₁', AppStep sys G₀ s₂ G₁' ∧ AppStep sys G₁' s₁ G₂ := by
  cases ha₁ : s₁.action with
  | internal p₁ =>
    rw [AppStep, ha₁] at h₁
    rcases h₁ with ⟨hsrc₁, hsys₁, rfl⟩
    cases ha₂ : s₂.action with
    | internal p₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨hsrc₂, hsys₂, rfl⟩
      have hp : p₁ ≠ p₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      refine ⟨⟨Function.update G₀.proc p₂ s₂.dst, G₀.chan⟩, ?_, ?_⟩
      · rw [AppStep, ha₂]; exact ⟨hsrc₂, hsys₂, rfl⟩
      · rw [AppStep, ha₁]
        refine ⟨by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hsys₁, ?_⟩
        refine GlobalState.ext (funext fun x => ?_) rfl
        simp [Function.update_comm hp]
    | send p₂ q₂ m₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨hsrc₂, hsys₂, rfl⟩
      have hp : p₁ ≠ p₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      refine ⟨⟨Function.update G₀.proc p₂ s₂.dst,
               fun a b => if a = p₂ ∧ b = q₂ then G₀.chan a b ++ [m₂] else G₀.chan a b⟩, ?_, ?_⟩
      · rw [AppStep, ha₂]; exact ⟨hsrc₂, hsys₂, rfl⟩
      · rw [AppStep, ha₁]
        refine ⟨by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hsys₁, ?_⟩
        refine GlobalState.ext (funext fun x => ?_) rfl
        simp [Function.update_comm hp]
    | recv p₂ q₂ m₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨rem, hsrc₂, hchan₂, hsys₂, rfl⟩
      have hp : p₁ ≠ q₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      refine ⟨⟨Function.update G₀.proc q₂ s₂.dst,
               fun a b => if a = p₂ ∧ b = q₂ then rem else G₀.chan a b⟩, ?_, ?_⟩
      · rw [AppStep, ha₂]; exact ⟨rem, hsrc₂, hchan₂, hsys₂, rfl⟩
      · rw [AppStep, ha₁]
        refine ⟨by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hsys₁, ?_⟩
        refine GlobalState.ext (funext fun x => ?_) rfl
        simp [Function.update_comm hp]
  | send p₁ q₁ m₁ =>
    rw [AppStep, ha₁] at h₁
    rcases h₁ with ⟨hsrc₁, hsys₁, rfl⟩
    cases ha₂ : s₂.action with
    | internal p₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨hsrc₂, hsys₂, rfl⟩
      have hp : p₁ ≠ p₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      refine ⟨⟨Function.update G₀.proc p₂ s₂.dst, G₀.chan⟩, ?_, ?_⟩
      · rw [AppStep, ha₂]; exact ⟨hsrc₂, hsys₂, rfl⟩
      · rw [AppStep, ha₁]
        refine ⟨by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hsys₁, ?_⟩
        refine GlobalState.ext (funext fun x => ?_) rfl
        simp [Function.update_comm hp]
    | send p₂ q₂ m₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨hsrc₂, hsys₂, rfl⟩
      have hp : p₁ ≠ p₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      refine ⟨⟨Function.update G₀.proc p₂ s₂.dst,
               fun a b => if a = p₂ ∧ b = q₂ then G₀.chan a b ++ [m₂] else G₀.chan a b⟩, ?_, ?_⟩
      · rw [AppStep, ha₂]; exact ⟨hsrc₂, hsys₂, rfl⟩
      · rw [AppStep, ha₁]
        refine ⟨by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hsys₁, ?_⟩
        refine GlobalState.ext (funext fun x => by simp [Function.update_comm hp])
          (funext fun a => funext fun b => ?_)
        dsimp only
        by_cases h1 : a = p₁ ∧ b = q₁ <;> by_cases h2 : a = p₂ ∧ b = q₂
        · exfalso; exact hp (h1.1.symm.trans h2.1)
        · rcases h1 with ⟨rfl, rfl⟩; simp [hp]
        · rcases h2 with ⟨rfl, rfl⟩; simp [hp.symm]
        · simp [h1, h2]
    | recv p₂ q₂ m₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨rem, hsrc₂, hchan₂, hsys₂, rfl⟩
      have hp : p₁ ≠ q₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      by_cases hch : p₂ = p₁ ∧ q₂ = q₁
      · rcases hch with ⟨rfl, rfl⟩
        have hne_ch : G₀.chan p₂ q₂ ≠ [] := hnonempty p₂ q₂ m₁ m₂ ha₁ ha₂
        cases hq : G₀.chan p₂ q₂ with
        | nil => exact absurd hq hne_ch
        | cons hd tl =>
          simp only [and_self, ↓reduceIte, hq, List.cons_append] at hchan₂
          injection hchan₂ with hm hrem
          subst hm; subst hrem
          refine ⟨⟨Function.update G₀.proc q₂ s₂.dst,
                   fun a b => if a = p₂ ∧ b = q₂ then tl else G₀.chan a b⟩, ?_, ?_⟩
          · rw [AppStep, ha₂]; exact ⟨tl, hsrc₂, hq, hsys₂, rfl⟩
          · rw [AppStep, ha₁]
            refine ⟨by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hsys₁, ?_⟩
            refine GlobalState.ext (funext fun x => by simp [Function.update_comm hp])
              (funext fun a => funext fun b => ?_)
            dsimp only
            by_cases hab : a = p₂ ∧ b = q₂
            · rcases hab with ⟨rfl, rfl⟩; simp
            · simp [hab]
      · simp only [hch, ↓reduceIte] at hchan₂
        refine ⟨⟨Function.update G₀.proc q₂ s₂.dst,
                 fun a b => if a = p₂ ∧ b = q₂ then rem else G₀.chan a b⟩, ?_, ?_⟩
        · rw [AppStep, ha₂]; exact ⟨rem, hsrc₂, hchan₂, hsys₂, rfl⟩
        · rw [AppStep, ha₁]
          refine ⟨by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hsys₁, ?_⟩
          refine GlobalState.ext (funext fun x => by simp [Function.update_comm hp])
            (funext fun a => funext fun b => ?_)
          dsimp only
          by_cases h1 : a = p₁ ∧ b = q₁ <;> by_cases h2 : a = p₂ ∧ b = q₂
          · exfalso; exact hch ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩
          · rcases h1 with ⟨rfl, rfl⟩; simp [h2]
          · rcases h2 with ⟨rfl, rfl⟩; simp [h1]
          · simp [h1, h2]
  | recv p₁ q₁ m₁ =>
    rw [AppStep, ha₁] at h₁
    rcases h₁ with ⟨rem₁, hsrc₁, hchan₁, hsys₁, rfl⟩
    cases ha₂ : s₂.action with
    | internal p₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨hsrc₂, hsys₂, rfl⟩
      have hp : q₁ ≠ p₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      refine ⟨⟨Function.update G₀.proc p₂ s₂.dst, G₀.chan⟩, ?_, ?_⟩
      · rw [AppStep, ha₂]; exact ⟨hsrc₂, hsys₂, rfl⟩
      · rw [AppStep, ha₁]
        refine ⟨rem₁, by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁, hchan₁, hsys₁, ?_⟩
        refine GlobalState.ext (funext fun x => ?_) rfl
        simp [Function.update_comm hp]
    | send p₂ q₂ m₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨hsrc₂, hsys₂, rfl⟩
      have hp : q₁ ≠ p₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      by_cases hch : p₂ = p₁ ∧ q₂ = q₁
      · rcases hch with ⟨rfl, rfl⟩
        refine ⟨⟨Function.update G₀.proc p₂ s₂.dst,
                 fun a b => if a = p₂ ∧ b = q₂ then G₀.chan a b ++ [m₂] else G₀.chan a b⟩, ?_, ?_⟩
        · rw [AppStep, ha₂]; exact ⟨hsrc₂, hsys₂, rfl⟩
        · rw [AppStep, ha₁]
          refine ⟨rem₁ ++ [m₂], by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁,
                  by simp [hchan₁], hsys₁, ?_⟩
          refine GlobalState.ext (funext fun x => by simp [Function.update_comm hp])
            (funext fun a => funext fun b => ?_)
          dsimp only
          by_cases hab : a = p₂ ∧ b = q₂
          · rcases hab with ⟨rfl, rfl⟩; simp
          · simp [hab]
      · refine ⟨⟨Function.update G₀.proc p₂ s₂.dst,
                 fun a b => if a = p₂ ∧ b = q₂ then G₀.chan a b ++ [m₂] else G₀.chan a b⟩, ?_, ?_⟩
        · rw [AppStep, ha₂]; exact ⟨hsrc₂, hsys₂, rfl⟩
        · rw [AppStep, ha₁]
          have hch' : ¬ (p₁ = p₂ ∧ q₁ = q₂) := fun ⟨h1, h2⟩ => hch ⟨h1.symm, h2.symm⟩
          refine ⟨rem₁, by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁,
                  by simp [hch', hchan₁], hsys₁, ?_⟩
          refine GlobalState.ext (funext fun x => by simp [Function.update_comm hp])
            (funext fun a => funext fun b => ?_)
          dsimp only
          by_cases h1 : a = p₁ ∧ b = q₁ <;> by_cases h2 : a = p₂ ∧ b = q₂
          · exfalso; exact hch ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩
          · rcases h1 with ⟨rfl, rfl⟩; simp [h2]
          · rcases h2 with ⟨rfl, rfl⟩; simp [h1]
          · simp [h1, h2]
    | recv p₂ q₂ m₂ =>
      rw [AppStep, ha₂] at h₂
      rcases h₂ with ⟨rem₂, hsrc₂, hchan₂, hsys₂, rfl⟩
      have hp : q₁ ≠ q₂ := by simpa [ha₁, ha₂, AppAction.proc] using hne
      dsimp only at hsrc₂; rw [Function.update_of_ne hp.symm] at hsrc₂
      have hch : ¬ (p₂ = p₁ ∧ q₂ = q₁) := fun ⟨_, hq⟩ => hp hq.symm
      have hch' : ¬ (p₁ = p₂ ∧ q₁ = q₂) := fun ⟨_, hq⟩ => hp hq
      simp only [hch, ↓reduceIte] at hchan₂
      refine ⟨⟨Function.update G₀.proc q₂ s₂.dst,
               fun a b => if a = p₂ ∧ b = q₂ then rem₂ else G₀.chan a b⟩, ?_, ?_⟩
      · rw [AppStep, ha₂]; exact ⟨rem₂, hsrc₂, hchan₂, hsys₂, rfl⟩
      · rw [AppStep, ha₁]
        refine ⟨rem₁, by dsimp only; rw [Function.update_of_ne hp]; exact hsrc₁,
                by simp [hch', hchan₁], hsys₁, ?_⟩
        refine GlobalState.ext (funext fun x => by simp [Function.update_comm hp])
          (funext fun a => funext fun b => ?_)
        dsimp only
        by_cases h1 : a = p₁ ∧ b = q₁ <;> by_cases h2 : a = p₂ ∧ b = q₂
        · exfalso; exact hch ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩
        · rcases h1 with ⟨rfl, rfl⟩; simp [h2]
        · rcases h2 with ⟨rfl, rfl⟩; simp [h1]
        · simp [h1, h2]

/-- Single adjacent swap of two independent (distinct-process) steps preserving validity from
`G₀` to `G₂`. -/
def AdjacentSwap (sys : FIFOSystem P S M) (G₀ G₂ : GlobalState P S M)
    (t₁ t₂ : List (TraceStep P S M)) : Prop :=
  ∃ pref s₁ s₂ suff,
    t₁ = pref ++ [s₁, s₂] ++ suff ∧
    t₂ = pref ++ [s₂, s₁] ++ suff ∧
    s₁.action.proc ≠ s₂.action.proc ∧
    ValidTrace sys G₀ t₁ G₂ ∧
    ValidTrace sys G₀ t₂ G₂

/-- Causal equivalence of two valid execution traces from `G₀` to `G₂`: connected by a finite
sequence of adjacent independent-step swaps (Chandy & Lamport 1985, §4). -/
def CausallyEquiv (sys : FIFOSystem P S M) (G₀ G₂ : GlobalState P S M) :
    List (TraceStep P S M) → List (TraceStep P S M) → Prop :=
  Relation.ReflTransGen (AdjacentSwap sys G₀ G₂)

theorem AdjacentSwap.preserves_localSteps {G₀ G₂ : GlobalState P S M}
    {t₁ t₂ : List (TraceStep P S M)} (h : AdjacentSwap sys G₀ G₂ t₁ t₂) (p : P) :
    localSteps p t₁ = localSteps p t₂ := by
  rcases h with ⟨pref, s₁, s₂, suff, rfl, rfl, hne, _, _⟩
  simp only [localSteps, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h1 : s₁.action.proc = p <;> by_cases h2 : s₂.action.proc = p
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem AdjacentSwap.preserves_sentOn {G₀ G₂ : GlobalState P S M}
    {t₁ t₂ : List (TraceStep P S M)} (h : AdjacentSwap sys G₀ G₂ t₁ t₂) (p q : P) :
    sentOn p q t₁ = sentOn p q t₂ := by
  rcases h with ⟨pref, s₁, s₂, suff, rfl, rfl, hne, _, _⟩
  simp only [sentOn_append]
  congr 1; congr 1
  cases ha₁ : s₁.action <;> cases ha₂ : s₂.action <;> simp [sentOn, ha₁, ha₂]
  rename_i p₁ q₁ m₁ p₂ q₂ m₂
  by_cases h1 : p₁ = p ∧ q₁ = q <;> by_cases h2 : p₂ = p ∧ q₂ = q
  · exfalso; apply hne; simp [ha₁, ha₂, AppAction.proc, h1.1, h2.1]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem AdjacentSwap.preserves_recvOn {G₀ G₂ : GlobalState P S M}
    {t₁ t₂ : List (TraceStep P S M)} (h : AdjacentSwap sys G₀ G₂ t₁ t₂) (p q : P) :
    recvOn p q t₁ = recvOn p q t₂ := by
  rcases h with ⟨pref, s₁, s₂, suff, rfl, rfl, hne, _, _⟩
  simp only [recvOn_append]
  congr 1; congr 1
  cases ha₁ : s₁.action <;> cases ha₂ : s₂.action <;> simp [recvOn, ha₁, ha₂]
  rename_i p₁ q₁ m₁ p₂ q₂ m₂
  by_cases h1 : p₁ = p ∧ q₁ = q <;> by_cases h2 : p₂ = p ∧ q₂ = q
  · exfalso; apply hne; simp [ha₁, ha₂, AppAction.proc, h1.2, h2.2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem CausallyEquiv.preserves_histories {G₀ G₂ : GlobalState P S M}
    {t₁ t₂ : List (TraceStep P S M)} (h : CausallyEquiv sys G₀ G₂ t₁ t₂) :
    (∀ p, localSteps p t₁ = localSteps p t₂) ∧
    (∀ p q, sentOn p q t₁ = sentOn p q t₂) ∧
    (∀ p q, recvOn p q t₁ = recvOn p q t₂) := by
  induction h with
  | refl => exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | tail _ hswap ih =>
    exact ⟨fun p => (ih.1 p).trans (hswap.preserves_localSteps p),
           fun p q => (ih.2.1 p q).trans (hswap.preserves_sentOn p q),
           fun p q => (ih.2.2 p q).trans (hswap.preserves_recvOn p q)⟩

/-! ### Induced `Execution P` from a Valid FIFO Trace -/

/-- The `k`-th step index in `l` satisfying predicate `pred` (0-indexed). -/
def nthIdx {α : Type*} (pred : α → Bool) : List α → ℕ → Option ℕ
  | [], _ => none
  | a :: rest, k =>
    if pred a then
      match k with
      | 0 => some 0
      | k' + 1 => (nthIdx pred rest k').map (· + 1)
    else
      (nthIdx pred rest k).map (· + 1)

theorem nthIdx_lt_length {α : Type*} (pred : α → Bool) (l : List α) (k n : ℕ)
    (h : nthIdx pred l k = some n) : n < l.length := by
  induction l generalizing k n with
  | nil => simp [nthIdx] at h
  | cons a rest ih =>
    unfold nthIdx at h
    by_cases ha : pred a
    · simp only [ha, ↓reduceIte] at h
      cases k with
      | zero =>
        injection h with h; subst h; exact Nat.succ_pos _
      | succ k' =>
        cases h' : nthIdx pred rest k' with
        | none => simp [h'] at h
        | some m =>
          simp only [h', Option.map_some, Option.some.injEq] at h
          subst h
          exact Nat.succ_lt_succ (ih k' m h')
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases h' : nthIdx pred rest k with
      | none => simp [h'] at h
      | some m =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst h
        exact Nat.succ_lt_succ (ih k m h')

theorem nthIdx_eq_some_iff {α : Type*} (pred : α → Bool) (l : List α) (k n : ℕ) :
    nthIdx pred l k = some n ↔
      ∃ hn : n < l.length, pred l[n] = true ∧ ((l.take n).filter pred).length = k := by
  induction l generalizing k n with
  | nil => simp [nthIdx]
  | cons a rest ih =>
    constructor
    · intro h
      unfold nthIdx at h
      cases ha : pred a with
      | true =>
        simp only [ha, ↓reduceIte] at h
        cases k with
        | zero =>
          injection h with h; subst h
          exact ⟨Nat.succ_pos _, ha, by simp⟩
        | succ k' =>
          cases h' : nthIdx pred rest k' with
          | none => simp [h'] at h
          | some m =>
            simp only [h', Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hm, hpm, hcnt⟩ := (ih k' m).mp h'
            refine ⟨Nat.succ_lt_succ hm, hpm, ?_⟩
            simp [ha, hcnt]
      | false =>
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases h' : nthIdx pred rest k with
        | none => simp [h'] at h
        | some m =>
          simp only [h', Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hm, hpm, hcnt⟩ := (ih k m).mp h'
          refine ⟨Nat.succ_lt_succ hm, hpm, ?_⟩
          simp [ha, hcnt]
    · rintro ⟨hn, hpn, hcnt⟩
      cases n with
      | zero =>
        simp only [List.getElem_cons_zero] at hpn
        simp only [List.take_zero, List.filter_nil, List.length_nil] at hcnt
        subst hcnt
        simp [nthIdx, hpn]
      | succ m =>
        have hm : m < rest.length := Nat.lt_of_succ_lt_succ hn
        simp only [List.getElem_cons_succ] at hpn
        unfold nthIdx
        by_cases ha : pred a = true
        · simp only [ha, ↓reduceIte]
          simp only [List.take_succ_cons, List.filter_cons, ha, ↓reduceIte, List.length_cons] at hcnt
          subst hcnt
          have h' : nthIdx pred rest ((rest.take m).filter pred).length = some m :=
            (ih _ m).mpr ⟨hm, hpn, rfl⟩
          simp [h']
        · have ha' : pred a = false := Bool.eq_false_iff.mpr ha
          simp only [ha]
          simp only [List.take_succ_cons, List.filter_cons, ha', Bool.false_eq_true, ↓reduceIte] at hcnt
          subst hcnt
          have h' : nthIdx pred rest ((rest.take m).filter pred).length = some m :=
            (ih _ m).mpr ⟨hm, hpn, rfl⟩
          simp [h']

theorem nthIdx_isSome_iff {α : Type*} (pred : α → Bool) (l : List α) (k : ℕ) :
    (nthIdx pred l k).isSome ↔ k < (l.filter pred).length := by
  induction l generalizing k with
  | nil => simp [nthIdx]
  | cons a rest ih =>
    unfold nthIdx
    cases ha : pred a with
    | true =>
      simp only [ha, ↓reduceIte, List.filter_cons, List.length_cons]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Option.isSome_map]
        rw [ih k']
        omega
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Option.isSome_map]
      exact ih k

theorem nthIdx_mono {α : Type*} (pred : α → Bool) (l : List α) {k₁ k₂ n₁ n₂ : ℕ}
    (h₁ : nthIdx pred l k₁ = some n₁) (h₂ : nthIdx pred l k₂ = some n₂) (hk : k₁ < k₂) :
    n₁ < n₂ := by
  obtain ⟨hn₁, hp₁, hc₁⟩ := (nthIdx_eq_some_iff pred l k₁ n₁).mp h₁
  obtain ⟨hn₂, hp₂, hc₂⟩ := (nthIdx_eq_some_iff pred l k₂ n₂).mp h₂
  by_contra hnot
  have hle : n₂ ≤ n₁ := not_lt.mp hnot
  have hsub : ((l.take n₂).filter pred).length ≤ ((l.take n₁).filter pred).length := by
    have hpre : l.take n₂ <+: l.take n₁ := List.take_prefix_take_left (l := l) hle
    rcases hpre with ⟨suff, hsuff⟩
    rw [← hsuff, List.filter_append, List.length_append]
    omega
  omega

theorem filter_take_lt_length {α : Type*} (pred : α → Bool) (l : List α) {n : ℕ}
    (hn : n < l.length) (hpn : pred l[n] = true) :
    ((l.take n).filter pred).length < (l.filter pred).length := by
  have hsplit : l = l.take n ++ l[n] :: l.drop (n + 1) := by
    have h1 := List.take_append_drop n l
    rw [List.cons_getElem_drop_succ (h := hn)]
    exact h1.symm
  have hlen : (l.filter pred).length = ((l.take n ++ l[n] :: l.drop (n + 1)).filter pred).length :=
    congrArg (fun x => (x.filter pred).length) hsplit
  simp only [List.filter_append, List.filter_cons, hpn, ↓reduceIte, List.length_append, List.length_cons] at hlen
  omega

/-- The number of local events of process `p` in trace `t`. -/
def traceNumEvents (t : List (TraceStep P S M)) (p : P) : ℕ :=
  (localSteps p t).length

/-- Map a local event `⟨p, i⟩` to its unique position in trace `t`. -/
def traceIdxOfEvent (t : List (TraceStep P S M)) (e : EventOf (traceNumEvents t)) : ℕ :=
  (nthIdx (fun s => decide (s.action.proc = e.1)) t e.2.val).get
    ((nthIdx_isSome_iff (fun s : TraceStep P S M => decide (s.action.proc = e.1)) t e.2.val).mpr e.2.isLt)

theorem traceIdxOfEvent_spec (t : List (TraceStep P S M)) (e : EventOf (traceNumEvents t)) :
    nthIdx (fun s => decide (s.action.proc = e.1)) t e.2.val = some (traceIdxOfEvent t e) := by
  simp [traceIdxOfEvent]

theorem traceIdxOfEvent_lt (t : List (TraceStep P S M)) (e : EventOf (traceNumEvents t)) :
    traceIdxOfEvent t e < t.length :=
  nthIdx_lt_length _ t e.2.val _ (traceIdxOfEvent_spec t e)

theorem traceIdxOfEvent_proc (t : List (TraceStep P S M)) (e : EventOf (traceNumEvents t)) :
    (t[traceIdxOfEvent t e]'(traceIdxOfEvent_lt t e)).action.proc = e.1 := by
  obtain ⟨_, hp, _⟩ := (nthIdx_eq_some_iff _ t e.2.val _).mp (traceIdxOfEvent_spec t e)
  exact of_decide_eq_true hp

/-- Map a trace position `n < t.length` to its corresponding local event in `EventOf (traceNumEvents t)`. -/
def traceEventOfIdx (t : List (TraceStep P S M)) (n : ℕ) (hn : n < t.length) :
    EventOf (traceNumEvents t) :=
  ⟨t[n].action.proc,
   ⟨((t.take n).filter (fun s => decide (s.action.proc = t[n].action.proc))).length,
    filter_take_lt_length _ t hn (by simp)⟩⟩

theorem traceIdxOfEvent_eventOfIdx (t : List (TraceStep P S M)) (n : ℕ) (hn : n < t.length) :
    traceIdxOfEvent t (traceEventOfIdx t n hn) = n := by
  have h1 := traceIdxOfEvent_spec t (traceEventOfIdx t n hn)
  have h2 : nthIdx (fun s => decide (s.action.proc = t[n].action.proc)) t
      ((t.take n).filter (fun s => decide (s.action.proc = t[n].action.proc))).length = some n :=
    (nthIdx_eq_some_iff _ t _ n).mpr ⟨hn, by simp, rfl⟩
  exact Option.some.inj (h1.symm.trans h2)

theorem traceEventOfIdx_idxOfEvent (t : List (TraceStep P S M)) (e : EventOf (traceNumEvents t)) :
    traceEventOfIdx t (traceIdxOfEvent t e) (traceIdxOfEvent_lt t e) = e := by
  obtain ⟨hn, hp, hc⟩ := (nthIdx_eq_some_iff _ t e.2.val _).mp (traceIdxOfEvent_spec t e)
  have hproc : t[traceIdxOfEvent t e].action.proc = e.1 := of_decide_eq_true hp
  rcases e with ⟨p, i⟩
  dsimp only at hproc hc
  refine Sigma.ext hproc ?_
  rw [Fin.heq_ext_iff (by dsimp [traceEventOfIdx]; rw [hproc])]
  dsimp [traceEventOfIdx]
  rw [hproc]
  exact hc

theorem traceIdxOfEvent_injective (t : List (TraceStep P S M)) :
    Function.Injective (traceIdxOfEvent t) := by
  intro e₁ e₂ h
  have h₁ := traceEventOfIdx_idxOfEvent t e₁
  have h₂ := traceEventOfIdx_idxOfEvent t e₂
  rw [← h₁, ← h₂]
  congr 1

/-- Boolean predicate identifying sends on channel `(p, q)`. -/
def isSendOn (p q : P) (s : TraceStep P S M) : Bool :=
  match s.action with
  | .send p' q' _ => decide (p' = p ∧ q' = q)
  | _ => false

/-- Boolean predicate identifying receives on channel `(p, q)`. -/
def isRecvOn (p q : P) (s : TraceStep P S M) : Bool :=
  match s.action with
  | .recv p' q' _ => decide (p' = p ∧ q' = q)
  | _ => false

theorem length_sentOn_eq_filter (p q : P) (t : List (TraceStep P S M)) :
    (sentOn p q t).length = (t.filter (isSendOn p q)).length := by
  induction t with
  | nil => rfl
  | cons s rest ih =>
    cases h : s.action with
    | internal _ => simp [sentOn, isSendOn, h, ih]
    | recv _ _ _ => simp [sentOn, isSendOn, h, ih]
    | send p' q' m =>
      by_cases hpq : p' = p ∧ q' = q <;> simp [sentOn, isSendOn, h, hpq, ih]

theorem length_recvOn_eq_filter (p q : P) (t : List (TraceStep P S M)) :
    (recvOn p q t).length = (t.filter (isRecvOn p q)).length := by
  induction t with
  | nil => rfl
  | cons s rest ih =>
    cases h : s.action with
    | internal _ => simp [recvOn, isRecvOn, h, ih]
    | send _ _ _ => simp [recvOn, isRecvOn, h, ih]
    | recv p' q' m =>
      by_cases hpq : p' = p ∧ q' = q <;> simp [recvOn, isRecvOn, h, hpq, ih]

/-- Send-to-receive matching for a FIFO trace `t` starting from initial channel states `initChan`:
the `r_num`-th receive on `(p, q)` matches the `(r_num - (initChan p q).length)`-th send on
`(p, q)` whenever `r_num ≥ (initChan p q).length`, and `none` if it dequeued an initially
buffered message. -/
def traceSenderOf (initChan : P → P → List M) (t : List (TraceStep P S M))
    (e : EventOf (traceNumEvents t)) : Option (EventOf (traceNumEvents t)) :=
  let r_idx := traceIdxOfEvent t e
  have hr : r_idx < t.length := traceIdxOfEvent_lt t e
  match t[r_idx].action with
  | .recv p q _ =>
    let r_num := ((t.take r_idx).filter (isRecvOn p q)).length
    if (initChan p q).length ≤ r_num then
      let s_num := r_num - (initChan p q).length
      match h : nthIdx (isSendOn p q) t s_num with
      | some s_idx => some (traceEventOfIdx t s_idx (nthIdx_lt_length _ t s_num s_idx h))
      | none => none
    else none
  | _ => none

/-- Every valid FIFO execution trace `ValidTrace sys G_init t G_final` induces an asynchronous
message-passing `Execution P` whose events correspond bijectively to the steps of `t`, with
send-to-receive edges matching FIFO message deliveries. -/
def traceExecution {G_init G_final : GlobalState P S M} {t : List (TraceStep P S M)}
    (ht : ValidTrace sys G_init t G_final) : Execution P where
  numEvents := traceNumEvents t
  senderOf := traceSenderOf G_init.chan t
  senderOf_injective := by
    intro r₁ r₂ s h₁ h₂
    unfold traceSenderOf at h₁ h₂
    dsimp only at h₁ h₂
    cases ha₁ : (t[traceIdxOfEvent t r₁]'(traceIdxOfEvent_lt t r₁)).action with
    | internal _ => rw [ha₁] at h₁; cases h₁
    | send _ _ _ => rw [ha₁] at h₁; cases h₁
    | recv p₁ q₁ m₁ =>
      cases ha₂ : (t[traceIdxOfEvent t r₂]'(traceIdxOfEvent_lt t r₂)).action with
      | internal _ => rw [ha₂] at h₂; cases h₂
      | send _ _ _ => rw [ha₂] at h₂; cases h₂
      | recv p₂ q₂ m₂ =>
        rw [ha₁] at h₁; dsimp only at h₁
        rw [ha₂] at h₂; dsimp only at h₂
        by_cases hle₁ : (G_init.chan p₁ q₁).length ≤ ((t.take (traceIdxOfEvent t r₁)).filter (isRecvOn p₁ q₁)).length
        · simp only [hle₁, ↓reduceIte] at h₁
          by_cases hle₂ : (G_init.chan p₂ q₂).length ≤ ((t.take (traceIdxOfEvent t r₂)).filter (isRecvOn p₂ q₂)).length
          · simp only [hle₂, ↓reduceIte] at h₂
            split at h₁
            · rename_i idx₁ hs₁
              split at h₂
              · rename_i idx₂ hs₂
                injection h₁ with h₁'
                injection h₂ with h₂'
                have hev : traceEventOfIdx t idx₁ (nthIdx_lt_length _ t _ idx₁ hs₁) =
                    traceEventOfIdx t idx₂ (nthIdx_lt_length _ t _ idx₂ hs₂) := h₁'.trans h₂'.symm
                have hidx_eq : idx₁ = idx₂ := by
                  have := congrArg (traceIdxOfEvent t) hev
                  rwa [traceIdxOfEvent_eventOfIdx, traceIdxOfEvent_eventOfIdx] at this
                subst hidx_eq
                obtain ⟨hidx_lt, hp₁, hc₁⟩ := (nthIdx_eq_some_iff _ t _ idx₁).mp hs₁
                obtain ⟨_, hp₂, hc₂⟩ := (nthIdx_eq_some_iff _ t _ idx₁).mp hs₂
                cases has : t[idx₁].action with
                | internal _ => simp [isSendOn, has] at hp₁
                | recv _ _ _ => simp [isSendOn, has] at hp₁
                | send ps qs ms =>
                  simp only [isSendOn, has, decide_eq_true_eq] at hp₁ hp₂
                  rcases hp₁ with ⟨rfl, rfl⟩
                  rcases hp₂ with ⟨rfl, rfl⟩
                  have hrnum :
                      ((t.take (traceIdxOfEvent t r₁)).filter (isRecvOn ps qs)).length =
                      ((t.take (traceIdxOfEvent t r₂)).filter (isRecvOn ps qs)).length := by
                    omega
                  have hr₁_pred : isRecvOn ps qs (t[traceIdxOfEvent t r₁]'(traceIdxOfEvent_lt t r₁)) = true := by
                    simp [isRecvOn, ha₁]
                  have hr₂_pred : isRecvOn ps qs (t[traceIdxOfEvent t r₂]'(traceIdxOfEvent_lt t r₂)) = true := by
                    simp [isRecvOn, ha₂]
                  have hnth₁ := (nthIdx_eq_some_iff (isRecvOn ps qs) t _ (traceIdxOfEvent t r₁)).mpr
                    ⟨traceIdxOfEvent_lt t r₁, hr₁_pred, rfl⟩
                  have hnth₂ := (nthIdx_eq_some_iff (isRecvOn ps qs) t _ (traceIdxOfEvent t r₂)).mpr
                    ⟨traceIdxOfEvent_lt t r₂, hr₂_pred, hrnum.symm⟩
                  rw [hnth₁] at hnth₂
                  exact traceIdxOfEvent_injective t (Option.some.inj hnth₂)
              · cases h₂
            · cases h₁
          · simp only [hle₂, ↓reduceIte] at h₂; cases h₂
        · simp only [hle₁, ↓reduceIte] at h₁; cases h₁
  send_recv_disjoint := by
    intro r s h
    unfold traceSenderOf at h ⊢
    dsimp only at h ⊢
    cases har : (t[traceIdxOfEvent t r]'(traceIdxOfEvent_lt t r)).action with
    | internal _ => rw [har] at h; cases h
    | send _ _ _ => rw [har] at h; cases h
    | recv p q m =>
      rw [har] at h; dsimp only at h
      by_cases hle : (G_init.chan p q).length ≤ ((t.take (traceIdxOfEvent t r)).filter (isRecvOn p q)).length
      · simp only [hle, ↓reduceIte] at h
        split at h
        · rename_i s_idx hs
          injection h with h'
          subst h'
          have hidx_eq := traceIdxOfEvent_eventOfIdx t s_idx (nthIdx_lt_length _ t _ s_idx hs)
          obtain ⟨hidx_lt, hsend, _⟩ := (nthIdx_eq_some_iff _ t _ s_idx).mp hs
          cases has : t[s_idx].action with
          | internal _ => simp [isSendOn, has] at hsend
          | recv _ _ _ => simp [isSendOn, has] at hsend
          | send ps qs ms =>
            simp [hidx_eq, has]
        · cases h
      · simp only [hle, ↓reduceIte] at h; cases h
  acyclic := by
    have hrank : ∀ ⦃x y : EventOf (traceNumEvents t)⦄,
        DirectEdge (traceNumEvents t) (traceSenderOf G_init.chan t) x y →
        traceIdxOfEvent t x < traceIdxOfEvent t y := by
      intro x y hedge
      cases hedge with
      | localStep p i j hij =>
        exact nthIdx_mono _ t (traceIdxOfEvent_spec t ⟨p, i⟩) (traceIdxOfEvent_spec t ⟨p, j⟩) hij
      | message _ _ hs =>
        unfold traceSenderOf at hs
        dsimp only at hs
        cases har : (t[traceIdxOfEvent t y]'(traceIdxOfEvent_lt t y)).action with
        | internal _ => rw [har] at hs; cases hs
        | send _ _ _ => rw [har] at hs; cases hs
        | recv p q m =>
          rw [har] at hs; dsimp only at hs
          by_cases hle : (G_init.chan p q).length ≤ ((t.take (traceIdxOfEvent t y)).filter (isRecvOn p q)).length
          · simp only [hle, ↓reduceIte] at hs
            split at hs
            · rename_i s_idx hnth
              injection hs with hs'
              subst hs'
              rw [traceIdxOfEvent_eventOfIdx]
              set r_idx := traceIdxOfEvent t y
              have hr_lt : r_idx < t.length := traceIdxOfEvent_lt t y
              have hsplit_list : t = t.take r_idx ++ t[r_idx] :: t.drop (r_idx + 1) := by
                have h1 := List.take_append_drop r_idx t
                rw [List.cons_getElem_drop_succ (h := hr_lt)]
                exact h1.symm
              have ht' : ValidTrace sys G_init (t.take r_idx ++ t[r_idx] :: t.drop (r_idx + 1)) G_final :=
                hsplit_list ▸ ht
              obtain ⟨G_mid, hpre, hpost⟩ := ht'.split
              cases hpost with
              | cons hstep _ =>
                rw [AppStep, har] at hstep
                rcases hstep with ⟨rem, _, hchan_mid, _, _⟩
                have hcons := hpre.chan_conservation p q
                have hlen := congrArg List.length hcons
                simp only [List.length_append, hchan_mid, List.length_cons,
                  length_recvOn_eq_filter, length_sentOn_eq_filter] at hlen
                have hs_lt_pre :
                    ((t.take r_idx).filter (isRecvOn p q)).length - (G_init.chan p q).length <
                    ((t.take r_idx).filter (isSendOn p q)).length := by omega
                obtain ⟨_, _, hscnt⟩ := (nthIdx_eq_some_iff _ t _ s_idx).mp hnth
                by_contra hnot
                have hge : r_idx ≤ s_idx := not_lt.mp hnot
                have hpre_sub : t.take r_idx <+: t.take s_idx := List.take_prefix_take_left (l := t) hge
                rcases hpre_sub with ⟨u, hu⟩
                have hle_cnt : ((t.take r_idx).filter (isSendOn p q)).length ≤
                    ((t.take s_idx).filter (isSendOn p q)).length := by
                  rw [← hu, List.filter_append, List.length_append]; omega
                omega
            · cases hs
          · simp only [hle, ↓reduceIte] at hs; cases hs
    have htrans : ∀ ⦃x y : EventOf (traceNumEvents t)⦄,
        Relation.TransGen (DirectEdge (traceNumEvents t) (traceSenderOf G_init.chan t)) x y →
        traceIdxOfEvent t x < traceIdxOfEvent t y := by
      intro x y h
      induction h with
      | single hedge => exact hrank hedge
      | tail _ hedge ih => exact lt_trans ih (hrank hedge)
    intro e he
    exact Nat.lt_irrefl _ (htrans he)

end TraceBasics

/-! ### Chandy–Lamport Distributed Snapshot Algorithm (1985) -/

/-- Items carried in FIFO channels during a Chandy–Lamport snapshot: either an application
message or a control marker. -/
inductive ChannelItem (M : Type*) where
  | msg (m : M)
  | marker

/-- Erase all Chandy–Lamport markers from a channel queue to recover the application messages. -/
def eraseMarkers {M : Type*} (l : List (ChannelItem M)) : List M :=
  l.filterMap fun
    | .msg m => some m
    | .marker => none

@[simp]
theorem eraseMarkers_nil {M : Type*} : eraseMarkers ([] : List (ChannelItem M)) = [] := rfl

@[simp]
theorem eraseMarkers_cons_msg {M : Type*} (m : M) (l : List (ChannelItem M)) :
    eraseMarkers (.msg m :: l) = m :: eraseMarkers l := rfl

@[simp]
theorem eraseMarkers_cons_marker {M : Type*} (l : List (ChannelItem M)) :
    eraseMarkers (.marker :: l) = eraseMarkers l := rfl

theorem eraseMarkers_append {M : Type*} (l₁ l₂ : List (ChannelItem M)) :
    eraseMarkers (l₁ ++ l₂) = eraseMarkers l₁ ++ eraseMarkers l₂ := by
  simp [eraseMarkers]

theorem eraseMarkers_map_msg {M : Type*} (l : List M) :
    eraseMarkers (l.map ChannelItem.msg) = l := by
  induction l with
  | nil => rfl
  | cons m rest ih => simp [ih]

theorem map_msg_eraseMarkers_of_not_mem {M : Type*} {l : List (ChannelItem M)}
    (h : ChannelItem.marker ∉ l) :
    (eraseMarkers l).map ChannelItem.msg = l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | msg m =>
      have h' : ChannelItem.marker ∉ rest := fun hm => h (List.mem_cons_of_mem _ hm)
      simp [ih h']
    | marker =>
      exact absurd List.mem_cons_self h

theorem marker_not_mem_map_msg {M : Type*} (l : List M) :
    ChannelItem.marker ∉ l.map ChannelItem.msg := by
  intro h
  rcases List.mem_map.mp h with ⟨_, _, heq⟩
  cases heq

/-- Recording lifecycle of an incoming channel `(p, q)` at receiver `q`. -/
inductive ChanStatus where
  | notStarted
  | recording
  | finished
  deriving DecidableEq

/-- Global state of a system augmented with the Chandy–Lamport snapshot protocol state. -/
structure SnapState (P S M : Type*) where
  /-- Current application local state of each process. -/
  proc : P → S
  /-- Current FIFO channel contents (application messages interleaved with markers). -/
  chan : P → P → List (ChannelItem M)
  /-- Recorded local state of each process (`none` until the process records its state). -/
  recordedState : P → Option S
  /-- Recording status of each directed channel `(p, q)` at receiver `q`. -/
  chanStatus : P → P → ChanStatus
  /-- Application messages recorded on incoming channel `(p, q)`. -/
  recordedChan : P → P → List M

/-- Initial Chandy–Lamport snapshot state corresponding to an application global state `G`. -/
def initSnap {P S M : Type*} (G : GlobalState P S M) : SnapState P S M where
  proc := G.proc
  chan := fun p q => (G.chan p q).map ChannelItem.msg
  recordedState := fun _ => none
  chanStatus := fun _ _ => .notStarted
  recordedChan := fun _ _ => []

/-- Erase all snapshot metadata and markers to obtain the underlying application global state. -/
def SnapState.erase {P S M : Type*} (σ : SnapState P S M) : GlobalState P S M where
  proc := σ.proc
  chan := fun p q => eraseMarkers (σ.chan p q)

/-- A snapshot has completed when every process has recorded its local state and every ordered
channel `(p, q)` in the complete directed network topology (including self-channels `(p, p)`) has
received its marker and finished recording. -/
def SnapComplete {P S M : Type*} (σ : SnapState P S M) : Prop :=
  (∀ p, (σ.recordedState p).isSome) ∧ (∀ p q, σ.chanStatus p q = .finished)

/-- The recorded global snapshot state `S*` extracted from a completed Chandy–Lamport run. -/
def recordedGlobalState {P S M : Type*} (σ : SnapState P S M) (h : SnapComplete σ) :
    GlobalState P S M where
  proc := fun p => (σ.recordedState p).get (h.1 p)
  chan := σ.recordedChan

/-- Actions of the Chandy–Lamport snapshot execution. -/
inductive SnapAction (P S M : Type*) where
  | app (step : TraceStep P S M)
  | initiate (p : P)
  | recvMarker (p q : P)

/-- Single-step transition relation of the Chandy–Lamport snapshot algorithm (1985, §3.2):
application steps run unchanged (logging received messages on channels currently in
`.recording` status), while `initiate` and `recvMarker` implement the Marker-Sending and
Marker-Receiving Rules. -/
inductive SnapStep {P S M : Type*} [DecidableEq P] (sys : FIFOSystem P S M) :
    SnapState P S M → SnapAction P S M → SnapState P S M → Prop
  | appInternal {σ : SnapState P S M} {p : P} {src dst : S}
      (hsrc : σ.proc p = src)
      (hsys : sys.internalStep p src dst) :
      SnapStep sys σ (.app ⟨.internal p, src, dst⟩)
        { σ with proc := Function.update σ.proc p dst }
  | appSend {σ : SnapState P S M} {p q : P} {m : M} {src dst : S}
      (hsrc : σ.proc p = src)
      (hsys : sys.sendStep p q m src dst) :
      SnapStep sys σ (.app ⟨.send p q m, src, dst⟩)
        { σ with
          proc := Function.update σ.proc p dst
          chan := fun a b => if a = p ∧ b = q then σ.chan a b ++ [.msg m] else σ.chan a b }
  | appRecv {σ : SnapState P S M} {p q : P} {m : M} {src dst : S} {rest : List (ChannelItem M)}
      (hsrc : σ.proc q = src)
      (hchan : σ.chan p q = .msg m :: rest)
      (hsys : sys.recvStep p q m src dst) :
      SnapStep sys σ (.app ⟨.recv p q m, src, dst⟩)
        { σ with
          proc := Function.update σ.proc q dst
          chan := fun a b => if a = p ∧ b = q then rest else σ.chan a b
          recordedChan := fun a b =>
            if a = p ∧ b = q ∧ σ.chanStatus p q = .recording then
              σ.recordedChan a b ++ [m]
            else σ.recordedChan a b }
  | initiate {σ : SnapState P S M} {p : P}
      (hnone : σ.recordedState p = none) :
      SnapStep sys σ (.initiate p)
        { σ with
          recordedState := Function.update σ.recordedState p (some (σ.proc p))
          chan := fun a b => if a = p then σ.chan a b ++ [.marker] else σ.chan a b
          chanStatus := fun a b => if b = p then .recording else σ.chanStatus a b }
  | recvMarkerFirst {σ : SnapState P S M} {p q : P} {rest : List (ChannelItem M)}
      (hchan : σ.chan p q = .marker :: rest)
      (hnone : σ.recordedState q = none) :
      SnapStep sys σ (.recvMarker p q)
        { σ with
          recordedState := Function.update σ.recordedState q (some (σ.proc q))
          chan := fun a b =>
            let base := if a = p ∧ b = q then rest else σ.chan a b
            if a = q then base ++ [ChannelItem.marker] else base
          chanStatus := fun a b =>
            if a = p ∧ b = q then .finished
            else if b = q then .recording
            else σ.chanStatus a b
          recordedChan := fun a b =>
            if a = p ∧ b = q then [] else σ.recordedChan a b }
  | recvMarkerSubsequent {σ : SnapState P S M} {p q : P} {rest : List (ChannelItem M)} {s : S}
      (hchan : σ.chan p q = .marker :: rest)
      (hsome : σ.recordedState q = some s) :
      SnapStep sys σ (.recvMarker p q)
        { σ with
          chan := fun a b => if a = p ∧ b = q then rest else σ.chan a b
          chanStatus := fun a b => if a = p ∧ b = q then .finished else σ.chanStatus a b }

/-- A finite execution trace of the Chandy–Lamport snapshot protocol. -/
inductive SnapTrace {P S M : Type*} [DecidableEq P] (sys : FIFOSystem P S M) :
    SnapState P S M → List (SnapAction P S M) → SnapState P S M → Prop
  | nil (σ : SnapState P S M) : SnapTrace sys σ [] σ
  | cons {σ₁ σ₂ σ₃ : SnapState P S M} {act : SnapAction P S M} {rest : List (SnapAction P S M)} :
      SnapStep sys σ₁ act σ₂ → SnapTrace sys σ₂ rest σ₃ → SnapTrace sys σ₁ (act :: rest) σ₃

/-- Extract the underlying sequence of application steps from a snapshot action sequence. -/
def extractAppSteps {P S M : Type*} : List (SnapAction P S M) → List (TraceStep P S M)
  | [] => []
  | .app step :: rest => step :: extractAppSteps rest
  | .initiate _ :: rest => extractAppSteps rest
  | .recvMarker _ _ :: rest => extractAppSteps rest

theorem extractAppSteps_append {P S M : Type*} (a₁ a₂ : List (SnapAction P S M)) :
    extractAppSteps (a₁ ++ a₂) = extractAppSteps a₁ ++ extractAppSteps a₂ := by
  induction a₁ with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [extractAppSteps, ih]

/-! ### Tagged Pre/Post-Recording Traces and the Chandy–Lamport Invariant -/

/-- An application step tagged with whether it occurred before (`isPre = true`) or after
(`isPre = false`) its executing process recorded its local state. -/
structure TaggedStep (P S M : Type*) where
  step : TraceStep P S M
  isPre : Bool

section InvariantAndReorder

variable {P S M : Type*} [DecidableEq P] {sys : FIFOSystem P S M}

/-- Underlying application steps of a tagged trace. -/
def untag (ts : List (TaggedStep P S M)) : List (TraceStep P S M) :=
  ts.map (·.step)

/-- Update the recorded-process predicate along a sequence of Chandy–Lamport snapshot actions:
a process becomes recorded upon executing `initiate p` or receiving its first marker
`recvMarker _ q`. -/
def recordedAfter (rec : P → Bool) : List (SnapAction P S M) → (P → Bool)
  | [] => rec
  | .app _ :: rest => recordedAfter rec rest
  | .initiate p :: rest => recordedAfter (Function.update rec p true) rest
  | .recvMarker _ q :: rest => recordedAfter (Function.update rec q true) rest

/-- Deterministically tag every application step in `acts` with whether its executing process
had NOT yet recorded its local state (`isPre = true`) prior to that step in `acts`, starting from
the recorded-process predicate `rec`. -/
def tagSnapActionsAux (rec : P → Bool) : List (SnapAction P S M) → List (TaggedStep P S M)
  | [] => []
  | .app step :: rest => ⟨step, !rec step.action.proc⟩ :: tagSnapActionsAux rec rest
  | .initiate p :: rest => tagSnapActionsAux (Function.update rec p true) rest
  | .recvMarker _ q :: rest => tagSnapActionsAux (Function.update rec q true) rest

/-- Deterministically tag every application step in a Chandy–Lamport snapshot action sequence `acts`
(starting from the initial state where no process has recorded) with `isPre = true` iff its
executing process has not yet executed `initiate` or `recvMarker` earlier in `acts`. -/
def tagSnapActions (acts : List (SnapAction P S M)) : List (TaggedStep P S M) :=
  tagSnapActionsAux (fun _ => false) acts

theorem recordedAfter_append (rec : P → Bool) (a₁ a₂ : List (SnapAction P S M)) :
    recordedAfter rec (a₁ ++ a₂) = recordedAfter (recordedAfter rec a₁) a₂ := by
  induction a₁ generalizing rec with
  | nil => rfl
  | cons act rest ih =>
    cases act <;> simp [recordedAfter, ih]

theorem tagSnapActionsAux_append (rec : P → Bool) (a₁ a₂ : List (SnapAction P S M)) :
    tagSnapActionsAux rec (a₁ ++ a₂) =
      tagSnapActionsAux rec a₁ ++ tagSnapActionsAux (recordedAfter rec a₁) a₂ := by
  induction a₁ generalizing rec with
  | nil => rfl
  | cons act rest ih =>
    cases act <;> simp [tagSnapActionsAux, recordedAfter, ih]

theorem tagSnapActionsAux_untag (rec : P → Bool) (acts : List (SnapAction P S M)) :
    untag (tagSnapActionsAux rec acts) = extractAppSteps acts := by
  induction acts generalizing rec with
  | nil => rfl
  | cons act rest ih =>
    cases act with
    | app step =>
      simp only [tagSnapActionsAux, extractAppSteps]
      exact congrArg (step :: ·) (ih rec)
    | initiate p => exact ih _
    | recvMarker _ q => exact ih _

theorem tagSnapActions_untag (acts : List (SnapAction P S M)) :
    untag (tagSnapActions acts) = extractAppSteps acts :=
  tagSnapActionsAux_untag (fun _ => false) acts

theorem tagSnapActions_length (acts : List (SnapAction P S M)) :
    (tagSnapActions acts).length = (extractAppSteps acts).length := by
  have h := congrArg List.length (tagSnapActions_untag acts)
  simpa [untag] using h

/-- Pre-recording steps of a tagged trace (in execution order). -/
def preTrace (ts : List (TaggedStep P S M)) : List (TraceStep P S M) :=
  (ts.filter (·.isPre)).map (·.step)

/-- Post-recording steps of a tagged trace (in execution order). -/
def postTrace (ts : List (TaggedStep P S M)) : List (TraceStep P S M) :=
  (ts.filter (fun x => !x.isPre)).map (·.step)

/-- Pre-recording messages sent on `(p, q)`. -/
def preSentOn (p q : P) (ts : List (TaggedStep P S M)) : List M :=
  sentOn p q (preTrace ts)

/-- Post-recording messages sent on `(p, q)`. -/
def postSentOn (p q : P) (ts : List (TaggedStep P S M)) : List M :=
  sentOn p q (postTrace ts)

/-- Pre-recording messages received on `(p, q)`. -/
def preRecvOn (p q : P) (ts : List (TaggedStep P S M)) : List M :=
  recvOn p q (preTrace ts)

omit [DecidableEq P] in
theorem untag_append (t₁ t₂ : List (TaggedStep P S M)) :
    untag (t₁ ++ t₂) = untag t₁ ++ untag t₂ := List.map_append

omit [DecidableEq P] in
theorem preTrace_append (t₁ t₂ : List (TaggedStep P S M)) :
    preTrace (t₁ ++ t₂) = preTrace t₁ ++ preTrace t₂ := by
  simp [preTrace, List.filter_append, List.map_append]

omit [DecidableEq P] in
theorem postTrace_append (t₁ t₂ : List (TaggedStep P S M)) :
    postTrace (t₁ ++ t₂) = postTrace t₁ ++ postTrace t₂ := by
  simp [postTrace, List.filter_append, List.map_append]

theorem preSentOn_append (p q : P) (t₁ t₂ : List (TaggedStep P S M)) :
    preSentOn p q (t₁ ++ t₂) = preSentOn p q t₁ ++ preSentOn p q t₂ := by
  simp [preSentOn, preTrace_append, sentOn_append]

theorem postSentOn_append (p q : P) (t₁ t₂ : List (TaggedStep P S M)) :
    postSentOn p q (t₁ ++ t₂) = postSentOn p q t₁ ++ postSentOn p q t₂ := by
  simp [postSentOn, postTrace_append, sentOn_append]

theorem preRecvOn_append (p q : P) (t₁ t₂ : List (TaggedStep P S M)) :
    preRecvOn p q (t₁ ++ t₂) = preRecvOn p q t₁ ++ preRecvOn p q t₂ := by
  simp [preRecvOn, preTrace_append, recvOn_append]

/-- Local monotonicity on tagged traces: for every process `p`, no post-recording step at `p`
precedes a pre-recording step at `p`. -/
def LocalMono (ts : List (TaggedStep P S M)) : Prop :=
  ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
    i < j → ts[i].step.action.proc = ts[j].step.action.proc →
    ts[i].isPre = false → ts[j].isPre = false

/-- Pre-recording FIFO surplus condition: before every pre-recording receive on `(p, q)`, the
count of earlier pre-recording receives on `(p, q)` is strictly less than the initial queue
length plus earlier pre-recording sends on `(p, q)`. -/
def PreFifoSurplus (G_init : GlobalState P S M) (ts : List (TaggedStep P S M)) : Prop :=
  ∀ (i : ℕ) (hi : i < ts.length) (p q : P) (m : M),
    ts[i].isPre = true → ts[i].step.action = .recv p q m →
    (preRecvOn p q (ts.take i)).length < (G_init.chan p q).length + (preSentOn p q (ts.take i)).length

/-- Master invariant relating a reachable Chandy–Lamport state `σ` to its tagged application
trace `ts` starting from `G_init`. -/
private structure SnapInvariant (sys : FIFOSystem P S M)
    (G_init : GlobalState P S M) (σ : SnapState P S M) (ts : List (TaggedStep P S M)) : Prop where
  valid : ValidTrace sys G_init (untag ts) σ.erase
  localMono : LocalMono ts
  preFifo : PreFifoSurplus G_init ts
  unrec_allPre : ∀ p, σ.recordedState p = none →
    ∀ x ∈ ts, x.step.action.proc = p → x.isPre = true
  rec_proc_eq : ∀ p s, σ.recordedState p = some s →
    s = ((localSteps p (preTrace ts)).getLast?.map (·.dst)).getD (G_init.proc p)
  status_notStarted_iff : ∀ p q, σ.chanStatus p q = .notStarted ↔ σ.recordedState q = none
  chan_unrec_sender : ∀ p q, σ.recordedState p = none →
    ChannelItem.marker ∉ σ.chan p q ∧
    σ.chanStatus p q ≠ .finished ∧
    postSentOn p q ts = [] ∧
    (σ.chanStatus p q = .notStarted →
      σ.recordedChan p q = [] ∧
      preRecvOn p q ts ++ eraseMarkers (σ.chan p q) = G_init.chan p q ++ preSentOn p q ts) ∧
    (σ.chanStatus p q = .recording →
      preRecvOn p q ts ++ σ.recordedChan p q ++ eraseMarkers (σ.chan p q) =
        G_init.chan p q ++ preSentOn p q ts)
  chan_rec_sender : ∀ p q, (σ.recordedState p).isSome →
    (σ.chanStatus p q = .notStarted →
      σ.recordedChan p q = [] ∧
      ∃ preRem,
        σ.chan p q = preRem.map ChannelItem.msg ++ [.marker] ++ (postSentOn p q ts).map ChannelItem.msg ∧
        preRecvOn p q ts ++ preRem = G_init.chan p q ++ preSentOn p q ts) ∧
    (σ.chanStatus p q = .recording →
      ∃ preRem,
        σ.chan p q = preRem.map ChannelItem.msg ++ [.marker] ++ (postSentOn p q ts).map ChannelItem.msg ∧
        preRecvOn p q ts ++ σ.recordedChan p q ++ preRem = G_init.chan p q ++ preSentOn p q ts) ∧
    (σ.chanStatus p q = .finished →
      ChannelItem.marker ∉ σ.chan p q ∧
      preRecvOn p q ts ++ σ.recordedChan p q = G_init.chan p q ++ preSentOn p q ts)

omit [DecidableEq P] in
private theorem localMono_snoc {ts : List (TaggedStep P S M)} {x : TaggedStep P S M}
    (hm : LocalMono ts)
    (hx : x.isPre = true → ∀ y ∈ ts, y.step.action.proc = x.step.action.proc → y.isPre = true) :
    LocalMono (ts ++ [x]) := by
  intro i j hi hj hij hproc hpre_i
  simp only [List.length_append, List.length_singleton] at hi hj
  by_cases hj' : j < ts.length
  · have hi' : i < ts.length := Nat.lt_trans hij hj'
    rw [List.getElem_append_left hi', List.getElem_append_left hj'] at hproc
    rw [List.getElem_append_left hi'] at hpre_i
    rw [List.getElem_append_left hj']
    exact hm i j hi' hj' hij hproc hpre_i
  · have hj_eq : j = ts.length := by omega
    have hi' : i < ts.length := by omega
    subst hj_eq
    rw [List.getElem_append_left hi', List.getElem_append_right (le_refl _)] at hproc
    rw [List.getElem_append_left hi'] at hpre_i
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero] at hproc ⊢
    cases hxb : x.isPre
    · rfl
    · have hmem : ts[i] ∈ ts := List.getElem_mem hi'
      have htrue := hx hxb ts[i] hmem hproc
      rw [hpre_i] at htrue
      cases htrue

private theorem preFifo_snoc {G_init : GlobalState P S M} {ts : List (TaggedStep P S M)}
    {x : TaggedStep P S M}
    (hf : PreFifoSurplus G_init ts)
    (hx : ∀ p q m, x.isPre = true → x.step.action = .recv p q m →
      (preRecvOn p q ts).length < (G_init.chan p q).length + (preSentOn p q ts).length) :
    PreFifoSurplus G_init (ts ++ [x]) := by
  intro i hi p q m hpre hact
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hi' : i < ts.length
  · rw [List.getElem_append_left hi'] at hpre hact
    rw [List.take_append_of_le_length (le_of_lt hi')]
    exact hf i hi' p q m hpre hact
  · have hi_eq : i = ts.length := by omega
    subst hi_eq
    rw [List.getElem_append_right (le_refl _)] at hpre hact
    simp only [Nat.sub_self, List.getElem_cons_zero] at hpre hact
    rw [List.take_left]
    exact hx p q m hpre hact

private theorem localSteps_preTrace_eq_of_all_pre (q : P) (l : List (TaggedStep P S M))
    (hall : ∀ x ∈ l, x.step.action.proc = q → x.isPre = true) :
    localSteps q (preTrace l) = localSteps q (untag l) := by
  induction l with
  | nil => rfl
  | cons y rest ih =>
    have hih := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))
    by_cases hyq : y.step.action.proc = q
    · have hypre : y.isPre = true := hall y List.mem_cons_self hyq
      simp [preTrace, untag, localSteps, hypre, hyq]
      exact hih
    · cases hyb : y.isPre <;> simp [preTrace, untag, localSteps, hyb, hyq] <;> exact hih

private theorem recvOn_untag_eq_preRecvOn (p q : P) (l : List (TaggedStep P S M))
    (hall : ∀ k (hk : k < l.length), l[k].step.action.proc = q → l[k].isPre = true) :
    recvOn p q (untag l) = preRecvOn p q l := by
  induction l with
  | nil => rfl
  | cons z r ihr =>
    have hih := ihr (fun k hk hkq => hall (k + 1) (Nat.succ_lt_succ hk) hkq)
    cases haz : z.step.action with
    | internal _ =>
      cases hzb : z.isPre <;>
        (simp only [untag, preRecvOn, preTrace, List.map_cons, List.filter_cons,
          hzb, Bool.false_eq_true, ↓reduceIte, recvOn, haz]; exact hih)
    | send _ _ _ =>
      cases hzb : z.isPre <;>
        (simp only [untag, preRecvOn, preTrace, List.map_cons, List.filter_cons,
          hzb, Bool.false_eq_true, ↓reduceIte, recvOn, haz]; exact hih)
    | recv p' q' m' =>
      by_cases hpq : p' = p ∧ q' = q
      · rcases hpq with ⟨rfl, rfl⟩
        have hzpre : z.isPre = true := hall 0 (Nat.succ_pos _) (by simp [haz, AppAction.proc])
        simp only [untag, preRecvOn, preTrace, List.map_cons, List.filter_cons,
          hzpre, ↓reduceIte, recvOn, haz, and_self]
        exact congrArg (List.cons m') hih
      · cases hzb : z.isPre <;>
          (simp only [untag, preRecvOn, preTrace, List.map_cons, List.filter_cons,
            hzb, Bool.false_eq_true, ↓reduceIte, recvOn, haz, hpq]; exact hih)

private theorem length_preSentOn_le_sentOn (p q : P) (l : List (TaggedStep P S M)) :
    (preSentOn p q l).length ≤ (sentOn p q (untag l)).length := by
  induction l with
  | nil => simp [preSentOn, preTrace, untag, sentOn]
  | cons z r ihr =>
    cases haz : z.step.action with
    | internal _ =>
      cases hzb : z.isPre <;>
        (simp only [untag, preSentOn, preTrace, List.map_cons, List.filter_cons,
          hzb, Bool.false_eq_true, ↓reduceIte, sentOn, haz]; exact ihr)
    | recv _ _ _ =>
      cases hzb : z.isPre <;>
        (simp only [untag, preSentOn, preTrace, List.map_cons, List.filter_cons,
          hzb, Bool.false_eq_true, ↓reduceIte, sentOn, haz]; exact ihr)
    | send p' q' m' =>
      by_cases hpq : p' = p ∧ q' = q
      · rcases hpq with ⟨rfl, rfl⟩
        cases hzb : z.isPre
        · simp only [untag, preSentOn, preTrace, List.map_cons, List.filter_cons,
            hzb, Bool.false_eq_true, ↓reduceIte, sentOn, haz, and_self, List.length_cons]
          exact Nat.le_succ_of_le ihr
        · simp only [untag, preSentOn, preTrace, List.map_cons, List.filter_cons,
            hzb, ↓reduceIte, sentOn, haz, and_self, List.length_cons]
          exact Nat.succ_le_succ ihr
      · cases hzb : z.isPre <;>
          (simp only [untag, preSentOn, preTrace, List.map_cons, List.filter_cons,
            hzb, Bool.false_eq_true, ↓reduceIte, sentOn, haz, hpq]; exact ihr)

private theorem snapStep_recordedAfter {σ₁ σ₂ : SnapState P S M} {act : SnapAction P S M}
    (hstep : SnapStep sys σ₁ act σ₂) :
    recordedAfter (fun r => (σ₁.recordedState r).isSome) [act] =
      fun r => (σ₂.recordedState r).isSome := by
  cases hstep with
  | appInternal _ _ => rfl
  | appSend _ _ => rfl
  | appRecv _ _ _ => rfl
  | @initiate p _ =>
    funext r
    simp only [recordedAfter, Function.update]
    split <;> simp
  | @recvMarkerFirst p q _ _ _ =>
    funext r
    simp only [recordedAfter, Function.update]
    split <;> simp
  | @recvMarkerSubsequent p q _ s _ hsome =>
    funext r
    simp only [recordedAfter, Function.update]
    split
    · next h => subst h; simp [hsome]
    · rfl

private theorem snapTrace_invariant_step {G_init : GlobalState P S M}
    {σ₁ σ₂ : SnapState P S M} {act : SnapAction P S M} {ts : List (TaggedStep P S M)}
    (hinv : SnapInvariant sys G_init σ₁ ts)
    (hstep : SnapStep sys σ₁ act σ₂) :
    SnapInvariant sys G_init σ₂
      (ts ++ tagSnapActionsAux (fun r => (σ₁.recordedState r).isSome) [act]) := by
  cases hstep with
  | @appInternal p src dst hsrc hsys =>
    let b : Bool := (σ₁.recordedState p).isNone
    let x : TaggedStep P S M := ⟨⟨.internal p, src, dst⟩, b⟩
    have htag : tagSnapActionsAux (fun r => (σ₁.recordedState r).isSome)
        [.app ⟨.internal p, src, dst⟩] = [x] := by
      simp [tagSnapActionsAux, x, b, AppAction.proc]
    rw [htag]
    have hvalid : ValidTrace sys G_init (untag (ts ++ [x]))
        ({ σ₁ with proc := Function.update σ₁.proc p dst }).erase := by
      rw [untag_append]
      refine hinv.valid.append (ValidTrace.cons ?_ (ValidTrace.nil _))
      rw [AppStep]
      exact ⟨hsrc, hsys, GlobalState.ext rfl rfl⟩
    have hmono : LocalMono (ts ++ [x]) := localMono_snoc hinv.localMono fun hb y hy hpy => by
      have hnone : σ₁.recordedState p = none := Option.isNone_iff_eq_none.mp hb
      exact hinv.unrec_allPre p hnone y hy hpy
    have hpreFifo : PreFifoSurplus G_init (ts ++ [x]) :=
      preFifo_snoc hinv.preFifo fun _ _ _ _ hact => by cases hact
    have hpreSent : ∀ a b', preSentOn a b' (ts ++ [x]) = preSentOn a b' ts := by
      intro a b'
      rw [preSentOn_append]
      cases hb : b <;> simp [preSentOn, preTrace, sentOn, x, hb]
    have hpostSent : ∀ a b', postSentOn a b' (ts ++ [x]) = postSentOn a b' ts := by
      intro a b'
      rw [postSentOn_append]
      cases hb : b <;> simp [postSentOn, postTrace, sentOn, x, hb]
    have hpreRecv : ∀ a b', preRecvOn a b' (ts ++ [x]) = preRecvOn a b' ts := by
      intro a b'
      rw [preRecvOn_append]
      cases hb : b <;> simp [preRecvOn, preTrace, recvOn, x, hb]
    refine ⟨hvalid, hmono, hpreFifo, ?_, ?_, hinv.status_notStarted_iff, ?_, ?_⟩
    · intro q hq y hy hpy
      dsimp only at hq
      rcases List.mem_append.mp hy with hy | hy
      · exact hinv.unrec_allPre q hq y hy hpy
      · simp only [List.mem_singleton] at hy; subst hy
        change p = q at hpy; subst hpy
        simp [x, b, hq]
    · intro q s hqs
      dsimp only at hqs
      have hloc : localSteps q (preTrace (ts ++ [x])) = localSteps q (preTrace ts) := by
        rw [preTrace_append, localSteps_append]
        by_cases hqp : p = q
        · subst hqp
          have hb : b = false := by simp [b, hqs]
          simp [preTrace, localSteps, x, hb]
        · cases hb : b <;> simp [preTrace, localSteps, x, hb, AppAction.proc, hqp]
      rw [hloc]
      exact hinv.rec_proc_eq q s hqs
    · intro a b' ha
      simpa [hpreSent, hpostSent, hpreRecv] using hinv.chan_unrec_sender a b' ha
    · intro a b' ha
      simpa [hpreSent, hpostSent, hpreRecv] using hinv.chan_rec_sender a b' ha
  | @appSend p q m src dst hsrc hsys =>
    let b : Bool := (σ₁.recordedState p).isNone
    let x : TaggedStep P S M := ⟨⟨.send p q m, src, dst⟩, b⟩
    have htag : tagSnapActionsAux (fun r => (σ₁.recordedState r).isSome)
        [.app ⟨.send p q m, src, dst⟩] = [x] := by
      simp [tagSnapActionsAux, x, b, AppAction.proc]
    rw [htag]
    have hvalid : ValidTrace sys G_init (untag (ts ++ [x]))
        ({ σ₁ with
          proc := Function.update σ₁.proc p dst
          chan := fun a b => if a = p ∧ b = q then σ₁.chan a b ++ [ChannelItem.msg m] else σ₁.chan a b }).erase := by
      rw [untag_append]
      refine hinv.valid.append (ValidTrace.cons ?_ (ValidTrace.nil _))
      rw [AppStep]
      refine ⟨hsrc, hsys, ?_⟩
      refine GlobalState.ext rfl (funext fun a => funext fun c => ?_)
      dsimp only [SnapState.erase]
      by_cases hac : a = p ∧ c = q
      · simp [hac, eraseMarkers_append]
      · simp [hac]
    have hmono : LocalMono (ts ++ [x]) := localMono_snoc hinv.localMono fun hb y hy hpy => by
      have hnone : σ₁.recordedState p = none := Option.isNone_iff_eq_none.mp hb
      exact hinv.unrec_allPre p hnone y hy hpy
    have hpreFifo : PreFifoSurplus G_init (ts ++ [x]) :=
      preFifo_snoc hinv.preFifo fun _ _ _ _ hact => by cases hact
    have hpreRecv : ∀ a c, preRecvOn a c (ts ++ [x]) = preRecvOn a c ts := by
      intro a c
      rw [preRecvOn_append]
      cases hb : b <;> simp [preRecvOn, preTrace, recvOn, x, hb]
    have hpreSent_eq : ∀ a c, preSentOn a c (ts ++ [x]) =
        if (a = p ∧ c = q) ∧ b = true then preSentOn a c ts ++ [m] else preSentOn a c ts := by
      intro a c
      rw [preSentOn_append]
      by_cases h1 : a = p ∧ c = q <;> cases hb : b
      · simp [preSentOn, preTrace, sentOn, x, h1, hb]
      · rcases h1 with ⟨rfl, rfl⟩
        simp [preSentOn, preTrace, sentOn, x, hb]
      · simp [preSentOn, preTrace, sentOn, x, h1, hb]
      · have h1' : ¬ (p = a ∧ q = c) := fun ⟨ha, hc⟩ => h1 ⟨ha.symm, hc.symm⟩
        simp [preSentOn, preTrace, sentOn, x, h1, h1', hb]
    have hpostSent_eq : ∀ a c, postSentOn a c (ts ++ [x]) =
        if (a = p ∧ c = q) ∧ b = false then postSentOn a c ts ++ [m] else postSentOn a c ts := by
      intro a c
      rw [postSentOn_append]
      by_cases h1 : a = p ∧ c = q <;> cases hb : b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [postSentOn, postTrace, sentOn, x, hb]
      · simp [postSentOn, postTrace, sentOn, x, h1, hb]
      · have h1' : ¬ (p = a ∧ q = c) := fun ⟨ha, hc⟩ => h1 ⟨ha.symm, hc.symm⟩
        simp [postSentOn, postTrace, sentOn, x, h1, h1', hb]
      · simp [postSentOn, postTrace, sentOn, x, h1, hb]
    refine ⟨hvalid, hmono, hpreFifo, ?_, ?_, hinv.status_notStarted_iff, ?_, ?_⟩
    · intro r hr y hy hry
      dsimp only at hr
      rcases List.mem_append.mp hy with hy | hy
      · exact hinv.unrec_allPre r hr y hy hry
      · simp only [List.mem_singleton] at hy; subst hy
        change p = r at hry; subst hry
        simp [x, b, hr]
    · intro r s hrs
      dsimp only at hrs
      have hloc : localSteps r (preTrace (ts ++ [x])) = localSteps r (preTrace ts) := by
        rw [preTrace_append, localSteps_append]
        by_cases hrp : p = r
        · subst hrp
          have hb : b = false := by simp [b, hrs]
          simp [preTrace, localSteps, x, hb]
        · cases hb : b <;> simp [preTrace, localSteps, x, hb, AppAction.proc, hrp]
      rw [hloc]
      exact hinv.rec_proc_eq r s hrs
    · intro a c ha
      dsimp only at ha
      obtain ⟨hnm, hnf, hps, hns, hrec⟩ := hinv.chan_unrec_sender a c ha
      by_cases hac : a = p ∧ c = q
      · rcases hac with ⟨rfl, rfl⟩
        have hb : b = true := by simp [b, ha]
        simp only [and_self, ↓reduceIte, hpreRecv, hpreSent_eq, hpostSent_eq, hb,
          Bool.true_eq_false, eraseMarkers_append, eraseMarkers_cons_msg, eraseMarkers_nil]
        refine ⟨?_, hnf, hps, ?_, ?_⟩
        · intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hnm hm
          · simp at hm
        · intro hst
          obtain ⟨hrc, heq⟩ := hns hst
          exact ⟨hrc, by rw [← List.append_assoc, heq, List.append_assoc]⟩
        · intro hst
          have heq := hrec hst
          rw [← List.append_assoc, heq, List.append_assoc]
      · simp only [hac, false_and, ↓reduceIte, hpreRecv, hpreSent_eq, hpostSent_eq]
        exact ⟨hnm, hnf, hps, hns, hrec⟩
    · intro a c ha
      dsimp only at ha
      obtain ⟨hns, hrec, hfin⟩ := hinv.chan_rec_sender a c ha
      by_cases hac : a = p ∧ c = q
      · rcases hac with ⟨rfl, rfl⟩
        have hb : b = false := by
          cases h : σ₁.recordedState a with
          | none => simp [h] at ha
          | some _ => simp [b, h]
        simp only [and_self, true_and, ↓reduceIte, hpreRecv, hpreSent_eq, hpostSent_eq, hb,
          Bool.false_eq_true]
        refine ⟨?_, ?_, ?_⟩
        · intro hst
          obtain ⟨hrc, preRem, hch, heq⟩ := hns hst
          refine ⟨hrc, preRem, ?_, heq⟩
          rw [hch]; simp [List.append_assoc]
        · intro hst
          obtain ⟨preRem, hch, heq⟩ := hrec hst
          refine ⟨preRem, ?_, heq⟩
          rw [hch]; simp [List.append_assoc]
        · intro hst
          obtain ⟨hnm, heq⟩ := hfin hst
          refine ⟨?_, heq⟩
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hnm hm
          · simp at hm
      · simp only [hac, false_and, ↓reduceIte, hpreRecv, hpreSent_eq, hpostSent_eq]
        exact ⟨hns, hrec, hfin⟩
  | @appRecv p q m src dst rest hsrc hchan hsys =>
    let b : Bool := (σ₁.recordedState q).isNone
    let x : TaggedStep P S M := ⟨⟨.recv p q m, src, dst⟩, b⟩
    have htag : tagSnapActionsAux (fun r => (σ₁.recordedState r).isSome)
        [.app ⟨.recv p q m, src, dst⟩] = [x] := by
      simp [tagSnapActionsAux, x, b, AppAction.proc]
    rw [htag]
    have hvalid : ValidTrace sys G_init (untag (ts ++ [x]))
        ({ σ₁ with
          proc := Function.update σ₁.proc q dst
          chan := fun a b => if a = p ∧ b = q then rest else σ₁.chan a b
          recordedChan := fun a b =>
            if a = p ∧ b = q ∧ σ₁.chanStatus p q = ChanStatus.recording then
              σ₁.recordedChan a b ++ [m]
            else σ₁.recordedChan a b }).erase := by
      rw [untag_append]
      refine hinv.valid.append (ValidTrace.cons ?_ (ValidTrace.nil _))
      rw [AppStep]
      refine ⟨eraseMarkers rest, hsrc, by simp [SnapState.erase, hchan], hsys, ?_⟩
      refine GlobalState.ext rfl (funext fun a => funext fun c => ?_)
      dsimp only [SnapState.erase]
      by_cases hac : a = p ∧ c = q
      · simp [hac]
      · simp [hac]
    have hmono : LocalMono (ts ++ [x]) := localMono_snoc hinv.localMono fun hb y hy hpy => by
      have hnone : σ₁.recordedState q = none := Option.isNone_iff_eq_none.mp hb
      exact hinv.unrec_allPre q hnone y hy hpy
    have hpreSent : ∀ a c, preSentOn a c (ts ++ [x]) = preSentOn a c ts := by
      intro a c
      rw [preSentOn_append]
      cases hb : b <;> simp [preSentOn, preTrace, sentOn, x, hb]
    have hpostSent : ∀ a c, postSentOn a c (ts ++ [x]) = postSentOn a c ts := by
      intro a c
      rw [postSentOn_append]
      cases hb : b <;> simp [postSentOn, postTrace, sentOn, x, hb]
    have hpreRecv_eq : ∀ a c, preRecvOn a c (ts ++ [x]) =
        if (a = p ∧ c = q) ∧ b = true then preRecvOn a c ts ++ [m] else preRecvOn a c ts := by
      intro a c
      rw [preRecvOn_append]
      by_cases h1 : a = p ∧ c = q <;> cases hb : b
      · simp [preRecvOn, preTrace, recvOn, x, h1, hb]
      · rcases h1 with ⟨rfl, rfl⟩
        simp [preRecvOn, preTrace, recvOn, x, hb]
      · simp [preRecvOn, preTrace, recvOn, x, h1, hb]
      · have h1' : ¬ (p = a ∧ q = c) := fun ⟨ha, hc⟩ => h1 ⟨ha.symm, hc.symm⟩
        simp [preRecvOn, preTrace, recvOn, x, h1, h1', hb]
    have hpreFifo : PreFifoSurplus G_init (ts ++ [x]) :=
      preFifo_snoc hinv.preFifo fun a c m' hpre hact => by
        cases hact
        have hqnone : σ₁.recordedState q = none := Option.isNone_iff_eq_none.mp hpre
        have hst : σ₁.chanStatus p q = .notStarted := (hinv.status_notStarted_iff p q).mpr hqnone
        cases hpa : σ₁.recordedState p with
        | none =>
          obtain ⟨_, _, _, hns, _⟩ := hinv.chan_unrec_sender p q hpa
          obtain ⟨_, heq⟩ := hns hst
          rw [hchan, eraseMarkers_cons_msg] at heq
          have hlen := congrArg List.length heq
          simp only [List.length_append, List.length_cons] at hlen
          omega
        | some s =>
          obtain ⟨hns, _, _⟩ := hinv.chan_rec_sender p q (by simp [hpa])
          obtain ⟨_, preRem, hch, heq⟩ := hns hst
          rw [hchan] at hch
          cases preRem with
          | nil => simp at hch
          | cons hd tl =>
            have hlen := congrArg List.length heq
            simp only [List.length_append, List.length_cons] at hlen
            omega
    refine ⟨hvalid, hmono, hpreFifo, ?_, ?_, hinv.status_notStarted_iff, ?_, ?_⟩
    · intro r hr y hy hry
      dsimp only at hr
      rcases List.mem_append.mp hy with hy | hy
      · exact hinv.unrec_allPre r hr y hy hry
      · simp only [List.mem_singleton] at hy; subst hy
        change q = r at hry; subst hry
        simp [x, b, hr]
    · intro r s hrs
      dsimp only at hrs
      have hloc : localSteps r (preTrace (ts ++ [x])) = localSteps r (preTrace ts) := by
        rw [preTrace_append, localSteps_append]
        by_cases hrq : q = r
        · subst hrq
          have hb : b = false := by simp [b, hrs]
          simp [preTrace, localSteps, x, hb]
        · cases hb : b <;> simp [preTrace, localSteps, x, hb, AppAction.proc, hrq]
      rw [hloc]
      exact hinv.rec_proc_eq r s hrs
    · intro a c ha
      dsimp only at ha
      obtain ⟨hnm, hnf, hps, hns, hrec⟩ := hinv.chan_unrec_sender a c ha
      by_cases hac : a = p ∧ c = q
      · rcases hac with ⟨rfl, rfl⟩
        have hnm' : ChannelItem.marker ∉ rest := fun hm =>
          hnm (by rw [hchan]; exact List.mem_cons_of_mem _ hm)
        simp only [and_self, true_and, ↓reduceIte, hpreSent, hpostSent, hpreRecv_eq]
        refine ⟨hnm', hnf, hps, ?_, ?_⟩
        · intro hst
          have hqnone : σ₁.recordedState c = none := (hinv.status_notStarted_iff a c).mp hst
          have hb : b = true := by simp [b, hqnone]
          obtain ⟨hrc, heq⟩ := hns hst
          rw [hchan, eraseMarkers_cons_msg] at heq
          simp only [hst, reduceCtorEq, ↓reduceIte, hb]
          refine ⟨hrc, ?_⟩
          simpa [List.append_assoc] using heq
        · intro hst
          have hqsome : σ₁.recordedState c ≠ none := fun hq => by
            have := (hinv.status_notStarted_iff a c).mpr hq
            rw [hst] at this; cases this
          have hb : b = false := by
            cases h : σ₁.recordedState c with
            | none => exact absurd h hqsome
            | some _ => simp [b, h]
          have heq := hrec hst
          rw [hchan, eraseMarkers_cons_msg] at heq
          simp only [hst, ↓reduceIte, hb, Bool.false_eq_true]
          simpa [List.append_assoc] using heq
      · have hac' : ¬ (a = p ∧ c = q ∧ σ₁.chanStatus p q = .recording) := fun ⟨h1, h2, _⟩ => hac ⟨h1, h2⟩
        simp only [hac, hac', false_and, ↓reduceIte, hpreSent, hpostSent, hpreRecv_eq]
        exact ⟨hnm, hnf, hps, hns, hrec⟩
    · intro a c ha
      dsimp only at ha
      obtain ⟨hns, hrec, hfin⟩ := hinv.chan_rec_sender a c ha
      by_cases hac : a = p ∧ c = q
      · rcases hac with ⟨rfl, rfl⟩
        simp only [and_self, true_and, ↓reduceIte, hpreSent, hpostSent, hpreRecv_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro hst
          have hqnone : σ₁.recordedState c = none := (hinv.status_notStarted_iff a c).mp hst
          have hb : b = true := by simp [b, hqnone]
          obtain ⟨hrc, preRem, hch, heq⟩ := hns hst
          rw [hchan] at hch
          cases preRem with
          | nil => simp at hch
          | cons hd tl =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, ChannelItem.msg.injEq] at hch
            rcases hch with ⟨rfl, hrest⟩
            simp only [hst, reduceCtorEq, ↓reduceIte, hb]
            exact ⟨hrc, tl, hrest, by simpa [List.append_assoc] using heq⟩
        · intro hst
          have hqsome : σ₁.recordedState c ≠ none := fun hq => by
            have := (hinv.status_notStarted_iff a c).mpr hq
            rw [hst] at this; cases this
          have hb : b = false := by
            cases h : σ₁.recordedState c with
            | none => exact absurd h hqsome
            | some _ => simp [b, h]
          obtain ⟨preRem, hch, heq⟩ := hrec hst
          rw [hchan] at hch
          cases preRem with
          | nil => simp at hch
          | cons hd tl =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, ChannelItem.msg.injEq] at hch
            rcases hch with ⟨rfl, hrest⟩
            simp only [hst, ↓reduceIte, hb, Bool.false_eq_true]
            exact ⟨tl, hrest, by simpa [List.append_assoc] using heq⟩
        · intro hst
          have hqsome : σ₁.recordedState c ≠ none := fun hq => by
            have := (hinv.status_notStarted_iff a c).mpr hq
            rw [hst] at this; cases this
          have hb : b = false := by
            cases h : σ₁.recordedState c with
            | none => exact absurd h hqsome
            | some _ => simp [b, h]
          obtain ⟨hnm, heq⟩ := hfin hst
          have hnm' : ChannelItem.marker ∉ rest := fun hm =>
            hnm (by rw [hchan]; exact List.mem_cons_of_mem _ hm)
          simp only [hst, reduceCtorEq, ↓reduceIte, hb, Bool.false_eq_true]
          exact ⟨hnm', heq⟩
      · have hac' : ¬ (a = p ∧ c = q ∧ σ₁.chanStatus p q = .recording) := fun ⟨h1, h2, _⟩ => hac ⟨h1, h2⟩
        simp only [hac, hac', false_and, ↓reduceIte, hpreSent, hpostSent, hpreRecv_eq]
        exact ⟨hns, hrec, hfin⟩
  | @initiate p hnone =>
    simp only [tagSnapActionsAux, List.append_nil]
    have herase : ({ σ₁ with
        recordedState := Function.update σ₁.recordedState p (some (σ₁.proc p))
        chan := fun a b => if a = p then σ₁.chan a b ++ [ChannelItem.marker] else σ₁.chan a b
        chanStatus := fun a b => if b = p then .recording else σ₁.chanStatus a b }).erase =
        σ₁.erase := by
      refine GlobalState.ext rfl (funext fun a => funext fun c => ?_)
      dsimp only [SnapState.erase]
      by_cases hap : a = p
      · simp [hap, eraseMarkers_append]
      · simp [hap]
    refine ⟨herase.symm ▸ hinv.valid, hinv.localMono, hinv.preFifo, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; simp at hq
      · dsimp only at *; rw [Function.update_of_ne hqp] at hq
        exact hinv.unrec_allPre q hq
    · intro q s hqs
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Option.some.injEq] at hqs
        subst hqs
        have hloc_eq : localSteps q (preTrace ts) = localSteps q (untag ts) :=
          localSteps_preTrace_eq_of_all_pre q ts (hinv.unrec_allPre q hnone)
        rw [hloc_eq]
        exact hinv.valid.proc_eq_last q
      · dsimp only at *; rw [Function.update_of_ne hqp] at hqs
        exact hinv.rec_proc_eq q s hqs
    · intro a c
      by_cases hcp : c = p
      · subst hcp; simp
      · simp [hcp, hinv.status_notStarted_iff a c]
    · intro a c ha
      have hap : a ≠ p := fun h => by subst h; simp at ha
      dsimp only at *; rw [Function.update_of_ne hap] at ha
      obtain ⟨hnm, hnf, hps, hns, hrec⟩ := hinv.chan_unrec_sender a c ha
      by_cases hcp : c = p
      · subst hcp
        have hst0 : σ₁.chanStatus a c = .notStarted := (hinv.status_notStarted_iff a c).mpr hnone
        obtain ⟨hrc, heq⟩ := hns hst0
        simp only [hap, ↓reduceIte, hrc, List.append_nil]
        exact ⟨hnm, by decide, hps, (fun h => by cases h), fun _ => heq⟩
      · simp only [hap, hcp, ↓reduceIte]
        exact ⟨hnm, hnf, hps, hns, hrec⟩
    · intro a c ha
      by_cases hap : a = p
      · subst hap
        obtain ⟨hnm, hnf, hps, hns, hrec⟩ := hinv.chan_unrec_sender a c hnone
        have hmap : (eraseMarkers (σ₁.chan a c)).map ChannelItem.msg = σ₁.chan a c :=
          map_msg_eraseMarkers_of_not_mem hnm
        by_cases hca : c = a
        · subst hca
          have hst0 : σ₁.chanStatus c c = .notStarted := (hinv.status_notStarted_iff c c).mpr hnone
          obtain ⟨hrc, heq⟩ := hns hst0
          simp only [↓reduceIte, hps, List.map_nil, List.append_nil]
          refine ⟨(fun h => by cases h), ?_, (fun h => by cases h)⟩
          intro _
          exact ⟨eraseMarkers (σ₁.chan c c), by rw [hmap], by rw [hrc, List.append_nil]; exact heq⟩
        · simp only [↓reduceIte, hca, hps, List.map_nil, List.append_nil]
          refine ⟨?_, ?_, fun h => absurd h hnf⟩
          · intro hst
            obtain ⟨hrc, heq⟩ := hns hst
            exact ⟨hrc, eraseMarkers (σ₁.chan a c), by rw [hmap], heq⟩
          · intro hst
            exact ⟨eraseMarkers (σ₁.chan a c), by rw [hmap], hrec hst⟩
      · dsimp only at *; rw [Function.update_of_ne hap] at ha
        obtain ⟨hns, hrec, hfin⟩ := hinv.chan_rec_sender a c ha
        by_cases hcp : c = p
        · subst hcp
          have hst0 : σ₁.chanStatus a c = .notStarted := (hinv.status_notStarted_iff a c).mpr hnone
          obtain ⟨hrc, preRem, hch, heq⟩ := hns hst0
          simp only [hap, ↓reduceIte]
          refine ⟨(fun h => by cases h), ?_, (fun h => by cases h)⟩
          intro _
          exact ⟨preRem, hch, by rw [hrc, List.append_nil]; exact heq⟩
        · simp only [hap, hcp, ↓reduceIte]
          exact ⟨hns, hrec, hfin⟩
  | @recvMarkerFirst p q rest hchan hnone =>
    have hp_some : (σ₁.recordedState p).isSome := by
      cases hp : σ₁.recordedState p with
      | none =>
        obtain ⟨hnm, _⟩ := hinv.chan_unrec_sender p q hp
        exact absurd (by rw [hchan]; exact List.mem_cons_self) hnm
      | some _ => rfl
    have hpq : p ≠ q := fun h => by subst h; rw [hnone] at hp_some; cases hp_some
    have hst_pq : σ₁.chanStatus p q = .notStarted := (hinv.status_notStarted_iff p q).mpr hnone
    obtain ⟨hns_pq, _, _⟩ := hinv.chan_rec_sender p q hp_some
    obtain ⟨_, preRem_pq, hch_pq, heq_pq⟩ := hns_pq hst_pq
    rw [hchan] at hch_pq
    have hpreRem_nil : preRem_pq = [] ∧ rest = (postSentOn p q ts).map ChannelItem.msg := by
      cases preRem_pq with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, true_and] at hch_pq
        exact ⟨rfl, hch_pq⟩
      | cons hd tl => simp at hch_pq
    rcases hpreRem_nil with ⟨rfl, hrest_eq⟩
    rw [List.append_nil] at heq_pq
    simp only [tagSnapActionsAux, List.append_nil]
    have herase : ({ σ₁ with
        recordedState := Function.update σ₁.recordedState q (some (σ₁.proc q))
        chan := fun a b =>
          let base := if a = p ∧ b = q then rest else σ₁.chan a b
          if a = q then base ++ [ChannelItem.marker] else base
        chanStatus := fun a b =>
          if a = p ∧ b = q then .finished
          else if b = q then .recording
          else σ₁.chanStatus a b
        recordedChan := fun a b =>
          if a = p ∧ b = q then [] else σ₁.recordedChan a b }).erase = σ₁.erase := by
      refine GlobalState.ext rfl (funext fun a => funext fun c => ?_)
      dsimp only [SnapState.erase]
      by_cases h1 : a = p ∧ c = q
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hpq, hchan]
      · by_cases haq : a = q
        · subst haq; simp [hpq.symm, eraseMarkers_append]
        · simp [h1, haq]
    refine ⟨herase.symm ▸ hinv.valid, hinv.localMono, hinv.preFifo, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases hrq : r = q
      · subst hrq; simp at hr
      · dsimp only at *; rw [Function.update_of_ne hrq] at hr
        exact hinv.unrec_allPre r hr
    · intro r s hrs
      by_cases hrq : r = q
      · subst hrq
        simp only [Function.update_self, Option.some.injEq] at hrs
        subst hrs
        have hloc_eq : localSteps r (preTrace ts) = localSteps r (untag ts) :=
          localSteps_preTrace_eq_of_all_pre r ts (hinv.unrec_allPre r hnone)
        rw [hloc_eq]
        exact hinv.valid.proc_eq_last r
      · dsimp only at *; rw [Function.update_of_ne hrq] at hrs
        exact hinv.rec_proc_eq r s hrs
    · intro a c
      by_cases h1 : a = p ∧ c = q
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · by_cases hcq : c = q
        · subst hcq
          have hap : a ≠ p := fun h => h1 ⟨h, rfl⟩
          simp [hap]
        · simp [hcq, hinv.status_notStarted_iff a c]
    · intro a c ha
      have haq : a ≠ q := fun h => by subst h; simp at ha
      dsimp only at *; rw [Function.update_of_ne haq] at ha
      have hap : a ≠ p := fun h => by subst h; rw [ha] at hp_some; cases hp_some
      obtain ⟨hnm, hnf, hps, hns, hrec⟩ := hinv.chan_unrec_sender a c ha
      by_cases hcq : c = q
      · subst hcq
        have hst0 : σ₁.chanStatus a c = .notStarted := (hinv.status_notStarted_iff a c).mpr hnone
        obtain ⟨hrc, heq⟩ := hns hst0
        simp only [hap, haq, false_and, ↓reduceIte, hrc, List.append_nil]
        exact ⟨hnm, by decide, hps, (fun h => by cases h), fun _ => heq⟩
      · simp only [hap, haq, hcq, false_and, ↓reduceIte]
        exact ⟨hnm, hnf, hps, hns, hrec⟩
    · intro a c ha
      by_cases h1 : a = p ∧ c = q
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, hpq, ↓reduceIte, List.append_nil]
        refine ⟨(fun h => by cases h), (fun h => by cases h), ?_⟩
        intro _
        exact ⟨by rw [hrest_eq]; exact marker_not_mem_map_msg _, heq_pq⟩
      · by_cases haq : a = q
        · subst haq
          obtain ⟨hnm, hnf, hps, hns, hrec⟩ := hinv.chan_unrec_sender a c hnone
          have hmap : (eraseMarkers (σ₁.chan a c)).map ChannelItem.msg = σ₁.chan a c :=
            map_msg_eraseMarkers_of_not_mem hnm
          by_cases hca : c = a
          · subst hca
            have hst0 : σ₁.chanStatus c c = .notStarted := (hinv.status_notStarted_iff c c).mpr hnone
            obtain ⟨hrc, heq⟩ := hns hst0
            simp only [hpq.symm, false_and, ↓reduceIte, hps, List.map_nil, List.append_nil]
            refine ⟨(fun h => by cases h), ?_, (fun h => by cases h)⟩
            intro _
            exact ⟨eraseMarkers (σ₁.chan c c), by rw [hmap], by rw [hrc, List.append_nil]; exact heq⟩
          · simp only [hpq.symm, false_and, ↓reduceIte, hca, hps, List.map_nil, List.append_nil]
            refine ⟨?_, ?_, fun h => absurd h hnf⟩
            · intro hst
              obtain ⟨hrc, heq⟩ := hns hst
              exact ⟨hrc, eraseMarkers (σ₁.chan a c), by rw [hmap], heq⟩
            · intro hst
              exact ⟨eraseMarkers (σ₁.chan a c), by rw [hmap], hrec hst⟩
        · dsimp only at *; rw [Function.update_of_ne haq] at ha
          obtain ⟨hns, hrec, hfin⟩ := hinv.chan_rec_sender a c ha
          by_cases hcq : c = q
          · subst hcq
            have hap : a ≠ p := fun h => h1 ⟨h, rfl⟩
            have hst0 : σ₁.chanStatus a c = .notStarted := (hinv.status_notStarted_iff a c).mpr hnone
            obtain ⟨hrc, preRem, hch, heq⟩ := hns hst0
            simp only [hap, haq, false_and, ↓reduceIte]
            refine ⟨(fun h => by cases h), ?_, (fun h => by cases h)⟩
            intro _
            exact ⟨preRem, hch, by rw [hrc, List.append_nil]; exact heq⟩
          · simp only [haq, hcq, and_false, ↓reduceIte]
            exact ⟨hns, hrec, hfin⟩
  | @recvMarkerSubsequent p q rest s hchan hsome =>
    have hp_some : (σ₁.recordedState p).isSome := by
      cases hp : σ₁.recordedState p with
      | none =>
        obtain ⟨hnm, _⟩ := hinv.chan_unrec_sender p q hp
        exact absurd (by rw [hchan]; exact List.mem_cons_self) hnm
      | some _ => rfl
    obtain ⟨_, hrec_pq, hfin_pq⟩ := hinv.chan_rec_sender p q hp_some
    have hst_pq : σ₁.chanStatus p q = .recording := by
      cases hst : σ₁.chanStatus p q with
      | notStarted =>
        have hqnone := (hinv.status_notStarted_iff p q).mp hst
        rw [hsome] at hqnone; cases hqnone
      | recording => rfl
      | finished =>
        obtain ⟨hnm, _⟩ := hfin_pq hst
        exact absurd (by rw [hchan]; exact List.mem_cons_self) hnm
    obtain ⟨preRem_pq, hch_pq, heq_pq⟩ := hrec_pq hst_pq
    rw [hchan] at hch_pq
    have hpreRem_nil : preRem_pq = [] ∧ rest = (postSentOn p q ts).map ChannelItem.msg := by
      cases preRem_pq with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, true_and] at hch_pq
        exact ⟨rfl, hch_pq⟩
      | cons hd tl => simp at hch_pq
    rcases hpreRem_nil with ⟨rfl, hrest_eq⟩
    rw [List.append_nil] at heq_pq
    simp only [tagSnapActionsAux, List.append_nil]
    have herase : ({ σ₁ with
        chan := fun a b => if a = p ∧ b = q then rest else σ₁.chan a b
        chanStatus := fun a b => if a = p ∧ b = q then .finished else σ₁.chanStatus a b }).erase =
        σ₁.erase := by
      refine GlobalState.ext rfl (funext fun a => funext fun c => ?_)
      dsimp only [SnapState.erase]
      by_cases h1 : a = p ∧ c = q
      · rcases h1 with ⟨rfl, rfl⟩; simp [hchan]
      · simp [h1]
    refine ⟨herase.symm ▸ hinv.valid, hinv.localMono, hinv.preFifo,
            hinv.unrec_allPre, hinv.rec_proc_eq, ?_, ?_, ?_⟩
    · intro a c
      by_cases h1 : a = p ∧ c = q
      · rcases h1 with ⟨rfl, rfl⟩; simp [hsome]
      · simp [h1, hinv.status_notStarted_iff a c]
    · intro a c ha
      have h1 : ¬ (a = p ∧ c = q) := fun ⟨h1, _⟩ => by
        subst h1; rw [ha] at hp_some; cases hp_some
      simp only [h1, ↓reduceIte]
      exact hinv.chan_unrec_sender a c ha
    · intro a c ha
      by_cases h1 : a = p ∧ c = q
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        refine ⟨(fun h => by cases h), (fun h => by cases h), ?_⟩
        intro _
        exact ⟨by rw [hrest_eq]; exact marker_not_mem_map_msg _, heq_pq⟩
      · simp only [h1, ↓reduceIte]
        exact hinv.chan_rec_sender a c ha

private theorem snapTrace_invariant {G_init : GlobalState P S M}
    {acts : List (SnapAction P S M)} {σ : SnapState P S M}
    (ht : SnapTrace sys (initSnap G_init) acts σ) :
    SnapInvariant sys G_init σ (tagSnapActions acts) := by
  suffices ∀ {σ₁ σ₂ : SnapState P S M} {acts' : List (SnapAction P S M)}
      {ts₁ : List (TaggedStep P S M)},
      SnapInvariant sys G_init σ₁ ts₁ →
      SnapTrace sys σ₁ acts' σ₂ →
      SnapInvariant sys G_init σ₂
        (ts₁ ++ tagSnapActionsAux (fun r => (σ₁.recordedState r).isSome) acts') by
    have hinit : SnapInvariant sys G_init (initSnap G_init) [] := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have heq : (initSnap G_init).erase = G_init :=
          GlobalState.ext rfl (funext fun _ => funext fun _ => eraseMarkers_map_msg _)
        rw [heq]; exact ValidTrace.nil G_init
      · intro i _ hi; simp at hi
      · intro i hi; simp at hi
      · intro _ _ _ h; simp at h
      · intro _ _ h; simp [initSnap] at h
      · intro _ _; simp [initSnap]
      · intro p q _
        refine ⟨marker_not_mem_map_msg _, by simp [initSnap], rfl, ?_, (fun h => by cases h)⟩
        intro _
        simp [initSnap, preRecvOn, preSentOn, preTrace, recvOn, sentOn, eraseMarkers_map_msg]
      · intro _ _ h; simp [initSnap] at h
    have hrec0 : (fun r : P => ((initSnap G_init).recordedState r).isSome) = (fun _ => false) := by
      funext r; rfl
    simpa [tagSnapActions, hrec0] using this hinit ht
  intro σ₁ σ₂ acts' ts₁ hinv htrace
  induction htrace generalizing ts₁ with
  | nil _ => simpa [tagSnapActionsAux] using hinv
  | @cons σ₁ σ₂ σ₃ act rest hstep _ ih =>
    have hmid := snapTrace_invariant_step hinv hstep
    have h₂ := ih hmid
    have hrec := snapStep_recordedAfter hstep
    have happ : ts₁ ++ tagSnapActionsAux (fun r => (σ₁.recordedState r).isSome) (act :: rest) =
        (ts₁ ++ tagSnapActionsAux (fun r => (σ₁.recordedState r).isSome) [act]) ++
          tagSnapActionsAux (fun r => (σ₂.recordedState r).isSome) rest := by
      rw [List.append_assoc, ← hrec, ← tagSnapActionsAux_append]
      rfl
    rw [happ]
    exact h₂

/-! ### Bubble-Sort Reordering of Pre-Recording Steps Before Post-Recording Steps -/

/-- Number of `(post, pre)` inversions in a tagged trace. -/
def postPreInversions (ts : List (TaggedStep P S M)) : ℕ :=
  match ts with
  | [] => 0
  | x :: rest =>
    (if x.isPre = false then (rest.filter (·.isPre)).length else 0) + postPreInversions rest

omit [DecidableEq P] in
/-- If `postPreInversions ts = 0`, then `ts` is already partitioned as all `pre` steps followed
by all `post` steps (`untag ts = preTrace ts ++ postTrace ts`). -/
theorem untag_eq_pre_append_post_of_inversions_zero {ts : List (TaggedStep P S M)}
    (h0 : postPreInversions ts = 0) :
    untag ts = preTrace ts ++ postTrace ts := by
  induction ts with
  | nil => rfl
  | cons x rest ih =>
    unfold postPreInversions at h0
    have hrest0 : postPreInversions rest = 0 := by omega
    cases hx : x.isPre
    · simp only [hx, ↓reduceIte] at h0
      have hfilt_nil : rest.filter (·.isPre) = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hall_false : rest.filter (fun y => !y.isPre) = rest := by
        clear ih hrest0 h0
        induction rest with
        | nil => rfl
        | cons y tl ihr =>
          cases hy : y.isPre
          · simp only [List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte] at hfilt_nil
            simp [hy, ihr hfilt_nil]
          · simp [hy] at hfilt_nil
      simp [untag, preTrace, postTrace, hx, hfilt_nil, hall_false]
    · simp only [hx, Bool.true_eq_false, ↓reduceIte, Nat.zero_add] at h0
      simp only [untag, preTrace, postTrace, hx, Bool.not_true, List.filter_cons,
        ↓reduceIte, Bool.false_eq_true, List.map_cons, List.cons_append]
      congr 1
      exact ih hrest0

omit [DecidableEq P] in
/-- Whenever `postPreInversions ts > 0`, there is an adjacent pair `(x, y)` with `x.isPre = false`
and `y.isPre = true`. -/
theorem exists_adjacent_post_pre {ts : List (TaggedStep P S M)}
    (hpos : 0 < postPreInversions ts) :
    ∃ pref x y suff,
      ts = pref ++ [x, y] ++ suff ∧ x.isPre = false ∧ y.isPre = true := by
  induction ts with
  | nil => simp [postPreInversions] at hpos
  | cons a rest ih =>
    cases rest with
    | nil => simp [postPreInversions] at hpos
    | cons b tl =>
      by_cases hab : a.isPre = false ∧ b.isPre = true
      · exact ⟨[], a, b, tl, rfl, hab.1, hab.2⟩
      · have hpos' : 0 < postPreInversions (b :: tl) := by
          cases ha : a.isPre
          · cases hb : b.isPre
            · simp only [postPreInversions, ha, hb, ↓reduceIte, List.filter_cons,
                Bool.false_eq_true] at hpos ⊢
              omega
            · exact absurd ⟨ha, hb⟩ hab
          · simp only [postPreInversions, ha, Bool.true_eq_false, ↓reduceIte, Nat.zero_add] at hpos
            exact hpos
        obtain ⟨pref, x, y, suff, heq, hx, hy⟩ := ih hpos'
        exact ⟨a :: pref, x, y, suff, by simp [heq], hx, hy⟩

omit [DecidableEq P] in
/-- Swapping an adjacent `(false, true)` pair strictly decreases `postPreInversions` by 1. -/
theorem postPreInversions_swap (pref suff : List (TaggedStep P S M)) (x y : TaggedStep P S M)
    (hx : x.isPre = false) (hy : y.isPre = true) :
    postPreInversions (pref ++ [y, x] ++ suff) + 1 = postPreInversions (pref ++ [x, y] ++ suff) := by
  induction pref with
  | nil =>
    simp [postPreInversions, hx, hy]
    omega
  | cons a rest ih =>
    have hfilt : ((rest ++ [y, x] ++ suff).filter (·.isPre)).length =
        ((rest ++ [x, y] ++ suff).filter (·.isPre)).length := by
      simp [List.filter_append, hx, hy]
    simp only [List.cons_append, postPreInversions, hfilt]
    omega

/-- Swapping an adjacent `(post, pre)` pair preserves `LocalMono`, `PreFifoSurplus`, `ValidTrace`,
`preTrace`, and `postTrace`, and is an `AdjacentSwap`. -/
private theorem swap_post_pre_step {G_init G_final : GlobalState P S M}
    {pref suff : List (TaggedStep P S M)} {x y : TaggedStep P S M}
    (hx : x.isPre = false) (hy : y.isPre = true)
    (hvalid : ValidTrace sys G_init (untag (pref ++ [x, y] ++ suff)) G_final)
    (hmono : LocalMono (pref ++ [x, y] ++ suff))
    (hfifo : PreFifoSurplus G_init (pref ++ [x, y] ++ suff)) :
    ValidTrace sys G_init (untag (pref ++ [y, x] ++ suff)) G_final ∧
    AdjacentSwap sys G_init G_final (untag (pref ++ [x, y] ++ suff)) (untag (pref ++ [y, x] ++ suff)) ∧
    LocalMono (pref ++ [y, x] ++ suff) ∧
    PreFifoSurplus G_init (pref ++ [y, x] ++ suff) ∧
    preTrace (pref ++ [y, x] ++ suff) = preTrace (pref ++ [x, y] ++ suff) ∧
    postTrace (pref ++ [y, x] ++ suff) = postTrace (pref ++ [x, y] ++ suff) := by
  set ts₁ := pref ++ [x, y] ++ suff
  set ts₂ := pref ++ [y, x] ++ suff
  have hne : x.step.action.proc ≠ y.step.action.proc := by
    intro heq
    have hi : pref.length < ts₁.length := by simp [ts₁]
    have hj : pref.length + 1 < ts₁.length := by simp [ts₁]
    have hxi : ts₁[pref.length]'hi = x := by simp [ts₁]
    have hyj : ts₁[pref.length + 1]'hj = y := by simp [ts₁]
    have hres := hmono pref.length (pref.length + 1) hi hj (Nat.lt_succ_self _)
      (by rw [hxi, hyj]; exact heq) (by rw [hxi]; exact hx)
    rw [hyj, hy] at hres
    cases hres
  have huntag₁ : untag ts₁ = untag pref ++ [x.step, y.step] ++ untag suff := by
    simp [ts₁, untag]
  have huntag₂ : untag ts₂ = untag pref ++ [y.step, x.step] ++ untag suff := by
    simp [ts₂, untag]
  rw [huntag₁, List.append_assoc] at hvalid
  obtain ⟨G_a, hpre_tr, hrest_tr⟩ := hvalid.split
  cases hrest_tr with
  | cons hx_step hrest' =>
    cases hrest' with
    | cons hy_step hsuff_tr =>
      have hnonempty : ∀ p q m₁ m₂, x.step.action = .send p q m₁ → y.step.action = .recv p q m₂ →
          G_a.chan p q ≠ [] := by
        intro p q m₁ m₂ hxs hyr
        have hj : pref.length + 1 < ts₁.length := by simp [ts₁]
        have hyj : ts₁[pref.length + 1]'hj = y := by simp [ts₁]
        have htake : ts₁.take (pref.length + 1) = pref ++ [x] := by
          have : ts₁ = (pref ++ [x]) ++ (y :: suff) := by simp [ts₁]
          rw [this, List.take_left' (by simp)]
        have hsurp := hfifo (pref.length + 1) hj p q m₂ (by rw [hyj]; exact hy) (by rw [hyj]; exact hyr)
        rw [htake, preRecvOn_append, preSentOn_append] at hsurp
        have hnil_pre : preRecvOn p q [x] = [] ∧ preSentOn p q [x] = [] := by
          simp [preRecvOn, preSentOn, preTrace, hx, recvOn, sentOn]
        rw [hnil_pre.1, hnil_pre.2, List.append_nil, List.append_nil] at hsurp
        have hrecv_eq : recvOn p q (untag pref) = preRecvOn p q pref := by
          refine recvOn_untag_eq_preRecvOn p q pref fun k hk hkq => ?_
          by_cases hkb : pref[k].isPre = true
          · exact hkb
          · have hkf : pref[k].isPre = false := Bool.eq_false_iff.mpr hkb
            have hk1 : k < ts₁.length := by simp [ts₁]; omega
            have hget_k : ts₁[k]'hk1 = pref[k]'hk := by
              simp [ts₁, List.getElem_append_left hk]
            have hres := hmono k (pref.length + 1) hk1 hj (by omega)
              (by rw [hget_k, hyj, hkq, hyr]; rfl)
              (by rw [hget_k]; exact hkf)
            rw [hyj, hy] at hres; cases hres
        have hsent_le : (preSentOn p q pref).length ≤ (sentOn p q (untag pref)).length :=
          length_preSentOn_le_sentOn p q pref
        have hcons := congrArg List.length (hpre_tr.chan_conservation p q)
        simp only [List.length_append] at hcons
        rw [hrecv_eq] at hcons
        intro hnil
        rw [hnil, List.length_nil] at hcons
        omega
      obtain ⟨G_b, hy_step', hx_step'⟩ := hx_step.commute_of_ne_proc hy_step hne hnonempty
      have hvalid₂ : ValidTrace sys G_init (untag ts₂) G_final := by
        rw [huntag₂, List.append_assoc]
        exact hpre_tr.append (ValidTrace.cons hy_step' (ValidTrace.cons hx_step' hsuff_tr))
      have hvalid₁ : ValidTrace sys G_init (untag ts₁) G_final := by
        rw [huntag₁, List.append_assoc]
        exact hpre_tr.append (ValidTrace.cons hx_step (ValidTrace.cons hy_step hsuff_tr))
      have hswap : AdjacentSwap sys G_init G_final (untag ts₁) (untag ts₂) :=
        ⟨untag pref, x.step, y.step, untag suff, huntag₁, huntag₂, hne, hvalid₁, hvalid₂⟩
      have hmono₂ : LocalMono ts₂ := by
        intro i j hi hj hij hproc hpre_i
        let mapIdx (k : ℕ) : ℕ :=
          if k = pref.length then pref.length + 1
          else if k = pref.length + 1 then pref.length
          else k
        have hmap_lt : ∀ k, k < ts₂.length → mapIdx k < ts₁.length := by
          intro k hk
          dsimp [mapIdx]
          split_ifs <;> (simp only [ts₁, ts₂, List.length_append, List.length_cons,
            List.length_nil] at hk ⊢; omega)
        have hmap_get : ∀ k (hk : k < ts₂.length), ts₂[k]'hk = ts₁[mapIdx k]'(hmap_lt k hk) := by
          intro k hk
          dsimp [mapIdx]
          by_cases h1 : k = pref.length
          · subst h1; simp [ts₁, ts₂]
          · by_cases h2 : k = pref.length + 1
            · subst h2; simp [ts₁, ts₂]
            · simp only [h1, h2, ↓reduceIte]
              by_cases hlt : k < pref.length
              · simp [ts₁, ts₂, List.getElem_append_left hlt]
              · have hk1 : (pref ++ [x, y]).length ≤ k := by simp; omega
                have hk2 : (pref ++ [y, x]).length ≤ k := by simp; omega
                have hk_ts1 : k < ts₁.length := by simpa [mapIdx, h1, h2] using hmap_lt k hk
                have hsuff_lt : k - (pref.length + 2) < suff.length := by simp [ts₂] at hk; omega
                have hget2 : ts₂[k]'hk = suff[k - (pref.length + 2)]'hsuff_lt := by
                  have := List.getElem_append_right (as := pref ++ [y, x]) (bs := suff)
                    (i := k) (h₁ := hk2) (h₂ := by simpa [ts₂, List.append_assoc] using hk)
                  simpa [ts₂, List.append_assoc] using this
                have hget1 : ts₁[k]'hk_ts1 = suff[k - (pref.length + 2)]'hsuff_lt := by
                  have := List.getElem_append_right (as := pref ++ [x, y]) (bs := suff)
                    (i := k) (h₁ := hk1) (h₂ := by simpa [ts₁, List.append_assoc] using hk_ts1)
                  simpa [ts₁, List.append_assoc] using this
                exact hget2.trans hget1.symm
        rw [hmap_get i hi, hmap_get j hj] at hproc
        rw [hmap_get i hi] at hpre_i
        rw [hmap_get j hj]
        by_cases hpair : i = pref.length ∧ j = pref.length + 1
        · rcases hpair with ⟨rfl, rfl⟩
          have h1 : ts₁[mapIdx pref.length]'(hmap_lt _ hi) = y := by simp [mapIdx, ts₁]
          have h2 : ts₁[mapIdx (pref.length + 1)]'(hmap_lt _ hj) = x := by simp [mapIdx, ts₁]
          rw [h1, h2] at hproc
          exact absurd hproc.symm hne
        · have hlt_map : mapIdx i < mapIdx j := by
            dsimp [mapIdx]
            split_ifs <;> omega
          exact hmono (mapIdx i) (mapIdx j) (hmap_lt i hi) (hmap_lt j hj) hlt_map hproc hpre_i
      have hfifo₂ : PreFifoSurplus G_init ts₂ := by
        intro i hi p q m hpre hact
        by_cases hlt : i < pref.length
        · have hi1 : i < ts₁.length := by simp [ts₁]; omega
          have hget : ts₂[i]'hi = ts₁[i]'hi1 := by simp [ts₁, ts₂, List.getElem_append_left hlt]
          have htake1 : ts₁.take i = pref.take i := by
            rw [show ts₁ = pref ++ ([x, y] ++ suff) by simp [ts₁]]
            exact List.take_append_of_le_length (le_of_lt hlt)
          have htake2 : ts₂.take i = pref.take i := by
            rw [show ts₂ = pref ++ ([y, x] ++ suff) by simp [ts₂]]
            exact List.take_append_of_le_length (le_of_lt hlt)
          rw [htake2, ← htake1]
          rw [hget] at hpre hact
          exact hfifo i hi1 p q m hpre hact
        · by_cases heq1 : i = pref.length
          · subst heq1
            have hy_i : ts₂[pref.length]'hi = y := by simp [ts₂]
            have hj1 : pref.length + 1 < ts₁.length := by simp [ts₁]
            have hy_j : ts₁[pref.length + 1]'hj1 = y := by simp [ts₁]
            have htake1 : ts₁.take (pref.length + 1) = pref ++ [x] := by
              rw [show ts₁ = (pref ++ [x]) ++ (y :: suff) by simp [ts₁]]
              exact List.take_left' (by simp)
            have htake2 : ts₂.take pref.length = pref := by
              rw [show ts₂ = pref ++ ([y, x] ++ suff) by simp [ts₂]]
              exact List.take_left
            rw [hy_i] at hpre hact
            have hsurp := hfifo (pref.length + 1) hj1 p q m (by rw [hy_j]; exact hpre) (by rw [hy_j]; exact hact)
            rw [htake1, preRecvOn_append, preSentOn_append] at hsurp
            simp only [preRecvOn, preSentOn, preTrace, List.filter_cons, hx, Bool.false_eq_true,
              ↓reduceIte, List.filter_nil, List.map_nil, recvOn, sentOn, List.append_nil] at hsurp
            rw [htake2]
            exact hsurp
          · by_cases heq2 : i = pref.length + 1
            · subst heq2
              have hx_i : ts₂[pref.length + 1]'hi = x := by simp [ts₂]
              rw [hx_i, hx] at hpre
              cases hpre
            · have hi1 : i < ts₁.length := by simp [ts₁, ts₂] at hi ⊢; exact hi
              have hk1 : (pref ++ [x, y]).length ≤ i := by simp; omega
              have hk2 : (pref ++ [y, x]).length ≤ i := by simp; omega
              have hget : ts₂[i]'hi = ts₁[i]'hi1 := by
                have hsuff_lt : i - (pref.length + 2) < suff.length := by simp [ts₂] at hi; omega
                have hget2 : ts₂[i]'hi = suff[i - (pref.length + 2)]'hsuff_lt := by
                  have := List.getElem_append_right (as := pref ++ [y, x]) (bs := suff)
                    (i := i) (h₁ := hk2) (h₂ := by simpa [ts₂, List.append_assoc] using hi)
                  simpa [ts₂, List.append_assoc] using this
                have hget1 : ts₁[i]'hi1 = suff[i - (pref.length + 2)]'hsuff_lt := by
                  have := List.getElem_append_right (as := pref ++ [x, y]) (bs := suff)
                    (i := i) (h₁ := hk1) (h₂ := by simpa [ts₁, List.append_assoc] using hi1)
                  simpa [ts₁, List.append_assoc] using this
                exact hget2.trans hget1.symm
              have htake1 : ts₁.take i = pref ++ [x, y] ++ suff.take (i - (pref.length + 2)) := by
                rw [show ts₁ = (pref ++ [x, y]) ++ suff by simp [ts₁]]
                rw [List.take_append, List.take_of_length_le hk1]
                simp
              have htake2 : ts₂.take i = pref ++ [y, x] ++ suff.take (i - (pref.length + 2)) := by
                rw [show ts₂ = (pref ++ [y, x]) ++ suff by simp [ts₂]]
                rw [List.take_append, List.take_of_length_le hk2]
                simp
              have hpre_eq : preTrace (ts₂.take i) = preTrace (ts₁.take i) := by
                rw [htake1, htake2]
                simp [preTrace, List.filter_append, hx, hy]
              rw [hget] at hpre hact
              have hsurp := hfifo i hi1 p q m hpre hact
              simpa [preRecvOn, preSentOn, hpre_eq] using hsurp
      have hpre_eq : preTrace ts₂ = preTrace ts₁ := by
        simp [ts₁, ts₂, preTrace, List.filter_append, hx, hy]
      have hpost_eq : postTrace ts₂ = postTrace ts₁ := by
        simp [ts₁, ts₂, postTrace, List.filter_append, hx, hy]
      exact ⟨hvalid₂, hswap, hmono₂, hfifo₂, hpre_eq, hpost_eq⟩

private theorem reorder_pre_before_post {G_init G_final : GlobalState P S M}
    (ts : List (TaggedStep P S M))
    (hvalid : ValidTrace sys G_init (untag ts) G_final)
    (hmono : LocalMono ts)
    (hfifo : PreFifoSurplus G_init ts) :
    CausallyEquiv sys G_init G_final (untag ts) (preTrace ts ++ postTrace ts) ∧
    ValidTrace sys G_init (preTrace ts ++ postTrace ts) G_final := by
  suffices ∀ n (ts : List (TaggedStep P S M)), postPreInversions ts = n →
      ValidTrace sys G_init (untag ts) G_final →
      LocalMono ts → PreFifoSurplus G_init ts →
      CausallyEquiv sys G_init G_final (untag ts) (preTrace ts ++ postTrace ts) ∧
      ValidTrace sys G_init (preTrace ts ++ postTrace ts) G_final from
    this (postPreInversions ts) ts rfl hvalid hmono hfifo
  intro n
  induction n with
  | zero =>
    intro ts h0 hv _ _
    have heq := untag_eq_pre_append_post_of_inversions_zero h0
    rw [← heq]
    exact ⟨Relation.ReflTransGen.refl, hv⟩
  | succ m ih =>
    intro ts hinv hv hm hf
    obtain ⟨pref, x, y, suff, rfl, hx, hy⟩ := exists_adjacent_post_pre (by rw [hinv]; exact Nat.succ_pos m)
    obtain ⟨hv', hswap, hm', hf', hpre_eq, hpost_eq⟩ := swap_post_pre_step hx hy hv hm hf
    have hinv' : postPreInversions (pref ++ [y, x] ++ suff) = m := by
      have := postPreInversions_swap pref suff x y hx hy
      omega
    obtain ⟨hequiv', hv_final⟩ := ih (pref ++ [y, x] ++ suff) hinv' hv' hm' hf'
    rw [hpre_eq, hpost_eq] at hequiv' hv_final
    exact ⟨Relation.ReflTransGen.head hswap hequiv', hv_final⟩

end InvariantAndReorder

/-! ### Main Chandy–Lamport Theorems (1985) -/

section MainTheorems

variable {P S M : Type*} [DecidableEq P] {sys : FIFOSystem P S M}

private theorem traceSenderOf_isPre {G_init : GlobalState P S M}
    {ts : List (TaggedStep P S M)} {t : List (TraceStep P S M)}
    (huntag : untag ts = t)
    (hmono : LocalMono ts)
    (hfifo : PreFifoSurplus G_init ts)
    {r s : EventOf (traceNumEvents t)}
    (hs : traceSenderOf G_init.chan t r = some s)
    (hr : (ts[traceIdxOfEvent t r]'(by
      have hlen := congrArg List.length huntag
      simp only [untag, List.length_map] at hlen
      rw [hlen]
      exact traceIdxOfEvent_lt t r)).isPre = true) :
    (ts[traceIdxOfEvent t s]'(by
      have hlen := congrArg List.length huntag
      simp only [untag, List.length_map] at hlen
      rw [hlen]
      exact traceIdxOfEvent_lt t s)).isPre = true := by
  have hlen : ts.length = t.length := by
    have := congrArg List.length huntag
    simpa [untag] using this
  unfold traceSenderOf at hs
  dsimp only at hs
  have hr_lt_t : traceIdxOfEvent t r < t.length := traceIdxOfEvent_lt t r
  have hr_lt_ts : traceIdxOfEvent t r < ts.length := hlen.symm ▸ hr_lt_t
  have hstep_eq : ∀ k (hk : k < ts.length), ts[k].step = t[k]'(hlen ▸ hk) := by
    intro k hk
    have hget : (untag ts)[k]'(by simpa [untag] using hk) = ts[k].step := by simp [untag]
    rw [← hget]; congr 1
  cases har : t[traceIdxOfEvent t r].action with
  | internal _ => rw [har] at hs; cases hs
  | send _ _ _ => rw [har] at hs; cases hs
  | recv p q m =>
    simp only [har] at hs
    by_cases hle : (G_init.chan p q).length ≤ ((t.take (traceIdxOfEvent t r)).filter (isRecvOn p q)).length
    · simp only [hle, ↓reduceIte] at hs
      split at hs
      · rename_i s_idx hnth
        injection hs with hs'
        subst hs'
        have hs_idx_eq : traceIdxOfEvent t (traceEventOfIdx t s_idx (nthIdx_lt_length _ t _ s_idx hnth)) = s_idx :=
          traceIdxOfEvent_eventOfIdx t s_idx _
        have hs_lt_t : s_idx < t.length := nthIdx_lt_length _ t _ s_idx hnth
        have hs_lt_ts : s_idx < ts.length := hlen.symm ▸ hs_lt_t
        have hsurp := hfifo (traceIdxOfEvent t r) hr_lt_ts p q m hr
          (by rw [hstep_eq (traceIdxOfEvent t r) hr_lt_ts]; exact har)
        have hrecv_eq : ((t.take (traceIdxOfEvent t r)).filter (isRecvOn p q)).length =
            (preRecvOn p q (ts.take (traceIdxOfEvent t r))).length := by
          rw [← length_recvOn_eq_filter]
          have huntag_take : ∀ n, t.take n = untag (ts.take n) := by
            intro n; rw [← huntag, untag, ← List.map_take]; rfl
          rw [huntag_take]
          congr 1
          refine recvOn_untag_eq_preRecvOn p q (ts.take (traceIdxOfEvent t r)) fun k hk hkq => ?_
          have hk_lt : k < traceIdxOfEvent t r := by
            have := List.length_take_le (traceIdxOfEvent t r) ts; omega
          have hk_ts : k < ts.length := Nat.lt_trans hk_lt hr_lt_ts
          rw [List.getElem_take] at hkq ⊢
          by_cases hkb : ts[k].isPre = true
          · exact hkb
          · have hfalse := hmono k (traceIdxOfEvent t r) hk_ts hr_lt_ts hk_lt
              (by rw [hkq, hstep_eq (traceIdxOfEvent t r) hr_lt_ts, har]; rfl) (Bool.eq_false_iff.mpr hkb)
            rw [hr] at hfalse; cases hfalse
        obtain ⟨_, hsend_s, hscnt⟩ := (nthIdx_eq_some_iff _ t _ s_idx).mp hnth
        have hs_act_proc : ts[s_idx].step.action.proc = p := by
          rw [hstep_eq s_idx hs_lt_ts]
          cases has : t[s_idx].action with
          | internal _ => simp [isSendOn, has] at hsend_s
          | recv _ _ _ => simp [isSendOn, has] at hsend_s
          | send ps qs ms =>
            simp only [isSendOn, has, decide_eq_true_eq] at hsend_s
            simp [AppAction.proc, hsend_s.1]
        have hs_pre : ts[s_idx].isPre = true := by
          by_contra hnot
          have hs_false : ts[s_idx].isPre = false := Bool.eq_false_iff.mpr hnot
          have hle_pre : (preSentOn p q (ts.take (traceIdxOfEvent t r))).length ≤
              ((t.take s_idx).filter (isSendOn p q)).length := by
            have hpre_split : ∀ l : List (TaggedStep P S M),
                (preSentOn p q l).length = (l.filter (fun z => z.isPre && isSendOn p q z.step)).length := by
              intro l
              rw [preSentOn, preTrace, length_sentOn_eq_filter, List.filter_map, List.length_map,
                List.filter_filter]
              congr 1
              apply List.filter_congr
              intro z _
              exact Bool.and_comm _ _
            rw [hpre_split]
            have hdrop_zero : ((ts.drop s_idx).filter (fun z => z.isPre && isSendOn p q z.step)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro z hz
              rw [List.mem_iff_getElem] at hz
              rcases hz with ⟨k, hk, rfl⟩
              rw [List.length_drop] at hk
              have hks : s_idx + k < ts.length := by omega
              rw [List.getElem_drop]
              intro hboth
              simp only [Bool.and_eq_true] at hboth
              rcases hboth with ⟨hzpre, hzsend⟩
              have hzproc : ts[s_idx + k].step.action.proc = p := by
                cases has : ts[s_idx + k].step.action with
                | internal _ => simp [isSendOn, has] at hzsend
                | recv _ _ _ => simp [isSendOn, has] at hzsend
                | send ps qs ms =>
                  simp only [isSendOn, has, decide_eq_true_eq] at hzsend
                  simp [AppAction.proc, hzsend.1]
              cases k with
              | zero => simp [hs_false] at hzpre
              | succ k' =>
                have hfalse := hmono s_idx (s_idx + (k' + 1)) hs_lt_ts hks (by omega)
                  (hs_act_proc.trans hzproc.symm) hs_false
                rw [hzpre] at hfalse; cases hfalse
            have hle_all : ((ts.take (traceIdxOfEvent t r)).filter (fun z => z.isPre && isSendOn p q z.step)).length ≤
                (ts.filter (fun z => z.isPre && isSendOn p q z.step)).length := by
              conv_rhs => rw [← List.take_append_drop (traceIdxOfEvent t r) ts]
              rw [List.filter_append, List.length_append]; omega
            have hts_eq : (ts.filter (fun z => z.isPre && isSendOn p q z.step)).length =
                ((ts.take s_idx).filter (fun z => z.isPre && isSendOn p q z.step)).length := by
              conv_lhs => rw [← List.take_append_drop s_idx ts]
              rw [List.filter_append, List.length_append, hdrop_zero, Nat.add_zero]
            have hle_send : ((ts.take s_idx).filter (fun z => z.isPre && isSendOn p q z.step)).length ≤
                ((ts.take s_idx).filter (fun z => isSendOn p q z.step)).length := by
              clear hdrop_zero hle_all hts_eq hpre_split
              induction (ts.take s_idx) with
              | nil => simp
              | cons z tl ih =>
                cases hz : z.isPre <;> cases hs : isSendOn p q z.step <;> simp [hz, hs] <;> omega
            have hmap_filt : ((ts.take s_idx).filter (fun z => isSendOn p q z.step)).length =
                ((t.take s_idx).filter (isSendOn p q)).length := by
              conv_rhs => rw [← huntag]
              simp only [untag, ← List.map_take, List.filter_map, List.length_map]
              rfl
            omega
          omega
        simpa [hs_idx_eq] using hs_pre
      · cases hs
    · simp [hle] at hs

/-- **Chandy–Lamport Snapshot Consistency Theorem (1985)**:
for every completed Chandy–Lamport snapshot execution from `G_init` to `σ_final`, the underlying
application trace `t = extractAppSteps acts` is a valid execution of `sys` from `G_init` to
`σ_final.erase`, and there exists a `ConsistentCut C` of its induced causal execution
`traceExecution hvalid` such that:
1. Every event's membership in `C` matches whether it occurred before its process recorded
   (so every recorded message receipt has its matching send recorded in `C`).
2. For every process `p`, the recorded local state `(recordedGlobalState σ_final hcomp).proc p`
   equals the local state of `p` after the events of `p` in `C`.
3. For every channel `(p, q)`, the recorded channel state `(recordedGlobalState σ_final hcomp).chan p q`
   satisfies `preRecv ++ recordedChan = G_init.chan p q ++ preSent` (the exact FIFO sequence of
   in-transit messages sent before `p`'s cut and not yet received before `q`'s cut). -/
theorem chandyLamport_consistentCut
    {G_init : GlobalState P S M} {acts : List (SnapAction P S M)} {σ_final : SnapState P S M}
    (ht : SnapTrace sys (initSnap G_init) acts σ_final)
    (hcomp : SnapComplete σ_final) :
    ∃ (hvalid : ValidTrace sys G_init (extractAppSteps acts) σ_final.erase)
      (C : ConsistentCut (traceExecution hvalid)),
      (∀ (e : (traceExecution hvalid).Event),
        (e : CausalEvent (traceExecution hvalid)) ∈ C ↔
          ((tagSnapActions acts)[traceIdxOfEvent (extractAppSteps acts) e]'(by
            rw [tagSnapActions_length]
            exact traceIdxOfEvent_lt _ e)).isPre = true) ∧
      (∀ p, (recordedGlobalState σ_final hcomp).proc p =
        ((localSteps p (preTrace (tagSnapActions acts))).getLast?.map (·.dst)).getD
          (G_init.proc p)) ∧
      (∀ p q, preRecvOn p q (tagSnapActions acts) ++ (recordedGlobalState σ_final hcomp).chan p q =
        G_init.chan p q ++ preSentOn p q (tagSnapActions acts)) := by
  have hinv := snapTrace_invariant ht
  have huntag : untag (tagSnapActions acts) = extractAppSteps acts := tagSnapActions_untag acts
  have hvalid : ValidTrace sys G_init (extractAppSteps acts) σ_final.erase := huntag ▸ hinv.valid
  have hlen : (tagSnapActions acts).length = (extractAppSteps acts).length :=
    tagSnapActions_length acts
  let ts := tagSnapActions acts
  let S_cut : Set (traceExecution hvalid).Event :=
    { e | (ts[traceIdxOfEvent (extractAppSteps acts) e]'(hlen.symm ▸ traceIdxOfEvent_lt _ e)).isPre = true }
  have hlocal : ∀ p (i j : Fin ((traceExecution hvalid).numEvents p)),
      i < j → (⟨p, j⟩ : (traceExecution hvalid).Event) ∈ S_cut → ⟨p, i⟩ ∈ S_cut := by
    intro p i j hij hj
    dsimp only [S_cut, Set.mem_ofPred_eq] at hj ⊢
    set idx_i := traceIdxOfEvent (extractAppSteps acts) ⟨p, i⟩
    set idx_j := traceIdxOfEvent (extractAppSteps acts) ⟨p, j⟩
    have hlt_idx : idx_i < idx_j :=
      nthIdx_mono _ (extractAppSteps acts)
        (traceIdxOfEvent_spec _ ⟨p, i⟩) (traceIdxOfEvent_spec _ ⟨p, j⟩) hij
    have hi_lt : idx_i < ts.length := hlen.symm ▸ traceIdxOfEvent_lt _ ⟨p, i⟩
    have hj_lt : idx_j < ts.length := hlen.symm ▸ traceIdxOfEvent_lt _ ⟨p, j⟩
    have hproc_i : ts[idx_i].step.action.proc = p := by
      have hget : (untag ts)[idx_i]'(by simpa [untag] using hi_lt) = ts[idx_i].step := by
        simp [untag]
      have hget' := traceIdxOfEvent_proc (extractAppSteps acts) ⟨p, i⟩
      have hstep_eq : ts[idx_i].step = (extractAppSteps acts)[idx_i]'(traceIdxOfEvent_lt _ ⟨p, i⟩) := by
        rw [← hget]; congr 1
      rw [hstep_eq]; exact hget'
    have hproc_j : ts[idx_j].step.action.proc = p := by
      have hget : (untag ts)[idx_j]'(by simpa [untag] using hj_lt) = ts[idx_j].step := by
        simp [untag]
      have hget' := traceIdxOfEvent_proc (extractAppSteps acts) ⟨p, j⟩
      have hstep_eq : ts[idx_j].step = (extractAppSteps acts)[idx_j]'(traceIdxOfEvent_lt _ ⟨p, j⟩) := by
        rw [← hget]; congr 1
      rw [hstep_eq]; exact hget'
    by_cases hbi : ts[idx_i].isPre = true
    · exact hbi
    · have hfalse := hinv.localMono idx_i idx_j hi_lt hj_lt hlt_idx
        (hproc_i.trans hproc_j.symm) (Bool.eq_false_iff.mpr hbi)
      change ts[idx_j].isPre = true at hj
      rw [hj] at hfalse; cases hfalse
  have hmsg : ∀ ⦃r s : (traceExecution hvalid).Event⦄,
      (traceExecution hvalid).senderOf r = some s → r ∈ S_cut → s ∈ S_cut := by
    intro r s hs hr
    exact traceSenderOf_isPre huntag hinv.localMono hinv.preFifo hs hr
  let C : ConsistentCut (traceExecution hvalid) := ConsistentCut.ofLocalAndMessage S_cut hlocal hmsg
  refine ⟨hvalid, C, ?_, ?_, ?_⟩
  · intro e; rfl
  · intro p
    dsimp [recordedGlobalState]
    exact hinv.rec_proc_eq p _ (Option.some_get (hcomp.1 p)).symm
  · intro p q
    dsimp [recordedGlobalState]
    obtain ⟨_, _, hfin⟩ := hinv.chan_rec_sender p q (hcomp.1 p)
    exact (hfin (hcomp.2 p q)).2

/-- **Empty-Initial-Channels Exact In-Transit Formula**:
when all channels start empty (`G_init.chan p q = []`), the recorded channel state `(p, q)`
of a completed Chandy–Lamport snapshot is literally
`(preSentOn p q (tagSnapActions acts)).drop (preRecvOn p q (tagSnapActions acts)).length`
— the exact FIFO sequence of messages sent before `p` recorded its local state in `acts` and not
yet received before `q` recorded its local state in `acts`. -/
theorem chandyLamport_channel_state_of_empty_init
    {G_init : GlobalState P S M} {acts : List (SnapAction P S M)} {σ_final : SnapState P S M}
    (ht : SnapTrace sys (initSnap G_init) acts σ_final)
    (hcomp : SnapComplete σ_final)
    (hempty : ∀ p q, G_init.chan p q = []) :
    ∀ p q, (recordedGlobalState σ_final hcomp).chan p q =
      (preSentOn p q (tagSnapActions acts)).drop (preRecvOn p q (tagSnapActions acts)).length := by
  obtain ⟨_, _, _, _, hch⟩ := chandyLamport_consistentCut ht hcomp
  intro p q
  have heq := hch p q
  rw [hempty p q, List.nil_append] at heq
  rw [← heq, List.drop_left]

/-- **Sandwich Reachability Theorem** (Chandy & Lamport 1985, Theorem 1, p. 72):
for any execution starting at `G_init` with a completed Chandy–Lamport snapshot recording
global state `S* = recordedGlobalState σ_final hcomp`, there exist traces `t_pre` and `t_post`
such that:
1. `t_pre ++ t_post` is **causally equivalent** (`CausallyEquiv`) to the actual application
   trace `extractAppSteps acts` (preserving all per-process local histories and per-channel FIFO
   message sequences via adjacent swaps of independent steps),
2. `ValidTrace sys G_init t_pre S*`, and
3. `ValidTrace sys S* t_post σ_final.erase`.

In particular, `Reachable sys G_init S* ∧ Reachable sys S* σ_final.erase`. -/
theorem chandyLamport_sandwich_reachability
    {G_init : GlobalState P S M} {acts : List (SnapAction P S M)} {σ_final : SnapState P S M}
    (ht : SnapTrace sys (initSnap G_init) acts σ_final)
    (hcomp : SnapComplete σ_final) :
    ∃ t_pre t_post : List (TraceStep P S M),
      CausallyEquiv sys G_init σ_final.erase (extractAppSteps acts) (t_pre ++ t_post) ∧
      ValidTrace sys G_init t_pre (recordedGlobalState σ_final hcomp) ∧
      ValidTrace sys (recordedGlobalState σ_final hcomp) t_post σ_final.erase := by
  have hinv := snapTrace_invariant ht
  let ts := tagSnapActions acts
  have huntag : untag ts = extractAppSteps acts := tagSnapActions_untag acts
  obtain ⟨hequiv, hv_split⟩ := reorder_pre_before_post ts hinv.valid hinv.localMono hinv.preFifo
  obtain ⟨G_mid, hpre, hpost⟩ := hv_split.split
  have hmid_eq : G_mid = recordedGlobalState σ_final hcomp := by
    refine GlobalState.ext (funext fun p => ?_) (funext fun p => funext fun q => ?_)
    · rw [hpre.proc_eq_last p]
      dsimp [recordedGlobalState]
      exact (hinv.rec_proc_eq p _ (Option.some_get (hcomp.1 p)).symm).symm
    · have h1 := hpre.chan_conservation p q
      obtain ⟨_, _, hfin⟩ := hinv.chan_rec_sender p q (hcomp.1 p)
      have h2 := (hfin (hcomp.2 p q)).2
      change preRecvOn p q ts ++ G_mid.chan p q = G_init.chan p q ++ preSentOn p q ts at h1
      rw [← h2] at h1
      exact List.append_cancel_left h1
  subst hmid_eq
  rw [huntag] at hequiv
  exact ⟨preTrace ts, postTrace ts, hequiv, hpre, hpost⟩

/-- Reachability corollary of the Sandwich Reachability Theorem: `G_init ⇝ S* ⇝ G_final`. -/
theorem chandyLamport_reachable_sandwich
    {G_init : GlobalState P S M} {acts : List (SnapAction P S M)} {σ_final : SnapState P S M}
    (ht : SnapTrace sys (initSnap G_init) acts σ_final)
    (hcomp : SnapComplete σ_final) :
    Reachable sys G_init (recordedGlobalState σ_final hcomp) ∧
    Reachable sys (recordedGlobalState σ_final hcomp) σ_final.erase := by
  obtain ⟨t_pre, t_post, _, hpre, hpost⟩ := chandyLamport_sandwich_reachability ht hcomp
  exact ⟨⟨t_pre, hpre⟩, ⟨t_post, hpost⟩⟩

/-- **Stable Property Detection Theorem** (Chandy & Lamport 1985, §1 & §5):
for any stable global predicate `Q` preserved by all transitions of `sys` and any completed
Chandy–Lamport snapshot recording `S*`:
* if `Q` held initially (`Q G_init`), then `Q` holds in the recorded snapshot (`Q S*`);
* if `Q` holds in the recorded snapshot (`Q S*`), then `Q` holds at the end (`Q σ_final.erase`). -/
theorem chandyLamport_stable_property
    {G_init : GlobalState P S M} {acts : List (SnapAction P S M)} {σ_final : SnapState P S M}
    (ht : SnapTrace sys (initSnap G_init) acts σ_final)
    (hcomp : SnapComplete σ_final)
    {Q : GlobalState P S M → Prop} (hQ : IsStable sys Q) :
    (Q G_init → Q (recordedGlobalState σ_final hcomp)) ∧
    (Q (recordedGlobalState σ_final hcomp) → Q σ_final.erase) := by
  obtain ⟨hreach₁, hreach₂⟩ := chandyLamport_reachable_sandwich ht hcomp
  exact ⟨hQ.preserved_by_reachable hreach₁, hQ.preserved_by_reachable hreach₂⟩

/-- **Non-Vacuity Witness (Zero-Application-Step Completed Snapshot)**:
for any finite process type `P` and any initial global state `G_init` with empty channels,
there exists a valid completed Chandy–Lamport snapshot run starting from `initSnap G_init`
(with no interleaved application steps: every process initiates and receives every incoming marker;
this establishes non-vacuity of `SnapTrace`/`SnapComplete` rather than the §3.3 liveness/termination
theorem under arbitrary fair schedules). -/
theorem exists_completed_snapshot [Fintype P] (G_init : GlobalState P S M)
    (hempty : ∀ p q, G_init.chan p q = []) :
    ∃ acts σ_final, SnapTrace sys (initSnap G_init) acts σ_final ∧ SnapComplete σ_final := by
  have hphase1 : ∀ (ps : List P), ps.Nodup →
      ∃ acts σ,
        SnapTrace sys (initSnap G_init) acts σ ∧
        (∀ p, σ.proc p = G_init.proc p) ∧
        (∀ p, σ.recordedState p = if p ∈ ps then some (G_init.proc p) else none) ∧
        (∀ p q, σ.chan p q = if p ∈ ps then [.marker] else []) ∧
        (∀ p q, σ.chanStatus p q = if q ∈ ps then .recording else .notStarted) := by
    intro ps hnd
    induction ps with
    | nil =>
      refine ⟨[], initSnap G_init, SnapTrace.nil _, fun _ => rfl, fun _ => rfl, ?_, fun _ _ => rfl⟩
      intro p q; simp [initSnap, hempty p q]
    | cons p rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨acts, σ, ht, hproc, hrec, hch, hst⟩ := ih hnd.2
      have hnone : σ.recordedState p = none := by simp [hrec p, hnd.1]
      let σ' : SnapState P S M :=
        { σ with
          recordedState := Function.update σ.recordedState p (some (σ.proc p))
          chan := fun a b => if a = p then σ.chan a b ++ [.marker] else σ.chan a b
          chanStatus := fun a b => if b = p then .recording else σ.chanStatus a b }
      have hstep : SnapStep sys σ (.initiate p) σ' := SnapStep.initiate hnone
      have htrace_snoc : ∀ {a b c : SnapState P S M} {l : List (SnapAction P S M)} {x : SnapAction P S M},
          SnapTrace sys a l b → SnapStep sys b x c → SnapTrace sys a (l ++ [x]) c := by
        intro a b c l x htr hst'
        induction htr with
        | nil _ => exact SnapTrace.cons hst' (SnapTrace.nil _)
        | cons hs _ ih' => exact SnapTrace.cons hs (ih' hst')
      refine ⟨acts ++ [.initiate p], σ', htrace_snoc ht hstep, hproc, ?_, ?_, ?_⟩
      · intro r
        by_cases hrp : r = p
        · subst hrp; simp [σ', hproc r]
        · simp [σ', hrp, hrec r]
      · intro a b
        by_cases hap : a = p
        · subst hap; simp [σ', hch a b, hnd.1]
        · simp [σ', hap, hch a b]
      · intro a b
        by_cases hbp : b = p
        · subst hbp; simp [σ']
        · simp [σ', hbp, hst a b]
  obtain ⟨ps, hps_nd, hps_mem⟩ : ∃ ps : List P, ps.Nodup ∧ ∀ p : P, p ∈ ps :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun p => Finset.mem_toList.mpr (Finset.mem_univ p)⟩
  obtain ⟨acts₁, σ₁, ht₁, _, hrec₁, hch₁, hst₁⟩ := hphase1 ps hps_nd
  have hphase2 : ∀ (chs : List (P × P)), chs.Nodup →
      ∃ acts₂ σ₂,
        SnapTrace sys σ₁ acts₂ σ₂ ∧
        (∀ p, (σ₂.recordedState p).isSome) ∧
        (∀ p q, σ₂.chan p q = if (p, q) ∈ chs then [] else [.marker]) ∧
        (∀ p q, σ₂.chanStatus p q = if (p, q) ∈ chs then .finished else .recording) := by
    intro chs hnd
    induction chs with
    | nil =>
      refine ⟨[], σ₁, SnapTrace.nil _, ?_, ?_, ?_⟩
      · intro p; simp [hrec₁ p, hps_mem p]
      · intro p q; simp [hch₁ p q, hps_mem p]
      · intro p q; simp [hst₁ p q, hps_mem q]
    | cons pq rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨acts₂, σ₂, ht₂, hrec₂, hch₂, hst₂⟩ := ih hnd.2
      rcases pq with ⟨p, q⟩
      have hch_pq : σ₂.chan p q = [.marker] := by simp [hch₂ p q, hnd.1]
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hrec₂ q)
      let σ₂' : SnapState P S M :=
        { σ₂ with
          chan := fun a b => if a = p ∧ b = q then [] else σ₂.chan a b
          chanStatus := fun a b => if a = p ∧ b = q then .finished else σ₂.chanStatus a b }
      have hstep : SnapStep sys σ₂ (.recvMarker p q) σ₂' :=
        SnapStep.recvMarkerSubsequent hch_pq hs
      have htrace_snoc : ∀ {a b c : SnapState P S M} {l : List (SnapAction P S M)} {x : SnapAction P S M},
          SnapTrace sys a l b → SnapStep sys b x c → SnapTrace sys a (l ++ [x]) c := by
        intro a b c l x htr hst'
        induction htr with
        | nil _ => exact SnapTrace.cons hst' (SnapTrace.nil _)
        | cons hs _ ih' => exact SnapTrace.cons hs (ih' hst')
      refine ⟨acts₂ ++ [.recvMarker p q], σ₂', htrace_snoc ht₂ hstep, hrec₂, ?_, ?_⟩
      · intro a b
        by_cases hab : a = p ∧ b = q
        · rcases hab with ⟨rfl, rfl⟩; simp [σ₂']
        · have hab' : (a, b) ≠ (p, q) := fun h => hab ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp [σ₂', hab, hab', hch₂ a b]
      · intro a b
        by_cases hab : a = p ∧ b = q
        · rcases hab with ⟨rfl, rfl⟩; simp [σ₂']
        · have hab' : (a, b) ≠ (p, q) := fun h => hab ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp [σ₂', hab, hab', hst₂ a b]
  obtain ⟨chs, hchs_nd, hchs_mem⟩ : ∃ chs : List (P × P), chs.Nodup ∧ ∀ pq : P × P, pq ∈ chs :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun pq => Finset.mem_toList.mpr (Finset.mem_univ pq)⟩
  obtain ⟨acts₂, σ₂, ht₂, hrec₂, _, hst₂⟩ := hphase2 chs hchs_nd
  have htrace_append : ∀ {a b c : SnapState P S M} {l₁ l₂ : List (SnapAction P S M)},
      SnapTrace sys a l₁ b → SnapTrace sys b l₂ c → SnapTrace sys a (l₁ ++ l₂) c := by
    intro a b c l₁ l₂ h₁ h₂
    induction h₁ with
    | nil _ => exact h₂
    | cons hs _ ih' => exact SnapTrace.cons hs (ih' h₂)
  refine ⟨acts₁ ++ acts₂, σ₂, htrace_append ht₁ ht₂, hrec₂, ?_⟩
  intro p q
  simp [hst₂ p q, hchs_mem (p, q)]

end MainTheorems

end TruthMines.Core.Distributed.CausalTimeAndSnapshots
