/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.List.Count

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.FLPImpossibility

/-!
# Asynchronous Message-Passing Systems and FLP Commutativity (Lemma 1)

This module formalizes the asynchronous message-passing consensus model of Fischer, Lynch, and
Paterson (JACM 1985, §2) over a finite process set `P`:

* **`AsyncProtocol P S M`**: deterministic processes with local states `S`, message alphabet `M`,
  binary input initialization `init`, write-once decision readout `dec : S → Option Bool`
  (`dec_permanent`), and atomic receive-and-send transition `step`.
* **`Config`, `Event`, `Schedule`, `applyEvent`, `applySchedule`, `ReachableFrom`, `Reachable`**:
  global configurations `(state : P → S, buffer : Multiset (P × M))`, applicability of null and
  message-delivery events, finite schedules, and reachability.
* **FLP Lemma 1 (`commute_events`, `commute_event_schedule`, `commute_schedules`)**: disjoint-process
  events and schedules preserve applicability and commute.
* **Message Conservation (`count_le_count_applySchedule_add_deliveries`)**: messages are never
  dropped—every copy of `(p, m)` initially in the buffer is either still buffered or delivered
  along the schedule.
* **Admissible Infinite Runs (`InfiniteRun`, `IsNonfaulty`, `IsAdmissible`, `StagedSchedule`)**:
  1-crash-admissible infinite executions with multiplicity-respecting eventual message delivery
  for all non-faulty processes, together with a reusable `StagedSchedule` constructor and
  `p`-free fair run builder.
* **1-Crash-Resilient Consensus (`IsOneCrashConsensus`, `SatisfiesValidity`)**: Agreement,
  Nontriviality (or Validity), and 1-Crash Termination.

## References

* M. J. Fischer, N. A. Lynch, M. S. Paterson, *Impossibility of Distributed Consensus with One
  Faulty Process*, Journal of the ACM 32(2), 1985, pp. 374–382.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 21.
-/

/-- An asynchronous message-passing consensus protocol over process set `P`, local state space `S`,
and message alphabet `M` (Fischer–Lynch–Paterson, JACM 1985, §2). -/
structure AsyncProtocol (P S M : Type*) where
  /-- Initial local state of process `p` on binary input bit `v`. -/
  init : P → Bool → S
  /-- Write-once decision readout (`none` if undecided, `some v` if decided `v`). -/
  dec : S → Option Bool
  /-- Deterministic atomic step: given process `p`, its current local state, and an optional
      delivered message (`none` for an empty receive), returns the next local state and the finite
      multiset of outgoing `(recipient, payload)` messages. -/
  step : P → S → Option M → S × Multiset (P × M)
  /-- Decision permanence: once `p` decides `some v`, every subsequent transition keeps `some v`. -/
  dec_permanent : ∀ (p : P) (s : S) (msg : Option M) (v : Bool),
    dec s = some v → dec (step p s msg).1 = some v

/-- A global configuration consists of each process's local state and the global multiset
message buffer of undelivered `(recipient, payload)` pairs. -/
@[ext]
structure Config (P S M : Type*) where
  state : P → S
  buffer : Multiset (P × M)

/-- An atomic event `(p, msg?)` where process `p` receives `msg?` (`none` = empty receive,
`some m` = delivery of one buffered copy of `(p, m)`). -/
abbrev Event (P M : Type*) := P × Option M

/-- A finite sequence of events. -/
abbrev Schedule (P M : Type*) := List (Event P M)

section Basic

variable {P S M : Type*}

/-- Initial configuration for binary input assignment `input : P → Bool` (empty message buffer). -/
def initConfig (proto : AsyncProtocol P S M) (input : P → Bool) : Config P S M where
  state := fun p => proto.init p (input p)
  buffer := 0

/-- An event `e = (p, msg?)` is applicable in `c` iff either `msg? = none` or `(p, m) ∈ c.buffer`. -/
def Applicable (c : Config P S M) (e : Event P M) : Prop :=
  match e.2 with
  | none => True
  | some m => (e.1, m) ∈ c.buffer

@[simp]
theorem applicable_none (c : Config P S M) (p : P) : Applicable c (p, none) :=
  trivial

@[simp]
theorem applicable_some (c : Config P S M) (p : P) (m : M) :
    Applicable c (p, some m) ↔ (p, m) ∈ c.buffer :=
  Iff.rfl

/-- Slice of events `[t, t + len)` from an infinite event sequence. -/
def eventSlice (events : ℕ → Event P M) (t len : ℕ) : Schedule P M :=
  (List.range len).map (fun i => events (t + i))

theorem eventSlice_zero (events : ℕ → Event P M) (t : ℕ) :
    eventSlice events t 0 = [] :=
  rfl

theorem eventSlice_add (events : ℕ → Event P M) (t a b : ℕ) :
    eventSlice events t (a + b) = eventSlice events t a ++ eventSlice events (t + a) b := by
  unfold eventSlice
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc]

/-- Remove the message consumed by event `e` (if any) from a message buffer. -/
def consumeMsg [DecidableEq P] [DecidableEq M] (buf : Multiset (P × M)) (e : Event P M) :
    Multiset (P × M) :=
  match e.2 with
  | none => buf
  | some m => buf.erase (e.1, m)

/-- Apply a single event `e` to configuration `c`. -/
def applyEvent [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (e : Event P M) : Config P S M :=
  let res := proto.step e.1 (c.state e.1) e.2
  { state := Function.update c.state e.1 res.1
    buffer := consumeMsg c.buffer e + res.2 }

theorem applyEvent_state_self [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (e : Event P M) :
    (applyEvent proto c e).state e.1 = (proto.step e.1 (c.state e.1) e.2).1 := by
  simp [applyEvent]

theorem applyEvent_state_of_ne [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (e : Event P M) {q : P} (hq : q ≠ e.1) :
    (applyEvent proto c e).state q = c.state q := by
  simp [applyEvent, Function.update_of_ne hq]

theorem dec_applyEvent_of_eq [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (e : Event P M) (q : P) (v : Bool)
    (hdec : proto.dec (c.state q) = some v) :
    proto.dec ((applyEvent proto c e).state q) = some v := by
  by_cases hq : q = e.1
  · subst hq
    rw [applyEvent_state_self]
    exact proto.dec_permanent _ _ _ _ hdec
  · rw [applyEvent_state_of_ne proto c e hq]
    exact hdec

/-- A finite schedule `σ` is applicable from `c` if each event is applicable in the configuration
resulting from executing all preceding events. -/
def ApplicableSchedule [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M) :
    Config P S M → Schedule P M → Prop
  | _, [] => True
  | c, e :: σ => Applicable c e ∧ ApplicableSchedule proto (applyEvent proto c e) σ

/-- Execute a finite schedule `σ` starting from configuration `c`. -/
def applySchedule [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M) :
    Config P S M → Schedule P M → Config P S M
  | c, [] => c
  | c, e :: σ => applySchedule proto (applyEvent proto c e) σ

@[simp]
theorem applicableSchedule_nil [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) : ApplicableSchedule proto c [] :=
  trivial

@[simp]
theorem applicableSchedule_cons [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (e : Event P M) (σ : Schedule P M) :
    ApplicableSchedule proto c (e :: σ) ↔
      Applicable c e ∧ ApplicableSchedule proto (applyEvent proto c e) σ :=
  Iff.rfl

@[simp]
theorem applySchedule_nil [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) : applySchedule proto c [] = c :=
  rfl

@[simp]
theorem applySchedule_cons [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (e : Event P M) (σ : Schedule P M) :
    applySchedule proto c (e :: σ) = applySchedule proto (applyEvent proto c e) σ :=
  rfl

theorem applySchedule_append [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (σ₁ σ₂ : Schedule P M) :
    applySchedule proto c (σ₁ ++ σ₂) = applySchedule proto (applySchedule proto c σ₁) σ₂ := by
  induction σ₁ generalizing c with
  | nil => rfl
  | cons e σ₁ ih => exact ih (applyEvent proto c e)

theorem applicableSchedule_append [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (σ₁ σ₂ : Schedule P M) :
    ApplicableSchedule proto c (σ₁ ++ σ₂) ↔
      ApplicableSchedule proto c σ₁ ∧ ApplicableSchedule proto (applySchedule proto c σ₁) σ₂ := by
  induction σ₁ generalizing c with
  | nil => simp
  | cons e σ₁ ih =>
    simp only [List.cons_append, applicableSchedule_cons, applySchedule_cons, ih]
    tauto

theorem dec_applySchedule_of_eq [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) (σ : Schedule P M) (q : P) (v : Bool)
    (hdec : proto.dec (c.state q) = some v) :
    proto.dec ((applySchedule proto c σ).state q) = some v := by
  induction σ generalizing c with
  | nil => exact hdec
  | cons e σ ih => exact ih _ (dec_applyEvent_of_eq proto c e q v hdec)

theorem applySchedule_state_of_not_proc [DecidableEq P] [DecidableEq M]
    (proto : AsyncProtocol P S M) (c : Config P S M) (σ : Schedule P M) {q : P}
    (hq : ∀ e ∈ σ, e.1 ≠ q) :
    (applySchedule proto c σ).state q = c.state q := by
  induction σ generalizing c with
  | nil => rfl
  | cons e σ ih =>
    have he : q ≠ e.1 := (hq e (List.mem_cons_self ..)).symm
    rw [applySchedule_cons, ih (applyEvent proto c e) (fun e' he' => hq e' (List.mem_cons_of_mem _ he')),
      applyEvent_state_of_ne proto c e he]

/-- Configuration `c'` is reachable from `c` via some finite applicable schedule. -/
def ReachableFrom [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c c' : Config P S M) : Prop :=
  ∃ σ : Schedule P M, ApplicableSchedule proto c σ ∧ applySchedule proto c σ = c'

/-- Configuration `c` is reachable from some initial configuration. -/
def Reachable [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) : Prop :=
  ∃ input : P → Bool, ReachableFrom proto (initConfig proto input) c

theorem reachableFrom_refl [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (c : Config P S M) : ReachableFrom proto c c :=
  ⟨[], trivial, rfl⟩

theorem reachableFrom_trans [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    {c₁ c₂ c₃ : Config P S M}
    (h₁ : ReachableFrom proto c₁ c₂) (h₂ : ReachableFrom proto c₂ c₃) :
    ReachableFrom proto c₁ c₃ := by
  rcases h₁ with ⟨σ₁, hσ₁, rfl⟩
  rcases h₂ with ⟨σ₂, hσ₂, rfl⟩
  exact ⟨σ₁ ++ σ₂, (applicableSchedule_append proto c₁ σ₁ σ₂).2 ⟨hσ₁, hσ₂⟩,
    applySchedule_append proto c₁ σ₁ σ₂⟩

theorem reachableFrom_applyEvent [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    {c : Config P S M} {e : Event P M} (he : Applicable c e) :
    ReachableFrom proto c (applyEvent proto c e) :=
  ⟨[e], ⟨he, trivial⟩, rfl⟩

theorem reachable_initConfig [DecidableEq P] [DecidableEq M] (proto : AsyncProtocol P S M)
    (input : P → Bool) : Reachable proto (initConfig proto input) :=
  ⟨input, reachableFrom_refl proto _⟩

theorem Reachable.trans [DecidableEq P] [DecidableEq M] {proto : AsyncProtocol P S M}
    {c c' : Config P S M} (hc : Reachable proto c) (hcc' : ReachableFrom proto c c') :
    Reachable proto c' := by
  rcases hc with ⟨input, hinit⟩
  exact ⟨input, reachableFrom_trans proto hinit hcc'⟩

/-! ### Multiset Buffer Lemmas & Message Conservation -/

section Buffer

variable [DecidableEq P] [DecidableEq M]

theorem consumeMsg_comm (buf : Multiset (P × M)) (e₁ e₂ : Event P M) :
    consumeMsg (consumeMsg buf e₁) e₂ = consumeMsg (consumeMsg buf e₂) e₁ := by
  cases h₁ : e₁.2 <;> cases h₂ : e₂.2 <;> simp [consumeMsg, h₁, h₂, Multiset.erase_comm]

theorem mem_consumeMsg_of_ne {buf : Multiset (P × M)} {e : Event P M} {x : P × M}
    (hx : x ∈ buf) (hne : e ≠ (x.1, some x.2)) :
    x ∈ consumeMsg buf e := by
  rcases e with ⟨p, msg⟩
  cases msg with
  | none => exact hx
  | some m =>
    have hpx : x ≠ (p, m) := by
      intro heq
      apply hne
      rcases x with ⟨px, mx⟩
      cases heq
      rfl
    exact (Multiset.mem_erase_of_ne hpx).2 hx

theorem applicable_applyEvent_of_ne (proto : AsyncProtocol P S M)
    {c : Config P S M} {e₁ e₂ : Event P M}
    (h₂ : Applicable c e₂) (hne : e₁ ≠ e₂) :
    Applicable (applyEvent proto c e₁) e₂ := by
  rcases e₂ with ⟨p₂, msg₂⟩
  cases msg₂ with
  | none => trivial
  | some m₂ =>
    exact Multiset.mem_add.2 (Or.inl (mem_consumeMsg_of_ne h₂ hne))

theorem applicable_applySchedule_of_not_mem (proto : AsyncProtocol P S M)
    {c : Config P S M} {e : Event P M} {σ : Schedule P M}
    (he : Applicable c e) (hnot : e ∉ σ) :
    Applicable (applySchedule proto c σ) e := by
  induction σ generalizing c with
  | nil => exact he
  | cons e' σ ih =>
    have hne : e' ≠ e := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : e ∉ σ := fun h => hnot (List.mem_cons_of_mem _ h)
    exact ih (applicable_applyEvent_of_ne proto he hne) hnot'

theorem consumeMsg_add_left_of_applicable {buf extra : Multiset (P × M)} {e : Event P M}
    (he : match e.2 with | none => True | some m => (e.1, m) ∈ buf) :
    consumeMsg (buf + extra) e = consumeMsg buf e + extra := by
  rcases e with ⟨p, msg⟩
  cases msg with
  | none => rfl
  | some m =>
    simp only [consumeMsg]
    exact Multiset.erase_add_left_pos extra he

/-- Single-step message conservation: delivering `(p, some m)` decreases `buffer.count (p, m)` by
at most 1, and every other event never decreases `buffer.count (p, m)`. -/
theorem count_le_count_applyEvent_add (proto : AsyncProtocol P S M)
    (c : Config P S M) (e : Event P M) (p : P) (m : M) :
    c.buffer.count (p, m) ≤
      (applyEvent proto c e).buffer.count (p, m) + (if e = (p, some m) then 1 else 0) := by
  rcases e with ⟨q, msg⟩
  cases msg with
  | none =>
    simp [applyEvent, consumeMsg, Multiset.count_add]
  | some m' =>
    simp only [applyEvent, consumeMsg, Multiset.count_add]
    by_cases hqm : (p, m) = (q, m')
    · rcases Prod.mk.inj hqm with ⟨rfl, rfl⟩
      rw [Multiset.count_erase_self]
      simp only [↓reduceIte]
      omega
    · have hne : (q, some m') ≠ (p, some m) := by
        intro h
        apply hqm
        rcases Prod.mk.inj h with ⟨rfl, hm⟩
        cases hm
        rfl
      rw [Multiset.count_erase_of_ne hqm]
      simp only [hne, ↓reduceIte, Nat.add_zero]
      omega

/-- **Message Conservation**: along any schedule `σ`, every copy of `(p, m)` initially in
`c.buffer` is either still present in `(applySchedule proto c σ).buffer` or delivered in `σ`. -/
theorem count_le_count_applySchedule_add_deliveries (proto : AsyncProtocol P S M)
    (c : Config P S M) (σ : Schedule P M) (p : P) (m : M) :
    c.buffer.count (p, m) ≤
      (applySchedule proto c σ).buffer.count (p, m) + σ.count (p, some m) := by
  induction σ generalizing c with
  | nil => simp
  | cons e σ ih =>
    have h1 := count_le_count_applyEvent_add proto c e p m
    have h2 := ih (applyEvent proto c e)
    have hcnt : (e :: σ).count (p, some m) =
        σ.count (p, some m) + (if e = (p, some m) then 1 else 0) := by
      rw [List.count_cons]
      by_cases he : e = (p, some m)
      · subst he; simp
      · have hbeq : (e == (p, some m)) = false := beq_false_of_ne he
        simp [he, hbeq]
    rw [applySchedule_cons, hcnt]
    omega

/-- Any list `L` whose multiset is contained in `c.buffer` yields an applicable delivery schedule. -/
theorem applicableSchedule_of_ofList_le (proto : AsyncProtocol P S M)
    {c : Config P S M} {L : List (P × M)} (hle : (L : Multiset (P × M)) ≤ c.buffer) :
    ApplicableSchedule proto c (L.map (fun x => (x.1, some x.2))) := by
  induction L generalizing c with
  | nil => trivial
  | cons x L ih =>
    simp only [List.map_cons, applicableSchedule_cons, applicable_some]
    have hx : x ∈ c.buffer :=
      Multiset.mem_of_le hle (by simp)
    refine ⟨hx, ih ?_⟩
    have h1 : (L : Multiset (P × M)) ≤ c.buffer.erase x := by
      rw [Multiset.le_iff_count] at hle ⊢
      intro y
      have hy := hle y
      simp only [Multiset.coe_count, List.count_cons] at hy ⊢
      by_cases hyx : y = x
      · subst hyx
        rw [Multiset.count_erase_self]
        simp at hy
        omega
      · rw [Multiset.count_erase_of_ne hyx]
        have hbeq : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
        simp [hbeq] at hy
        exact hy
    exact le_trans h1 (Multiset.le_add_right _ _)

/-! ### FLP Lemma 1: Commutativity of Disjoint-Process Events and Schedules -/

/-- **FLP Lemma 1 (Single Events)**: Two applicable events on distinct processes remain mutually
applicable and commute. -/
theorem commute_events (proto : AsyncProtocol P S M)
    {c : Config P S M} {e₁ e₂ : Event P M}
    (h₁ : Applicable c e₁) (h₂ : Applicable c e₂) (hne : e₁.1 ≠ e₂.1) :
    Applicable (applyEvent proto c e₁) e₂ ∧
    Applicable (applyEvent proto c e₂) e₁ ∧
    applyEvent proto (applyEvent proto c e₁) e₂ =
      applyEvent proto (applyEvent proto c e₂) e₁ := by
  have hene : e₁ ≠ e₂ := fun h => hne (congrArg Prod.fst h)
  have hap₁₂ : Applicable (applyEvent proto c e₁) e₂ :=
    applicable_applyEvent_of_ne proto h₂ hene
  have hap₂₁ : Applicable (applyEvent proto c e₂) e₁ :=
    applicable_applyEvent_of_ne proto h₁ hene.symm
  refine ⟨hap₁₂, hap₂₁, ?_⟩
  have hmem₂ : match e₂.2 with | none => True | some m => (e₂.1, m) ∈ consumeMsg c.buffer e₁ := by
    rcases e₂ with ⟨p₂, msg₂⟩
    cases msg₂ with
    | none => trivial
    | some m₂ => exact mem_consumeMsg_of_ne h₂ hene
  have hmem₁ : match e₁.2 with | none => True | some m => (e₁.1, m) ∈ consumeMsg c.buffer e₂ := by
    rcases e₁ with ⟨p₁, msg₁⟩
    cases msg₁ with
    | none => trivial
    | some m₁ => exact mem_consumeMsg_of_ne h₁ hene.symm
  ext q
  · simp only [applyEvent, Function.update_of_ne hne.symm, Function.update_of_ne hne]
    exact congrFun (Function.update_comm hne _ _ c.state) q
  · simp only [applyEvent, Function.update_of_ne hne.symm, Function.update_of_ne hne]
    rw [consumeMsg_add_left_of_applicable hmem₂, consumeMsg_add_left_of_applicable hmem₁,
      consumeMsg_comm]
    simp only [Multiset.count_add]
    omega

/-- **FLP Lemma 1 (Event vs. Schedule)**: An applicable event `e` and an applicable schedule `σ`
involving no steps of `e.1` remain mutually applicable and commute. -/
theorem commute_event_schedule (proto : AsyncProtocol P S M)
    {c : Config P S M} {e : Event P M} {σ : Schedule P M}
    (he : Applicable c e) (hσ : ApplicableSchedule proto c σ)
    (hdisj : ∀ e' ∈ σ, e'.1 ≠ e.1) :
    ApplicableSchedule proto (applyEvent proto c e) σ ∧
    Applicable (applySchedule proto c σ) e ∧
    applySchedule proto (applyEvent proto c e) σ =
      applyEvent proto (applySchedule proto c σ) e := by
  induction σ generalizing c with
  | nil => exact ⟨trivial, he, rfl⟩
  | cons e' σ ih =>
    rcases hσ with ⟨he', hσ'⟩
    have hne : e.1 ≠ e'.1 := (hdisj e' (List.mem_cons_self ..)).symm
    obtain ⟨hap₁, hap₂, hcomm⟩ := commute_events proto he he' hne
    have hdisj' : ∀ x ∈ σ, x.1 ≠ e.1 := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih hap₂ hσ' hdisj'
    refine ⟨⟨hap₁, ?_⟩, ih₂, ?_⟩
    · rw [hcomm]
      exact ih₁
    · simp only [applySchedule_cons, hcomm]
      exact ih₃

/-- **FLP Lemma 1 (Disjoint Schedules)**: Two applicable schedules acting on disjoint sets of
processes remain mutually applicable and commute. -/
theorem commute_schedules (proto : AsyncProtocol P S M)
    {c : Config P S M} {σ₁ σ₂ : Schedule P M}
    (h₁ : ApplicableSchedule proto c σ₁) (h₂ : ApplicableSchedule proto c σ₂)
    (hdisj : ∀ e₁ ∈ σ₁, ∀ e₂ ∈ σ₂, e₁.1 ≠ e₂.1) :
    ApplicableSchedule proto (applySchedule proto c σ₁) σ₂ ∧
    ApplicableSchedule proto (applySchedule proto c σ₂) σ₁ ∧
    applySchedule proto (applySchedule proto c σ₁) σ₂ =
      applySchedule proto (applySchedule proto c σ₂) σ₁ := by
  induction σ₁ generalizing c with
  | nil => exact ⟨h₂, trivial, rfl⟩
  | cons e₁ σ₁ ih =>
    rcases h₁ with ⟨he₁, hσ₁⟩
    have hdisj_e₁ : ∀ e₂ ∈ σ₂, e₂.1 ≠ e₁.1 :=
      fun e₂ he₂ => (hdisj e₁ (List.mem_cons_self ..) e₂ he₂).symm
    obtain ⟨hσ₂', he₁', hcomm⟩ := commute_event_schedule proto he₁ h₂ hdisj_e₁
    have hdisj' : ∀ x ∈ σ₁, ∀ y ∈ σ₂, x.1 ≠ y.1 :=
      fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y hy
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih hσ₁ hσ₂' hdisj'
    refine ⟨ih₁, ⟨he₁', ?_⟩, ?_⟩
    · rw [← hcomm]
      exact ih₂
    · simp only [applySchedule_cons]
      rw [ih₃, hcomm]

/-- Two configurations agreeing on their buffer and on all processes `q ≠ p` remain agreeing
after executing any `p`-free schedule `σ`. -/
theorem agree_off_proc_schedule (proto : AsyncProtocol P S M)
    {c₁ c₂ : Config P S M} {p : P} {σ : Schedule P M}
    (hbuf : c₁.buffer = c₂.buffer)
    (hst : ∀ q, q ≠ p → c₁.state q = c₂.state q)
    (hσ : ApplicableSchedule proto c₁ σ)
    (hpfree : ∀ e ∈ σ, e.1 ≠ p) :
    ApplicableSchedule proto c₂ σ ∧
    (applySchedule proto c₁ σ).buffer = (applySchedule proto c₂ σ).buffer ∧
    ∀ q, q ≠ p → (applySchedule proto c₁ σ).state q = (applySchedule proto c₂ σ).state q := by
  induction σ generalizing c₁ c₂ with
  | nil => exact ⟨trivial, hbuf, hst⟩
  | cons e σ ih =>
    rcases hσ with ⟨he, hσ'⟩
    have hep : e.1 ≠ p := hpfree e (List.mem_cons_self ..)
    have he₂ : Applicable c₂ e := by
      rcases e with ⟨q, msg⟩
      cases msg with
      | none => trivial
      | some m => simpa [Applicable, hbuf] using he
    have heq_step : proto.step e.1 (c₁.state e.1) e.2 = proto.step e.1 (c₂.state e.1) e.2 := by
      rw [hst e.1 hep]
    have hbuf' : (applyEvent proto c₁ e).buffer = (applyEvent proto c₂ e).buffer := by
      simp [applyEvent, hbuf, heq_step]
    have hst' : ∀ q, q ≠ p → (applyEvent proto c₁ e).state q = (applyEvent proto c₂ e).state q := by
      intro q hqp
      by_cases hqe : q = e.1
      · subst hqe
        simp [applyEvent_state_self, heq_step]
      · simp [applyEvent_state_of_ne proto _ e hqe, hst q hqp]
    have hpfree' : ∀ x ∈ σ, x.1 ≠ p := fun x hx => hpfree x (List.mem_cons_of_mem _ hx)
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih hbuf' hst' hσ' hpfree'
    exact ⟨⟨he₂, ih₁⟩, ih₂, ih₃⟩

/-! ### Infinite Runs, Admissibility, and Staged Run Construction -/

/-- Configuration reached after `t` steps of an infinite event sequence starting from `c₀`. -/
def runConfig (proto : AsyncProtocol P S M) (c₀ : Config P S M)
    (events : ℕ → Event P M) : ℕ → Config P S M
  | 0 => c₀
  | t + 1 => applyEvent proto (runConfig proto c₀ events t) (events t)

theorem runConfig_add (proto : AsyncProtocol P S M) (c₀ : Config P S M)
    (events : ℕ → Event P M) (t len : ℕ) :
    runConfig proto c₀ events (t + len) =
      applySchedule proto (runConfig proto c₀ events t) (eventSlice events t len) := by
  induction len with
  | zero => simp [eventSlice]
  | succ len ih =>
    rw [show t + (len + 1) = (t + len) + 1 by omega, runConfig, ih,
      eventSlice_add, applySchedule_append]
    simp [eventSlice, List.range_succ]

/-- An infinite applicable execution starting from `c₀`. -/
structure InfiniteRun (proto : AsyncProtocol P S M) (c₀ : Config P S M) where
  events : ℕ → Event P M
  applicable : ∀ t : ℕ, Applicable (runConfig proto c₀ events t) (events t)

/-- Configuration at step `t` of an `InfiniteRun`. -/
def InfiniteRun.configAt {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (run : InfiniteRun proto c₀) (t : ℕ) : Config P S M :=
  runConfig proto c₀ run.events t

theorem InfiniteRun.applicableSchedule_slice {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (run : InfiniteRun proto c₀) (t len : ℕ) :
    ApplicableSchedule proto (run.configAt t) (eventSlice run.events t len) := by
  induction len with
  | zero => trivial
  | succ len ih =>
    rw [eventSlice_add, applicableSchedule_append]
    refine ⟨ih, ?_⟩
    rw [InfiniteRun.configAt, ← runConfig_add]
    simp only [eventSlice, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, applicableSchedule_cons, applicableSchedule_nil, and_true, Nat.add_zero]
    exact run.applicable (t + len)

theorem InfiniteRun.reachableFrom_configAt {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (run : InfiniteRun proto c₀) (t : ℕ) :
    ReachableFrom proto c₀ (run.configAt t) := by
  refine ⟨eventSlice run.events 0 t, ?_, ?_⟩
  · simpa [InfiniteRun.configAt, runConfig] using run.applicableSchedule_slice 0 t
  · simpa [InfiniteRun.configAt, runConfig] using (runConfig_add proto c₀ run.events 0 t).symm

/-- A process `q` is *nonfaulty* in an infinite run `run` (FLP §2, p. 376) if it takes
infinitely many steps. -/
def IsNonfaulty (proto : AsyncProtocol P S M) {c₀ : Config P S M}
    (run : InfiniteRun proto c₀) (q : P) : Prop :=
  ∀ t : ℕ, ∃ t' ≥ t, (run.events t').1 = q

/-- Admissibility of an infinite run (FLP §2, pp. 376–377):
1. At most one process is faulty (some `f : P` has every `q ≠ f` nonfaulty).
2. Every individual buffered message copy `(q, m)` addressed to any **nonfaulty** process `q`
   (i.e. any process taking infinitely many steps, including `f` if `f` steps infinitely often)
   is eventually delivered (multiplicity-respecting fairness). -/
def IsAdmissible (proto : AsyncProtocol P S M) {c₀ : Config P S M}
    (run : InfiniteRun proto c₀) : Prop :=
  (∃ f : P, ∀ q : P, q ≠ f → IsNonfaulty proto run q) ∧
  (∀ (q : P) (m : M), IsNonfaulty proto run q → ∀ t : ℕ,
    ∃ T ≥ t,
      (run.configAt t).buffer.count (q, m) ≤ (eventSlice run.events t (T - t)).count (q, some m))

/-- Weak eventual delivery follows from multiplicity-respecting admissibility. -/
theorem IsAdmissible.eventually_delivered {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    {run : InfiniteRun proto c₀} (hadm : IsAdmissible proto run)
    {q : P} {m : M} (hq : IsNonfaulty proto run q) {t : ℕ}
    (hmem : (q, m) ∈ (run.configAt t).buffer) :
    ∃ t' ≥ t, run.events t' = (q, some m) := by
  obtain ⟨T, hT, hcnt⟩ := hadm.2 q m hq t
  have hpos : 0 < (run.configAt t).buffer.count (q, m) := Multiset.count_pos.2 hmem
  have hpos' : 0 < (eventSlice run.events t (T - t)).count (q, some m) := lt_of_lt_of_le hpos hcnt
  have hmem' : (q, some m) ∈ eventSlice run.events t (T - t) := List.count_pos_iff.1 hpos'
  rcases List.mem_map.1 hmem' with ⟨i, _, hi⟩
  exact ⟨t + i, Nat.le_add_right t i, hi⟩

/-- Prepend a finite applicable schedule `σ` before an infinite run starting at
`applySchedule proto c₀ σ`. -/
def prependSchedule (proto : AsyncProtocol P S M) {c₀ : Config P S M}
    (σ : Schedule P M) (hσ : ApplicableSchedule proto c₀ σ)
    (run : InfiniteRun proto (applySchedule proto c₀ σ)) :
    InfiniteRun proto c₀ where
  events t :=
    if h : t < σ.length then σ[t] else run.events (t - σ.length)
  applicable := by
    have hcfg : ∀ t,
        runConfig proto c₀ (fun t => if h : t < σ.length then σ[t] else run.events (t - σ.length)) t =
        if t ≤ σ.length then applySchedule proto c₀ (σ.take t)
        else run.configAt (t - σ.length) := by
      intro t
      induction t with
      | zero => simp [runConfig]
      | succ t ih =>
        rw [runConfig, ih]
        by_cases hlt : t < σ.length
        · have hle : t ≤ σ.length := Nat.le_of_lt hlt
          have hle' : t + 1 ≤ σ.length := hlt
          simp only [hle, hlt, hle', ↓reduceIte, ↓reduceDIte]
          rw [List.take_succ_eq_append_getElem hlt, applySchedule_append]
          simp
        · have hle_not : ¬ t + 1 ≤ σ.length := by omega
          by_cases heq : t = σ.length
          · subst heq
            simp only [le_refl, ↓reduceIte, lt_irrefl, ↓reduceDIte, List.take_length,
              Nat.sub_self, hle_not, show σ.length + 1 - σ.length = 1 by omega,
              InfiniteRun.configAt, runConfig]
          · have hle_not' : ¬ t ≤ σ.length := by omega
            have hsub : t + 1 - σ.length = (t - σ.length) + 1 := by omega
            simp only [hle_not', hlt, hle_not, ↓reduceIte, ↓reduceDIte, hsub,
              InfiniteRun.configAt, runConfig]
    intro t
    rw [hcfg t]
    by_cases hlt : t < σ.length
    · have hle : t ≤ σ.length := Nat.le_of_lt hlt
      simp only [hle, hlt, ↓reduceIte, ↓reduceDIte]
      have hsplit : σ = σ.take t ++ σ[t] :: σ.drop (t + 1) := by
        rw [List.cons_getElem_drop_succ (h := hlt), List.take_append_drop]
      have hσ' : ApplicableSchedule proto c₀ (σ.take t ++ σ[t] :: σ.drop (t + 1)) := by
        rwa [← hsplit]
      exact ((applicableSchedule_append proto c₀ _ _).1 hσ').2.1
    · by_cases heq : t = σ.length
      · subst heq
        simp only [le_refl, ↓reduceIte, lt_irrefl, ↓reduceDIte, List.take_length, Nat.sub_self]
        simpa [InfiniteRun.configAt, runConfig] using run.applicable 0
      · have hle_not : ¬ t ≤ σ.length := by omega
        simp only [hle_not, hlt, ↓reduceIte, ↓reduceDIte]
        exact run.applicable (t - σ.length)

theorem prependSchedule_configAt_add (proto : AsyncProtocol P S M) {c₀ : Config P S M}
    (σ : Schedule P M) (hσ : ApplicableSchedule proto c₀ σ)
    (run : InfiniteRun proto (applySchedule proto c₀ σ)) (k : ℕ) :
    (prependSchedule proto σ hσ run).configAt (σ.length + k) = run.configAt k := by
  induction k with
  | zero =>
    have hprefix : ∀ t ≤ σ.length,
        (prependSchedule proto σ hσ run).configAt t = applySchedule proto c₀ (σ.take t) := by
      intro t ht
      induction t with
      | zero => simp [InfiniteRun.configAt, runConfig]
      | succ t ih =>
        have hlt : t < σ.length := ht
        rw [InfiniteRun.configAt, runConfig, ← InfiniteRun.configAt, ih (Nat.le_of_lt hlt)]
        simp only [prependSchedule, hlt, ↓reduceDIte]
        rw [List.take_succ_eq_append_getElem hlt, applySchedule_append]
        simp
    simpa [InfiniteRun.configAt, runConfig] using hprefix σ.length le_rfl
  | succ k ih =>
    rw [show σ.length + (k + 1) = (σ.length + k) + 1 by omega]
    simp only [InfiniteRun.configAt, runConfig] at ih ⊢
    rw [ih]
    have hnot : ¬ σ.length + k < σ.length := by omega
    simp [prependSchedule, hnot]

theorem prependSchedule_eventSlice_ge (proto : AsyncProtocol P S M) {c₀ : Config P S M}
    (σ : Schedule P M) (hσ : ApplicableSchedule proto c₀ σ)
    (run : InfiniteRun proto (applySchedule proto c₀ σ)) (k len : ℕ) :
    eventSlice (prependSchedule proto σ hσ run).events (σ.length + k) len =
      eventSlice run.events k len := by
  unfold eventSlice
  apply List.map_congr_left
  intro i _
  have hnot : ¬ σ.length + k + i < σ.length := by omega
  have hsub : σ.length + k + i - σ.length = k + i := by omega
  simp [prependSchedule, hnot, hsub]

/-- Prepending a finite applicable schedule preserves the set of nonfaulty processes. -/
theorem isNonfaulty_prependSchedule_iff (proto : AsyncProtocol P S M) {c₀ : Config P S M}
    (σ : Schedule P M) (hσ : ApplicableSchedule proto c₀ σ)
    (run : InfiniteRun proto (applySchedule proto c₀ σ)) (q : P) :
    IsNonfaulty proto (prependSchedule proto σ hσ run) q ↔ IsNonfaulty proto run q := by
  constructor
  · intro h t
    obtain ⟨t', ht', hstep⟩ := h (σ.length + t)
    have hnot : ¬ t' < σ.length := by omega
    refine ⟨t' - σ.length, by omega, ?_⟩
    simpa [prependSchedule, hnot] using hstep
  · intro h t
    obtain ⟨t', ht', hstep⟩ := h (t - σ.length)
    have hnot : ¬ σ.length + t' < σ.length := by omega
    refine ⟨σ.length + t', by omega, ?_⟩
    simpa [prependSchedule, hnot] using hstep

/-- Prepending any finite applicable schedule preserves 1-crash admissibility. -/
theorem isAdmissible_prependSchedule (proto : AsyncProtocol P S M) {c₀ : Config P S M}
    (σ : Schedule P M) (hσ : ApplicableSchedule proto c₀ σ)
    (run : InfiniteRun proto (applySchedule proto c₀ σ))
    (hadm : IsAdmissible proto run) :
    IsAdmissible proto (prependSchedule proto σ hσ run) := by
  constructor
  · obtain ⟨f, hf⟩ := hadm.1
    exact ⟨f, fun q hq => (isNonfaulty_prependSchedule_iff proto σ hσ run q).2 (hf q hq)⟩
  · intro q m hq t
    have hq' : IsNonfaulty proto run q :=
      (isNonfaulty_prependSchedule_iff proto σ hσ run q).1 hq
    by_cases ht : σ.length ≤ t
    · obtain ⟨T', hT', hcnt⟩ := hadm.2 q m hq' (t - σ.length)
      refine ⟨σ.length + T', by omega, ?_⟩
      have htk : t = σ.length + (t - σ.length) := by omega
      have hdiff : σ.length + T' - t = T' - (t - σ.length) := by omega
      rw [hdiff, htk, prependSchedule_configAt_add, prependSchedule_eventSlice_ge]
      simpa [Nat.add_sub_cancel_left] using hcnt
    · obtain ⟨T', hT', hcnt⟩ := hadm.2 q m hq' 0
      refine ⟨σ.length + T', by omega, ?_⟩
      have hsplit : σ.length + T' - t = (σ.length - t) + T' := by omega
      rw [hsplit, eventSlice_add, List.count_append]
      have hstep1 := count_le_count_applySchedule_add_deliveries proto
        ((prependSchedule proto σ hσ run).configAt t)
        (eventSlice (prependSchedule proto σ hσ run).events t (σ.length - t)) q m
      have hcfg_eq : applySchedule proto ((prependSchedule proto σ hσ run).configAt t)
          (eventSlice (prependSchedule proto σ hσ run).events t (σ.length - t)) =
          run.configAt 0 := by
        rw [InfiniteRun.configAt, ← runConfig_add,
          show t + (σ.length - t) = σ.length + 0 by omega]
        exact prependSchedule_configAt_add proto σ hσ run 0
      have hslice_eq : eventSlice (prependSchedule proto σ hσ run).events (t + (σ.length - t)) T' =
          eventSlice run.events 0 (T' - 0) := by
        rw [show t + (σ.length - t) = σ.length + 0 by omega, Nat.sub_zero]
        exact prependSchedule_eventSlice_ge proto σ hσ run 0 T'
      rw [hcfg_eq] at hstep1
      rw [hslice_eq]
      omega

/-! ### Staged Infinite Run Infrastructure -/

/-- Advance a `(stage, index)` cursor by one step across stages of positive lengths `len`. -/
def locateStep (len : ℕ → ℕ) (kj : ℕ × ℕ) : ℕ × ℕ :=
  if kj.2 + 1 < len kj.1 then (kj.1, kj.2 + 1) else (kj.1 + 1, 0)

/-- Map global step `t` to its `(stage, offset-within-stage)` pair. -/
def locate (len : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => locateStep len (locate len t)

/-- Cumulative starting time of stage `k`. -/
def stageOffset (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => stageOffset len k + len k

theorem locate_snd_lt (len : ℕ → ℕ) (hpos : ∀ k, 0 < len k) (t : ℕ) :
    (locate len t).2 < len (locate len t).1 := by
  induction t with
  | zero => exact hpos 0
  | succ t ih =>
    simp only [locate, locateStep]
    split_ifs with h
    · exact h
    · exact hpos _

theorem locate_stageOffset_add (len : ℕ → ℕ) (hpos : ∀ k, 0 < len k) (k j : ℕ)
    (hj : j < len k) :
    locate len (stageOffset len k + j) = (k, j) := by
  have hzero : ∀ k, locate len (stageOffset len k) = (k, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : ∀ j < len k, locate len (stageOffset len k + j) = (k, j) := by
        intro j hj
        induction j with
        | zero => simpa using ih
        | succ j ihj =>
          rw [show stageOffset len k + (j + 1) = (stageOffset len k + j) + 1 by omega,
            locate, ihj (by omega)]
          simp [locateStep, hj]
      have hlen : 0 < len k := hpos k
      rw [stageOffset, show stageOffset len k + len k = (stageOffset len k + (len k - 1)) + 1 by omega,
        locate, hstep (len k - 1) (by omega)]
      simp [locateStep, show ¬ (len k - 1 + 1 < len k) by omega]
  induction j with
  | zero => simpa using hzero k
  | succ j ih =>
    rw [show stageOffset len k + (j + 1) = (stageOffset len k + j) + 1 by omega,
      locate, ih (by omega)]
    simp [locateStep, hj]

theorem stageOffset_add_locate (len : ℕ → ℕ) (hpos : ∀ k, 0 < len k) (t : ℕ) :
    stageOffset len (locate len t).1 + (locate len t).2 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt := locate_snd_lt len hpos t
    simp only [locate, locateStep]
    split_ifs with h
    · dsimp only
      omega
    · dsimp only
      rw [stageOffset]
      omega

/-- A sequence of nonempty applicable finite schedules `seg k` chaining configurations `cfg k`. -/
structure StagedSchedule (proto : AsyncProtocol P S M) (c₀ : Config P S M) where
  cfg : ℕ → Config P S M
  seg : ℕ → Schedule P M
  cfg_zero : cfg 0 = c₀
  seg_pos : ∀ k, 0 < (seg k).length
  seg_app : ∀ k, ApplicableSchedule proto (cfg k) (seg k)
  cfg_succ : ∀ k, cfg (k + 1) = applySchedule proto (cfg k) (seg k)

/-- Concatenated event stream of a `StagedSchedule`. -/
def StagedSchedule.events {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (S : StagedSchedule proto c₀) (t : ℕ) : Event P M :=
  let len := fun k => (S.seg k).length
  let kj := locate len t
  (S.seg kj.1)[kj.2]'(locate_snd_lt len S.seg_pos t)

theorem StagedSchedule.events_stageOffset_add {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (S : StagedSchedule proto c₀) (k j : ℕ) (hj : j < (S.seg k).length) :
    S.events (stageOffset (fun k => (S.seg k).length) k + j) = (S.seg k)[j] := by
  simp only [StagedSchedule.events]
  have hloc := locate_stageOffset_add (fun k => (S.seg k).length) S.seg_pos k j hj
  generalize_proofs hpf
  revert hpf
  rw [hloc]
  intro _
  rfl

theorem StagedSchedule.eventSlice_stage {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (S : StagedSchedule proto c₀) (k : ℕ) :
    eventSlice S.events (stageOffset (fun k => (S.seg k).length) k) (S.seg k).length = S.seg k := by
  apply List.ext_getElem
  · simp [eventSlice]
  · intro i h₁ h₂
    simp only [eventSlice, List.getElem_map, List.getElem_range]
    exact S.events_stageOffset_add k i h₂

theorem StagedSchedule.runConfig_stageOffset_add {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (S : StagedSchedule proto c₀) (k j : ℕ) (hj : j ≤ (S.seg k).length) :
    runConfig proto c₀ S.events (stageOffset (fun k => (S.seg k).length) k + j) =
      applySchedule proto (S.cfg k) ((S.seg k).take j) := by
  have hzero : ∀ k,
      runConfig proto c₀ S.events (stageOffset (fun k => (S.seg k).length) k) = S.cfg k := by
    intro k
    induction k with
    | zero => simpa [stageOffset, runConfig] using S.cfg_zero.symm
    | succ k ih =>
      have hstep : ∀ j ≤ (S.seg k).length,
          runConfig proto c₀ S.events (stageOffset (fun k => (S.seg k).length) k + j) =
            applySchedule proto (S.cfg k) ((S.seg k).take j) := by
        intro j hj
        induction j with
        | zero => simpa using ih
        | succ j ihj =>
          rw [show stageOffset (fun k => (S.seg k).length) k + (j + 1) =
              (stageOffset (fun k => (S.seg k).length) k + j) + 1 by omega,
            runConfig, ihj (by omega), S.events_stageOffset_add k j (by omega),
            List.take_succ_eq_append_getElem (by omega), applySchedule_append]
          simp
      rw [stageOffset, hstep (S.seg k).length le_rfl, List.take_length, S.cfg_succ]
  induction j with
  | zero => simpa using hzero k
  | succ j ih =>
    rw [show stageOffset (fun k => (S.seg k).length) k + (j + 1) =
        (stageOffset (fun k => (S.seg k).length) k + j) + 1 by omega,
      runConfig, ih (by omega), S.events_stageOffset_add k j (by omega),
      List.take_succ_eq_append_getElem (by omega), applySchedule_append]
    simp

/-- Convert a `StagedSchedule` into an `InfiniteRun`. -/
def StagedSchedule.toInfiniteRun {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (S : StagedSchedule proto c₀) : InfiniteRun proto c₀ where
  events := S.events
  applicable t := by
    let len := fun k => (S.seg k).length
    have hlt := locate_snd_lt len S.seg_pos t
    have ht := stageOffset_add_locate len S.seg_pos t
    set k := (locate len t).1
    set j := (locate len t).2
    rw [← ht, S.runConfig_stageOffset_add k j (Nat.le_of_lt hlt), S.events_stageOffset_add k j hlt]
    have hsplit : S.seg k = (S.seg k).take j ++ (S.seg k)[j] :: (S.seg k).drop (j + 1) := by
      rw [List.cons_getElem_drop_succ (h := hlt), List.take_append_drop]
    have hseg := S.seg_app k
    rw [hsplit, applicableSchedule_append] at hseg
    exact hseg.2.1

theorem StagedSchedule.reachableFrom_configAt_to_cfg_succ {proto : AsyncProtocol P S M}
    {c₀ : Config P S M} (S : StagedSchedule proto c₀) (t : ℕ) :
    ReachableFrom proto (S.toInfiniteRun.configAt t)
      (S.cfg ((locate (fun k => (S.seg k).length) t).1 + 1)) := by
  let len := fun k => (S.seg k).length
  have hlt := locate_snd_lt len S.seg_pos t
  have ht := stageOffset_add_locate len S.seg_pos t
  set k := (locate len t).1
  set j := (locate len t).2
  refine ⟨(S.seg k).drop j, ?_, ?_⟩
  · have hseg := S.seg_app k
    rw [← List.take_append_drop j (S.seg k), applicableSchedule_append] at hseg
    rw [InfiniteRun.configAt, StagedSchedule.toInfiniteRun, ← ht,
      S.runConfig_stageOffset_add k j (Nat.le_of_lt hlt)]
    exact hseg.2
  · rw [InfiniteRun.configAt, StagedSchedule.toInfiniteRun, ← ht,
      S.runConfig_stageOffset_add k j (Nat.le_of_lt hlt), ← applySchedule_append,
      List.take_append_drop, ← S.cfg_succ]

/-- If every stage of a `StagedSchedule` gives every process `q ≠ f` a step and delivers every
copy of every buffered message addressed to any nonfaulty process of the resulting run, then the
resulting infinite run is admissible. -/
theorem StagedSchedule.isAdmissible {proto : AsyncProtocol P S M} {c₀ : Config P S M}
    (S : StagedSchedule proto c₀) (f : P)
    (hproc : ∀ k, ∀ q : P, q ≠ f → ∃ e ∈ S.seg k, e.1 = q)
    (hmsg : ∀ k, ∀ (q : P) (m : M),
      IsNonfaulty proto S.toInfiniteRun q →
      (S.cfg k).buffer.count (q, m) ≤ (S.seg k).count (q, some m)) :
    IsAdmissible proto S.toInfiniteRun := by
  let len := fun k => (S.seg k).length
  constructor
  · refine ⟨f, fun q hq t => ?_⟩
    have hlt := locate_snd_lt len S.seg_pos t
    have ht := stageOffset_add_locate len S.seg_pos t
    set k := (locate len t).1
    set j := (locate len t).2
    obtain ⟨e, he_mem, he_proc⟩ := hproc (k + 1) q hq
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem he_mem
    refine ⟨stageOffset len (k + 1) + i, ?_, ?_⟩
    · rw [stageOffset]
      omega
    · simp only [StagedSchedule.toInfiniteRun]
      rw [S.events_stageOffset_add (k + 1) i hi_lt, hi_eq, he_proc]
  · intro q m hq t
    have hlt := locate_snd_lt len S.seg_pos t
    have ht := stageOffset_add_locate len S.seg_pos t
    set k := (locate len t).1
    set j := (locate len t).2
    let T₁ := stageOffset len (k + 1)
    let T₂ := stageOffset len (k + 2)
    have hT₁ : t ≤ T₁ := by
      show t ≤ stageOffset len k + len k
      omega
    have hT₂ : t ≤ T₂ := by
      show t ≤ stageOffset len (k + 1) + len (k + 1)
      omega
    refine ⟨T₂, hT₂, ?_⟩
    have hsplit : T₂ - t = (T₁ - t) + len (k + 1) := by
      show stageOffset len (k + 1) + len (k + 1) - t = (stageOffset len (k + 1) - t) + len (k + 1)
      omega
    rw [hsplit, eventSlice_add, List.count_append]
    have hstep1 := count_le_count_applySchedule_add_deliveries proto
      (S.toInfiniteRun.configAt t) (eventSlice S.events t (T₁ - t)) q m
    have hcfg1 : applySchedule proto (S.toInfiniteRun.configAt t) (eventSlice S.events t (T₁ - t)) =
        S.cfg (k + 1) := by
      rw [InfiniteRun.configAt, StagedSchedule.toInfiniteRun, ← runConfig_add,
        show t + (T₁ - t) = stageOffset len (k + 1) + 0 by omega]
      simpa using S.runConfig_stageOffset_add (k + 1) 0 (Nat.zero_le _)
    have hslice2 : eventSlice S.events (t + (T₁ - t)) (len (k + 1)) = S.seg (k + 1) := by
      rw [show t + (T₁ - t) = stageOffset len (k + 1) by omega]
      exact S.eventSlice_stage (k + 1)
    have hstage := hmsg (k + 1) q m hq
    rw [hcfg1] at hstep1
    simp only [StagedSchedule.toInfiniteRun] at hstep1 ⊢
    rw [hslice2]
    omega

/-! ### Existence of `p`-Free Admissible Runs -/

/-- One stage of a `p`-free fair execution: deliver every currently buffered message addressed to
any `q ≠ p`, then execute a null receive for every `q ≠ p`. -/
noncomputable def pFreeStage [Fintype P] (c : Config P S M) (p : P) : Schedule P M :=
  (c.buffer.filter (fun x => x.1 ≠ p)).toList.map (fun x => (x.1, some x.2)) ++
    (Finset.univ.erase p).toList.map (fun q => (q, none))

omit [DecidableEq M] in
theorem pFreeStage_not_proc [Fintype P] (c : Config P S M) (p : P) :
    ∀ e ∈ pFreeStage c p, e.1 ≠ p := by
  intro e he
  simp only [pFreeStage, List.mem_append, List.mem_map, Multiset.mem_toList,
    Multiset.mem_filter, Finset.mem_toList, Finset.mem_erase] at he
  rcases he with ⟨x, ⟨_, hxp⟩, rfl⟩ | ⟨q, ⟨hqp, _⟩, rfl⟩
  · exact hxp
  · exact hqp

omit [DecidableEq M] in
theorem pFreeStage_pos [Fintype P] (hcard : 2 ≤ Fintype.card P) (c : Config P S M) (p : P) :
    0 < (pFreeStage c p).length := by
  have hne : (Finset.univ.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    omega
  rcases hne with ⟨q, hq⟩
  have hmem : (q, (none : Option M)) ∈ pFreeStage c p := by
    simp only [pFreeStage, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr ⟨q, hq, rfl⟩
  exact List.length_pos_of_mem hmem

theorem pFreeStage_applicable [Fintype P] (proto : AsyncProtocol P S M)
    (c : Config P S M) (p : P) :
    ApplicableSchedule proto c (pFreeStage c p) := by
  unfold pFreeStage
  rw [applicableSchedule_append]
  constructor
  · apply applicableSchedule_of_ofList_le
    rw [Multiset.coe_toList]
    exact Multiset.filter_le _ _
  · generalize (applySchedule proto c _) = c'
    induction (Finset.univ.erase p).toList generalizing c' with
    | nil => trivial
    | cons q qs ih => exact ⟨trivial, ih _⟩

omit [DecidableEq M] in
theorem pFreeStage_has_proc [Fintype P] (c : Config P S M) (p q : P) (hq : q ≠ p) :
    ∃ e ∈ pFreeStage c p, e.1 = q := by
  refine ⟨(q, none), ?_, rfl⟩
  simp only [pFreeStage, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_erase]
  exact Or.inr ⟨q, ⟨hq, Finset.mem_univ q⟩, rfl⟩

theorem pFreeStage_delivers [Fintype P] (c : Config P S M) (p q : P) (m : M) (hq : q ≠ p) :
    c.buffer.count (q, m) ≤ (pFreeStage c p).count (q, some m) := by
  unfold pFreeStage
  rw [List.count_append]
  have hle : c.buffer.count (q, m) ≤
      ((c.buffer.filter (fun x => x.1 ≠ p)).toList.map (fun x => (x.1, some x.2))).count
        (q, some m) := by
    have hinj : Function.Injective (fun x : P × M => (x.1, some x.2)) := by
      intro x y hxy
      rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      simp only [Prod.mk.injEq, Option.some.injEq] at hxy
      exact Prod.ext hxy.1 hxy.2
    have hmap := List.count_map_of_injective
      (l := (c.buffer.filter (fun x => x.1 ≠ p)).toList)
      (f := fun x : P × M => (x.1, some x.2)) hinj (q, m)
    rw [hmap]
    have hcnt : ((c.buffer.filter (fun x => x.1 ≠ p)).toList).count (q, m) =
        (c.buffer.filter (fun x => x.1 ≠ p)).count (q, m) := by
      rw [← Multiset.coe_count, Multiset.coe_toList]
    rw [hcnt, Multiset.count_filter_of_pos (p := fun x : P × M => x.1 ≠ p) hq]
  omega

/-- From any configuration `c₀`, there exists a `p`-free admissible infinite run (all processes
`q ≠ p` take infinitely many steps and receive every copy of every message addressed to them, while
`p` takes zero steps and is therefore faulty). -/
theorem exists_pFree_admissibleRun [Fintype P] (hcard : 2 ≤ Fintype.card P)
    (proto : AsyncProtocol P S M) (c₀ : Config P S M) (p : P) :
    ∃ run : InfiniteRun proto c₀,
      IsAdmissible proto run ∧ ∀ t : ℕ, (run.events t).1 ≠ p := by
  let cfg : ℕ → Config P S M := Nat.rec c₀ (fun _ c => applySchedule proto c (pFreeStage c p))
  let S : StagedSchedule proto c₀ :=
    { cfg := cfg
      seg := fun k => pFreeStage (cfg k) p
      cfg_zero := rfl
      seg_pos := fun k => pFreeStage_pos hcard (cfg k) p
      seg_app := fun k => pFreeStage_applicable proto (cfg k) p
      cfg_succ := fun _ => rfl }
  have hpfree : ∀ t : ℕ, (S.toInfiniteRun.events t).1 ≠ p :=
    fun t => pFreeStage_not_proc (cfg _) p _ (List.getElem_mem _)
  refine ⟨S.toInfiniteRun, S.isAdmissible p (fun k q hq => pFreeStage_has_proc (cfg k) p q hq)
    (fun k q m hnf => pFreeStage_delivers (cfg k) p q m (fun hqp => by
      subst hqp
      obtain ⟨t, _, ht⟩ := hnf 0
      exact hpfree t ht)), hpfree⟩

/-! ### Consensus Specifications -/

/-- Configuration `c` has some process decided on `v`. -/
def HasDecision (proto : AsyncProtocol P S M) (c : Config P S M) (v : Bool) : Prop :=
  ∃ p : P, proto.dec (c.state p) = some v

theorem hasDecision_of_reachableFrom (proto : AsyncProtocol P S M)
    {c c' : Config P S M} {v : Bool}
    (hdec : HasDecision proto c v) (hreach : ReachableFrom proto c c') :
    HasDecision proto c' v := by
  rcases hdec with ⟨p, hp⟩
  rcases hreach with ⟨σ, _, rfl⟩
  exact ⟨p, dec_applySchedule_of_eq proto c σ p v hp⟩

/-- **1-Crash-Resilient Binary Consensus** (Fischer–Lynch–Paterson, JACM 1985, §2):
1. **Agreement**: no reachable configuration has two processes deciding different values.
2. **Nontriviality**: both `false` and `true` are decided in some reachable configurations.
3. **1-Crash Termination**: in every 1-crash-admissible infinite run from any initial
   configuration, some non-faulty process eventually decides. -/
structure IsOneCrashConsensus (proto : AsyncProtocol P S M) : Prop where
  agreement : ∀ c : Config P S M, Reachable proto c →
    ∀ (p₁ p₂ : P) (v₁ v₂ : Bool),
      proto.dec (c.state p₁) = some v₁ → proto.dec (c.state p₂) = some v₂ → v₁ = v₂
  nontrivial : ∀ v : Bool, ∃ c : Config P S M, Reachable proto c ∧ HasDecision proto c v
  termination : ∀ (input : P → Bool) (run : InfiniteRun proto (initConfig proto input)),
    IsAdmissible proto run →
    ∃ (t : ℕ) (q : P) (v : Bool),
      IsNonfaulty proto run q ∧ proto.dec ((run.configAt t).state q) = some v

/-- Standard **Validity**: if all processes start with input `v`, no process ever decides `≠ v`. -/
def SatisfiesValidity (proto : AsyncProtocol P S M) : Prop :=
  ∀ (v : Bool) (c : Config P S M),
    ReachableFrom proto (initConfig proto (fun _ => v)) c →
    ∀ (p : P) (w : Bool), proto.dec (c.state p) = some w → w = v

/-- Validity plus 1-crash termination implies Nontriviality (given at least 2 processes). -/
theorem nontrivial_of_validity [Fintype P] (hcard : 2 ≤ Fintype.card P)
    (proto : AsyncProtocol P S M)
    (hval : SatisfiesValidity proto)
    (hterm : ∀ (input : P → Bool) (run : InfiniteRun proto (initConfig proto input)),
      IsAdmissible proto run →
      ∃ (t : ℕ) (q : P) (v : Bool), proto.dec ((run.configAt t).state q) = some v) :
    ∀ v : Bool, ∃ c : Config P S M, Reachable proto c ∧ HasDecision proto c v := by
  intro v
  have hne : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p₀⟩ := hne
  obtain ⟨run, hadm, _⟩ := exists_pFree_admissibleRun hcard proto (initConfig proto (fun _ => v)) p₀
  obtain ⟨t, q, w, hdec⟩ := hterm (fun _ => v) run hadm
  have hreach : ReachableFrom proto (initConfig proto (fun _ => v)) (run.configAt t) :=
    run.reachableFrom_configAt t
  have hw : w = v := hval v (run.configAt t) hreach q w hdec
  exact ⟨run.configAt t, ⟨fun _ => v, hreach⟩, ⟨q, hw ▸ hdec⟩⟩

end Buffer

end Basic

end TruthMines.Core.Distributed.FLPImpossibility
