/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Fin.Basic

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.CausalTimeAndSnapshots

/-!
# Lamport's Happened-Before Relation, Logical Clocks, Consistent Cuts, and Linearizations

This module formalizes the foundational theory of logical time and causal order in asynchronous
message-passing systems following Lamport (1978), Mattern (1989), Lynch (*Distributed Algorithms*,
Ch. 18), and Raynal (*Distributed Algorithms for Message-Passing Systems*, Ch. 2 & 12):

* **`Execution P`**: finite asynchronous message-passing execution over processes `P`, with local
  event histories `Fin (numEvents p)`, an injective send-to-receive message map `senderOf`,
  disjointness of send and receive events, and causal acyclicity.
* **`Execution.HappenedBefore` (`≺`)**: Lamport's happened-before strict partial order
  (irreflexivity, asymmetry, transitivity, immediate-predecessor characterization, finite causal
  pasts, and well-foundedness).
* **`Execution.lamportClock`**: Lamport's logical clock construction satisfying the **Clock
  Condition** (`lamportClock_strictMono`), strict monotonicity along local histories and
  send-to-receive edges, and the exact Lamport (1978) recursive update rules.
* **`ConsistentCut E`**: downward-closed subsets under `HappenedBefore`, forming a bounded
  distributive lattice (`DistribLattice`, `BoundedOrder` — Mattern 1989), together with cut
  frontiers (`ConsistentCut.frontier`) and their lattice characterization.
* **`CausalLinearization E`**: existence of a causal linearization extending `HappenedBefore`,
  characterization of consistent cuts as prefixes of causal linearizations, and the **Execution
  Equivalence Theorem** (`causalLinearization_equivalence`).

## References

* L. Lamport, *Time, Clocks, and the Ordering of Events in a Distributed System*,
  Communications of the ACM 21(7), 1978, pp. 558–565.
* F. Mattern, *Virtual Time and Global States of Distributed Systems*,
  in Parallel and Distributed Algorithms, North-Holland, 1989, pp. 215–226.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 18.
* M. Raynal, *Distributed Algorithms for Message-Passing Systems*, Springer, 2013, Chapters 2 & 12.
-/

/-- The event type of a system whose process `p` executes `numEvents p` local events. -/
abbrev EventOf {P : Type*} (numEvents : P → ℕ) := Σ p : P, Fin (numEvents p)

/-- Direct causal edges generating Lamport's happened-before relation:
(1) local program order on the same process, and
(2) message delivery from a send event `s` to its matching receive event `r`. -/
inductive DirectEdge {P : Type*} (numEvents : P → ℕ)
    (senderOf : EventOf numEvents → Option (EventOf numEvents)) :
    EventOf numEvents → EventOf numEvents → Prop
  | localStep (p : P) (i j : Fin (numEvents p)) (hij : i < j) :
      DirectEdge numEvents senderOf ⟨p, i⟩ ⟨p, j⟩
  | message (s r : EventOf numEvents) (h : senderOf r = some s) :
      DirectEdge numEvents senderOf s r

/-- A finite asynchronous message-passing execution over a process type `P`.

Each process `p` executes a totally ordered local history of `numEvents p` events. Each receive
event `r` identifies its unique matching send event via `senderOf r = some s`; internal and send
events have `senderOf e = none`. Messages are uniquely delivered (`senderOf_injective`), sends
and receives are disjoint (`send_recv_disjoint`), and the transitive causal graph is acyclic. -/
structure Execution (P : Type*) where
  /-- Number of local events executed by each process. -/
  numEvents : P → ℕ
  /-- Maps each receive event to the unique send event that produced its message, and all
      non-receive events to `none`. -/
  senderOf : EventOf numEvents → Option (EventOf numEvents)
  /-- Each sent message is received by at most one event. -/
  senderOf_injective : ∀ ⦃r₁ r₂ s⦄, senderOf r₁ = some s → senderOf r₂ = some s → r₁ = r₂
  /-- No event is simultaneously a send event and a receive event. -/
  send_recv_disjoint : ∀ ⦃r s⦄, senderOf r = some s → senderOf s = none
  /-- Causal acyclicity: no event happens before itself. -/
  acyclic : ∀ e, ¬ Relation.TransGen (DirectEdge numEvents senderOf) e e

namespace Execution

variable {P : Type*} (E : Execution P)

/-- Events of the execution `E`. -/
abbrev Event := EventOf E.numEvents

/-- The process at which an event occurs. -/
def proc (e : E.Event) : P := e.1

/-- The local sequence index of an event on its process. -/
def index (e : E.Event) : Fin (E.numEvents e.1) := e.2

/-- Lamport's happened-before relation `e ≺ e'` (Lamport 1978, §"The Partial Ordering"):
the transitive closure of local program order and send-to-receive message edges. -/
def HappenedBefore : E.Event → E.Event → Prop :=
  Relation.TransGen (DirectEdge E.numEvents E.senderOf)

/-- Reflexive happened-before relation `e ⪯ e'`. -/
def HappenedBeforeEq (e e' : E.Event) : Prop :=
  e = e' ∨ E.HappenedBefore e e'

/-- Two distinct events are concurrent when neither happens before the other. -/
def Concurrent (e e' : E.Event) : Prop :=
  e ≠ e' ∧ ¬ E.HappenedBefore e e' ∧ ¬ E.HappenedBefore e' e

theorem happenedBefore_local (p : P) {i j : Fin (E.numEvents p)} (hij : i < j) :
    E.HappenedBefore ⟨p, i⟩ ⟨p, j⟩ :=
  Relation.TransGen.single (DirectEdge.localStep p i j hij)

theorem happenedBefore_message {s r : E.Event} (h : E.senderOf r = some s) :
    E.HappenedBefore s r :=
  Relation.TransGen.single (DirectEdge.message s r h)

theorem happenedBefore_irrefl (e : E.Event) : ¬ E.HappenedBefore e e :=
  E.acyclic e

theorem happenedBefore_trans {e₁ e₂ e₃ : E.Event}
    (h₁₂ : E.HappenedBefore e₁ e₂) (h₂₃ : E.HappenedBefore e₂ e₃) :
    E.HappenedBefore e₁ e₃ :=
  Relation.TransGen.trans h₁₂ h₂₃

theorem happenedBefore_asymm {e₁ e₂ : E.Event} (h₁₂ : E.HappenedBefore e₁ e₂) :
    ¬ E.HappenedBefore e₂ e₁ :=
  fun h₂₁ => E.happenedBefore_irrefl e₁ (E.happenedBefore_trans h₁₂ h₂₁)

theorem happenedBefore_ne {e₁ e₂ : E.Event} (h : E.HappenedBefore e₁ e₂) : e₁ ≠ e₂ := by
  intro heq
  subst heq
  exact E.happenedBefore_irrefl e₁ h

theorem happenedBeforeEq_refl (e : E.Event) : E.HappenedBeforeEq e e :=
  Or.inl rfl

theorem happenedBeforeEq_of_happenedBefore {e₁ e₂ : E.Event} (h : E.HappenedBefore e₁ e₂) :
    E.HappenedBeforeEq e₁ e₂ :=
  Or.inr h

theorem happenedBeforeEq_trans {e₁ e₂ e₃ : E.Event}
    (h₁₂ : E.HappenedBeforeEq e₁ e₂) (h₂₃ : E.HappenedBeforeEq e₂ e₃) :
    E.HappenedBeforeEq e₁ e₃ := by
  rcases h₁₂ with rfl | h₁₂
  · exact h₂₃
  · rcases h₂₃ with rfl | h₂₃
    · exact Or.inr h₁₂
    · exact Or.inr (E.happenedBefore_trans h₁₂ h₂₃)

theorem happenedBeforeEq_antisymm {e₁ e₂ : E.Event}
    (h₁₂ : E.HappenedBeforeEq e₁ e₂) (h₂₁ : E.HappenedBeforeEq e₂ e₁) :
    e₁ = e₂ := by
  rcases h₁₂ with rfl | h₁₂
  · rfl
  · rcases h₂₁ with rfl | h₂₁
    · rfl
    · exact (E.happenedBefore_asymm h₁₂ h₂₁).elim

theorem happenedBefore_of_happenedBeforeEq_trans {e₁ e₂ e₃ : E.Event}
    (h₁₂ : E.HappenedBeforeEq e₁ e₂) (h₂₃ : E.HappenedBefore e₂ e₃) :
    E.HappenedBefore e₁ e₃ := by
  rcases h₁₂ with rfl | h₁₂
  · exact h₂₃
  · exact E.happenedBefore_trans h₁₂ h₂₃

theorem happenedBefore_of_trans_happenedBeforeEq {e₁ e₂ e₃ : E.Event}
    (h₁₂ : E.HappenedBefore e₁ e₂) (h₂₃ : E.HappenedBeforeEq e₂ e₃) :
    E.HappenedBefore e₁ e₃ := by
  rcases h₂₃ with rfl | h₂₃
  · exact h₁₂
  · exact E.happenedBefore_trans h₁₂ h₂₃

theorem happenedBefore_same_proc_iff (p : P) (i j : Fin (E.numEvents p)) :
    E.HappenedBefore ⟨p, i⟩ ⟨p, j⟩ ↔ i < j := by
  constructor
  · intro h
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hji | hji
    · exact E.happenedBefore_asymm h (E.happenedBefore_local p hji)
    · subst hji
      exact E.happenedBefore_irrefl ⟨p, j⟩ h
  · exact E.happenedBefore_local p

theorem happenedBeforeEq_same_proc_iff (p : P) (i j : Fin (E.numEvents p)) :
    E.HappenedBeforeEq ⟨p, i⟩ ⟨p, j⟩ ↔ i ≤ j := by
  constructor
  · rintro (heq | h)
    · have hij : i = j := eq_of_heq (Sigma.mk.inj heq).2
      exact le_of_eq hij
    · exact le_of_lt ((E.happenedBefore_same_proc_iff p i j).mp h)
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inr (E.happenedBefore_local p hlt)
    · exact Or.inl rfl

theorem concurrent_irrefl (e : E.Event) : ¬ E.Concurrent e e :=
  fun h => h.1 rfl

theorem concurrent_symm {e₁ e₂ : E.Event} (h : E.Concurrent e₁ e₂) : E.Concurrent e₂ e₁ :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem happenedBefore_trichotomy (e₁ e₂ : E.Event) :
    e₁ = e₂ ∨ E.HappenedBefore e₁ e₂ ∨ E.HappenedBefore e₂ e₁ ∨ E.Concurrent e₁ e₂ := by
  by_cases heq : e₁ = e₂
  · exact Or.inl heq
  · by_cases h₁₂ : E.HappenedBefore e₁ e₂
    · exact Or.inr (Or.inl h₁₂)
    · by_cases h₂₁ : E.HappenedBefore e₂ e₁
      · exact Or.inr (Or.inr (Or.inl h₂₁))
      · exact Or.inr (Or.inr (Or.inr ⟨heq, h₁₂, h₂₁⟩))

/-- Immediate-predecessor characterization of `HappenedBefore`: `e ≺ ⟨p, k⟩` iff either
`e ⪯ ⟨p, k - 1⟩` (when `k > 0`) or `e ⪯ s` where `s` is the sender of `⟨p, k⟩`. -/
theorem happenedBefore_iff_immediate_pred (e : E.Event) (p : P) (k : Fin (E.numEvents p)) :
    E.HappenedBefore e ⟨p, k⟩ ↔
      (0 < k.val ∧ E.HappenedBeforeEq e ⟨p, ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩⟩) ∨
      (∃ s, E.senderOf ⟨p, k⟩ = some s ∧ E.HappenedBeforeEq e s) := by
  constructor
  · intro h
    cases h with
    | single hedge =>
      cases hedge with
      | localStep _ i _ hik =>
        left
        have hk : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le i.val) hik
        refine ⟨hk, ?_⟩
        have hle : i ≤ ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩ := by
          change i.val ≤ k.val - 1
          omega
        exact (E.happenedBeforeEq_same_proc_iff p i _).mpr hle
      | message _ _ hs =>
        right
        exact ⟨e, hs, E.happenedBeforeEq_refl e⟩
    | @tail mid _ hmid hedge =>
      cases hedge with
      | localStep _ i _ hik =>
        left
        have hk : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le i.val) hik
        refine ⟨hk, ?_⟩
        have hle : i ≤ ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩ := by
          change i.val ≤ k.val - 1
          omega
        exact E.happenedBeforeEq_trans (Or.inr hmid)
          ((E.happenedBeforeEq_same_proc_iff p i _).mpr hle)
      | message _ _ hs =>
        right
        exact ⟨mid, hs, Or.inr hmid⟩
  · rintro (⟨hk, hpre⟩ | ⟨s, hs, hpre⟩)
    · have hlt : (⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩ : Fin (E.numEvents p)) < k := by
        change k.val - 1 < k.val
        omega
      exact E.happenedBefore_of_happenedBeforeEq_trans hpre (E.happenedBefore_local p hlt)
    · exact E.happenedBefore_of_happenedBeforeEq_trans hpre (E.happenedBefore_message hs)

section FiniteCausalPast

variable [Fintype P]

/-- The finite set of events strictly preceding `e` in causal order (`{x | x ≺ e}`). -/
noncomputable def strictCausalPast (e : E.Event) : Finset E.Event :=
  letI := Classical.decPred (fun x => E.HappenedBefore x e)
  Finset.univ.filter (fun x => E.HappenedBefore x e)

/-- The finite set of events in the reflexive causal past of `e` (`{x | x ⪯ e}`). -/
noncomputable def causalPast (e : E.Event) : Finset E.Event :=
  letI := Classical.decPred (fun x => E.HappenedBeforeEq x e)
  Finset.univ.filter (fun x => E.HappenedBeforeEq x e)

@[simp]
theorem mem_strictCausalPast {x e : E.Event} :
    x ∈ E.strictCausalPast e ↔ E.HappenedBefore x e := by
  simp [strictCausalPast]

@[simp]
theorem mem_causalPast {x e : E.Event} :
    x ∈ E.causalPast e ↔ E.HappenedBeforeEq x e := by
  simp [causalPast]

theorem strictCausalPast_ssubset_of_happenedBefore {e₁ e₂ : E.Event}
    (h : E.HappenedBefore e₁ e₂) :
    E.strictCausalPast e₁ ⊂ E.strictCausalPast e₂ := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    rw [mem_strictCausalPast] at hx ⊢
    exact E.happenedBefore_trans hx h
  · intro heq
    have hmem : e₁ ∈ E.strictCausalPast e₂ := (E.mem_strictCausalPast).mpr h
    rw [← heq, mem_strictCausalPast] at hmem
    exact E.happenedBefore_irrefl e₁ hmem

theorem strictCausalPast_card_lt_of_happenedBefore {e₁ e₂ : E.Event}
    (h : E.HappenedBefore e₁ e₂) :
    (E.strictCausalPast e₁).card < (E.strictCausalPast e₂).card :=
  Finset.card_lt_card (E.strictCausalPast_ssubset_of_happenedBefore h)

/-- `HappenedBefore` is well-founded on any execution over a finite process set. -/
theorem happenedBefore_wf : WellFounded E.HappenedBefore :=
  Subrelation.wf
    (fun h => E.strictCausalPast_card_lt_of_happenedBefore h)
    (InvImage.wf (fun e => (E.strictCausalPast e).card) wellFounded_lt)

/-! ### Lamport Logical Clocks (Lamport 1978) -/

/-- Lamport's logical clock (Lamport 1978, pp. 559–560), defined by well-founded recursion along
`HappenedBefore`: each event's timestamp is `max(localPredClock, senderClock) + 1` (with `0`
when a predecessor is absent). -/
noncomputable def lamportClock : E.Event → ℕ :=
  WellFounded.fix E.happenedBefore_wf fun e rec =>
    let localPrev : ℕ :=
      if hk : 0 < e.2.val then
        rec ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩
          (E.happenedBefore_local e.1 (show (⟨e.2.val - 1, _⟩ : Fin (E.numEvents e.1)) < e.2 by
            change e.2.val - 1 < e.2.val; omega))
      else 0
    let msgPrev : ℕ :=
      match hmsg : E.senderOf e with
      | some s => rec s (E.happenedBefore_message hmsg)
      | none => 0
    max localPrev msgPrev + 1

/-- Unfolding equation for `lamportClock`. -/
theorem lamportClock_eq (e : E.Event) :
    E.lamportClock e =
      max (if 0 < e.2.val then
            E.lamportClock ⟨e.1, ⟨e.2.val - 1, Nat.sub_lt_of_lt e.2.isLt⟩⟩
          else 0)
          (match E.senderOf e with
          | some s => E.lamportClock s
          | none => 0) + 1 := by
  conv_lhs => unfold lamportClock; rw [WellFounded.fix_eq]
  change max _ _ + 1 = _
  congr 1
  congr 1
  split <;> simp_all [lamportClock]

theorem lamportClock_pos (e : E.Event) : 0 < E.lamportClock e := by
  rw [E.lamportClock_eq]
  omega

theorem lamportClock_zero_nonrecv (p : P) (h0 : 0 < E.numEvents p)
    (hmsg : E.senderOf ⟨p, ⟨0, h0⟩⟩ = none) :
    E.lamportClock ⟨p, ⟨0, h0⟩⟩ = 1 := by
  rw [E.lamportClock_eq]
  simp [hmsg]

theorem lamportClock_succ_nonrecv (p : P) (k : ℕ) (hk : k + 1 < E.numEvents p)
    (hmsg : E.senderOf ⟨p, ⟨k + 1, hk⟩⟩ = none) :
    E.lamportClock ⟨p, ⟨k + 1, hk⟩⟩ = E.lamportClock ⟨p, ⟨k, Nat.lt_of_succ_lt hk⟩⟩ + 1 := by
  rw [E.lamportClock_eq]
  simp [hmsg]

theorem lamportClock_zero_recv (p : P) (h0 : 0 < E.numEvents p) {s : E.Event}
    (hmsg : E.senderOf ⟨p, ⟨0, h0⟩⟩ = some s) :
    E.lamportClock ⟨p, ⟨0, h0⟩⟩ = E.lamportClock s + 1 := by
  rw [E.lamportClock_eq]
  simp [hmsg]

theorem lamportClock_succ_recv (p : P) (k : ℕ) (hk : k + 1 < E.numEvents p) {s : E.Event}
    (hmsg : E.senderOf ⟨p, ⟨k + 1, hk⟩⟩ = some s) :
    E.lamportClock ⟨p, ⟨k + 1, hk⟩⟩ =
      max (E.lamportClock ⟨p, ⟨k, Nat.lt_of_succ_lt hk⟩⟩) (E.lamportClock s) + 1 := by
  rw [E.lamportClock_eq]
  simp [hmsg]

theorem lamportClock_local_pred (p : P) (k : Fin (E.numEvents p)) (hk : 0 < k.val) :
    E.lamportClock ⟨p, ⟨k.val - 1, Nat.sub_lt_of_lt k.isLt⟩⟩ < E.lamportClock ⟨p, k⟩ := by
  rw [E.lamportClock_eq ⟨p, k⟩]
  simp only [hk, ↓reduceIte]
  exact Nat.lt_succ_of_le (le_max_left _ _)

theorem lamportClock_local_mono (p : P) {i j : Fin (E.numEvents p)} (hij : i < j) :
    E.lamportClock ⟨p, i⟩ < E.lamportClock ⟨p, j⟩ := by
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  change iv < jv at hij
  induction jv with
  | zero => omega
  | succ m ih =>
    have hm : m < E.numEvents p := Nat.lt_of_succ_lt hjv
    have hstep : E.lamportClock ⟨p, ⟨m, hm⟩⟩ < E.lamportClock ⟨p, ⟨m + 1, hjv⟩⟩ :=
      E.lamportClock_local_pred p ⟨m + 1, hjv⟩ (Nat.succ_pos m)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact lt_trans (ih hm hlt) hstep
    · exact hstep

theorem lamportClock_message {s r : E.Event} (h : E.senderOf r = some s) :
    E.lamportClock s < E.lamportClock r := by
  rw [E.lamportClock_eq r, h]
  exact Nat.lt_succ_of_le (le_max_right _ _)

/-- **Lamport's Clock Condition** (Lamport 1978, §"Logical Clocks", p. 559):
if `e` happened before `e'`, then `lamportClock e < lamportClock e'`. -/
theorem lamportClock_strictMono {e e' : E.Event} (h : E.HappenedBefore e e') :
    E.lamportClock e < E.lamportClock e' := by
  induction h with
  | single hedge =>
    cases hedge with
    | localStep p i j hij => exact E.lamportClock_local_mono p hij
    | message s r hs => exact E.lamportClock_message hs
  | tail _ hedge ih =>
    refine lt_trans ih ?_
    cases hedge with
    | localStep p i j hij => exact E.lamportClock_local_mono p hij
    | message s r hs => exact E.lamportClock_message hs

end FiniteCausalPast

end Execution

/-! ### Consistent Cuts and the Lattice of Global States (Mattern 1989) -/

/-- A consistent cut (consistent global state) of an execution `E`: a subset of events that is
downward-closed under Lamport's happened-before relation (Mattern 1989, §3; Raynal Ch. 12). -/
@[ext]
structure ConsistentCut {P : Type*} (E : Execution P) where
  /-- The underlying set of events included in the cut. -/
  events : Set E.Event
  /-- Downward closure under `HappenedBefore`. -/
  downward_closed : ∀ ⦃e e' : E.Event⦄, E.HappenedBefore e e' → e' ∈ events → e ∈ events

namespace ConsistentCut

variable {P : Type*} {E : Execution P}

instance : SetLike (ConsistentCut E) E.Event where
  coe C := C.events
  coe_injective C₁ C₂ h := by
    cases C₁; cases C₂; congr

@[simp]
theorem mem_mk (s : Set E.Event)
    (hs : ∀ ⦃e e' : E.Event⦄, E.HappenedBefore e e' → e' ∈ s → e ∈ s) (e : E.Event) :
    e ∈ (⟨s, hs⟩ : ConsistentCut E) ↔ e ∈ s :=
  Iff.rfl

theorem mem_of_happenedBefore (C : ConsistentCut E) {e e' : E.Event}
    (h : E.HappenedBefore e e') (he' : e' ∈ C) : e ∈ C :=
  C.downward_closed h he'

theorem mem_of_happenedBeforeEq (C : ConsistentCut E) {e e' : E.Event}
    (h : E.HappenedBeforeEq e e') (he' : e' ∈ C) : e ∈ C := by
  rcases h with rfl | h
  · exact he'
  · exact C.downward_closed h he'

/-- Characterization of consistent cuts by local prefix closure and message causality closure. -/
def ofLocalAndMessage (s : Set E.Event)
    (hlocal : ∀ p (i j : Fin (E.numEvents p)), i < j → (⟨p, j⟩ : E.Event) ∈ s → ⟨p, i⟩ ∈ s)
    (hmsg : ∀ ⦃r s' : E.Event⦄, E.senderOf r = some s' → r ∈ s → s' ∈ s) :
    ConsistentCut E where
  events := s
  downward_closed := by
    intro e e' h he'
    induction h with
    | single hedge =>
      cases hedge with
      | localStep p i j hij => exact hlocal p i j hij he'
      | message s' r hs => exact hmsg hs he'
    | tail _ hedge ih =>
      apply ih
      cases hedge with
      | localStep p i j hij => exact hlocal p i j hij he'
      | message s' r hs => exact hmsg hs he'

/-- The lattice of consistent cuts of an execution forms a distributive lattice under set
union and intersection (Mattern 1989, Theorem 1; Birkhoff's representation theorem). -/
instance : DistribLattice (ConsistentCut E) where
  le C₁ C₂ := C₁.events ⊆ C₂.events
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁₂ h₂₁ := ConsistentCut.ext (Set.Subset.antisymm h₁₂ h₂₁)
  sup C₁ C₂ :=
    { events := C₁.events ∪ C₂.events
      downward_closed := fun _ _ h he' =>
        he'.imp (C₁.downward_closed h) (C₂.downward_closed h) }
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf C₁ C₂ :=
    { events := C₁.events ∩ C₂.events
      downward_closed := fun _ _ h he' =>
        ⟨C₁.downward_closed h he'.1, C₂.downward_closed h he'.2⟩ }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf C₁ C₂ C₃ := by
    change (C₁.events ∪ C₂.events) ∩ (C₁.events ∪ C₃.events) ⊆ C₁.events ∪ C₂.events ∩ C₃.events
    rw [← Set.union_inter_distrib_left]

/-- Consistent cuts have bottom `∅` (initial global state) and top `Set.univ` (final state). -/
instance : BoundedOrder (ConsistentCut E) where
  bot :=
    { events := ∅
      downward_closed := fun _ _ _ h => h.elim }
  bot_le _ := Set.empty_subset _
  top :=
    { events := Set.univ
      downward_closed := fun _ _ _ _ => trivial }
  le_top _ := Set.subset_univ _

@[simp]
theorem mem_sup {C₁ C₂ : ConsistentCut E} {e : E.Event} :
    e ∈ C₁ ⊔ C₂ ↔ e ∈ C₁ ∨ e ∈ C₂ :=
  Iff.rfl

@[simp]
theorem mem_inf {C₁ C₂ : ConsistentCut E} {e : E.Event} :
    e ∈ C₁ ⊓ C₂ ↔ e ∈ C₁ ∧ e ∈ C₂ :=
  Iff.rfl

@[simp]
theorem mem_bot {e : E.Event} : e ∈ (⊥ : ConsistentCut E) ↔ False :=
  Iff.rfl

@[simp]
theorem mem_top {e : E.Event} : e ∈ (⊤ : ConsistentCut E) ↔ True :=
  Iff.rfl

theorem le_iff {C₁ C₂ : ConsistentCut E} : C₁ ≤ C₂ ↔ ∀ e, e ∈ C₁ → e ∈ C₂ :=
  Iff.rfl

/-- The cut frontier at process `p`: the number of events of `p` contained in the cut `C`. -/
noncomputable def frontier (C : ConsistentCut E) (p : P) : ℕ :=
  letI := Classical.decPred (fun i : Fin (E.numEvents p) => (⟨p, i⟩ : E.Event) ∈ C)
  (Finset.univ.filter (fun i : Fin (E.numEvents p) => (⟨p, i⟩ : E.Event) ∈ C)).card

theorem frontier_le_numEvents (C : ConsistentCut E) (p : P) :
    C.frontier p ≤ E.numEvents p := by
  classical
  unfold frontier
  calc (Finset.univ.filter (fun i : Fin (E.numEvents p) => (⟨p, i⟩ : E.Event) ∈ C)).card
      ≤ (Finset.univ : Finset (Fin (E.numEvents p))).card := Finset.card_filter_le _ _
    _ = E.numEvents p := Fintype.card_fin _

/-- A local event `⟨p, i⟩` belongs to a consistent cut `C` iff `i < C.frontier p`. -/
theorem mem_iff_lt_frontier (C : ConsistentCut E) (p : P) (i : Fin (E.numEvents p)) :
    (⟨p, i⟩ : E.Event) ∈ C ↔ i.val < C.frontier p := by
  classical
  let S : Finset (Fin (E.numEvents p)) :=
    Finset.univ.filter (fun j : Fin (E.numEvents p) => (⟨p, j⟩ : E.Event) ∈ C)
  have hcard : C.frontier p = S.card := by
    simp only [frontier, S]
  rw [hcard]
  constructor
  · intro hi
    let I : Finset (Fin (E.numEvents p)) := Finset.univ.filter (fun j => j.val ≤ i.val)
    have hsub : I ⊆ S := by
      intro j hj
      simp only [I, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact C.mem_of_happenedBeforeEq ((E.happenedBeforeEq_same_proc_iff p j i).mpr hj) hi
    have hIcard : I.card = i.val + 1 := by
      have hbij : I = Finset.image
          (fun k : Fin (i.val + 1) =>
            (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩ : Fin (E.numEvents p)))
          Finset.univ := by
        ext j
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          refine ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, ?_⟩
          ext; rfl
        · rintro ⟨k, rfl⟩
          exact Nat.le_of_lt_succ k.isLt
      rw [hbij, Finset.card_image_of_injective]
      · exact Fintype.card_fin (i.val + 1)
      · intro a b hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnot
    let J : Finset (Fin (E.numEvents p)) := Finset.univ.filter (fun j => j.val < i.val)
    have hsub : S ⊆ J := by
      intro j hj
      simp only [S, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hij : i ≤ j := not_lt.mp hge
      exact hnot (C.mem_of_happenedBeforeEq ((E.happenedBeforeEq_same_proc_iff p i j).mpr hij) hj)
    have hJcard : J.card = i.val := by
      have hbij : J = Finset.image
          (fun k : Fin i.val => (⟨k.val, Nat.lt_trans k.isLt i.isLt⟩ : Fin (E.numEvents p)))
          Finset.univ := by
        ext j
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          refine ⟨⟨j.val, hj⟩, ?_⟩
          ext; rfl
        · rintro ⟨k, rfl⟩
          exact k.isLt
      rw [hbij, Finset.card_image_of_injective]
      · exact Fintype.card_fin i.val
      · intro a b hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hle := Finset.card_le_card hsub
    omega

theorem le_iff_frontier_le {C₁ C₂ : ConsistentCut E} :
    C₁ ≤ C₂ ↔ ∀ p, C₁.frontier p ≤ C₂.frontier p := by
  constructor
  · intro h p
    by_contra hnot
    have hlt : C₂.frontier p < C₁.frontier p := not_le.mp hnot
    have hbound : C₂.frontier p < E.numEvents p :=
      lt_of_lt_of_le hlt (C₁.frontier_le_numEvents p)
    let i : Fin (E.numEvents p) := ⟨C₂.frontier p, hbound⟩
    have h1 : (⟨p, i⟩ : E.Event) ∈ C₁ := (C₁.mem_iff_lt_frontier p i).mpr hlt
    have h2 : (⟨p, i⟩ : E.Event) ∈ C₂ := h h1
    exact Nat.lt_irrefl _ ((C₂.mem_iff_lt_frontier p i).mp h2)
  · intro hf e he
    rcases e with ⟨p, i⟩
    exact (C₂.mem_iff_lt_frontier p i).mpr (lt_of_lt_of_le ((C₁.mem_iff_lt_frontier p i).mp he) (hf p))

theorem ext_frontier {C₁ C₂ : ConsistentCut E} (h : ∀ p, C₁.frontier p = C₂.frontier p) :
    C₁ = C₂ :=
  le_antisymm (le_iff_frontier_le.mpr (fun p => le_of_eq (h p)))
    (le_iff_frontier_le.mpr (fun p => le_of_eq (h p).symm))

theorem frontier_sup (C₁ C₂ : ConsistentCut E) (p : P) :
    (C₁ ⊔ C₂).frontier p = max (C₁.frontier p) (C₂.frontier p) := by
  apply le_antisymm
  · by_contra hnot
    have hlt : max (C₁.frontier p) (C₂.frontier p) < (C₁ ⊔ C₂).frontier p := not_le.mp hnot
    have hbound : max (C₁.frontier p) (C₂.frontier p) < E.numEvents p :=
      lt_of_lt_of_le hlt ((C₁ ⊔ C₂).frontier_le_numEvents p)
    let i : Fin (E.numEvents p) := ⟨max (C₁.frontier p) (C₂.frontier p), hbound⟩
    have hmem : (⟨p, i⟩ : E.Event) ∈ C₁ ⊔ C₂ := ((C₁ ⊔ C₂).mem_iff_lt_frontier p i).mpr hlt
    rcases hmem with h1 | h2
    · exact absurd ((C₁.mem_iff_lt_frontier p i).mp h1) (not_lt.mpr (le_max_left _ _))
    · exact absurd ((C₂.mem_iff_lt_frontier p i).mp h2) (not_lt.mpr (le_max_right _ _))
  · exact max_le
      (le_iff_frontier_le.mp le_sup_left p)
      (le_iff_frontier_le.mp le_sup_right p)

theorem frontier_inf (C₁ C₂ : ConsistentCut E) (p : P) :
    (C₁ ⊓ C₂).frontier p = min (C₁.frontier p) (C₂.frontier p) := by
  apply le_antisymm
  · exact le_min
      (le_iff_frontier_le.mp inf_le_left p)
      (le_iff_frontier_le.mp inf_le_right p)
  · by_contra hnot
    have hlt : (C₁ ⊓ C₂).frontier p < min (C₁.frontier p) (C₂.frontier p) := not_le.mp hnot
    have hbound : (C₁ ⊓ C₂).frontier p < E.numEvents p :=
      lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (C₁.frontier_le_numEvents p))
    let i : Fin (E.numEvents p) := ⟨(C₁ ⊓ C₂).frontier p, hbound⟩
    have h1 : (⟨p, i⟩ : E.Event) ∈ C₁ :=
      (C₁.mem_iff_lt_frontier p i).mpr (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 : (⟨p, i⟩ : E.Event) ∈ C₂ :=
      (C₂.mem_iff_lt_frontier p i).mpr (lt_of_lt_of_le hlt (min_le_right _ _))
    have hmem : (⟨p, i⟩ : E.Event) ∈ C₁ ⊓ C₂ := ⟨h1, h2⟩
    exact Nat.lt_irrefl _ (((C₁ ⊓ C₂).mem_iff_lt_frontier p i).mp hmem)

theorem frontier_bot (p : P) : (⊥ : ConsistentCut E).frontier p = 0 := by
  classical
  simp [frontier]

theorem frontier_top (p : P) : (⊤ : ConsistentCut E).frontier p = E.numEvents p := by
  classical
  simp [frontier]

/-- The reflexive causal past `{x | x ⪯ e}` of any event `e` is a consistent cut. -/
def causalPastCut (E : Execution P) (e : E.Event) : ConsistentCut E where
  events := {x | E.HappenedBeforeEq x e}
  downward_closed := fun _ _ h hx => E.happenedBeforeEq_trans (Or.inr h) hx

@[simp]
theorem mem_causalPastCut {x e : E.Event} :
    x ∈ causalPastCut E e ↔ E.HappenedBeforeEq x e :=
  Iff.rfl

/-- The finite set of events in a consistent cut (when `P` is finite). -/
noncomputable def toFinset [Fintype P] (C : ConsistentCut E) : Finset E.Event :=
  letI := Classical.decPred (fun e : E.Event => e ∈ C)
  Finset.univ.filter (fun e => e ∈ C)

@[simp]
theorem mem_toFinset [Fintype P] (C : ConsistentCut E) (e : E.Event) :
    e ∈ C.toFinset ↔ e ∈ C := by
  simp [toFinset]

end ConsistentCut

/-! ### Causal Linearizations and Execution Equivalence (Lamport 1978) -/

/-- A causal linearization (topological sort) of a finite execution `E`: a bijection between
`E.Event` and `Fin (Fintype.card E.Event)` respecting Lamport's happened-before order. -/
structure CausalLinearization {P : Type*} [Fintype P] (E : Execution P) where
  /-- Position of each event in the total order. -/
  pos : E.Event ≃ Fin (Fintype.card E.Event)
  /-- Every causal dependency is respected by the total order. -/
  respects_hb : ∀ ⦃e e' : E.Event⦄, E.HappenedBefore e e' → pos e < pos e'

namespace CausalLinearization

variable {P : Type*} [Fintype P] {E : Execution P}

/-- The ordered list of all events in the linearization. -/
def toList (σ : CausalLinearization E) : List E.Event :=
  List.ofFn σ.pos.symm

/-- The local event sequence of process `p` induced by the linearization `σ`. -/
def localHistory [DecidableEq P] (σ : CausalLinearization E) (p : P) : List E.Event :=
  σ.toList.filter (fun e => decide (e.1 = p))

/-- Every prefix of length `k` of a causal linearization is a consistent cut. -/
def prefixCut (σ : CausalLinearization E) (k : ℕ) : ConsistentCut E where
  events := {e | (σ.pos e).val < k}
  downward_closed := fun _ _ h he' => Nat.lt_trans (σ.respects_hb h) he'

@[simp]
theorem mem_prefixCut (σ : CausalLinearization E) (k : ℕ) (e : E.Event) :
    e ∈ σ.prefixCut k ↔ (σ.pos e).val < k :=
  Iff.rfl

theorem local_order_iff (σ : CausalLinearization E) (p : P) (i j : Fin (E.numEvents p)) :
    σ.pos ⟨p, i⟩ < σ.pos ⟨p, j⟩ ↔ i < j := by
  constructor
  · intro h
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hji | rfl
    · exact lt_asymm h (σ.respects_hb (E.happenedBefore_local p hji))
    · exact lt_irrefl _ h
  · intro hij
    exact σ.respects_hb (E.happenedBefore_local p hij)

theorem message_order (σ : CausalLinearization E) {r s : E.Event}
    (h : E.senderOf r = some s) :
    σ.pos s < σ.pos r :=
  σ.respects_hb (E.happenedBefore_message h)

/-- **Causal Linearization Realization Theorem** (Lamport 1978; Mattern 1989):
every consistent cut `C` of a finite execution `E` is realized as a prefix of some causal
linearization `σ` of `E`. -/
theorem exists_realizing_cut (E : Execution P) (C : ConsistentCut E) :
    ∃ σ : CausalLinearization E, σ.prefixCut C.toFinset.card = C := by
  classical
  let tie : E.Event ≃ Fin (Fintype.card E.Event) := Fintype.equivFin E.Event
  let key : E.Event → (ℕ ×ₗ (ℕ ×ₗ Fin (Fintype.card E.Event))) := fun e =>
    toLex (if e ∈ C then 0 else 1, toLex (E.lamportClock e, tie e))
  have hinj : Function.Injective key := by
    intro e₁ e₂ h
    have h' := congrArg (fun x => (ofLex (ofLex x).2).2) h
    exact tie.injective h'
  have hmono : ∀ ⦃e e' : E.Event⦄, E.HappenedBefore e e' → key e < key e' := by
    intro e e' h
    by_cases hC' : e' ∈ C
    · have hC : e ∈ C := C.downward_closed h hC'
      simp only [key, hC, hC', ↓reduceIte]
      refine Prod.Lex.right _ ?_
      exact Prod.Lex.left _ _ (E.lamportClock_strictMono h)
    · by_cases hC : e ∈ C
      · simp only [key, hC, hC', ↓reduceIte]
        exact Prod.Lex.left _ _ (by decide)
      · simp only [key, hC, hC', ↓reduceIte]
        refine Prod.Lex.right _ ?_
        exact Prod.Lex.left _ _ (E.lamportClock_strictMono h)
  let _ : LinearOrder E.Event := LinearOrder.lift' key hinj
  let iso : E.Event ≃o Fin (Fintype.card E.Event) :=
    (Fintype.orderIsoFinOfCardEq (α := E.Event) rfl).symm
  let σ : CausalLinearization E := ⟨iso.toEquiv, fun _ _ h => iso.strictMono (hmono h)⟩
  refine ⟨σ, ?_⟩
  ext e
  change (σ.pos e).val < C.toFinset.card ↔ e ∈ C
  have hC_lt_notC : ∀ ⦃a b : E.Event⦄, a ∈ C → b ∉ C → σ.pos a < σ.pos b := by
    intro a b ha hb
    apply iso.strictMono
    show key a < key b
    simp only [key, ha, hb, ↓reduceIte]
    exact Prod.Lex.left _ _ (by decide)
  constructor
  · intro hlt
    by_contra hnot
    have hsub : C.toFinset.image (fun a => σ.pos a) ⊆
        Finset.univ.filter (fun k : Fin (Fintype.card E.Event) => k.val < (σ.pos e).val) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
      rw [ConsistentCut.mem_toFinset] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hC_lt_notC ha hnot
    have hcard1 : (C.toFinset.image (fun a => σ.pos a)).card = C.toFinset.card :=
      Finset.card_image_of_injective _ σ.pos.injective
    have hcard2 : (Finset.univ.filter
        (fun k : Fin (Fintype.card E.Event) => k.val < (σ.pos e).val)).card = (σ.pos e).val := by
      have hbij : Finset.univ.filter
          (fun k : Fin (Fintype.card E.Event) => k.val < (σ.pos e).val) =
          Finset.image
            (fun j : Fin (σ.pos e).val =>
              (⟨j.val, Nat.lt_trans j.isLt (σ.pos e).isLt⟩ : Fin (Fintype.card E.Event)))
            Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk; refine ⟨⟨k.val, hk⟩, ?_⟩; ext; rfl
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [hbij, Finset.card_image_of_injective]
      · exact Fintype.card_fin _
      · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hle := Finset.card_le_card hsub
    omega
  · intro heC
    let S := Finset.univ.filter (fun k : Fin (Fintype.card E.Event) => k.val ≤ (σ.pos e).val)
    have hsub : S.image σ.pos.symm ⊆ C.toFinset := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [ConsistentCut.mem_toFinset]
      by_contra hnot
      have hlt : σ.pos e < σ.pos (σ.pos.symm k) := hC_lt_notC heC hnot
      rw [Equiv.apply_symm_apply] at hlt
      exact absurd hlt (not_lt.mpr hk)
    have hcardS : S.card = (σ.pos e).val + 1 := by
      have hbij : S = Finset.image
          (fun j : Fin ((σ.pos e).val + 1) =>
            (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt (σ.pos e).isLt)⟩ :
              Fin (Fintype.card E.Event)))
          Finset.univ := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk; refine ⟨⟨k.val, Nat.lt_succ_of_le hk⟩, ?_⟩; ext; rfl
        · rintro ⟨j, rfl⟩; exact Nat.le_of_lt_succ j.isLt
      rw [hbij, Finset.card_image_of_injective]
      · exact Fintype.card_fin _
      · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hcardImg : (S.image σ.pos.symm).card = S.card :=
      Finset.card_image_of_injective _ σ.pos.symm.injective
    have hle := Finset.card_le_card hsub
    omega

/-- **Existence of Causal Linearizations** (Lamport 1978, §"Ordering the Events", p. 561):
every finite asynchronous execution admits a total ordering extending `HappenedBefore`. -/
theorem exists_causalLinearization (E : Execution P) :
    Nonempty (CausalLinearization E) := by
  obtain ⟨σ, _⟩ := exists_realizing_cut E ⊥
  exact ⟨σ⟩

/-- Filtering `toList` to process `p` yields the exact canonical local event list
`[⟨p, 0⟩, ⟨p, 1⟩, ..., ⟨p, numEvents p - 1⟩]` for every causal linearization `σ`. -/
theorem localHistory_eq [DecidableEq P] (σ : CausalLinearization E) (p : P) :
    σ.localHistory p = List.ofFn (fun i : Fin (E.numEvents p) => (⟨p, i⟩ : E.Event)) := by
  let lhs := σ.localHistory p
  let rhs := List.ofFn (fun i : Fin (E.numEvents p) => (⟨p, i⟩ : E.Event))
  have hlhs_mem : ∀ e, e ∈ lhs ↔ e.1 = p := by
    intro e
    simp only [lhs, localHistory, toList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hp⟩; exact hp
    · intro hp; exact ⟨⟨σ.pos e, σ.pos.symm_apply_apply e⟩, hp⟩
  have hrhs_mem : ∀ e, e ∈ rhs ↔ e.1 = p := by
    intro e
    simp only [rhs, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; rfl
    · rcases e with ⟨q, i⟩
      intro hq; dsimp at hq; subst hq; exact ⟨i, rfl⟩
  have hlhs_pair : lhs.Pairwise (fun a b => E.HappenedBefore a b) := by
    have htoList : σ.toList.Pairwise (fun a b => σ.pos a < σ.pos b) := by
      rw [toList, List.pairwise_ofFn]
      intro i j hij
      simpa using hij
    have hfilt := htoList.filter (fun e => decide (e.1 = p))
    refine hfilt.imp_of_mem ?_
    intro a b ha hb hlt
    have hap : a.1 = p := (hlhs_mem a).mp ha
    have hbp : b.1 = p := (hlhs_mem b).mp hb
    rcases a with ⟨pa, ia⟩
    rcases b with ⟨pb, ib⟩
    dsimp at hap hbp
    cases hap; cases hbp
    exact E.happenedBefore_local p ((σ.local_order_iff p ia ib).mp hlt)
  have hrhs_pair : rhs.Pairwise (fun a b => E.HappenedBefore a b) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact E.happenedBefore_local p hij
  have hrec : ∀ l₁ l₂ : List E.Event,
      (∀ e, e ∈ l₁ ↔ e ∈ l₂) →
      (∀ e ∈ l₁, e.1 = p) →
      l₁.Pairwise (fun a b => E.HappenedBefore a b) →
      l₂.Pairwise (fun a b => E.HappenedBefore a b) →
      l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hmem _ _ _
      cases l₂ with
      | nil => rfl
      | cons b bs =>
        exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
    | cons a as ih =>
      intro l₂ hmem hp₁ hpair₁ hpair₂
      cases l₂ with
      | nil =>
        exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
      | cons b bs =>
        have ha_mem : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb_mem : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        have ha_eq_b : a = b := by
          rcases List.mem_cons.mp ha_mem with rfl | ha_bs
          · rfl
          · rcases List.mem_cons.mp hb_mem with rfl | hb_as
            · rfl
            · have h₁ : E.HappenedBefore a b := (List.pairwise_cons.mp hpair₁).1 b hb_as
              have h₂ : E.HappenedBefore b a := (List.pairwise_cons.mp hpair₂).1 a ha_bs
              exact (E.happenedBefore_asymm h₁ h₂).elim
        subst ha_eq_b
        congr 1
        refine ih bs ?_ (fun e he => hp₁ e (List.mem_cons_of_mem a he))
          (List.pairwise_cons.mp hpair₁).2 (List.pairwise_cons.mp hpair₂).2
        intro e
        constructor
        · intro he
          have he' : e ∈ a :: bs := (hmem e).mp (List.mem_cons_of_mem a he)
          rcases List.mem_cons.mp he' with rfl | he_bs
          · exact (E.happenedBefore_irrefl e ((List.pairwise_cons.mp hpair₁).1 e he)).elim
          · exact he_bs
        · intro he
          have he' : e ∈ a :: as := (hmem e).mpr (List.mem_cons_of_mem a he)
          rcases List.mem_cons.mp he' with rfl | he_as
          · exact (E.happenedBefore_irrefl e ((List.pairwise_cons.mp hpair₂).1 e he)).elim
          · exact he_as
  exact hrec lhs rhs (fun e => (hlhs_mem e).trans (hrhs_mem e).symm)
    (fun e he => (hlhs_mem e).mp he) hlhs_pair hrhs_pair

/-- **Execution Equivalence Theorem** (Lamport 1978): any two causal linearizations of the same
execution induce identical per-process local histories and respect every send-before-receive
message dependency. -/
theorem causalLinearization_equivalence [DecidableEq P]
    (σ₁ σ₂ : CausalLinearization E) :
    (∀ p, σ₁.localHistory p = σ₂.localHistory p) ∧
    (∀ r s, E.senderOf r = some s → σ₁.pos s < σ₁.pos r ∧ σ₂.pos s < σ₂.pos r) :=
  ⟨fun p => (σ₁.localHistory_eq p).trans (σ₂.localHistory_eq p).symm,
   fun _ _ h => ⟨σ₁.message_order h, σ₂.message_order h⟩⟩

end CausalLinearization

end TruthMines.Core.Distributed.CausalTimeAndSnapshots
