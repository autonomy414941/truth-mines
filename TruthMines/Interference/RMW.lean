module

public import TruthMines.Interference.Protocol

/-!
# Ordinary read-modify-write programs

One operation chooses a location and two functions of its old contents,
one for the new contents and one for the private successor state.
The locations may also be arbitrary deterministic objects, each with
state space W. Reads use the identity update, blind writes use two
constant functions, and purely local steps can use a read that ignores
its reply.
-/

@[expose] public section

namespace TruthMines.Interference

open Finset Function

namespace RMW

structure Request (S A W : Type) where
  addr : A
  post : W → W
  reply : W → S

inductive Instruction (D S A W : Type)
  | done (value : D)
  | call (q : Request S A W)

structure Program (P D S A W : Type) where
  initial : A → W
  start : P → D → S
  op : P → S → Instruction D S A W

/-- Two different counts of unavoidable simultaneous contention. -/
inductive Test
  /-- Count only nonblind operations that would change memory right now. -/
  | changing
  /-- Count pairs that fail all three global commutation and overwrite identities. -/
  | algebraic

def Test.cost : Test → ℕ
  | .changing => 1
  | .algebraic => 2

variable {P D S A W : Type} [DecidableEq P] [DecidableEq A]
  {M : Program P D S A W} {x : State P D S (A → W)}
  {q r : Request S A W} {m : A → W} {i j : P} {k : ℕ}

def Request.Blind (q : Request S A W) :=
  (∀ a b, q.post a = q.post b) ∧ (∀ a b, q.reply a = q.reply b)

def Request.Changes (q : Request S A W) (m : A → W) :=
  ¬q.Blind ∧ q.post (m q.addr) ≠ m q.addr

/-- The first transformation overwrites the second. -/
def Erases (f g : W → W) := ∀ w, f (g w) = f w

/-- One identity for the whole state space, chosen for this pair of updates. -/
def Interfere (f g : W → W) :=
  Function.Commute f g ∨ Erases f g ∨ Erases g f

def Race (t : Test) (m : A → W) (q r : Request S A W) :=
  q.addr = r.addr ∧
    match t with
    | .changing => q.Changes m ∧ r.Changes m
    | .algebraic => ¬ Interfere q.post r.post

namespace Program

variable (M)

def init (u : P → D) : State P D S (A → W) :=
  ⟨u,M.initial,fun i => M.start i (u i),0⟩

def step (i : P) (x : State P D S (A → W)) : State P D S (A → W) :=
  match M.op i (x.pc i) with
  | .done _ => x
  | .call c =>
    let w := x.mem c.addr
    ⟨x.input,update x.mem c.addr (c.post w),update x.pc i (c.reply w),x.time+1⟩

inductive Reach : State P D S (A → W) → Prop
  | init (u : P → D) : Reach (M.init u)
  | step {x : State P D S (A → W)} (i : P) : Reach x → Reach (M.step i x)

def Safe (k : ℕ) :=
  ∀ x, M.Reach x → ∀ O : Finset D,
    (∀ d ∈ O, ∃ i, M.op i (x.pc i) = .done d) →
      O.card ≤ k ∧ ∀ d ∈ O, ∃ i, x.input i = d

def WaitFree :=
  ∀ (u : P → D) (sched : ℕ → P) (x : ℕ → State P D S (A → W)),
    x 0 = M.init u → (∀ n, x (n+1) = M.step (sched n) (x n)) →
    ∀ i, (∀ n, ∃ t ≥ n, sched t = i) → ∃ n d, M.op i ((x n).pc i) = .done d

def Poised (x : State P D S (A → W)) (i : P) (q : Request S A W) :=
  M.op i (x.pc i) = .call q

def Clash (t : Test) (x : State P D S (A → W)) (i j : P) :=
  i ≠ j ∧ ∃ q r, M.Poised x i q ∧ M.Poised x j r ∧ Race t x.mem q r

end Program

/-- Internal labels. A passive call represents a read or a request
that would leave the location unchanged. -/
inductive Op (W : Type)
  | passive
  | store (value : W)
  | modify (f : W → W)

def Op.apply : Op W → W → W
  | .passive => id
  | .store w => fun _ => w
  | .modify f => f

abbrev Label (A W : Type) := A × Op W
abbrev Event (P A W : Type) := P × Label A W

noncomputable def tag (t : Test) (q : Request S A W) (m : A → W) : Label A W := by
  classical
  exact (q.addr,match t with
    | .algebraic => .modify q.post
    | .changing =>
      if q.Blind then .store (q.post (m q.addr))
      else if q.post (m q.addr) = m q.addr then .passive else .modify q.post)

def applyOp (b : Label A W) (m : A → W) :=
  update m b.1 (b.2.apply (m b.1))

noncomputable def encode (M : Program P D S A W) (t : Test) :
    Protocol P D S (Label A W) (A → W) where
  initial := M.initial
  start := M.start
  next i s := match M.op i s with
    | .done d => .done d
    | .call c => .act (tag t c) (fun v => c.reply (v c.addr))
  change := applyOp

omit [DecidableEq P] in
theorem apply_tag (t : Test) (q : Request S A W) (m : A → W) :
    applyOp (tag t q m) m = update m q.addr (q.post (m q.addr)) := by
  classical
  cases t with
  | algebraic => rfl
  | changing =>
    by_cases h : q.Blind
    · simp [applyOp,tag,h,Op.apply]
    by_cases e : q.post (m q.addr) = m q.addr
    · simp [applyOp,tag,h,e,Op.apply]
    simp [applyOp,tag,h,e,Op.apply]

theorem step_eq (t : Test) (i : P) (x : State P D S (A → W)) :
    (encode M t).step i x = M.step i x := by
  simp only [Protocol.step,encode,Program.step]
  cases h : M.op i (x.pc i) <;> simp [apply_tag]

theorem reach {t : Test} (h : (encode M t).Reach x) : M.Reach x := by
  obtain ⟨u,h⟩ := h
  have aux {a b} (g : (encode M t).Exec a b) : M.Reach a → M.Reach b := by
    induction g with
    | refl => exact id
    | cons i _ ih => rw [step_eq] at ih; exact fun h => ih (h.step i)
  exact aux h (.init u)

theorem safe (t : Test) (h : M.Safe k) : (encode M t).Safe k := by
  intro x hx O ho
  apply h _ (reach hx) O
  intro d hd
  obtain ⟨i,hi⟩ := ho d hd
  refine ⟨i,?_⟩
  simp only [encode] at hi
  split at hi
  next e => exact (Action.done.inj hi) ▸ e
  contradiction

theorem live (t : Test) (h : M.WaitFree) : (encode M t).WaitFree := by
  intro u s x he ht i hi
  obtain ⟨n,d,hd⟩ := h u s x he (fun n => (ht n).trans (step_eq ..)) i hi
  exact ⟨n,d,by simp [encode,hd]⟩

omit [DecidableEq P] in
theorem enabled {t : Test} {e : Event P A W} (h : (encode M t).Poised x e) :
    ∃ q, M.Poised x e.1 q ∧ e.2 = tag t q x.mem := by
  obtain ⟨a,f,ha,he⟩ := h
  simp only [encode] at ha
  split at ha
  · contradiction
  next q hq =>
    exact ⟨q,hq,by rw [← he,← (Action.act.inj ha).1]⟩

end RMW

end TruthMines.Interference
