module

public import TruthMines.SwapWait.Transport

/-!
# Deterministic wait-free protocols on swap-only objects

The step counter counts only steps of processes that have not
returned. The model puts no finiteness assumption on addresses,
object values or private states.
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

variable {P A S D W : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
  {k : ℕ}

inductive Op (A S D W : Type)
  | done (d : D)
  | silent (next : S)
  | swap (a : A) (post : W) (resume : W → S)

structure Protocol (P A S D W : Type) where
  initial : A → W
  start : P → D → S
  op : P → S → Op A S D W

structure History (P A S D W : Type) where
  input : P → D
  mem : A → W
  pc : P → S
  time : ℕ

namespace Protocol

variable (M : Protocol P A S D W)

def init (u : P → D) : History P A S D W := ⟨u,M.initial,fun i => M.start i (u i),0⟩

def step (i : P) (x : History P A S D W) : History P A S D W :=
  match M.op i (x.pc i) with
  | .done _ => x
  | .silent s => ⟨x.input,x.mem,update x.pc i s,x.time+1⟩
  | .swap a w f => ⟨x.input,update x.mem a w,update x.pc i (f (x.mem a)),x.time+1⟩

inductive Reach : History P A S D W → Prop
  | init (u : P → D) : Reach (M.init u)
  | step {x} (i : P) : Reach x → Reach (M.step i x)

def Returns (x : History P A S D W) (d : D) : Prop := ∃ i, M.op i (x.pc i) = .done d

def Safe (k : ℕ) : Prop :=
  ∀ x, M.Reach x → ∀ O : Finset D, (∀ d ∈ O, M.Returns x d) →
    O.card ≤ k ∧ ∀ d ∈ O, ∃ i, x.input i = d

def Bounded : Prop := ∃ N, ∀ x, M.Reach x → x.time ≤ N

omit [Fintype P] in
theorem other (i j : P) (x : History P A S D W) (ne : j ≠ i) :
    (M.step i x).pc j = x.pc j := by unfold step; split <;> simp [ne]

omit [Fintype P] in
theorem input (i : P) (x : History P A S D W) : (M.step i x).input = x.input := by
  unfold step; split <;> rfl

omit [Fintype P] in
theorem time (i : P) (x : History P A S D W) : x.time ≤ (M.step i x).time := by
  unfold step; split <;> simp

end Protocol

abbrev View (P A S D W : Type) := Set (History P A S D W)

def Fixed (U : View P A S D W) (i : P) : Prop := ∃ s, ∀ x ∈ U, x.pc i = s

def Go (M : Protocol P A S D W) (i : P) (U : View P A S D W) : Prop :=
  Fixed U i ∧ ∀ x ∈ U, ∀ d, M.op i (x.pc i) ≠ .done d

def Known (M : Protocol P A S D W) (U : View P A S D W) (d : D) : Prop :=
  ∀ x ∈ U, M.Returns x d

def Done (M : Protocol P A S D W) (U : View P A S D W) := ∃ d, Known M U d

def Sparse (U : View P A S D W) (b : ℕ) : Prop :=
  ∃ (I : Finset P) (J : Finset A), I.card + J.card ≤ b ∧
    (∀ i ∉ I, Fixed U i) ∧ (∀ a ∉ J, ∀ x ∈ U, ∀ y ∈ U, x.mem a = y.mem a)

def Sound (F : Frame X (History P A S D W)) (M : Protocol P A S D W) : Prop :=
  ∀ x, F.good x → (F.view x).Nonempty ∧ (∀ h ∈ F.view x, M.Reach h) ∧
    Sparse (F.view x) (2 * F.dim x)

variable {M : Protocol P A S D W} {i : P} {U T : View P A S D W}

omit [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem stable (M : Protocol P A S D W) (i : P) : Frame.Stable (Go M i) := by
  rintro s t sub ⟨⟨a,h⟩,g⟩
  exact ⟨⟨a,fun x hx => h _ (sub hx)⟩,fun x hx => g _ (sub hx)⟩

omit [Fintype P] in
theorem Go.tick (g : Go M i U) {x} (hx : x ∈ U) :
    (M.step i x).time = x.time + 1 := by
  unfold Protocol.step
  split
  next e => exact (g.2 x hx _ e).elim
  all_goals rfl

end TruthMines.SwapWait
