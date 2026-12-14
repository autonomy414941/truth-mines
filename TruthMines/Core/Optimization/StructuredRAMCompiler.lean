-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- lean/OAI/Optimization/LinearProgramming/{RAM/Execution,RAM/Code,RAM/Loops,RAM/Footprint,
-- RAM/Layout,RAM/CallMemory,RAM/Call,RAM/TapeBits,PrimalDual/Bits}.lean)
-- under the Apache License 2.0 (see TruthMines/Core/LICENSE-APACHE and TruthMines/Core/NOTICE).

module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Lemmas
public import TruthMines.Core.Optimization.OrderedFieldRAM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Ordered-Field RAM Assembler, Isolated Subroutine Inliner, and Rational Bit Calculus

Provides the reusable compiler and verification infrastructure for uniform `OrderedFieldRAM`
algorithms over arbitrary ordered fields `K` and `ℚ`:

1. **Invariant-Preserving Counted Executions and Code Placement (`Execution`, `CodeAt`)**:
   Composable multi-step transitions tracking a per-state invariant (such as `scalarBound B`) at
   every visited machine configuration, bridging bidirectionally with `OrderedFieldRAM.Trace`.
2. **Structured Imperative Blocks and Counted Loops (`Memory`, `Cond`, `Block`, `Block.Eval`,
   `Block.forRange`, `Block.forRowsCols`)**:
   Compiles structured sequences, branches, and loops to flat `List Instr` at any base `pc` with
   verified step counts and scalar invariants (`Block.Eval.compile_correct`,
   `Block.Eval.halted_trace`).
3. **Quantitative Register Window Footprints (`Instr.addressBudget`, `addressBudget`, `Footprint`,
   `trace_footprint`)**:
   Bounds every active register address and index value of a `k`-step trace linearly in `k`.
4. **Variable-Width Relocation and Even/Odd Isolated Subroutine Inlining (`Layout.assemble`,
   `Call.pack`, `Call.subroutine`, `Call.simulate_execution`, `Call.simulate_trace`)**:
   Inlines any compiled callee `Program` into the even register bank (`2 * r`) with at most a `2×`
   step overhead while preserving the caller's entire odd register bank (`2 * r + 1`), even across
   arbitrary indirect loads and stores by the callee.
5. **Reduced-Rational `ratBits` / `totalBits` and `polyBound` Envelope Calculus**:
   Linear bit-size bounds for negation, reciprocals, products, additions, and subtractions
   (`ratBits_neg`, `ratBits_inv_le`, `ratBits_mul_le`, `ratBits_add_le`, `ratBits_sub_le`), tape
   element/length bounds (`member_bits_le_totalBits`, `entry_count_le_totalBits`), and `polyBound`
   closure under monotonicity, sums, and polynomial composition.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Optimization.StructuredRAM

open TruthMines.Core.Optimization.OrderedFieldRAM

universe u

/-! ## Counted Invariant-Preserving Executions and Contiguous Code Windows -/

section Execution

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A counted `k`-step execution of `p` maintaining `safe` at both endpoints and every intermediate
machine state. -/
inductive Execution (p : Program) (safe : State K → Prop) : State K → Nat → State K → Prop where
  | done (s : State K) (hs : safe s) : Execution p safe s 0 s
  | next {s t z : State K} {k : Nat} (hs : safe s) (step_eq : step p s = some t)
      (rest : Execution p safe t k z) : Execution p safe s (k + 1) z

namespace Execution

variable {p : Program} {safe : State K → Prop} {s t z : State K} {k l : Nat}

theorem append (h : Execution p safe s k t) (g : Execution p safe t l z) :
    Execution p safe s (k + l) z := by
  induction h with
  | done _ _ => simpa using g
  | next hsafe hstep _ ih =>
    simpa only [Nat.succ_add] using Execution.next hsafe hstep (ih g)

theorem safe_start (h : Execution p safe s k t) : safe s := by
  cases h with
  | done _ hs => exact hs
  | next hs _ _ => exact hs

theorem safe_end (h : Execution p safe s k t) : safe t := by
  induction h with
  | done _ hs => exact hs
  | next _ _ _ ih => exact ih

theorem one (hs : safe s) (h : step p s = some t) (ht : safe t) :
    Execution p safe s 1 t :=
  .next hs h (.done t ht)

theorem weaken {Q : State K → Prop} (h : Execution p safe s k t) (hw : ∀ st, safe st → Q st) :
    Execution p Q s k t := by
  induction h with
  | done st hs => exact .done st (hw st hs)
  | next hs hstep _ ih => exact .next (hw _ hs) hstep ih

theorem of_trace {k : Nat} {trace : Fin (k + 1) → State K}
    (h : Trace p s k trace) (hs : ∀ i, safe (trace i)) :
    Execution p safe s k (trace (Fin.last k)) := by
  induction k generalizing s with
  | zero =>
    have hz : trace (Fin.last 0) = s := h.1
    rw [hz]
    exact .done s (h.1 ▸ hs 0)
  | succ k ih =>
    let tail : Fin (k + 1) → State K := fun i => trace i.succ
    have ht : Trace p (tail 0) k tail := ⟨rfl, fun i => h.2 i.succ⟩
    have first := h.2 0
    rw [show trace (0 : Fin (k + 1)).castSucc = s from h.1] at first
    exact .next (h.1 ▸ hs 0) first (ih ht (fun i => hs i.succ))

theorem to_trace (h : Execution p safe s k t) :
    ∃ trace : Fin (k + 1) → State K,
      Trace p s k trace ∧ trace (Fin.last k) = t ∧ ∀ i, safe (trace i) := by
  induction h with
  | done s hs => exact ⟨fun _ => s, ⟨rfl, Fin.elim0⟩, rfl, fun _ => hs⟩
  | @next s t z k hs hstep _ ih =>
    obtain ⟨tail, htail, hend, hsafe⟩ := ih
    let trace : Fin (k + 2) → State K := Fin.cases s tail
    refine ⟨trace, ⟨rfl, ?_⟩, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change step p s = some (tail 0)
        rw [htail.1]
        exact hstep
      · simpa [trace] using htail.2 j
    · change tail (Fin.last k) = z
      exact hend
    · exact Fin.cases hs hsafe

end Execution

end Execution

/-- `code` occupies a contiguous slice of `p` beginning at `pc`. -/
def CodeAt (p : Program) (pc : Nat) (code : List Instr) : Prop :=
  ∃ pre post : List Instr, pre.length = pc ∧ p = pre ++ code ++ post

namespace CodeAt

theorem whole (code : List Instr) : CodeAt code 0 code :=
  ⟨[], [], rfl, by simp⟩

theorem left {p pc a b} (h : CodeAt p pc (a ++ b)) : CodeAt p pc a := by
  obtain ⟨pre, post, hlen, rfl⟩ := h
  exact ⟨pre, b ++ post, hlen, by simp [List.append_assoc]⟩

theorem right {p pc a b} (h : CodeAt p pc (a ++ b)) : CodeAt p (pc + a.length) b := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ a, post, by simp, by simp [List.append_assoc]⟩

theorem head {p pc i rest} (h : CodeAt p pc (i :: rest)) : p[pc]? = some i := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp [List.append_assoc]

end CodeAt

/-! ## Structured Imperative Blocks and Counted Loops -/

structure Memory (K : Type*) where
  data : Nat → K
  index : Nat → Nat

def _root_.TruthMines.Core.Optimization.OrderedFieldRAM.State.memory {K : Type*} (s : State K) : Memory K := ⟨s.data, s.index⟩

def Memory.atPC {K : Type*} (m : Memory K) (pc : Nat) : State K := ⟨pc, m.data, m.index, none⟩

theorem Execution.halt_at {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {safe : State K → Prop} {m : Memory K} {pc tag : Nat}
    (hi : p[pc]? = some (.halt tag))
    (hs : safe (m.atPC pc)) (ht : safe ⟨pc, m.data, m.index, some tag⟩) :
    Execution p safe (m.atPC pc) 1 ⟨pc, m.data, m.index, some tag⟩ :=
  Execution.one hs (by simp [step, Memory.atPC, hi, execInstr]) ht

def Memory.putData {K : Type*} (m : Memory K) (dst : Nat) (x : K) : Memory K :=
  { m with data := Function.update m.data dst x }

def Memory.putIndex {K : Type*} (m : Memory K) (dst x : Nat) : Memory K :=
  { m with index := Function.update m.index dst x }

def Memory.AllData {K : Type*} (P : K → Prop) (m : Memory K) : Prop := ∀ j, P (m.data j)

theorem Memory.AllData.putData {K : Type*} {P : K → Prop} {m : Memory K}
    (hm : m.AllData P) (j : Nat) {x : K} (hx : P x) : (m.putData j x).AllData P := by
  intro k
  by_cases h : k = j
  · simpa [Memory.putData, h] using hx
  · simpa [Memory.putData, Function.update_of_ne h] using hm k

theorem Memory.AllData.putIndex {K : Type*} {P : K → Prop} {m : Memory K}
    (hm : m.AllData P) (j v : Nat) : (m.putIndex j v).AllData P := hm

@[simp] theorem Memory.putData_index {K : Type*} (m : Memory K) (dst : Nat) (x : K) :
    (m.putData dst x).index = m.index := rfl

@[simp] theorem Memory.putIndex_data {K : Type*} (m : Memory K) (dst val : Nat) :
    (m.putIndex dst val).data = m.data := rfl

@[simp] theorem Memory.putData_same {K : Type*} (m : Memory K) (dst : Nat) (x : K) :
    (m.putData dst x).data dst = x := Function.update_self ..

@[simp] theorem Memory.putData_ne {K : Type*} (m : Memory K) {k dst : Nat} (h : k ≠ dst) (x : K) :
    (m.putData dst x).data k = m.data k := Function.update_of_ne h ..

@[simp] theorem Memory.putIndex_same {K : Type*} (m : Memory K) (dst val : Nat) :
    (m.putIndex dst val).index dst = val := Function.update_self ..

@[simp] theorem Memory.putIndex_ne {K : Type*} (m : Memory K) {k dst : Nat} (h : k ≠ dst) (val : Nat) :
    (m.putIndex dst val).index k = m.index k := Function.update_of_ne h ..

inductive Cond where
  | scalarLT (left right : Nat)
  | addrLT (left right : Nat)
  deriving Repr

def Cond.test {K : Type*} [LT K] [DecidableLT K] (c : Cond) (m : Memory K) : Bool :=
  match c with
  | .scalarLT a b => decide (m.data a < m.data b)
  | .addrLT a b => decide (m.index a < m.index b)

def Cond.instr (c : Cond) (yes no : Nat) : Instr :=
  match c with
  | .scalarLT a b => .branchLT a b yes no
  | .addrLT a b => .branchAddrLT a b yes no

inductive Block where
  | skip
  | op (i : Instr)
  | seq (first next : Block)
  | branch (cond : Cond) (yes no : Block)
  | loop (cond : Cond) (body : Block)
  deriving Repr

namespace Block

def size : Block → Nat
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .branch _ a b => 1 + a.size + 1 + b.size
  | .loop _ a => 1 + a.size + 1

def compile : Block → Nat → List Instr
  | .skip, _ => []
  | .op i, _ => [i]
  | .seq a b, pc => a.compile pc ++ b.compile (pc + a.size)
  | .branch cond a b, pc =>
    let no := pc + 1 + a.size + 1
    [cond.instr (pc + 1) no] ++ a.compile (pc + 1) ++ [.jump (no + b.size)] ++ b.compile no
  | .loop cond a, pc =>
    [cond.instr (pc + 1) (pc + 1 + a.size + 1)] ++ a.compile (pc + 1) ++ [.jump pc]

@[simp] theorem length_compile (b : Block) (pc : Nat) : (b.compile pc).length = b.size := by
  induction b generalizing pc <;> simp_all [compile, size, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

def straight : List Instr → Block
  | [] => .skip
  | i :: rest => .seq (.op i) (straight rest)

@[simp] theorem size_straight (is : List Instr) : (straight is).size = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [straight, size, ih, Nat.add_comm]

def forRange (idx sizeReg : Nat) (body : Block) : Block :=
  .seq (.op (.addrConst idx 0)) (.loop (.addrLT idx sizeReg) (.seq body (.op (.incr idx idx))))

def forRowsCols (row rows col cols : Nat) (body : Block) : Block :=
  forRange row rows (forRange col cols body)

section Eval

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

inductive Eval (safe : Memory K → Prop) : Block → Memory K → Nat → Memory K → Prop where
  | skip {m} : safe m → Eval safe .skip m 0 m
  | op {i m n} : safe m → safe n →
      (∀ pc, execInstr i (m.atPC pc) = some (n.atPC (pc + 1))) → Eval safe (.op i) m 1 n
  | seq {a b m n z k l} : Eval safe a m k n → Eval safe b n l z → Eval safe (.seq a b) m (k + l) z
  | branchTrue {c a b m z k} : c.test m = true → Eval safe a m k z →
      Eval safe (.branch c a b) m (1 + k + 1) z
  | branchFalse {c a b m z k} : c.test m = false → Eval safe b m k z →
      Eval safe (.branch c a b) m (1 + k) z
  | loopFalse {c body m} : c.test m = false → safe m → Eval safe (.loop c body) m 1 m
  | loopTrue {c body m n z k l} : c.test m = true → Eval safe body m k n →
      Eval safe (.loop c body) n l z → Eval safe (.loop c body) m (1 + k + 1 + l) z

namespace Eval

variable {safe : Memory K → Prop} {b : Block} {m n : Memory K} {k : Nat}

theorem safe_start (h : Eval safe b m k n) : safe m := by induction h <;> assumption

theorem safe_end (h : Eval safe b m k n) : safe n := by induction h <;> assumption

theorem weaken {Q : Memory K → Prop} (h : Eval safe b m k n) (hw : ∀ s, safe s → Q s) :
    Eval Q b m k n := by
  induction h with
  | skip hs => exact .skip (hw _ hs)
  | op hs hn eff => exact .op (hw _ hs) (hw _ hn) eff
  | seq _ _ ia ib => exact .seq ia ib
  | branchTrue hc _ ia => exact .branchTrue hc ia
  | branchFalse hc _ ib => exact .branchFalse hc ib
  | loopFalse hc hs => exact .loopFalse hc (hw _ hs)
  | loopTrue hc _ _ ib il => exact .loopTrue hc ib il

private theorem cond_exec (c : Cond) (m : Memory K) (pc yes no : Nat) :
    execInstr (c.instr yes no) (m.atPC pc) = some (m.atPC (if c.test m then yes else no)) := by
  cases c with
  | scalarLT a b =>
    by_cases h : m.data a < m.data b <;> simp [Cond.instr, Cond.test, execInstr, Memory.atPC, h]
  | addrLT a b =>
    by_cases h : m.index a < m.index b <;> simp [Cond.instr, Cond.test, execInstr, Memory.atPC, h]

private theorem jump_exec (p : Program) (pc dst : Nat) (m : Memory K) (hs : safe m)
    (hi : p[pc]? = some (.jump dst)) :
    Execution p (fun s => safe s.memory) (m.atPC pc) 1 (m.atPC dst) :=
  .one hs (by simp [step, Memory.atPC, hi, execInstr]) hs

private theorem test_exec (p : Program) (c : Cond) (m : Memory K) (pc yes no : Nat)
    (hs : safe m) (hi : p[pc]? = some (c.instr yes no)) :
    Execution p (fun s => safe s.memory) (m.atPC pc) 1
      (m.atPC (if c.test m then yes else no)) := by
  apply Execution.one hs _ hs
  change (match (none : Option Nat), p[pc]? with
    | none, some i => execInstr i (m.atPC pc)
    | _, _ => none) = _
  rw [hi]
  exact cond_exec _ _ _ _ _

private theorem tail_at {p pc i xs} (h : CodeAt p pc (i :: xs)) : CodeAt p (pc + 1) xs :=
  CodeAt.right (a := [i]) h

private theorem branch_parts {p pc c a b} (h : CodeAt p pc (compile (.branch c a b) pc)) :
    let no := pc + 1 + a.size + 1
    p[pc]? = some (c.instr (pc + 1) no) ∧ CodeAt p (pc + 1) (a.compile (pc + 1)) ∧
      p[pc + 1 + a.size]? = some (.jump (no + b.size)) ∧ CodeAt p no (b.compile no) := by
  let no := pc + 1 + a.size + 1
  have whole : CodeAt p pc (c.instr (pc + 1) no ::
      (a.compile (pc + 1) ++ (.jump (no + b.size) :: b.compile no))) := by
    simpa [compile, no, List.append_assoc] using h
  have right := (tail_at whole).right
  rw [length_compile] at right
  exact ⟨whole.head, (tail_at whole).left, right.head, tail_at right⟩

private theorem loop_parts {p pc c a} (h : CodeAt p pc (compile (.loop c a) pc)) :
    p[pc]? = some (c.instr (pc + 1) (pc + 1 + a.size + 1)) ∧
      CodeAt p (pc + 1) (a.compile (pc + 1)) ∧ p[pc + 1 + a.size]? = some (.jump pc) := by
  have whole : CodeAt p pc (c.instr (pc + 1) (pc + 1 + a.size + 1) ::
      (a.compile (pc + 1) ++ [.jump pc])) := by
    simpa [compile, List.append_assoc] using h
  have right := (tail_at whole).right
  rw [length_compile] at right
  exact ⟨whole.head, (tail_at whole).left, right.head⟩

theorem compile_correct {p : Program} {pc : Nat} (h : Eval safe b m k n)
    (code : CodeAt p pc (b.compile pc)) :
    Execution p (fun s => safe s.memory) (m.atPC pc) k (n.atPC (pc + b.size)) := by
  induction h generalizing pc with
  | skip hs => exact .done _ hs
  | op hs hn effect =>
    have hi := code.head
    apply Execution.one hs _ hn
    change (match (none : Option Nat), p[pc]? with
      | none, some i => execInstr i _
      | _, _ => none) = _
    rw [hi]
    exact effect pc
  | @seq a b m n z k l _ _ ia ib =>
    have left := ia code.left
    have right := code.right
    rw [length_compile] at right
    simpa [size, Nat.add_assoc] using left.append (ib right)
  | @branchTrue c a b m z k ht ea ia =>
    obtain ⟨hi, hyes, hj, _⟩ := branch_parts code
    have first := test_exec p c m pc _ _ ea.safe_start hi
    simp [ht] at first
    have middle := ia hyes
    have last := jump_exec p _ _ z ea.safe_end hj
    simpa [size, Nat.add_assoc] using (first.append middle).append last
  | @branchFalse c a b m z k ht eb ib =>
    obtain ⟨hi, _, _, hno⟩ := branch_parts code
    have first := test_exec p c m pc _ _ eb.safe_start hi
    simp [ht] at first
    simpa [size, Nat.add_assoc] using first.append (ib hno)
  | @loopFalse c a m ht hs =>
    obtain ⟨hi, _, _⟩ := loop_parts code
    simpa [ht, size, Nat.add_assoc] using test_exec p c m pc _ _ hs hi
  | @loopTrue c a m n z k l ht ea _ ia il =>
    obtain ⟨hi, ha, hj⟩ := loop_parts code
    have first := test_exec p c m pc _ _ ea.safe_start hi
    simp [ht] at first
    have body := ia ha
    have back := jump_exec p _ _ n ea.safe_end hj
    exact ((first.append body).append back).append (il code)

theorem op_const (m : Memory K) (dst : Nat) (q : ℚ) (hs : safe m)
    (ht : safe (m.putData dst (q : K))) :
    Eval safe (.op (.const dst q)) m 1 (m.putData dst (q : K)) :=
  .op hs ht (fun _ => rfl)

theorem op_copy (m : Memory K) (dst src : Nat) (hs : safe m)
    (ht : safe (m.putData dst (m.data src))) :
    Eval safe (.op (.copy dst src)) m 1 (m.putData dst (m.data src)) :=
  .op hs ht (fun _ => rfl)

theorem op_add (m : Memory K) (dst x y : Nat) (hs : safe m)
    (ht : safe (m.putData dst (m.data x + m.data y))) :
    Eval safe (.op (.add dst x y)) m 1 (m.putData dst (m.data x + m.data y)) :=
  .op hs ht (fun _ => rfl)

theorem op_sub (m : Memory K) (dst x y : Nat) (hs : safe m)
    (ht : safe (m.putData dst (m.data x - m.data y))) :
    Eval safe (.op (.sub dst x y)) m 1 (m.putData dst (m.data x - m.data y)) :=
  .op hs ht (fun _ => rfl)

theorem op_mul (m : Memory K) (dst x y : Nat) (hs : safe m)
    (ht : safe (m.putData dst (m.data x * m.data y))) :
    Eval safe (.op (.mul dst x y)) m 1 (m.putData dst (m.data x * m.data y)) :=
  .op hs ht (fun _ => rfl)

theorem op_div (m : Memory K) (dst x y : Nat) (hy : m.data y ≠ 0) (hs : safe m)
    (ht : safe (m.putData dst (m.data x / m.data y))) :
    Eval safe (.op (.div dst x y)) m 1 (m.putData dst (m.data x / m.data y)) :=
  .op hs ht (fun _ => by simp [execInstr, Memory.atPC, State.putData, Memory.putData, hy])

theorem op_load (m : Memory K) (dst addr : Nat) (hs : safe m)
    (ht : safe (m.putData dst (m.data (m.index addr)))) :
    Eval safe (.op (.load dst addr)) m 1 (m.putData dst (m.data (m.index addr))) :=
  .op hs ht (fun _ => rfl)

theorem op_store (m : Memory K) (addr src : Nat) (hs : safe m)
    (ht : safe (m.putData (m.index addr) (m.data src))) :
    Eval safe (.op (.store addr src)) m 1 (m.putData (m.index addr) (m.data src)) :=
  .op hs ht (fun _ => rfl)

theorem op_addrConst (m : Memory K) (dst n : Nat) (hs : safe m)
    (ht : safe (m.putIndex dst n)) :
    Eval safe (.op (.addrConst dst n)) m 1 (m.putIndex dst n) :=
  .op hs ht (fun _ => rfl)

theorem op_addrCopy (m : Memory K) (dst src : Nat) (hs : safe m)
    (ht : safe (m.putIndex dst (m.index src))) :
    Eval safe (.op (.addrCopy dst src)) m 1 (m.putIndex dst (m.index src)) :=
  .op hs ht (fun _ => rfl)

theorem op_incr (m : Memory K) (dst src : Nat) (hs : safe m)
    (ht : safe (m.putIndex dst (m.index src + 1))) :
    Eval safe (.op (.incr dst src)) m 1 (m.putIndex dst (m.index src + 1)) :=
  .op hs ht (fun _ => rfl)

theorem op_decr (m : Memory K) (dst src : Nat) (hs : safe m)
    (ht : safe (m.putIndex dst (m.index src - 1))) :
    Eval safe (.op (.decr dst src)) m 1 (m.putIndex dst (m.index src - 1)) :=
  .op hs ht (fun _ => rfl)

theorem op_addrLoad (m : Memory K) (dst addr : Nat) (hs : safe m)
    (ht : safe (m.putIndex dst (m.index (m.index addr)))) :
    Eval safe (.op (.addrLoad dst addr)) m 1 (m.putIndex dst (m.index (m.index addr))) :=
  .op hs ht (fun _ => rfl)

theorem op_addrStore (m : Memory K) (addr src : Nat) (hs : safe m)
    (ht : safe (m.putIndex (m.index addr) (m.index src))) :
    Eval safe (.op (.addrStore addr src)) m 1 (m.putIndex (m.index addr) (m.index src)) :=
  .op hs ht (fun _ => rfl)

theorem loop_invariant {c : Cond} {body : Block} (I : Nat → Memory K → Prop)
    (m : Memory K) (n B : Nat) (hstart : I 0 m)
    (hbody : ∀ j < n, ∀ s, I j s → c.test s = true ∧
      ∃ t k, k ≤ B ∧ Eval safe body s k t ∧ I (j + 1) t)
    (hstop : ∀ t, I n t → c.test t = false ∧ safe t) :
    ∃ t k, k ≤ n * (B + 2) + 1 ∧ Eval safe (.loop c body) m k t ∧ I n t := by
  induction n generalizing I m with
  | zero =>
    obtain ⟨test, hs⟩ := hstop m hstart
    exact ⟨m, 1, by simp, Eval.loopFalse test hs, hstart⟩
  | succ n ih =>
    obtain ⟨test, t, k, hk, first, ht⟩ := hbody 0 (Nat.zero_lt_succ _) m hstart
    obtain ⟨z, l, hl, rest, hz⟩ := ih (fun j => I (j + 1)) t ht
      (fun j hj => hbody (j + 1) (Nat.succ_lt_succ hj)) hstop
    exact ⟨z, 1 + k + 1 + l, by rw [Nat.succ_mul]; omega, Eval.loopTrue test first rest, hz⟩

theorem forRange_invariant {body : Block} (idx sizeReg n B : Nat)
    (I : Nat → Memory K → Prop) (m : Memory K) (hs : safe m) (hi : I 0 (m.putIndex idx 0))
    (hI : ∀ j s, I j s → safe s ∧ s.index idx = j ∧ s.index sizeReg = n)
    (hb : ∀ j < n, ∀ s, I j s → ∃ t k, k ≤ B ∧ Eval safe body s k t ∧
      I (j + 1) (t.putIndex idx (t.index idx + 1))) :
    ∃ t k, k ≤ n * (B + 3) + 2 ∧ Eval safe (forRange idx sizeReg body) m k t ∧ I n t := by
  have init := op_addrConst m idx 0 hs (hI 0 _ hi).1
  obtain ⟨t, k, hk, loop, ht⟩ := loop_invariant (safe := safe) (c := .addrLT idx sizeReg)
    (body := .seq body (.op (.incr idx idx))) I (m.putIndex idx 0) n (B + 1) hi
    (by
      intro j hj s hij
      obtain ⟨_, hidx, hsize⟩ := hI j s hij
      obtain ⟨t, k, hk, run, hnext⟩ := hb j hj s hij
      refine ⟨by simp [Cond.test, hidx, hsize, hj], t.putIndex idx (t.index idx + 1), k + 1,
        Nat.succ_le_succ hk, run.seq ?_, hnext⟩
      exact op_incr t idx idx run.safe_end (hI _ _ hnext).1)
    (by
      intro t ht
      obtain ⟨safe', hidx, hsize⟩ := hI n t ht
      exact ⟨by simp [Cond.test, hidx, hsize], safe'⟩)
  change k ≤ n * (B + 3) + 1 at hk
  exact ⟨t, 1 + k, by omega, init.seq loop, ht⟩

theorem forRowsCols_invariant {body : Block} (row rows col cols N D B : Nat)
    (R : Nat → Memory K → Prop) (C : Nat → Nat → Memory K → Prop) (m : Memory K)
    (hs : safe m) (hi : R 0 (m.putIndex row 0))
    (hR : ∀ r s, R r s → safe s ∧ s.index row = r ∧ s.index rows = N)
    (hstartRow : ∀ r < N, ∀ s, R r s → C r 0 (s.putIndex col 0))
    (hC : ∀ r j s, C r j s → safe s ∧ s.index col = j ∧ s.index cols = D)
    (hcell : ∀ r < N, ∀ j < D, ∀ s, C r j s →
      ∃ t k, k ≤ B ∧ Eval safe body s k t ∧ C r (j + 1) (t.putIndex col (t.index col + 1)))
    (hendRow : ∀ r < N, ∀ t, C r D t → R (r + 1) (t.putIndex row (t.index row + 1))) :
    ∃ t k, k ≤ N * (D * (B + 3) + 5) + 2 ∧
      Eval safe (forRowsCols row rows col cols body) m k t ∧ R N t := by
  apply forRange_invariant row rows N (D * (B + 3) + 2) R m hs hi hR
  intro r hr s hrow
  obtain ⟨t, k, hk, run, hend⟩ := forRange_invariant col cols D B (C r) s (hR _ _ hrow).1
    (hstartRow r hr s hrow) (hC r) (hcell r hr)
  exact ⟨t, k, hk, run, hendRow r hr t hend⟩

end Eval

end Eval

end Block

/-! ## Variable-Width Relocation and Even/Odd Isolated Subroutine Inlining -/

namespace Layout

def addr (p : Program) (width : Instr → Nat) (base j : Nat) : Nat :=
  base + ((p.take j).map width).sum

@[simp] theorem addr_zero (p : Program) (width : Instr → Nat) (base : Nat) :
    addr p width base 0 = base := by
  simp [addr]

def assemble (p : Program) (width : Instr → Nat) (base : Nat)
    (emit : (Nat → Nat) → Instr → Program) : Program :=
  p.flatMap (emit (addr p width base))

private theorem block_length (width : Instr → Nat) (f : Instr → Program)
    (hw : ∀ i, (f i).length = width i) (code : Program) :
    (code.flatMap f).length = (code.map width).sum := by
  induction code with
  | nil => rfl
  | cons i t ih => simp [hw, ih]

theorem addr_succ {p : Program} {width : Instr → Nat} {base j : Nat} {i : Instr}
    (h : p[j]? = some i) : addr p width base (j + 1) = addr p width base j + width i := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold addr
  rw [List.take_succ_eq_append_getElem hj]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem assemble_length (p : Program) (width : Instr → Nat) (base : Nat)
    (emit : (Nat → Nat) → Instr → Program) (hw : ∀ a i, (emit a i).length = width i) :
    (assemble p width base emit).length = (p.map width).sum :=
  block_length width _ (hw _) p

theorem codeAt_emit {target p : Program} {width : Instr → Nat} {base j : Nat}
    {emit : (Nat → Nat) → Instr → Program} {i : Instr}
    (hw : ∀ a i, (emit a i).length = width i)
    (h : CodeAt target base (assemble p width base emit)) (hj : p[j]? = some i) :
    CodeAt target (addr p width base j) (emit (addr p width base) i) := by
  let f := emit (addr p width base)
  have hsplit : p = p.take j ++ i :: p.drop (j + 1) := by
    obtain ⟨hj', hi⟩ := List.getElem?_eq_some_iff.mp hj
    rw [← hi, ← List.drop_eq_getElem_cons hj', List.take_append_drop]
  obtain ⟨pre, post, hp, htarget⟩ := h
  refine ⟨pre ++ (p.take j).flatMap f, (p.drop (j + 1)).flatMap f ++ post, ?_, ?_⟩
  · rw [List.length_append, hp, block_length width f (hw _)]
    rfl
  · have hf := congrArg (List.flatMap f) hsplit
    simp only [List.flatMap_append, List.flatMap_cons] at hf
    change target = _ ++ f i ++ _
    change target = pre ++ p.flatMap f ++ post at htarget
    rw [htarget, hf]
    simp [List.append_assoc]

end Layout

namespace Call

def pack {K : Type*} (v frame : Memory K) : Memory K where
  data i := if i % 2 = 0 then v.data (i / 2) else frame.data (i / 2)
  index i := if i % 2 = 0 then 2 * v.index (i / 2) else frame.index (i / 2)

@[simp] theorem data_even {K : Type*} (v f : Memory K) (i : Nat) :
    (pack v f).data (2 * i) = v.data i := by
  simp [pack]

@[simp] theorem index_even {K : Type*} (v f : Memory K) (i : Nat) :
    (pack v f).index (2 * i) = 2 * v.index i := by
  simp [pack]

@[simp] theorem data_odd {K : Type*} (v f : Memory K) (i : Nat) :
    (pack v f).data (2 * i + 1) = f.data i := by
  simp [pack, show (2 * i + 1) / 2 = i by omega]

@[simp] theorem index_odd {K : Type*} (v f : Memory K) (i : Nat) :
    (pack v f).index (2 * i + 1) = f.index i := by
  simp [pack, show (2 * i + 1) / 2 = i by omega]

private theorem mem_ext {K : Type*} {m n : Memory K} (hd : ∀ j, m.data j = n.data j)
    (hi : ∀ j, m.index j = n.index j) : m = n := by
  cases m; cases n
  congr <;> funext j
  · exact hd j
  · exact hi j

private theorem even_odd_elim (P : Nat → Prop) (he : ∀ j, P (2 * j)) (ho : ∀ j, P (2 * j + 1))
    (i : Nat) : P i := by
  by_cases h : i % 2 = 0
  · exact (show 2 * (i / 2) = i by omega) ▸ he (i / 2)
  · exact (show 2 * (i / 2) + 1 = i by omega) ▸ ho (i / 2)

@[simp] theorem pack_write_data {K : Type*} (v f : Memory K) (i : Nat) (x : K) :
    (pack v f).putData (2 * i) x = pack (v.putData i x) f := by
  apply mem_ext
  · apply even_odd_elim
    · intro j
      by_cases h : j = i
      · subst j; simp [Memory.putData]
      · have h₂ : 2 * j ≠ 2 * i := by omega
        simp [Memory.putData, Function.update_of_ne, h, h₂]
    · intro j
      have h : 2 * j + 1 ≠ 2 * i := by omega
      simp [Memory.putData, Function.update_of_ne h]
  · exact even_odd_elim _ (fun j => by simp [Memory.putData]) (fun j => by simp [Memory.putData])

@[simp] theorem pack_write_index {K : Type*} (v f : Memory K) (i n : Nat) :
    (pack v f).putIndex (2 * i) (2 * n) = pack (v.putIndex i n) f := by
  apply mem_ext
  · exact even_odd_elim _ (fun j => by simp [Memory.putIndex]) (fun j => by simp [Memory.putIndex])
  · apply even_odd_elim
    · intro j
      by_cases h : j = i
      · subst j; simp [Memory.putIndex]
      · have h₂ : 2 * j ≠ 2 * i := by omega
        simp [Memory.putIndex, Function.update_of_ne, h, h₂]
    · intro j
      have h : 2 * j + 1 ≠ 2 * i := by omega
      simp [Memory.putIndex, Function.update_of_ne h]

/-- Extract the caller's odd register bank from a packed memory `m`. -/
def oddFrame {K : Type*} (m : Memory K) : Memory K where
  data i := m.data (2 * i + 1)
  index i := m.index (2 * i + 1)

theorem pack_oddFrame_eq {K : Type*} (v m : Memory K)
    (hdata : ∀ i, m.data (2 * i) = v.data i)
    (hindex : ∀ i, m.index (2 * i) = 2 * v.index i) :
    pack v (oddFrame m) = m := by
  apply mem_ext
  · exact even_odd_elim _ (fun j => by simp [hdata j]) (fun j => by simp [oddFrame])
  · exact even_odd_elim _ (fun j => by simp [hindex j]) (fun j => by simp [oddFrame])

theorem pack_allData {K : Type*} {P : K → Prop} (v f : Memory K)
    (hv : v.AllData P) (hf : f.AllData P) : (pack v f).AllData P :=
  even_odd_elim _ (fun j => by simpa using hv j) (fun j => by simpa using hf j)

theorem pack_scalar_bound (v f : Memory ℚ) (B : Nat)
    (hv : ∀ i, ratBits (v.data i) ≤ B) (hf : ∀ i, ratBits (f.data i) ≤ B) :
    ∀ i, ratBits ((pack v f).data i) ≤ B :=
  pack_allData (P := fun q => ratBits q ≤ B) v f hv hf

def width : Instr → Nat
  | .incr .. | .decr .. => 2
  | _ => 1

def emit (ret addr : Nat → Nat) : Instr → Program
  | .const d q => [.const (2 * d) q]
  | .copy d a => [.copy (2 * d) (2 * a)]
  | .add d a b => [.add (2 * d) (2 * a) (2 * b)]
  | .sub d a b => [.sub (2 * d) (2 * a) (2 * b)]
  | .mul d a b => [.mul (2 * d) (2 * a) (2 * b)]
  | .div d a b => [.div (2 * d) (2 * a) (2 * b)]
  | .load d a => [.load (2 * d) (2 * a)]
  | .store a d => [.store (2 * a) (2 * d)]
  | .addrConst d n => [.addrConst (2 * d) (2 * n)]
  | .addrCopy d a => [.addrCopy (2 * d) (2 * a)]
  | .incr d a => [.incr (2 * d) (2 * a), .incr (2 * d) (2 * d)]
  | .decr d a => [.decr (2 * d) (2 * a), .decr (2 * d) (2 * d)]
  | .addrLoad d a => [.addrLoad (2 * d) (2 * a)]
  | .addrStore a d => [.addrStore (2 * a) (2 * d)]
  | .branchLT a b y n => [.branchLT (2 * a) (2 * b) (addr y) (addr n)]
  | .branchAddrLT a b y n => [.branchAddrLT (2 * a) (2 * b) (addr y) (addr n)]
  | .jump j => [.jump (addr j)]
  | .halt tag => [.jump (ret tag)]

@[simp] theorem emit_length (ret addr : Nat → Nat) (i : Instr) :
    (emit ret addr i).length = width i := by
  cases i <;> rfl

theorem width_le_two (i : Instr) : width i ≤ 2 := by
  cases i <;> simp [width]

def position {K : Type*} (ret addr : Nat → Nat) (s : State K) : Nat :=
  match s.output with
  | none => addr s.pc
  | some tag => ret tag

def image {K : Type*} (f : Memory K) (ret addr : Nat → Nat) (s : State K) : State K :=
  (pack s.memory f).atPC (position ret addr s)

@[simp] private theorem at_memory {K : Type*} (m : Memory K) (j : Nat) : (m.atPC j).memory = m := rfl
@[simp] private theorem at_data {K : Type*} (m : Memory K) (j i : Nat) : (m.atPC j).data i = m.data i := rfl
@[simp] private theorem at_index {K : Type*} (m : Memory K) (j i : Nat) : (m.atPC j).index i = m.index i := rfl
@[simp] private theorem data_at {K : Type*} (m : Memory K) (j i : Nat) (x : K) :
    (m.atPC j).putData i x = (m.putData i x).atPC (j + 1) := rfl
@[simp] private theorem index_at {K : Type*} (m : Memory K) (j i n : Nat) :
    (m.atPC j).putIndex i n = (m.putIndex i n).atPC (j + 1) := rfl
@[simp] private theorem image_at {K : Type*} (m f : Memory K) (ret addr : Nat → Nat) (j : Nat) :
    image f ret addr (m.atPC j) = (pack m f).atPC (addr j) := rfl

private theorem step_at {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {pc : Nat} {i : Instr} (m : Memory K)
    (h : p[pc]? = some i) : step p (m.atPC pc) = execInstr i (m.atPC pc) := by
  simp [step, Memory.atPC, h]

private theorem putIndex_twice {K : Type*} (m : Memory K) (i a b : Nat) :
    (m.putIndex i a).putIndex i b = m.putIndex i b := by
  simp [Memory.putIndex, Function.update_idem]

private theorem simulate_instr {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {v f : Memory K} {pc : Nat}
    {t : State K} {op : Instr} {ret addr : Nat → Nat} {good : (Nat → K) → Prop}
    (src : execInstr op (v.atPC pc) = some t)
    (code : CodeAt p (addr pc) (emit ret addr op))
    (fall : addr (pc + 1) = addr pc + width op)
    (hs : good (pack v f).data) (ht : good (pack t.memory f).data) :
    Execution p (fun st => good st.data) ((pack v f).atPC (addr pc)) (width op)
      (image f ret addr t) := by
  cases op with
  | const d q | copy d q | add d q _ | sub d q _ | mul d q _ | load d q | store d q | addrConst d q | addrCopy d q | addrLoad d q | addrStore d q =>
    simp only [execInstr, data_at, index_at, at_data, at_index, Option.some.injEq] at src
    subst t
    apply Execution.one hs _ ht
    rw [step_at _ code.head]
    simp [execInstr, fall, width]
  | div d a b =>
    by_cases hz : v.data b = 0
    · simp [execInstr, hz] at src
    · simp [execInstr, hz] at src
      subst t
      apply Execution.one hs _ ht
      rw [step_at _ code.head]
      simp [execInstr, hz, fall, width]
  | incr d a =>
    simp only [execInstr, index_at, at_index, Option.some.injEq] at src
    subst t
    let m := pack v f
    let intermediate := m.putIndex (2 * d) (2 * v.index a + 1)
    have hi := code.head
    have second := (CodeAt.right (a := [.incr (2 * d) (2 * a)]) code).head
    simp only [List.length_singleton] at second
    have h1 : step p (m.atPC (addr pc)) = some (intermediate.atPC (addr pc + 1)) := by
      rw [step_at _ hi]
      simp [execInstr, m, intermediate]
    have h2 : step p (intermediate.atPC (addr pc + 1)) =
        some (image f ret addr ((v.putIndex d (v.index a + 1)).atPC (pc + 1))) := by
      rw [step_at _ second]
      simp only [execInstr, index_at, at_index, image_at]
      have at_d : intermediate.index (2 * d) = 2 * v.index a + 1 := Function.update_self ..
      rw [at_d]
      change some (((m.putIndex (2 * d) _).putIndex (2 * d) _).atPC _) = _
      rw [putIndex_twice, show 2 * v.index a + 1 + 1 = 2 * (v.index a + 1) by omega]
      simp [m, fall, width, Nat.add_assoc]
    exact .next hs h1 (.one (show good intermediate.data from hs) h2 ht)
  | decr d a =>
    simp only [execInstr, index_at, at_index, Option.some.injEq] at src
    subst t
    let m := pack v f
    let intermediate := m.putIndex (2 * d) (2 * v.index a - 1)
    have hi := code.head
    have second := (CodeAt.right (a := [.decr (2 * d) (2 * a)]) code).head
    simp only [List.length_singleton] at second
    have h1 : step p (m.atPC (addr pc)) = some (intermediate.atPC (addr pc + 1)) := by
      rw [step_at _ hi]
      simp [execInstr, m, intermediate]
    have h2 : step p (intermediate.atPC (addr pc + 1)) =
        some (image f ret addr ((v.putIndex d (v.index a - 1)).atPC (pc + 1))) := by
      rw [step_at _ second]
      simp only [execInstr, index_at, at_index, image_at]
      have at_d : intermediate.index (2 * d) = 2 * v.index a - 1 := Function.update_self ..
      rw [at_d]
      change some (((m.putIndex (2 * d) _).putIndex (2 * d) _).atPC _) = _
      rw [putIndex_twice, show 2 * v.index a - 1 - 1 = 2 * (v.index a - 1) by omega]
      simp [m, fall, width, Nat.add_assoc]
    exact .next hs h1 (.one (show good intermediate.data from hs) h2 ht)
  | branchLT a b y n =>
    by_cases test : v.data a < v.data b <;>
      simp [execInstr, test] at src <;> subst t <;> apply Execution.one hs _ ht <;>
      rw [step_at _ code.head] <;> simp [execInstr, test, image, position, OrderedFieldRAM.State.memory, Memory.atPC, pack]
  | branchAddrLT a b y n =>
    by_cases test : v.index a < v.index b <;>
      simp [execInstr, test] at src <;> subst t <;> apply Execution.one hs _ ht <;>
      rw [step_at _ code.head] <;> simp [execInstr, test, image, position, OrderedFieldRAM.State.memory, Memory.atPC, pack]
  | jump j | halt j =>
    simp [execInstr] at src
    subst t
    apply Execution.one hs _ ht
    rw [step_at _ code.head]
    rfl

/-- Relocate `original` to `base` running in the even register bank (`2 * r`) and jumping to
`ret tag` upon `.halt tag`. -/
def subroutine (original : Program) (base : Nat) (ret : Nat → Nat) : Program :=
  Layout.assemble original width base (emit ret)

@[simp] theorem subroutine_length (original : Program) (base : Nat) (ret : Nat → Nat) :
    (subroutine original base ret).length = (original.map width).sum :=
  Layout.assemble_length original width base (emit ret) (emit_length ret)

theorem simulate_execution {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {original target : Program} {base : Nat} {ret : Nat → Nat}
    {s t : State K} {k : Nat} {f : Memory K} {good : (Nat → K) → Prop}
    (code : CodeAt target base (subroutine original base ret))
    (h : Execution original (fun st => good (pack st.memory f).data) s k t) :
    ∃ l ≤ 2 * k, Execution target (fun st => good st.data)
      (image f ret (Layout.addr original width base) s) l
      (image f ret (Layout.addr original width base) t) := by
  induction h with
  | done x hx => exact ⟨0, by omega, .done _ hx⟩
  | @next x y z k hx hs hrest ih =>
    obtain ⟨l, hl, htail⟩ := ih
    have live : x.output = none := by
      cases h : x.output with
      | none => rfl
      | some tag => simp [step, h] at hs
    obtain ⟨op, hf, hex⟩ : ∃ i : Instr, original[x.pc]? = some i ∧
        execInstr i x = some y := by
      cases hf : original[x.pc]? with
      | none => simp [step, live, hf] at hs
      | some op => exact ⟨op, rfl, by simpa [step, live, hf] using hs⟩
    have rebuild : x.memory.atPC x.pc = x := by
      cases x with
      | mk pc ds idx out => simp_all [OrderedFieldRAM.State.memory, Memory.atPC]
    have src : execInstr op (x.memory.atPC x.pc) = some y := by rw [rebuild, hex]
    have part := Layout.codeAt_emit (emit_length ret) code hf
    have head := simulate_instr (ret := ret) src part (Layout.addr_succ hf) hx hrest.safe_start
    have hi : image f ret (Layout.addr original width base) x =
        (pack x.memory f).atPC (Layout.addr original width base x.pc) := by
      simp [image, position, live]
    refine ⟨width op + l, ?_, ?_⟩
    · have := width_le_two op; omega
    · rw [hi]; exact head.append htail

end Call

/-! ## Quantitative Register Window Footprints -/

section FootprintSection

/-- Upper bound on all direct register indices, jump targets, and address literals in `Instr`. -/
def _root_.TruthMines.Core.Optimization.OrderedFieldRAM.Instr.addressBudget : Instr → Nat
  | .const d _ => d
  | .copy d a | .load d a | .store d a | .addrConst d a | .addrCopy d a |
    .incr d a | .decr d a | .addrLoad d a | .addrStore d a => d + a
  | .add d a b | .sub d a b | .mul d a b | .div d a b => d + a + b
  | .branchLT a b y n | .branchAddrLT a b y n => a + b + y + n
  | .jump j | .halt j => j

/-- Static address budget of a compiled `OrderedFieldRAM.Program`. -/
def addressBudget (p : Program) : Nat := (p.map Instr.addressBudget).sum

/-- Every index value is at most `B` and both register banks vanish strictly above `B`. -/
structure Footprint {K : Type*} [Zero K] (B : Nat) (s : State K) : Prop where
  address : ∀ i, s.index i ≤ B
  data_zero : ∀ i, B < i → s.data i = 0
  index_zero : ∀ i, B < i → s.index i = 0

namespace Footprint

variable {K : Type*} [Zero K] {s : State K} {B C : Nat}

theorem mono (h : Footprint B s) (hBC : B ≤ C) : Footprint C s :=
  ⟨fun i => (h.address i).trans hBC, fun i hi => h.data_zero i (hBC.trans_lt hi),
    fun i hi => h.index_zero i (hBC.trans_lt hi)⟩

private theorem data_write (h : Footprint B s) {d : Nat} (hd : d ≤ B) (x : K) :
    Footprint B (s.putData d x) := by
  refine ⟨h.address, ?_, h.index_zero⟩
  intro j hj
  exact (Function.update_of_ne (by omega : j ≠ d) x s.data).trans (h.data_zero j hj)

private theorem index_write (h : Footprint B s) {d x : Nat} (hd : d ≤ B) (hx : x ≤ B) :
    Footprint B (s.putIndex d x) := by
  refine ⟨?_, h.data_zero, ?_⟩
  · intro i
    by_cases hi : i = d
    · subst i; simpa [State.putIndex] using hx
    · simpa [State.putIndex, Function.update_of_ne hi] using h.address i
  · intro i hi
    exact (Function.update_of_ne (by omega : i ≠ d) x s.index).trans (h.index_zero i hi)

theorem initial (dims : List Nat) (input : List K) (hi : input.length ≤ B)
    (hd : dims.length ≤ B) (hv : ∀ a ∈ dims, a ≤ B) : Footprint B (start dims input) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [start]
    cases e : dims[i]? with
    | none => exact Nat.zero_le _
    | some a => exact hv a (List.mem_of_getElem? e)
  · intro i h
    simp [start, List.getElem?_eq_none (by omega : input.length ≤ i)]
  · intro i h
    simp [start, List.getElem?_eq_none (by omega : dims.length ≤ i)]

end Footprint

private theorem instr_footprint {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {i : Instr} {s t : State K} {B : Nat}
    (h : Footprint B s) (hi : i.addressBudget ≤ B) (ht : execInstr i s = some t) :
    Footprint (B + 1) t := by
  have h' := h.mono (Nat.le_succ B)
  cases i with
  | const d q | copy d q | add d q _ | sub d q _ | mul d q _ | load d q =>
    simp only [execInstr, Option.some.injEq] at ht
    subst t
    apply h'.data_write
    simp only [Instr.addressBudget] at hi; omega
  | div d a b =>
    by_cases hb : s.data b = 0
    · simp [execInstr, hb] at ht
    · simp [execInstr, hb] at ht
      subst t
      apply h'.data_write
      simp only [Instr.addressBudget] at hi; omega
  | store a d =>
    simp only [execInstr, Option.some.injEq] at ht
    subst t
    exact h'.data_write (h'.address a) _
  | addrConst d n | addrCopy d n | incr d n | decr d n | addrLoad d n =>
    simp only [execInstr, Option.some.injEq] at ht
    subst t
    apply h'.index_write
    · simp only [Instr.addressBudget] at hi; omega
    · first | exact h'.address _ | exact Nat.succ_le_succ (h.address n) |
        exact (Nat.sub_le _ _).trans (h'.address n) | (simp only [Instr.addressBudget] at hi; omega)
  | addrStore a d =>
    simp only [execInstr, Option.some.injEq] at ht
    subst t
    exact h'.index_write (h'.address a) (h'.address d)
  | branchLT a b y n | branchAddrLT a b y n | jump _ | halt _ =>
    simp only [execInstr, Option.some.injEq] at ht
    subst t
    exact ⟨h'.address, h'.data_zero, h'.index_zero⟩

private theorem step_footprint {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {s t : State K} {B : Nat} (hp : addressBudget p ≤ B)
    (hs : Footprint B s) (ht : step p s = some t) : Footprint (B + 1) t := by
  cases he : s.output with
  | some tag => simp [step, he] at ht
  | none =>
    cases hi : p[s.pc]? with
    | none => simp [step, he, hi] at ht
    | some i =>
      have mem : i.addressBudget ∈ p.map Instr.addressBudget := List.mem_map.mpr
        ⟨i, List.mem_of_getElem? hi, rfl⟩
      have hsmall : i.addressBudget ≤ addressBudget p :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ mem
      exact instr_footprint hs (le_trans hsmall hp) (by simpa [step, he, hi] using ht)

theorem trace_footprint {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {s : State K} {B k : Nat} {t : Fin (k + 1) → State K}
    (hp : addressBudget p ≤ B) (hs : Footprint B s) (ht : Trace p s k t) (i : Fin (k + 1)) :
    Footprint (B + i.val) (t i) := by
  induction i using Fin.induction with
  | zero => simpa [ht.1] using hs
  | succ j ih =>
    exact step_footprint (hp.trans (Nat.le_add_right _ _)) ih (ht.2 j)

end FootprintSection

/-! ## Reusable Index Arithmetic and Even/Odd Register Frame Primitives -/

namespace Frame

section Helpers

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Add `index[addend]` into `index[dst]` using `tmp` as loop counter, leaving `data` untouched. -/
def addrAdd (dst addend tmp : Nat) : Block :=
  Block.forRange tmp addend (.op (.incr dst dst))

theorem addrAdd_correct {P : K → Prop} {dst addend tmp : Nat}
    (hdst_tmp : dst ≠ tmp) (hadd_tmp : addend ≠ tmp) (hdst_add : dst ≠ addend)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t k, k ≤ s.index addend * 4 + 2 ∧
      Block.Eval (Memory.AllData P) (addrAdd dst addend tmp) s k t ∧
      t.data = s.data ∧
      t.index dst = s.index dst + s.index addend ∧
      ∀ r, r ≠ dst → r ≠ tmp → t.index r = s.index r := by
  let I : Nat → Memory K → Prop := fun j m =>
    m.AllData P ∧ m.data = s.data ∧ m.index tmp = j ∧
      m.index dst = s.index dst + j ∧
      ∀ r, r ≠ dst → r ≠ tmp → m.index r = s.index r
  obtain ⟨t, k, hk, hrun, ht⟩ :=
    Block.Eval.forRange_invariant tmp addend (s.index addend) 1 I s hs
      ⟨hs, rfl, by simp, by simp [hdst_tmp], fun r _ h2 => by simp [h2]⟩
      (fun j m hm => ⟨hm.1, hm.2.2.1, hm.2.2.2.2 addend hdst_add.symm hadd_tmp⟩)
      (fun j _ m hm => by
        rcases hm with ⟨hmP, hdat, htmp, hdst, hoth⟩
        let m₁ := m.putIndex dst (m.index dst + 1)
        refine ⟨m₁, 1, le_rfl, Block.Eval.op_incr m dst dst hmP hmP, hmP, hdat, ?_, ?_, ?_⟩
        · simp [m₁, hdst_tmp.symm, htmp]
        · simp [m₁, hdst_tmp, hdst, Nat.add_assoc]
        · intro r hr1 hr2
          simp [m₁, hr1, hr2, hoth r hr1 hr2])
  exact ⟨t, k, hk, hrun, ht.2.1, ht.2.2.2.1, ht.2.2.2.2⟩

/-- Compute `index[dst] := 2 * index[src]` using `tmp` as loop counter, leaving `data` untouched. -/
def addrDouble (dst src tmp : Nat) : Block :=
  .seq (.op (.addrConst dst 0))
    (Block.forRange tmp src (.seq (.op (.incr dst dst)) (.op (.incr dst dst))))

theorem addrDouble_correct {P : K → Prop} {dst src tmp : Nat}
    (hdst_src : dst ≠ src) (hdst_tmp : dst ≠ tmp) (hsrc_tmp : src ≠ tmp)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t k, k ≤ s.index src * 5 + 3 ∧
      Block.Eval (Memory.AllData P) (addrDouble dst src tmp) s k t ∧
      t.data = s.data ∧
      t.index dst = 2 * s.index src ∧
      ∀ r, r ≠ dst → r ≠ tmp → t.index r = s.index r := by
  let s₀ := s.putIndex dst 0
  have h0 := Block.Eval.op_addrConst (safe := Memory.AllData P) s dst 0 hs hs
  let I : Nat → Memory K → Prop := fun j m =>
    m.AllData P ∧ m.data = s.data ∧ m.index tmp = j ∧
      m.index dst = 2 * j ∧
      ∀ r, r ≠ dst → r ≠ tmp → m.index r = s.index r
  obtain ⟨t, k, hk, hrun, ht⟩ :=
    Block.Eval.forRange_invariant tmp src (s.index src) 2 I s₀ hs
      ⟨hs, rfl, by simp, by simp [s₀, hdst_tmp], fun r hr1 hr2 => by simp [s₀, hr1, hr2]⟩
      (fun j m hm => ⟨hm.1, hm.2.2.1, hm.2.2.2.2 src hdst_src.symm hsrc_tmp⟩)
      (fun j _ m hm => by
        rcases hm with ⟨hmP, hdat, htmp, hdst, hoth⟩
        let m₁ := m.putIndex dst (m.index dst + 1)
        let m₂ := m₁.putIndex dst (m₁.index dst + 1)
        have e1 := Block.Eval.op_incr (safe := Memory.AllData P) m dst dst hmP hmP
        have e2 := Block.Eval.op_incr (safe := Memory.AllData P) m₁ dst dst hmP hmP
        refine ⟨m₂, 2, le_rfl, e1.seq e2, hmP, hdat, ?_, ?_, ?_⟩
        · simp [m₂, m₁, hdst_tmp.symm, htmp]
        · simp [m₂, m₁, hdst_tmp, hdst]; omega
        · intro r hr1 hr2
          simp [m₂, m₁, hr1, hr2, hoth r hr1 hr2])
  exact ⟨t, 1 + k, by omega, h0.seq hrun, ht.2.1, ht.2.2.2.1, ht.2.2.2.2⟩

/-- Compute `index[dst] := index[a] * index[b]` using `tmp1, tmp2` as loop counters. -/
def addrMul (dst a b tmp1 tmp2 : Nat) : Block :=
  .seq (.op (.addrConst dst 0))
    (Block.forRange tmp1 a (addrAdd dst b tmp2))

theorem addrMul_correct {P : K → Prop} {dst a b tmp1 tmp2 : Nat}
    (hdst_a : dst ≠ a) (hdst_b : dst ≠ b) (hdst_1 : dst ≠ tmp1) (hdst_2 : dst ≠ tmp2)
    (h1_a : tmp1 ≠ a) (h1_b : tmp1 ≠ b) (h1_2 : tmp1 ≠ tmp2)
    (h2_a : tmp2 ≠ a) (h2_b : tmp2 ≠ b)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t k, k ≤ s.index a * (s.index b * 4 + 5) + 3 ∧
      Block.Eval (Memory.AllData P) (addrMul dst a b tmp1 tmp2) s k t ∧
      t.data = s.data ∧
      t.index dst = s.index a * s.index b ∧
      ∀ r, r ≠ dst → r ≠ tmp1 → r ≠ tmp2 → t.index r = s.index r := by
  let s₀ := s.putIndex dst 0
  have h0 := Block.Eval.op_addrConst (safe := Memory.AllData P) s dst 0 hs hs
  let I : Nat → Memory K → Prop := fun j m =>
    m.AllData P ∧ m.data = s.data ∧ m.index tmp1 = j ∧
      m.index dst = j * s.index b ∧
      ∀ r, r ≠ dst → r ≠ tmp1 → r ≠ tmp2 → m.index r = s.index r
  obtain ⟨t, k, hk, hrun, ht⟩ :=
    Block.Eval.forRange_invariant tmp1 a (s.index a) (s.index b * 4 + 2) I s₀ hs
      ⟨hs, rfl, by simp, by simp [s₀, hdst_1],
        fun r hr1 hr2 _ => by simp [s₀, hr1, hr2]⟩
      (fun j m hm => ⟨hm.1, hm.2.2.1, hm.2.2.2.2 a hdst_a.symm h1_a.symm h2_a.symm⟩)
      (fun j _ m hm => by
        rcases hm with ⟨hmP, hdat, htmp1, hdst, hoth⟩
        have hb_eq : m.index b = s.index b := hoth b hdst_b.symm h1_b.symm h2_b.symm
        obtain ⟨t₁, k₁, hk₁, hadd, hdat₁, hdst₁, hoth₁⟩ :=
          addrAdd_correct hdst_2 h2_b.symm hdst_b m hmP
        rw [hb_eq] at hk₁ hdst₁
        have htmp1_eq : t₁.index tmp1 = j := (hoth₁ tmp1 hdst_1.symm h1_2).trans htmp1
        refine ⟨t₁, k₁, hk₁, hadd, hadd.safe_end, hdat₁.trans hdat, ?_, ?_, ?_⟩
        · simp [htmp1_eq]
        · simp [hdst_1, hdst₁, hdst, Nat.succ_mul]
        · intro r hr1 hr2 hr3
          simp [hr2, (hoth₁ r hr1 hr3).trans (hoth r hr1 hr2 hr3)])
  change k ≤ s.index a * (s.index b * 4 + 5) + 2 at hk
  exact ⟨t, 1 + k, by omega, h0.seq hrun, ht.2.1, ht.2.2.2.1, ht.2.2.2.2⟩

/-- Compute `index[dst] := (index[base]) ^ e` for a compile-time exponent `e : Nat`. -/
def addrPowConst : Nat → (dst base acc tmp1 tmp2 : Nat) → Block
  | 0, dst, _, _, _, _ => .op (.addrConst dst 1)
  | e + 1, dst, base, acc, tmp1, tmp2 =>
    .seq (addrPowConst e dst base acc tmp1 tmp2)
      (.seq (.op (.addrCopy acc dst)) (addrMul dst acc base tmp1 tmp2))

theorem addrPowConst_correct {P : K → Prop} (e : Nat) {dst base acc tmp1 tmp2 : Nat}
    (hdb : dst ≠ base) (hda : dst ≠ acc) (hd1 : dst ≠ tmp1) (hd2 : dst ≠ tmp2)
    (hba : base ≠ acc) (hb1 : base ≠ tmp1) (hb2 : base ≠ tmp2)
    (ha1 : acc ≠ tmp1) (ha2 : acc ≠ tmp2) (h12 : tmp1 ≠ tmp2)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t k, k ≤ (e + 1) * ((s.index base + 1) ^ (e + 1) * 9 + 5) ∧
      Block.Eval (Memory.AllData P) (addrPowConst e dst base acc tmp1 tmp2) s k t ∧
      t.data = s.data ∧
      t.index dst = (s.index base) ^ e ∧
      ∀ r, r ≠ dst → r ≠ acc → r ≠ tmp1 → r ≠ tmp2 → t.index r = s.index r := by
  induction e with
  | zero =>
    refine ⟨s.putIndex dst 1, 1, ?_,
      Block.Eval.op_addrConst s dst 1 hs hs, rfl, by simp,
      fun r hr _ _ _ => by simp [hr]⟩
    rw [pow_one]
    omega
  | succ e ih =>
    obtain ⟨m₁, k₁, hk₁, hrun₁, hdat₁, hdst₁, hoth₁⟩ := ih
    let m₂ := m₁.putIndex acc (m₁.index dst)
    have hcopy := Block.Eval.op_addrCopy (safe := Memory.AllData P) m₁ acc dst
      hrun₁.safe_end hrun₁.safe_end
    have hbase₂ : m₂.index base = s.index base := by
      simp [m₂, hba, hoth₁ base hdb.symm hba hb1 hb2]
    have hacc₂ : m₂.index acc = (s.index base) ^ e := by
      simp [m₂, hdst₁]
    obtain ⟨t, k₂, hk₂, hmul, hdat₂, hdst₂, hoth₂⟩ :=
      addrMul_correct hda hdb hd1 hd2 ha1.symm hb1.symm h12 ha2.symm hb2.symm m₂ hrun₁.safe_end
    rw [hacc₂, hbase₂] at hk₂ hdst₂
    have hB1 : 1 ≤ s.index base + 1 := by omega
    have hpow_mono : (s.index base + 1) ^ (e + 1) ≤ (s.index base + 1) ^ (e + 2) :=
      Nat.pow_le_pow_right hB1 (by omega)
    have hk₁' : k₁ ≤ (e + 1) * ((s.index base + 1) ^ (e + 2) * 9 + 5) :=
      hk₁.trans (Nat.mul_le_mul_left (e + 1) (by omega))
    have hbe_le : (s.index base) ^ e ≤ (s.index base + 1) ^ e :=
      Nat.pow_le_pow_left (by omega) e
    have hb_factor : s.index base * 4 + 5 ≤ (s.index base + 1) * 9 := by omega
    have hk₂' : 1 + k₂ ≤ (s.index base + 1) ^ (e + 2) * 9 + 5 := by
      have hprod : (s.index base) ^ e * (s.index base * 4 + 5) ≤
          (s.index base + 1) ^ (e + 1) * 9 := by
        calc
          (s.index base) ^ e * (s.index base * 4 + 5)
            ≤ (s.index base + 1) ^ e * ((s.index base + 1) * 9) :=
              Nat.mul_le_mul hbe_le hb_factor
          _ = (s.index base + 1) ^ (e + 1) * 9 := by rw [pow_succ, Nat.mul_assoc]
      omega
    have htot : k₁ + (1 + k₂) ≤ (e + 1 + 1) * ((s.index base + 1) ^ (e + 2) * 9 + 5) := by
      calc
        k₁ + (1 + k₂)
          ≤ (e + 1) * ((s.index base + 1) ^ (e + 2) * 9 + 5) +
              ((s.index base + 1) ^ (e + 2) * 9 + 5) :=
            Nat.add_le_add hk₁' hk₂'
        _ = (e + 1 + 1) * ((s.index base + 1) ^ (e + 2) * 9 + 5) := by ring
    refine ⟨t, k₁ + (1 + k₂), htot, hrun₁.seq (hcopy.seq hmul),
      hdat₂.trans hdat₁, by simpa [pow_succ] using hdst₂, ?_⟩
    intro r hr1 hr2 hr3 hr4
    rw [hoth₂ r hr1 hr3 hr4]
    simp [m₂, hr2, hoth₁ r hr1 hr2 hr3 hr4]

private theorem eval_straight_one {safe : Memory K → Prop} {i : Instr} {m n : Memory K}
    (h1 : Block.Eval safe (.op i) m 1 n) :
    Block.Eval safe (Block.straight [i]) m 1 n :=
  h1.seq (.skip h1.safe_end)

private theorem eval_straight_cons {safe : Memory K → Prop} {i : Instr} {is : List Instr}
    {m n z : Memory K} {k : Nat}
    (h1 : Block.Eval safe (.op i) m 1 n) (h2 : Block.Eval safe (Block.straight is) n k z) :
    Block.Eval safe (Block.straight (i :: is)) m (1 + k) z :=
  h1.seq h2

/-- Zero both `data[2 * j]` and `index[2 * j]` for all `0 ≤ j < index[countReg]` using odd
registers `3` (`= 0`), `5` (loop counter), and `7` (even pointer), leaving all odd data registers
(except `data[3] := 0`) and all odd index registers outside `{3, 5, 7}` untouched. -/
def clearEvenBank (countReg : Nat) : Block :=
  .seq (.op (.const 3 0))
    (.seq (.op (.addrConst 3 0))
      (.seq (.op (.addrConst 7 0))
        (Block.forRange 5 countReg
          (Block.straight [.store 7 3, .addrStore 7 3, .incr 7 7, .incr 7 7]))))

theorem clearEvenBank_correct {P : K → Prop} {countReg : Nat}
    (hodd : countReg % 2 = 1) (h3 : countReg ≠ 3) (h5 : countReg ≠ 5) (h7 : countReg ≠ 7)
    (s : Memory K) (hP0 : P 0) (hs : s.AllData P) :
    ∃ t k, k ≤ s.index countReg * 7 + 5 ∧
      Block.Eval (Memory.AllData P) (clearEvenBank countReg) s k t ∧
      t.data 3 = 0 ∧
      t.index 3 = 0 ∧
      (∀ j < s.index countReg, t.data (2 * j) = 0 ∧ t.index (2 * j) = 0) ∧
      (∀ j ≥ s.index countReg, t.data (2 * j) = s.data (2 * j) ∧ t.index (2 * j) = s.index (2 * j)) ∧
      (∀ j, 2 * j + 1 ≠ 3 → t.data (2 * j + 1) = s.data (2 * j + 1)) ∧
      (∀ r, r % 2 = 1 → r ≠ 3 → r ≠ 5 → r ≠ 7 → t.index r = s.index r) := by
  let n := s.index countReg
  let s₁ := s.putData 3 (0 : K)
  have hs₁P : s₁.AllData P := hs.putData 3 hP0
  have e1 : Block.Eval (Memory.AllData P) (.op (.const 3 0)) s 1 s₁ := by
    simpa [s₁] using Block.Eval.op_const (safe := Memory.AllData P) s 3 0 hs (by simpa using hs₁P)
  let s₂ := s₁.putIndex 3 0
  have e2 := Block.Eval.op_addrConst (safe := Memory.AllData P) s₁ 3 0 hs₁P hs₁P
  let s₃ := s₂.putIndex 7 0
  have e3 := Block.Eval.op_addrConst (safe := Memory.AllData P) s₂ 7 0 hs₁P hs₁P
  let I : Nat → Memory K → Prop := fun j m =>
    m.AllData P ∧ m.data 3 = 0 ∧ m.index 3 = 0 ∧ m.index 5 = j ∧ m.index 7 = 2 * j ∧
      (∀ a < j, m.data (2 * a) = 0 ∧ m.index (2 * a) = 0) ∧
      (∀ a ≥ j, m.data (2 * a) = s.data (2 * a) ∧ m.index (2 * a) = s.index (2 * a)) ∧
      (∀ a, 2 * a + 1 ≠ 3 → m.data (2 * a + 1) = s.data (2 * a + 1)) ∧
      (∀ r, r % 2 = 1 → r ≠ 3 → r ≠ 5 → r ≠ 7 → m.index r = s.index r)
  obtain ⟨t, k, hk, hloop, ht⟩ :=
    Block.Eval.forRange_invariant 5 countReg n 4 I s₃ hs₁P
      ⟨hs₁P, rfl, by simp [s₃, s₂], by simp, by simp [s₃],
        fun _ ha => False.elim (Nat.not_lt_zero _ ha),
        fun a _ => ⟨by simp [s₃, s₂, s₁, show 2 * a ≠ 3 by omega],
          by simp [s₃, s₂, s₁, show 2 * a ≠ 3 by omega, show 2 * a ≠ 5 by omega,
            show 2 * a ≠ 7 by omega]⟩,
        fun a ha => by simp [s₃, s₂, s₁, ha],
        fun r _ hr3 hr5 hr7 => by simp [s₃, s₂, s₁, hr3, hr5, hr7]⟩
      (fun j m hm => ⟨hm.1, hm.2.2.2.1, hm.2.2.2.2.2.2.2.2 countReg hodd h3 h5 h7⟩)
      (fun j _ m hm => by
        rcases hm with ⟨hmP, hd3, hi3, hi5, hi7, hlt, hge, hoddD, hoddI⟩
        let m₁ := m.putData (2 * j) (m.data 3)
        have hm₁P : m₁.AllData P := hmP.putData (2 * j) (hmP 3)
        have b1 : Block.Eval (Memory.AllData P) (.op (.store 7 3)) m 1 m₁ := by
          simpa [m₁, hi7] using Block.Eval.op_store m 7 3 hmP (by simpa [hi7] using hm₁P)
        let m₂ := m₁.putIndex (2 * j) (m₁.index 3)
        have b2 : Block.Eval (Memory.AllData P) (.op (.addrStore 7 3)) m₁ 1 m₂ := by
          have hi7₁ : m₁.index 7 = 2 * j := hi7
          simpa [m₂, hi7₁] using Block.Eval.op_addrStore m₁ 7 3 hm₁P hm₁P
        have hm₂_i7 : m₂.index 7 = 2 * j := by
          dsimp [m₂, m₁]
          rw [Memory.putIndex_ne _ (by omega : (7 : Nat) ≠ 2 * j), Memory.putData_index, hi7]
        let m₃ := m₂.putIndex 7 (2 * j + 1)
        have b3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₂ 1 m₃ := by
          simpa [m₃, hm₂_i7] using Block.Eval.op_incr m₂ 7 7 hm₁P hm₁P
        have hm₃_i7 : m₃.index 7 = 2 * j + 1 := by simp [m₃]
        let m₄ := m₃.putIndex 7 (2 * j + 2)
        have b4 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₃ 1 m₄ := by
          simpa [m₄, hm₃_i7] using Block.Eval.op_incr m₃ 7 7 hm₁P hm₁P
        have hbody : Block.Eval (Memory.AllData P)
            (Block.straight [.store 7 3, .addrStore 7 3, .incr 7 7, .incr 7 7]) m 4 m₄ :=
          eval_straight_cons b1 (eval_straight_cons b2 (eval_straight_cons b3
            (eval_straight_one b4)))
        have hi5₄ : m₄.index 5 = j := by
          dsimp [m₄, m₃, m₂, m₁]
          rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
            Memory.putIndex_ne _ (by omega : (5 : Nat) ≠ 2 * j), Memory.putData_index, hi5]
        refine ⟨m₄, 4, le_rfl, hbody, hm₁P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [m₄, m₃, m₂, m₁, Memory.putIndex]
          rw [Memory.putData_ne _ (by omega : (3 : Nat) ≠ 2 * j), hd3]
        · dsimp [m₄, m₃, m₂, m₁]
          rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
            Memory.putIndex_ne _ (by decide),
            Memory.putIndex_ne _ (by omega : (3 : Nat) ≠ 2 * j), Memory.putData_index, hi3]
        · simp [hi5₄]
        · rw [Memory.putIndex_ne _ (by decide)]; simp [m₄]; omega
        · intro a ha
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt_a | rfl
          · have hne : 2 * a ≠ 2 * j := by omega
            refine ⟨?_, ?_⟩
            · dsimp [m₄, m₃, m₂, m₁, Memory.putIndex]
              rw [Memory.putData_ne _ hne, (hlt a hlt_a).1]
            · dsimp [m₄, m₃, m₂, m₁]
              rw [Memory.putIndex_ne _ (by omega : 2 * a ≠ 5),
                Memory.putIndex_ne _ (by omega : 2 * a ≠ 7),
                Memory.putIndex_ne _ (by omega : 2 * a ≠ 7),
                Memory.putIndex_ne _ hne, Memory.putData_index, (hlt a hlt_a).2]
          · refine ⟨?_, ?_⟩
            · dsimp [m₄, m₃, m₂, m₁, Memory.putIndex]
              simp only [Memory.putData_same, hd3]
            · dsimp [m₄, m₃, m₂, m₁]
              rw [Memory.putIndex_ne _ (by omega : 2 * a ≠ 5),
                Memory.putIndex_ne _ (by omega : 2 * a ≠ 7),
                Memory.putIndex_ne _ (by omega : 2 * a ≠ 7),
                Memory.putIndex_same, hi3]
        · intro a ha
          have hne : 2 * a ≠ 2 * j := by omega
          refine ⟨?_, ?_⟩
          · dsimp [m₄, m₃, m₂, m₁, Memory.putIndex]
            rw [Memory.putData_ne _ hne, (hge a (by omega)).1]
          · dsimp [m₄, m₃, m₂, m₁]
            rw [Memory.putIndex_ne _ (by omega : 2 * a ≠ 5),
              Memory.putIndex_ne _ (by omega : 2 * a ≠ 7),
              Memory.putIndex_ne _ (by omega : 2 * a ≠ 7),
              Memory.putIndex_ne _ hne, Memory.putData_index, (hge a (by omega)).2]
        · intro a ha
          dsimp [m₄, m₃, m₂, m₁, Memory.putIndex]
          rw [Memory.putData_ne _ (by omega : 2 * a + 1 ≠ 2 * j), hoddD a ha]
        · intro r hr_odd hr3 hr5 hr7
          dsimp [m₄, m₃, m₂, m₁]
          rw [Memory.putIndex_ne _ hr5, Memory.putIndex_ne _ hr7, Memory.putIndex_ne _ hr7,
            Memory.putIndex_ne _ (by omega : r ≠ 2 * j), Memory.putData_index,
            hoddI r hr_odd hr3 hr5 hr7])
  refine ⟨t, 1 + (1 + (1 + k)), by omega, e1.seq (e2.seq (e3.seq hloop)),
    ht.2.1, ht.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Save `data[0 .. L₀ - 1]` (`L₀ = index[lenReg]`) into strided odd slots
`data[baseOdd + 2 * j]` (`baseOdd = index[baseReg]`, requiring `L₀ + 4 ≤ baseOdd`), while setting
`data[3] := 0` and preserving `Memory.AllData P`. -/
def saveTapeToOddBank (lenReg baseReg : Nat) : Block :=
  .seq (.op (.addrCopy 7 baseReg))
    (.seq (Block.straight [.store 7 0, .incr 7 7, .incr 7 7])
      (.seq (Block.straight [.store 7 1, .incr 7 7, .incr 7 7])
        (.seq (Block.straight [.store 7 2, .incr 7 7, .incr 7 7])
          (.seq (Block.straight [.store 7 3, .incr 7 7, .incr 7 7])
            (.seq (Block.straight [.const 3 0, .addrConst 5 4])
              (Block.loop (.addrLT 5 lenReg)
                (Block.straight [.load 1 5, .store 7 1, .incr 5 5, .incr 7 7, .incr 7 7])))))))

theorem saveTapeToOddBank_correct {P : K → Prop} {lenReg baseReg : Nat}
    (hlen5 : lenReg ≠ 5) (hlen7 : lenReg ≠ 7)
    (_hbase5 : baseReg ≠ 5) (_hbase7 : baseReg ≠ 7)
    (s : Memory K) (hgap : s.index lenReg + 4 ≤ s.index baseReg)
    (hP0 : P 0) (hs : s.AllData P) :
    ∃ t k, k ≤ s.index lenReg * 7 + 16 ∧
      Block.Eval (Memory.AllData P) (saveTapeToOddBank lenReg baseReg) s k t ∧
      t.data 3 = 0 ∧
      (∀ j < s.index lenReg, t.data (s.index baseReg + 2 * j) = s.data j) ∧
      (∀ i, s.index baseReg + 2 * (s.index lenReg + 4) ≤ i → t.data i = s.data i) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → t.index r = s.index r) := by
  let L₀ := s.index lenReg
  let B := s.index baseReg
  have hB4 : 4 ≤ B := by dsimp [B, L₀] at *; omega
  let p0 := s.putIndex 7 B
  have ep0 := Block.Eval.op_addrCopy (safe := Memory.AllData P) s 7 baseReg hs hs
  let p1 := ((p0.putData B (s.data 0)).putIndex 7 (B + 1)).putIndex 7 (B + 2)
  have hp1P : (p0.putData B (s.data 0)).AllData P := hs.putData B (hs 0)
  have ep1 : Block.Eval (Memory.AllData P)
      (Block.straight [.store 7 0, .incr 7 7, .incr 7 7]) p0 3 p1 := by
    have a1 : Block.Eval (Memory.AllData P) (.op (.store 7 0)) p0 1 (p0.putData B (s.data 0)) := by
      simpa [p0] using Block.Eval.op_store p0 7 0 hs (by simpa [p0] using hp1P)
    have a2 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) (p0.putData B (s.data 0)) 1
        ((p0.putData B (s.data 0)).putIndex 7 (B + 1)) := by
      simpa [p0] using Block.Eval.op_incr (p0.putData B (s.data 0)) 7 7 hp1P hp1P
    have a3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7))
        ((p0.putData B (s.data 0)).putIndex 7 (B + 1)) 1 p1 := by
      simpa [p1] using
        Block.Eval.op_incr ((p0.putData B (s.data 0)).putIndex 7 (B + 1)) 7 7 hp1P hp1P
    exact eval_straight_cons a1 (eval_straight_cons a2 (eval_straight_one a3))
  have hp1_d1 : p1.data 1 = s.data 1 := by
    dsimp [p1, p0, Memory.putIndex]
    rw [Memory.putData_ne _ (by omega : (1 : Nat) ≠ B)]
  let p2 := ((p1.putData (B + 2) (s.data 1)).putIndex 7 (B + 3)).putIndex 7 (B + 4)
  have hp2P : (p1.putData (B + 2) (s.data 1)).AllData P := hp1P.putData (B + 2) (hs 1)
  have ep2 : Block.Eval (Memory.AllData P)
      (Block.straight [.store 7 1, .incr 7 7, .incr 7 7]) p1 3 p2 := by
    have hi : p1.index 7 = B + 2 := by simp [p1]
    have a1 : Block.Eval (Memory.AllData P) (.op (.store 7 1)) p1 1 (p1.putData (B + 2) (s.data 1)) := by
      simpa [hi, hp1_d1] using Block.Eval.op_store p1 7 1 hp1P (by simpa [hi, hp1_d1] using hp2P)
    have a2 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) (p1.putData (B + 2) (s.data 1)) 1
        ((p1.putData (B + 2) (s.data 1)).putIndex 7 (B + 3)) := by
      simpa [hi] using Block.Eval.op_incr (p1.putData (B + 2) (s.data 1)) 7 7 hp2P hp2P
    have a3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7))
        ((p1.putData (B + 2) (s.data 1)).putIndex 7 (B + 3)) 1 p2 := by
      simpa [p2] using
        Block.Eval.op_incr ((p1.putData (B + 2) (s.data 1)).putIndex 7 (B + 3)) 7 7 hp2P hp2P
    exact eval_straight_cons a1 (eval_straight_cons a2 (eval_straight_one a3))
  have hp2_d2 : p2.data 2 = s.data 2 := by
    dsimp [p2, p1, p0, Memory.putIndex]
    rw [Memory.putData_ne _ (by omega : (2 : Nat) ≠ B + 2),
      Memory.putData_ne _ (by omega : (2 : Nat) ≠ B)]
  let p3 := ((p2.putData (B + 4) (s.data 2)).putIndex 7 (B + 5)).putIndex 7 (B + 6)
  have hp3P : (p2.putData (B + 4) (s.data 2)).AllData P := hp2P.putData (B + 4) (hs 2)
  have ep3 : Block.Eval (Memory.AllData P)
      (Block.straight [.store 7 2, .incr 7 7, .incr 7 7]) p2 3 p3 := by
    have hi : p2.index 7 = B + 4 := by simp [p2]
    have a1 : Block.Eval (Memory.AllData P) (.op (.store 7 2)) p2 1 (p2.putData (B + 4) (s.data 2)) := by
      simpa [hi, hp2_d2] using Block.Eval.op_store p2 7 2 hp2P (by simpa [hi, hp2_d2] using hp3P)
    have a2 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) (p2.putData (B + 4) (s.data 2)) 1
        ((p2.putData (B + 4) (s.data 2)).putIndex 7 (B + 5)) := by
      simpa [hi] using Block.Eval.op_incr (p2.putData (B + 4) (s.data 2)) 7 7 hp3P hp3P
    have a3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7))
        ((p2.putData (B + 4) (s.data 2)).putIndex 7 (B + 5)) 1 p3 := by
      simpa [p3] using
        Block.Eval.op_incr ((p2.putData (B + 4) (s.data 2)).putIndex 7 (B + 5)) 7 7 hp3P hp3P
    exact eval_straight_cons a1 (eval_straight_cons a2 (eval_straight_one a3))
  have hp3_d3 : p3.data 3 = s.data 3 := by
    dsimp [p3, p2, p1, p0, Memory.putIndex]
    rw [Memory.putData_ne _ (by omega : (3 : Nat) ≠ B + 4),
      Memory.putData_ne _ (by omega : (3 : Nat) ≠ B + 2),
      Memory.putData_ne _ (by omega : (3 : Nat) ≠ B)]
  let p4 := ((p3.putData (B + 6) (s.data 3)).putIndex 7 (B + 7)).putIndex 7 (B + 8)
  have hp4P : (p3.putData (B + 6) (s.data 3)).AllData P := hp3P.putData (B + 6) (hs 3)
  have ep4 : Block.Eval (Memory.AllData P)
      (Block.straight [.store 7 3, .incr 7 7, .incr 7 7]) p3 3 p4 := by
    have hi : p3.index 7 = B + 6 := by simp [p3]
    have a1 : Block.Eval (Memory.AllData P) (.op (.store 7 3)) p3 1 (p3.putData (B + 6) (s.data 3)) := by
      simpa [hi, hp3_d3] using Block.Eval.op_store p3 7 3 hp3P (by simpa [hi, hp3_d3] using hp4P)
    have a2 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) (p3.putData (B + 6) (s.data 3)) 1
        ((p3.putData (B + 6) (s.data 3)).putIndex 7 (B + 7)) := by
      simpa [hi] using Block.Eval.op_incr (p3.putData (B + 6) (s.data 3)) 7 7 hp4P hp4P
    have a3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7))
        ((p3.putData (B + 6) (s.data 3)).putIndex 7 (B + 7)) 1 p4 := by
      simpa [p4] using
        Block.Eval.op_incr ((p3.putData (B + 6) (s.data 3)).putIndex 7 (B + 7)) 7 7 hp4P hp4P
    exact eval_straight_cons a1 (eval_straight_cons a2 (eval_straight_one a3))
  let p5 := (p4.putData 3 (0 : K)).putIndex 5 4
  have hp40P : (p4.putData 3 (0 : K)).AllData P := hp4P.putData 3 hP0
  have ep5 : Block.Eval (Memory.AllData P)
      (Block.straight [.const 3 0, .addrConst 5 4]) p4 2 p5 := by
    have a1 : Block.Eval (Memory.AllData P) (.op (.const 3 0)) p4 1 (p4.putData 3 (0 : K)) := by
      simpa using Block.Eval.op_const (safe := Memory.AllData P) p4 3 0 hp4P (by simpa using hp40P)
    have a2 := Block.Eval.op_addrConst (safe := Memory.AllData P) (p4.putData 3 (0 : K)) 5 4 hp40P hp40P
    exact eval_straight_cons a1 (eval_straight_one a2)
  let I : Nat → Memory K → Prop := fun k m =>
    m.AllData P ∧ m.data 3 = 0 ∧ m.index 5 = 4 + k ∧ m.index 7 = B + 2 * (4 + k) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → m.index r = s.index r) ∧
      (∀ a < 4 + k, m.data (B + 2 * a) = s.data a) ∧
      (∀ i, 4 ≤ i → i < B → m.data i = s.data i) ∧
      (∀ i, B + 2 * (4 + k) ≤ i → m.data i = s.data i)
  have hI0 : I 0 p5 := by
    refine ⟨hp40P, by simp [p5], by simp [p5], by simp [p5, p4], ?_, ?_, ?_, ?_⟩
    · intro r hr5 hr7
      simp [p5, p4, p3, p2, p1, p0, hr5, hr7]
    · intro a ha
      have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha4 with rfl | rfl | rfl | rfl
      · dsimp [p5, p4, p3, p2, p1, p0, Memory.putIndex]
        rw [Memory.putData_ne _ (by omega : B ≠ 3),
          Memory.putData_ne _ (by omega : B ≠ B + 6),
          Memory.putData_ne _ (by omega : B ≠ B + 4),
          Memory.putData_ne _ (by omega : B ≠ B + 2), Memory.putData_same]
      · dsimp [p5, p4, p3, p2, p1, p0, Memory.putIndex]
        rw [Memory.putData_ne _ (by omega : B + 2 ≠ 3),
          Memory.putData_ne _ (by omega : B + 2 ≠ B + 6),
          Memory.putData_ne _ (by omega : B + 2 ≠ B + 4), Memory.putData_same]
      · dsimp [p5, p4, p3, p2, p1, p0, Memory.putIndex]
        rw [Memory.putData_ne _ (by omega : B + 4 ≠ 3),
          Memory.putData_ne _ (by omega : B + 4 ≠ B + 6), Memory.putData_same]
      · dsimp [p5, p4, p3, p2, p1, p0, Memory.putIndex]
        rw [Memory.putData_ne _ (by omega : B + 6 ≠ 3), Memory.putData_same]
    · intro i hi4 hiB
      dsimp [p5, p4, p3, p2, p1, p0, Memory.putIndex]
      rw [Memory.putData_ne _ (by omega : i ≠ 3),
        Memory.putData_ne _ (by omega : i ≠ B + 6),
        Memory.putData_ne _ (by omega : i ≠ B + 4),
        Memory.putData_ne _ (by omega : i ≠ B + 2),
        Memory.putData_ne _ (by omega : i ≠ B)]
    · intro i hi
      dsimp [p5, p4, p3, p2, p1, p0, Memory.putIndex]
      rw [Memory.putData_ne _ (by omega : i ≠ 3),
        Memory.putData_ne _ (by omega : i ≠ B + 6),
        Memory.putData_ne _ (by omega : i ≠ B + 4),
        Memory.putData_ne _ (by omega : i ≠ B + 2),
        Memory.putData_ne _ (by omega : i ≠ B)]
  obtain ⟨t, kl, hkl, hloop, ht⟩ :=
    Block.Eval.loop_invariant (safe := Memory.AllData P) (c := .addrLT 5 lenReg)
      (body := Block.straight [.load 1 5, .store 7 1, .incr 5 5, .incr 7 7, .incr 7 7])
      I p5 (L₀ - 4) 5 hI0
      (fun k hk m hm => by
        rcases hm with ⟨hmP, hd3, hi5, hi7, hothI, hsaved, hmid, hfar⟩
        have hkL : 4 + k < L₀ := by omega
        have hkB : 4 + k < B := by dsimp [B, L₀] at *; omega
        have hlen_m : m.index lenReg = L₀ := hothI lenReg hlen5 hlen7
        have hval_eq : m.data (4 + k) = s.data (4 + k) := hmid (4 + k) (by omega) hkB
        let m₁ := m.putData 1 (s.data (4 + k))
        have hm₁P : m₁.AllData P := hmP.putData 1 (hs (4 + k))
        have b1 : Block.Eval (Memory.AllData P) (.op (.load 1 5)) m 1 m₁ := by
          simpa [m₁, hi5, hval_eq] using
            Block.Eval.op_load m 1 5 hmP (by simpa [hi5, hval_eq] using hm₁P)
        let m₂ := m₁.putData (B + 2 * (4 + k)) (s.data (4 + k))
        have hm₂P : m₂.AllData P := hm₁P.putData _ (hs (4 + k))
        have b2 : Block.Eval (Memory.AllData P) (.op (.store 7 1)) m₁ 1 m₂ := by
          have hi7₁ : m₁.index 7 = B + 2 * (4 + k) := hi7
          have hd1₁ : m₁.data 1 = s.data (4 + k) := by simp [m₁]
          simpa [m₂, hi7₁, hd1₁] using
            Block.Eval.op_store m₁ 7 1 hm₁P (by simpa [hi7₁, hd1₁] using hm₂P)
        let m₃ := m₂.putIndex 5 (4 + k + 1)
        have b3 : Block.Eval (Memory.AllData P) (.op (.incr 5 5)) m₂ 1 m₃ := by
          have : m₂.index 5 = 4 + k := hi5
          simpa [m₃, this] using Block.Eval.op_incr m₂ 5 5 hm₂P hm₂P
        let m₄ := m₃.putIndex 7 (B + 2 * (4 + k) + 1)
        have b4 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₃ 1 m₄ := by
          have : m₃.index 7 = B + 2 * (4 + k) := by simp [m₃, m₂, m₁, hi7]
          simpa [m₄, this] using Block.Eval.op_incr m₃ 7 7 hm₂P hm₂P
        let m₅ := m₄.putIndex 7 (B + 2 * (4 + k) + 2)
        have b5 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₄ 1 m₅ := by
          have : m₄.index 7 = B + 2 * (4 + k) + 1 := by simp [m₄]
          simpa [m₅, this] using Block.Eval.op_incr m₄ 7 7 hm₂P hm₂P
        have hbody : Block.Eval (Memory.AllData P)
            (Block.straight [.load 1 5, .store 7 1, .incr 5 5, .incr 7 7, .incr 7 7]) m 5 m₅ :=
          eval_straight_cons b1 (eval_straight_cons b2 (eval_straight_cons b3
            (eval_straight_cons b4 (eval_straight_one b5))))
        refine ⟨by simp [Cond.test, hi5, hlen_m, hkL], m₅, 5, le_rfl, hbody,
          hm₂P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [m₅, m₄, m₃, m₂, m₁, Memory.putIndex]
          rw [Memory.putData_ne _ (by omega : (3 : Nat) ≠ B + 2 * (4 + k)),
            Memory.putData_ne _ (by decide), hd3]
        · rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide)]
          simp [m₃]; omega
        · simp [m₅]; omega
        · intro r hr5 hr7
          simp [m₅, m₄, m₃, m₂, m₁, hr5, hr7, hothI r hr5 hr7]
        · intro a ha
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show a < (4 + k) + 1 by omega) with hlt_a | rfl
          · dsimp [m₅, m₄, m₃, m₂, m₁, Memory.putIndex]
            rw [Memory.putData_ne _ (by omega : B + 2 * a ≠ B + 2 * (4 + k)),
              Memory.putData_ne _ (by omega : B + 2 * a ≠ 1), hsaved a hlt_a]
          · dsimp [m₅, m₄, m₃, m₂, Memory.putIndex]; simp only [Memory.putData_same]
        · intro i hi4 hiB
          dsimp [m₅, m₄, m₃, m₂, m₁, Memory.putIndex]
          rw [Memory.putData_ne _ (by omega : i ≠ B + 2 * (4 + k)),
            Memory.putData_ne _ (by omega : i ≠ 1), hmid i hi4 hiB]
        · intro i hi
          dsimp [m₅, m₄, m₃, m₂, m₁, Memory.putIndex]
          rw [Memory.putData_ne _ (by omega : i ≠ B + 2 * (4 + k)),
            Memory.putData_ne _ (by omega : i ≠ 1), hfar i (by omega)])
      (fun t ht => by
        have hlen_t : t.index lenReg = L₀ := ht.2.2.2.2.1 lenReg hlen5 hlen7
        have h5_t : t.index 5 = 4 + (L₀ - 4) := ht.2.2.1
        have hnot : ¬ (4 + (L₀ - 4) < L₀) := by omega
        exact ⟨by simp [Cond.test, h5_t, hlen_t, hnot], ht.1⟩)
  refine ⟨t, 1 + (3 + (3 + (3 + (3 + (2 + kl))))), by omega,
    ep0.seq (ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq hloop))))),
    ht.2.1, ?_, ?_, ht.2.2.2.2.1⟩
  · intro j hj
    exact ht.2.2.2.2.2.1 j (by omega)
  · intro i hi
    exact ht.2.2.2.2.2.2.2 i (by omega)

/-- Copy `n = index[countReg]` strided scalars `data[src + 2 * j] → data[dst + 2 * j]` (with
`src % 2 ≠ dst % 2`), optionally negating via `.sub 1 3 1` when `data[3] = 0`. -/
def copyStrided2 (srcReg dstReg countReg : Nat) (negate : Bool) : Block :=
  .seq (.op (.addrCopy 7 srcReg))
    (.seq (.op (.addrCopy 9 dstReg))
      (Block.forRange 5 countReg
        (if negate then
          Block.straight
            [.load 1 7, .sub 1 3 1, .store 9 1, .incr 7 7, .incr 7 7, .incr 9 9, .incr 9 9]
         else
          Block.straight
            [.load 1 7, .store 9 1, .incr 7 7, .incr 7 7, .incr 9 9, .incr 9 9])))

theorem copyStrided2_correct {P : K → Prop} {srcReg dstReg countReg : Nat} {negate : Bool}
    (_hsrcR : srcReg ≠ 5 ∧ srcReg ≠ 7 ∧ srcReg ≠ 9)
    (hdstR : dstReg ≠ 5 ∧ dstReg ≠ 7 ∧ dstReg ≠ 9)
    (hcntR : countReg ≠ 5 ∧ countReg ≠ 7 ∧ countReg ≠ 9)
    (s : Memory K)
    (hpar : s.index srcReg % 2 ≠ s.index dstReg % 2)
    (hsrc_safe : ∀ a < s.index countReg, s.index srcReg + 2 * a ≠ 1 ∧ s.index srcReg + 2 * a ≠ 3)
    (hdst_safe : ∀ a < s.index countReg, s.index dstReg + 2 * a ≠ 1 ∧ s.index dstReg + 2 * a ≠ 3)
    (hz3 : negate = true → s.data 3 = 0)
    (hnegP : negate = true → ∀ x, P x → P (-x))
    (hs : s.AllData P) :
    ∃ t k, k ≤ s.index countReg * 10 + 4 ∧
      Block.Eval (Memory.AllData P) (copyStrided2 srcReg dstReg countReg negate) s k t ∧
      (∀ j < s.index countReg, t.data (s.index dstReg + 2 * j) =
        if negate then -s.data (s.index srcReg + 2 * j) else s.data (s.index srcReg + 2 * j)) ∧
      (∀ i, i ≠ 1 → (∀ j < s.index countReg, i ≠ s.index dstReg + 2 * j) → t.data i = s.data i) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → t.index r = s.index r) := by
  let src := s.index srcReg
  let dst := s.index dstReg
  let n := s.index countReg
  let s₁ := s.putIndex 7 src
  have e1 := Block.Eval.op_addrCopy (safe := Memory.AllData P) s 7 srcReg hs hs
  let s₂ := s₁.putIndex 9 dst
  have e2 : Block.Eval (Memory.AllData P) (.op (.addrCopy 9 dstReg)) s₁ 1 s₂ := by
    have : s₁.index dstReg = dst := by simp [s₁, hdstR.2.1, dst]
    simpa [s₂, this] using Block.Eval.op_addrCopy s₁ 9 dstReg hs hs
  cases negate with
  | false =>
    let I : Nat → Memory K → Prop := fun j m =>
      m.AllData P ∧ m.index 5 = j ∧ m.index 7 = src + 2 * j ∧ m.index 9 = dst + 2 * j ∧
        (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → m.index r = s.index r) ∧
        (∀ a < j, m.data (dst + 2 * a) = s.data (src + 2 * a)) ∧
        (∀ i, i ≠ 1 → (∀ a < j, i ≠ dst + 2 * a) → m.data i = s.data i)
    obtain ⟨t, k, hk, hloop, ht⟩ :=
      Block.Eval.forRange_invariant 5 countReg n 6 I s₂ hs
        ⟨hs, by simp, by simp [s₂, s₁], by simp [s₂],
          fun r hr5 hr7 hr9 => by simp [s₂, s₁, hr5, hr7, hr9],
          fun _ ha => False.elim (Nat.not_lt_zero _ ha),
          fun _ _ _ => rfl⟩
        (fun j m hm => ⟨hm.1, hm.2.1, hm.2.2.2.2.1 countReg hcntR.1 hcntR.2.1 hcntR.2.2⟩)
        (fun j hj m hm => by
          rcases hm with ⟨hmP, hi5, hi7, hi9, hothI, hcopied, hrestD⟩
          have hsrc_val : m.data (src + 2 * j) = s.data (src + 2 * j) :=
            hrestD (src + 2 * j) (hsrc_safe j hj).1 (fun a _ => by omega)
          let m₁ := m.putData 1 (s.data (src + 2 * j))
          have hm₁P : m₁.AllData P := hmP.putData 1 (hs (src + 2 * j))
          have b1 : Block.Eval (Memory.AllData P) (.op (.load 1 7)) m 1 m₁ := by
            simpa [m₁, hi7, hsrc_val] using
              Block.Eval.op_load m 1 7 hmP (by simpa [hi7, hsrc_val] using hm₁P)
          let m₂ := m₁.putData (dst + 2 * j) (s.data (src + 2 * j))
          have hm₂P : m₂.AllData P := hm₁P.putData _ (hs (src + 2 * j))
          have b2 : Block.Eval (Memory.AllData P) (.op (.store 9 1)) m₁ 1 m₂ := by
            have hi9₁ : m₁.index 9 = dst + 2 * j := hi9
            have hd1₁ : m₁.data 1 = s.data (src + 2 * j) := by simp [m₁]
            simpa [m₂, hi9₁, hd1₁] using
              Block.Eval.op_store m₁ 9 1 hm₁P (by simpa [hi9₁, hd1₁] using hm₂P)
          let p7a := m₂.putIndex 7 (src + 2 * j + 1)
          let p7b := p7a.putIndex 7 (src + 2 * j + 2)
          let p9a := p7b.putIndex 9 (dst + 2 * j + 1)
          let m₃ := p9a.putIndex 9 (dst + 2 * j + 2)
          have b3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₂ 1 p7a := by
            have : m₂.index 7 = src + 2 * j := hi7
            simpa [p7a, this] using Block.Eval.op_incr m₂ 7 7 hm₂P hm₂P
          have b4 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) p7a 1 p7b := by
            have : p7a.index 7 = src + 2 * j + 1 := by simp [p7a]
            simpa [p7b, this] using Block.Eval.op_incr p7a 7 7 hm₂P hm₂P
          have b5 : Block.Eval (Memory.AllData P) (.op (.incr 9 9)) p7b 1 p9a := by
            have : p7b.index 9 = dst + 2 * j := by simp [p7b, p7a, m₂, m₁, hi9]
            simpa [p9a, this] using Block.Eval.op_incr p7b 9 9 hm₂P hm₂P
          have b6 : Block.Eval (Memory.AllData P) (.op (.incr 9 9)) p9a 1 m₃ := by
            have : p9a.index 9 = dst + 2 * j + 1 := by simp [p9a]
            simpa [m₃, this] using Block.Eval.op_incr p9a 9 9 hm₂P hm₂P
          have hbody : Block.Eval (Memory.AllData P)
              (Block.straight [.load 1 7, .store 9 1, .incr 7 7, .incr 7 7, .incr 9 9, .incr 9 9])
              m 6 m₃ :=
            eval_straight_cons b1 (eval_straight_cons b2 (eval_straight_cons b3
              (eval_straight_cons b4 (eval_straight_cons b5 (eval_straight_one b6)))))
          refine ⟨m₃, 6, le_rfl, hbody, hm₂P, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [m₃, p9a, p7b, p7a, m₂, m₁, hi5]
          · rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
              Memory.putIndex_ne _ (by decide)]
            simp [p7b]; omega
          · rw [Memory.putIndex_ne _ (by decide)]; simp [m₃]; omega
          · intro r hr5 hr7 hr9; simp [m₃, p9a, p7b, p7a, m₂, m₁, hr5, hr7, hr9, hothI r hr5 hr7 hr9]
          · intro a ha
            rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt_a | rfl
            · dsimp [m₃, p9a, p7b, p7a, m₂, m₁, Memory.putIndex]
              rw [Memory.putData_ne _ (by omega : dst + 2 * a ≠ dst + 2 * j),
                Memory.putData_ne _ (hdst_safe a (hlt_a.trans hj)).1, hcopied a hlt_a]
            · dsimp [m₃, p9a, p7b, p7a, m₂, Memory.putIndex]; simp only [Memory.putData_same]
          · intro i hi1 hno
            dsimp [m₃, p9a, p7b, p7a, m₂, m₁, Memory.putIndex]
            rw [Memory.putData_ne _ (hno j (Nat.lt_succ_self j)),
              Memory.putData_ne _ hi1, hrestD i hi1 (fun a ha => hno a (Nat.lt_succ_of_lt ha))])
    refine ⟨t, 1 + (1 + k), by omega, by simpa [copyStrided2] using e1.seq (e2.seq hloop),
      fun j hj => by simpa using ht.2.2.2.2.2.1 j hj, ht.2.2.2.2.2.2, ht.2.2.2.2.1⟩
  | true =>
    let I : Nat → Memory K → Prop := fun j m =>
      m.AllData P ∧ m.index 5 = j ∧ m.index 7 = src + 2 * j ∧ m.index 9 = dst + 2 * j ∧
        (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → m.index r = s.index r) ∧
        (∀ a < j, m.data (dst + 2 * a) = -s.data (src + 2 * a)) ∧
        (∀ i, i ≠ 1 → (∀ a < j, i ≠ dst + 2 * a) → m.data i = s.data i)
    obtain ⟨t, k, hk, hloop, ht⟩ :=
      Block.Eval.forRange_invariant 5 countReg n 7 I s₂ hs
        ⟨hs, by simp, by simp [s₂, s₁], by simp [s₂],
          fun r hr5 hr7 hr9 => by simp [s₂, s₁, hr5, hr7, hr9],
          fun _ ha => False.elim (Nat.not_lt_zero _ ha),
          fun _ _ _ => rfl⟩
        (fun j m hm => ⟨hm.1, hm.2.1, hm.2.2.2.2.1 countReg hcntR.1 hcntR.2.1 hcntR.2.2⟩)
        (fun j hj m hm => by
          rcases hm with ⟨hmP, hi5, hi7, hi9, hothI, hcopied, hrestD⟩
          have hsrc_val : m.data (src + 2 * j) = s.data (src + 2 * j) :=
            hrestD (src + 2 * j) (hsrc_safe j hj).1 (fun a _ => by omega)
          have hd3_m : m.data 3 = 0 :=
            (hrestD 3 (by decide) (fun a ha => (hdst_safe a (ha.trans hj)).2.symm)).trans (hz3 rfl)
          let m₁ := m.putData 1 (s.data (src + 2 * j))
          have hm₁P : m₁.AllData P := hmP.putData 1 (hs (src + 2 * j))
          have b1 : Block.Eval (Memory.AllData P) (.op (.load 1 7)) m 1 m₁ := by
            simpa [m₁, hi7, hsrc_val] using
              Block.Eval.op_load m 1 7 hmP (by simpa [hi7, hsrc_val] using hm₁P)
          let m₁' := m₁.putData 1 (-s.data (src + 2 * j))
          have hm₁'P : m₁'.AllData P := hm₁P.putData 1 (hnegP rfl _ (hs (src + 2 * j)))
          have b1' : Block.Eval (Memory.AllData P) (.op (.sub 1 3 1)) m₁ 1 m₁' := by
            have hd3₁ : m₁.data 3 = 0 := by
              dsimp [m₁]; rw [Memory.putData_ne _ (by decide), hd3_m]
            have hd1₁ : m₁.data 1 = s.data (src + 2 * j) := by simp [m₁]
            simpa [m₁', hd3₁, hd1₁, zero_sub] using
              Block.Eval.op_sub m₁ 1 3 1 hm₁P (by simpa [hd3₁, hd1₁, zero_sub] using hm₁'P)
          let m₂ := m₁'.putData (dst + 2 * j) (-s.data (src + 2 * j))
          have hm₂P : m₂.AllData P := hm₁'P.putData _ (hnegP rfl _ (hs (src + 2 * j)))
          have b2 : Block.Eval (Memory.AllData P) (.op (.store 9 1)) m₁' 1 m₂ := by
            have hi9₁ : m₁'.index 9 = dst + 2 * j := hi9
            have hd1₁ : m₁'.data 1 = -s.data (src + 2 * j) := by simp [m₁']
            simpa [m₂, hi9₁, hd1₁] using
              Block.Eval.op_store m₁' 9 1 hm₁'P (by simpa [hi9₁, hd1₁] using hm₂P)
          let p7a := m₂.putIndex 7 (src + 2 * j + 1)
          let p7b := p7a.putIndex 7 (src + 2 * j + 2)
          let p9a := p7b.putIndex 9 (dst + 2 * j + 1)
          let m₃ := p9a.putIndex 9 (dst + 2 * j + 2)
          have b3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₂ 1 p7a := by
            have : m₂.index 7 = src + 2 * j := hi7
            simpa [p7a, this] using Block.Eval.op_incr m₂ 7 7 hm₂P hm₂P
          have b4 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) p7a 1 p7b := by
            have : p7a.index 7 = src + 2 * j + 1 := by simp [p7a]
            simpa [p7b, this] using Block.Eval.op_incr p7a 7 7 hm₂P hm₂P
          have b5 : Block.Eval (Memory.AllData P) (.op (.incr 9 9)) p7b 1 p9a := by
            have : p7b.index 9 = dst + 2 * j := by simp [p7b, p7a, m₂, m₁', m₁, hi9]
            simpa [p9a, this] using Block.Eval.op_incr p7b 9 9 hm₂P hm₂P
          have b6 : Block.Eval (Memory.AllData P) (.op (.incr 9 9)) p9a 1 m₃ := by
            have : p9a.index 9 = dst + 2 * j + 1 := by simp [p9a]
            simpa [m₃, this] using Block.Eval.op_incr p9a 9 9 hm₂P hm₂P
          have hbody : Block.Eval (Memory.AllData P)
              (Block.straight [.load 1 7, .sub 1 3 1, .store 9 1,
                .incr 7 7, .incr 7 7, .incr 9 9, .incr 9 9]) m 7 m₃ :=
            eval_straight_cons b1 (eval_straight_cons b1' (eval_straight_cons b2
              (eval_straight_cons b3 (eval_straight_cons b4
                (eval_straight_cons b5 (eval_straight_one b6))))))
          refine ⟨m₃, 7, le_rfl, hbody, hm₂P, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [m₃, p9a, p7b, p7a, m₂, m₁', m₁, hi5]
          · rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
              Memory.putIndex_ne _ (by decide)]
            simp [p7b]; omega
          · rw [Memory.putIndex_ne _ (by decide)]; simp [m₃]; omega
          · intro r hr5 hr7 hr9
            simp [m₃, p9a, p7b, p7a, m₂, m₁', m₁, hr5, hr7, hr9, hothI r hr5 hr7 hr9]
          · intro a ha
            rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt_a | rfl
            · dsimp [m₃, p9a, p7b, p7a, m₂, m₁', m₁, Memory.putIndex]
              rw [Memory.putData_ne _ (by omega : dst + 2 * a ≠ dst + 2 * j),
                Memory.putData_ne _ (hdst_safe a (hlt_a.trans hj)).1,
                Memory.putData_ne _ (hdst_safe a (hlt_a.trans hj)).1, hcopied a hlt_a]
            · dsimp [m₃, p9a, p7b, p7a, m₂, Memory.putIndex]; simp only [Memory.putData_same]
          · intro i hi1 hno
            dsimp [m₃, p9a, p7b, p7a, m₂, m₁', m₁, Memory.putIndex]
            rw [Memory.putData_ne _ (hno j (Nat.lt_succ_self j)),
              Memory.putData_ne _ hi1, Memory.putData_ne _ hi1,
              hrestD i hi1 (fun a ha => hno a (Nat.lt_succ_of_lt ha))])
    refine ⟨t, 1 + (1 + k), by omega, by simpa [copyStrided2] using e1.seq (e2.seq hloop),
      fun j hj => by simpa using ht.2.2.2.2.2.1 j hj, ht.2.2.2.2.2.2, ht.2.2.2.2.1⟩

/-- Export `n = index[countReg]` scalars from strided odd buffer `data[srcOdd + 2 * j]`
(`srcOdd = index[srcOddReg]`, requiring `n + 4 ≤ srcOdd`) directly into final output registers
`data[0 .. n - 1]`, restoring `data[1]` when `1 < n`. -/
def exportOddToDirect (srcOddReg countReg : Nat) : Block :=
  .seq (.op (.addrCopy 7 srcOddReg))
    (.seq (.op (.addrConst 9 0))
      (.seq
        (Block.forRange 5 countReg
          (Block.straight [.load 1 7, .store 9 1, .incr 7 7, .incr 7 7, .incr 9 9]))
        (.seq (.op (.addrConst 5 1))
          (Block.branch (.addrLT 5 countReg)
            (Block.straight [.addrCopy 7 srcOddReg, .incr 7 7, .incr 7 7, .load 1 7])
            .skip))))

theorem exportOddToDirect_correct {P : K → Prop} {srcOddReg countReg : Nat}
    (hsrcR : srcOddReg ≠ 5 ∧ srcOddReg ≠ 7 ∧ srcOddReg ≠ 9)
    (hcntR : countReg ≠ 5 ∧ countReg ≠ 7 ∧ countReg ≠ 9)
    (s : Memory K) (hgap : s.index countReg + 4 ≤ s.index srcOddReg) (hs : s.AllData P) :
    ∃ t k, k ≤ s.index countReg * 8 + 13 ∧
      Block.Eval (Memory.AllData P) (exportOddToDirect srcOddReg countReg) s k t ∧
      (∀ j < s.index countReg, t.data j = s.data (s.index srcOddReg + 2 * j)) := by
  let src := s.index srcOddReg
  let n := s.index countReg
  let s₁ := s.putIndex 7 src
  have e1 := Block.Eval.op_addrCopy (safe := Memory.AllData P) s 7 srcOddReg hs hs
  let s₂ := s₁.putIndex 9 0
  have e2 := Block.Eval.op_addrConst (safe := Memory.AllData P) s₁ 9 0 hs hs
  let I : Nat → Memory K → Prop := fun j m =>
    m.AllData P ∧ m.index 5 = j ∧ m.index 7 = src + 2 * j ∧ m.index 9 = j ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → m.index r = s.index r) ∧
      (∀ a < j, a ≠ 1 → m.data a = s.data (src + 2 * a)) ∧
      (∀ i, src ≤ i → m.data i = s.data i)
  obtain ⟨mL, kL, hkL, hloop, hmL⟩ :=
    Block.Eval.forRange_invariant 5 countReg n 5 I s₂ hs
      ⟨hs, by simp, by simp [s₂, s₁], by simp [s₂],
        fun r hr5 hr7 hr9 => by simp [s₂, s₁, hr5, hr7, hr9],
        fun _ ha => False.elim (Nat.not_lt_zero _ ha),
        fun _ _ => rfl⟩
      (fun j m hm => ⟨hm.1, hm.2.1, hm.2.2.2.2.1 countReg hcntR.1 hcntR.2.1 hcntR.2.2⟩)
      (fun j _ m hm => by
        rcases hm with ⟨hmP, hi5, hi7, hi9, hothI, hlow, hhigh⟩
        have hsrc_val : m.data (src + 2 * j) = s.data (src + 2 * j) :=
          hhigh (src + 2 * j) (by omega)
        let m₁ := m.putData 1 (s.data (src + 2 * j))
        have hm₁P : m₁.AllData P := hmP.putData 1 (hs (src + 2 * j))
        have b1 : Block.Eval (Memory.AllData P) (.op (.load 1 7)) m 1 m₁ := by
          simpa [m₁, hi7, hsrc_val] using
            Block.Eval.op_load m 1 7 hmP (by simpa [hi7, hsrc_val] using hm₁P)
        let m₂ := m₁.putData j (s.data (src + 2 * j))
        have hm₂P : m₂.AllData P := hm₁P.putData j (hs (src + 2 * j))
        have b2 : Block.Eval (Memory.AllData P) (.op (.store 9 1)) m₁ 1 m₂ := by
          have hi9₁ : m₁.index 9 = j := hi9
          have hd1₁ : m₁.data 1 = s.data (src + 2 * j) := by simp [m₁]
          simpa [m₂, hi9₁, hd1₁] using
            Block.Eval.op_store m₁ 9 1 hm₁P (by simpa [hi9₁, hd1₁] using hm₂P)
        let p7a := m₂.putIndex 7 (src + 2 * j + 1)
        let p7b := p7a.putIndex 7 (src + 2 * j + 2)
        let m₃ := p7b.putIndex 9 (j + 1)
        have b3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₂ 1 p7a := by
          have : m₂.index 7 = src + 2 * j := hi7
          simpa [p7a, this] using Block.Eval.op_incr m₂ 7 7 hm₂P hm₂P
        have b4 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) p7a 1 p7b := by
          have : p7a.index 7 = src + 2 * j + 1 := by simp [p7a]
          simpa [p7b, this] using Block.Eval.op_incr p7a 7 7 hm₂P hm₂P
        have b5 : Block.Eval (Memory.AllData P) (.op (.incr 9 9)) p7b 1 m₃ := by
          have : p7b.index 9 = j := by simp [p7b, p7a, m₂, m₁, hi9]
          simpa [m₃, this] using Block.Eval.op_incr p7b 9 9 hm₂P hm₂P
        have hbody : Block.Eval (Memory.AllData P)
            (Block.straight [.load 1 7, .store 9 1, .incr 7 7, .incr 7 7, .incr 9 9]) m 5 m₃ :=
          eval_straight_cons b1 (eval_straight_cons b2 (eval_straight_cons b3
            (eval_straight_cons b4 (eval_straight_one b5))))
        refine ⟨m₃, 5, le_rfl, hbody, hm₂P, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [m₃, p7b, p7a, m₂, m₁, hi5]
        · rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide)]
          simp [p7b]; omega
        · rw [Memory.putIndex_ne _ (by decide)]; simp [m₃]
        · intro r hr5 hr7 hr9; simp [m₃, p7b, p7a, m₂, m₁, hr5, hr7, hr9, hothI r hr5 hr7 hr9]
        · intro a ha ha1
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt_a | rfl
          · dsimp [m₃, p7b, p7a, m₂, m₁, Memory.putIndex]
            rw [Memory.putData_ne _ (by omega : a ≠ j), Memory.putData_ne _ ha1, hlow a hlt_a ha1]
          · dsimp [m₃, p7b, p7a, m₂, Memory.putIndex]; simp only [Memory.putData_same]
        · intro i hi
          have hij : i ≠ j := by dsimp [src, n] at *; omega
          have hi1 : i ≠ 1 := by dsimp [src, n] at *; omega
          dsimp [m₃, p7b, p7a, m₂, m₁, Memory.putIndex]
          rw [Memory.putData_ne _ hij, Memory.putData_ne _ hi1, hhigh i hi])
  rcases hmL with ⟨hmLP, _, _, _, hothIL, hlowL, hhighL⟩
  let mB := mL.putIndex 5 1
  have hmBP : mB.AllData P := hmLP
  have e4 := Block.Eval.op_addrConst (safe := Memory.AllData P) mL 5 1 hmLP hmBP
  have hcntB : mB.index countReg = n := by
    dsimp [mB, n]; rw [Memory.putIndex_ne _ hcntR.1, hothIL countReg hcntR.1 hcntR.2.1 hcntR.2.2]
  have hsrcB : mB.index srcOddReg = src := by
    dsimp [mB, src]; rw [Memory.putIndex_ne _ hsrcR.1, hothIL srcOddReg hsrcR.1 hsrcR.2.1 hsrcR.2.2]
  by_cases h1n : 1 < n
  · have hcond : (Cond.addrLT 5 countReg).test mB = true := by
      simp [Cond.test, mB, hcntB, h1n]
    let q1 := mB.putIndex 7 src
    let q2 := q1.putIndex 7 (src + 1)
    let t₁ := q2.putIndex 7 (src + 2)
    have c1 : Block.Eval (Memory.AllData P) (.op (.addrCopy 7 srcOddReg)) mB 1 q1 := by
      simpa [q1, hsrcB] using Block.Eval.op_addrCopy mB 7 srcOddReg hmBP hmBP
    have c2 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) q1 1 q2 := by
      have : q1.index 7 = src := by simp [q1]
      simpa [q2, this] using Block.Eval.op_incr q1 7 7 hmBP hmBP
    have c3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) q2 1 t₁ := by
      have : q2.index 7 = src + 1 := by simp [q2]
      simpa [t₁, this] using Block.Eval.op_incr q2 7 7 hmBP hmBP
    have hval1 : t₁.data (src + 2) = s.data (src + 2) := by
      simpa [t₁, q2, q1, mB] using hhighL (src + 2) (by omega)
    let t := t₁.putData 1 (s.data (src + 2))
    have htP : t.AllData P := hmBP.putData 1 (hs (src + 2))
    have c4 : Block.Eval (Memory.AllData P) (.op (.load 1 7)) t₁ 1 t := by
      have : t₁.index 7 = src + 2 := by simp [t₁]
      simpa [t, this, hval1] using Block.Eval.op_load t₁ 1 7 hmBP (by simpa [this, hval1] using htP)
    have ey : Block.Eval (Memory.AllData P)
        (Block.straight [.addrCopy 7 srcOddReg, .incr 7 7, .incr 7 7, .load 1 7]) mB 4 t :=
      eval_straight_cons c1 (eval_straight_cons c2 (eval_straight_cons c3
        (eval_straight_one c4)))
    have ebr := Block.Eval.branchTrue (b := .skip) hcond ey
    refine ⟨t, 1 + (1 + (kL + (1 + (1 + 4 + 1)))), by omega,
      e1.seq (e2.seq (hloop.seq (e4.seq ebr))), ?_⟩
    intro j hj
    by_cases hj1 : j = 1
    · subst hj1; simp [t, src]
    · dsimp [t, t₁, q2, q1, mB, Memory.putIndex]
      rw [Memory.putData_ne _ hj1, hlowL j hj hj1]
  · have hcond : (Cond.addrLT 5 countReg).test mB = false := by
      simp [Cond.test, mB, hcntB, h1n]
    have ebr := Block.Eval.branchFalse
      (a := Block.straight [.addrCopy 7 srcOddReg, .incr 7 7, .incr 7 7, .load 1 7])
      hcond (Block.Eval.skip hmBP)
    refine ⟨mB, 1 + (1 + (kL + (1 + (1 + 0)))), by omega,
      e1.seq (e2.seq (hloop.seq (e4.seq ebr))), ?_⟩
    intro j hj
    have hj1 : j ≠ 1 := by omega
    simpa [mB] using hlowL j hj hj1

end Helpers

end Frame

/-! ## Reduced-Rational `ratBits` / `totalBits` and `polyBound` Envelope Calculus -/

section BitBounds

private def ratHeight (q : ℚ) : Nat := max q.num.natAbs q.den
private def ratWidth (q : ℚ) : Nat := (ratHeight q).log2 + 1

private theorem ratHeight_pos (q : ℚ) : 0 < ratHeight q :=
  q.pos.trans_le (le_max_right _ _)

private theorem log2_mono {x y : Nat} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.lt_succ_iff.mp <| (Nat.log2_lt hx.ne').2 (h.trans_lt Nat.lt_log2_self)

private theorem ratWidth_le_ratBits (q : ℚ) : ratWidth q ≤ ratBits q := by
  rcases le_total q.num.natAbs q.den with h | h
  · simp only [ratWidth, ratHeight, max_eq_right h, ratBits]; omega
  · simp only [ratWidth, ratHeight, max_eq_left h, ratBits]; omega

private theorem ratBits_le_ratWidth (q : ℚ) : ratBits q ≤ 1 + 2 * ratWidth q := by
  have hn := log2_mono (le_max_left q.num.natAbs q.den)
  have hd := log2_mono (le_max_right q.num.natAbs q.den)
  unfold ratBits ratWidth ratHeight
  omega

private theorem ratHeight_mul (q r : ℚ) : ratHeight (q * r) ≤ ratHeight q * ratHeight r := by
  apply max_le
  · rw [Rat.mul_num]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans <| by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
  · exact (Nat.le_of_dvd (Nat.mul_pos q.pos r.pos) (Rat.mul_den_dvd q r)).trans
      (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

private theorem ratHeight_add (q r : ℚ) : ratHeight (q + r) ≤ 2 * (ratHeight q * ratHeight r) := by
  apply max_le
  · rw [Rat.num_add]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans <| (Int.natAbs_add_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := Nat.mul_le_mul (le_max_left q.num.natAbs q.den) (le_max_right r.num.natAbs r.den)
    have h2 := Nat.mul_le_mul (le_max_right q.num.natAbs q.den) (le_max_left r.num.natAbs r.den)
    unfold ratHeight
    rw [Nat.mul_comm r.num.natAbs q.den]
    omega
  · have h := (Nat.le_of_dvd (Nat.mul_pos q.pos r.pos) (Rat.add_den_dvd q r)).trans
      (Nat.mul_le_mul (le_max_right q.num.natAbs q.den) (le_max_right r.num.natAbs r.den))
    unfold ratHeight
    omega

private theorem ratHeight_product_lt (q r : ℚ) :
    ratHeight q * ratHeight r < 2 ^ (ratWidth q + ratWidth r) := by
  rw [pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.lt_log2_self (n := ratHeight r)).le)
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := ratHeight q)) (by positivity))

private theorem ratWidth_mul (q r : ℚ) : ratWidth (q * r) ≤ ratWidth q + ratWidth r :=
  Nat.succ_le_of_lt <| (Nat.log2_lt (ratHeight_pos _).ne').2
    ((ratHeight_mul _ _).trans_lt (ratHeight_product_lt _ _))

private theorem ratWidth_add (q r : ℚ) : ratWidth (q + r) ≤ ratWidth q + ratWidth r + 1 := by
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt (ratHeight_pos _).ne').2
  refine (ratHeight_add _ _).trans_lt ?_
  rw [pow_succ, Nat.mul_comm _ 2]
  exact Nat.mul_lt_mul_of_pos_left (ratHeight_product_lt _ _) (by decide)

private theorem ratWidth_neg (q : ℚ) : ratWidth (-q) = ratWidth q := by
  simp [ratWidth, ratHeight]

private theorem ratWidth_inv (q : ℚ) : ratWidth q⁻¹ = ratWidth q := by
  by_cases h : q.num = 0
  · rw [Rat.zero_of_num_zero h, inv_zero]
  · simp [ratWidth, ratHeight, Rat.den_inv, h, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero h,
      max_comm]

@[simp] theorem ratBits_zero : ratBits 0 = 3 := by decide

@[simp] theorem ratBits_neg_one : ratBits (-1) = 3 := by decide

@[simp] theorem ratBits_neg (q : ℚ) : ratBits (-q) = ratBits q := by
  simp [ratBits]

theorem ratBits_inv_le (q : ℚ) : ratBits q⁻¹ ≤ 1 + 2 * ratBits q := by
  have h := ratBits_le_ratWidth q⁻¹
  rw [ratWidth_inv] at h
  linarith [ratWidth_le_ratBits q]

theorem ratBits_add_le (q r : ℚ) : ratBits (q + r) ≤ 3 + 2 * (ratBits q + ratBits r) := by
  have h := ratWidth_add q r
  linarith [ratBits_le_ratWidth (q + r), ratWidth_le_ratBits q, ratWidth_le_ratBits r]

theorem ratBits_sub_le (q r : ℚ) : ratBits (q - r) ≤ 3 + 2 * (ratBits q + ratBits r) := by
  rw [sub_eq_add_neg]
  have h := ratBits_add_le q (-r)
  rwa [ratBits_neg] at h

theorem ratBits_mul_le (q r : ℚ) : ratBits (q * r) ≤ 1 + 2 * (ratBits q + ratBits r) := by
  linarith [ratBits_le_ratWidth (q * r), ratWidth_mul q r,
    ratWidth_le_ratBits q, ratWidth_le_ratBits r]

theorem ratBits_div_le (q r : ℚ) : ratBits (q / r) ≤ 3 + 2 * ratBits q + 4 * ratBits r := by
  rw [div_eq_mul_inv]
  linarith [ratBits_mul_le q r⁻¹, ratBits_inv_le r]

theorem ratBits_partial_dot_le {ι : Type*} (t : Finset ι) (a b : ι → ℚ) :
    ratBits (∑ i ∈ t, a i * b i) ≤ 3 + 2 * ∑ i ∈ t, (ratBits (a i) + ratBits (b i) + 1) := by
  classical
  have h : ratWidth (∑ i ∈ t, a i * b i) ≤
      1 + ∑ i ∈ t, (ratBits (a i) + ratBits (b i) + 1) := by
    induction t using Finset.induction_on with
    | empty =>
      have : ratWidth 0 = 1 := by decide
      simp [this]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ratWidth_add _ _).trans <| by
        linarith [ratWidth_mul (a i) (b i), ratWidth_le_ratBits (a i),
          ratWidth_le_ratBits (b i)]
  linarith [ratBits_le_ratWidth (∑ i ∈ t, a i * b i)]

theorem member_bits_le_totalBits {q : ℚ} {tape : List ℚ} (hq : q ∈ tape) :
    ratBits q ≤ totalBits tape := by
  induction tape with
  | nil => simp at hq
  | cons a t ih =>
    rcases List.mem_cons.mp hq with rfl | h
    · simp [totalBits]
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem entry_count_le_totalBits (tape : List ℚ) : tape.length ≤ totalBits tape := by
  induction tape with
  | nil => simp [totalBits]
  | cons a t ih =>
    have h : 1 ≤ ratBits a := by unfold ratBits; omega
    change t.length + 1 ≤ ratBits a + totalBits t
    omega

theorem polyBound_mono {c e n m : Nat} (h : n ≤ m) :
    polyBound c e n ≤ polyBound c e m :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) e)

theorem polyBound_add_le (c₁ e₁ c₂ e₂ n : Nat) :
    polyBound c₁ e₁ n + polyBound c₂ e₂ n ≤ polyBound (c₁ + c₂) (max e₁ e₂) n := by
  unfold polyBound
  have hbase : 1 ≤ n + 1 := by omega
  have h1 : (n + 1) ^ e₁ ≤ (n + 1) ^ max e₁ e₂ := Nat.pow_le_pow_right hbase (le_max_left _ _)
  have h2 : (n + 1) ^ e₂ ≤ (n + 1) ^ max e₁ e₂ := Nat.pow_le_pow_right hbase (le_max_right _ _)
  calc
    c₁ * (n + 1) ^ e₁ + c₂ * (n + 1) ^ e₂
      ≤ c₁ * (n + 1) ^ max e₁ e₂ + c₂ * (n + 1) ^ max e₁ e₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c₁ + c₂) * (n + 1) ^ max e₁ e₂ := (Nat.add_mul _ _ _).symm

theorem polyBound_comp_le (c₁ e₁ c₂ e₂ n : Nat) :
    polyBound c₁ e₁ (polyBound c₂ e₂ n) ≤ polyBound (c₁ * (c₂ + 1) ^ e₁) (e₁ * e₂) n := by
  unfold polyBound
  have h1 : c₂ * (n + 1) ^ e₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ e₂ := by
    have hp : 1 ≤ (n + 1) ^ e₂ := Nat.one_le_pow e₂ (n + 1) (by omega)
    calc
      c₂ * (n + 1) ^ e₂ + 1 ≤ c₂ * (n + 1) ^ e₂ + 1 * (n + 1) ^ e₂ := by omega
      _ = (c₂ + 1) * (n + 1) ^ e₂ := (Nat.add_mul _ _ _).symm
  calc
    c₁ * (c₂ * (n + 1) ^ e₂ + 1) ^ e₁
      ≤ c₁ * ((c₂ + 1) * (n + 1) ^ e₂) ^ e₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left h1 e₁)
    _ = c₁ * ((c₂ + 1) ^ e₁ * ((n + 1) ^ e₂) ^ e₁) := by rw [Nat.mul_pow]
    _ = (c₁ * (c₂ + 1) ^ e₁) * (n + 1) ^ (e₁ * e₂) := by
        rw [← Nat.pow_mul, Nat.mul_comm e₂ e₁, Nat.mul_assoc]

end BitBounds

end TruthMines.Core.Optimization.StructuredRAM
