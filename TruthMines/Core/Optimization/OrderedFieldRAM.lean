-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- lean/OAI/Optimization/LinearProgramming/{RAM/Basic,FieldTransfer/Execution}.lean)
-- under the Apache License 2.0 (see TruthMines/Core/LICENSE-APACHE and TruthMines/Core/NOTICE).

module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Function.Basic

/-!
# Uniform Ordered-Field Scalar/Address RAM and Homomorphism Trace Transfer

Provides the uniform sequential scalar/address machine (`Instr`, `Program`, `State K`, `step`,
`Trace`, `runExactly`), dimension-polynomial step envelopes (`polyBound`), reduced-rational bit
sizes (`ratBits`, `totalBits`, `scalarBound`), and strict-monotone ordered-field embedding trace
invariance and descent (`execInstr_map`, `step_map`, `runExactly_map`, `map_trace`,
`descends_trace`).

In this model:
* The program `p : Program` is a finite list of instructions with rational scalar literals and
  disjoint scalar (`data : Nat → K`) and address/index (`index : Nat → Nat`) register banks.
* Scalar inputs from an arbitrary ordered field `K` (`[Field K] [LinearOrder K]
  [IsStrictOrderedRing K]`) are accessed solely through exact ring arithmetic (`+`, `-`, `*`),
  guarded division (`div`, halting with `none` on zero divisor), and order comparisons (`branchLT`).
* Every strictly monotone field homomorphism `f : K →+* L` commutes identically with single-step
  and multi-step execution, so bounded legal traces transfer forward from `K` to `L` and descend
  backward from `L` to `K`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Optimization.OrderedFieldRAM

/-- Instruction set of the uniform ordered-field scalar/address RAM. -/
inductive Instr where
  | const (dst : Nat) (q : ℚ)
  | copy (dst src : Nat)
  | add (dst left right : Nat)
  | sub (dst left right : Nat)
  | mul (dst left right : Nat)
  | div (dst left right : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | addrConst (dst n : Nat)
  | addrCopy (dst src : Nat)
  | incr (dst src : Nat)
  | decr (dst src : Nat)
  | addrLoad (dst addr : Nat)
  | addrStore (addr src : Nat)
  | branchLT (left right yes no : Nat)
  | branchAddrLT (left right yes no : Nat)
  | jump (target : Nat)
  | halt (tag : Nat)
  deriving DecidableEq, Repr

/-- A uniform finite RAM program. -/
abbrev Program := List Instr

/-- Instantaneous machine configuration over scalar type `K`. -/
structure State (K : Type*) where
  pc : Nat
  data : Nat → K
  index : Nat → Nat
  output : Option Nat

/-- Initial machine configuration loading problem dimensions into `index` and problem scalars into
`data` (with zero default elsewhere). -/
def start {K : Type*} [Zero K] (dims : List Nat) (input : List K) : State K where
  pc := 0
  data i := input[i]?.getD 0
  index i := dims[i]?.getD 0
  output := none

/-- Write scalar `x` into scalar register `dst` and advance `pc`. -/
def State.putData {K : Type*} (s : State K) (dst : Nat) (x : K) : State K :=
  { s with pc := s.pc + 1, data := Function.update s.data dst x }

/-- Write address `x` into address register `dst` and advance `pc`. -/
def State.putIndex {K : Type*} (s : State K) (dst x : Nat) : State K :=
  { s with pc := s.pc + 1, index := Function.update s.index dst x }

/-- Read a contiguous length-`n` vector of scalars starting at register `offset`. -/
def readVector {K : Type*} (s : State K) (offset n : Nat) : Fin n → K :=
  fun i => s.data (offset + i.val)

/-- Row-major flattening of an `m × d` matrix over `K`. -/
def matrixEntries {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K) : List K :=
  (List.ofFn fun i => List.ofFn (A i)).flatten

/-- Single-instruction semantics over an ordered field `K`. Division by zero fails (`none`). -/
def execInstr {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : Instr) (s : State K) : Option (State K) :=
  match i with
  | .const d q => some (s.putData d (q : K))
  | .copy d a => some (s.putData d (s.data a))
  | .add d a b => some (s.putData d (s.data a + s.data b))
  | .sub d a b => some (s.putData d (s.data a - s.data b))
  | .mul d a b => some (s.putData d (s.data a * s.data b))
  | .div d a b => if s.data b = 0 then none else some (s.putData d (s.data a / s.data b))
  | .load d a => some (s.putData d (s.data (s.index a)))
  | .store a d => some (s.putData (s.index a) (s.data d))
  | .addrConst d n => some (s.putIndex d n)
  | .addrCopy d a => some (s.putIndex d (s.index a))
  | .incr d a => some (s.putIndex d (s.index a + 1))
  | .decr d a => some (s.putIndex d (s.index a - 1))
  | .addrLoad d a => some (s.putIndex d (s.index (s.index a)))
  | .addrStore a d => some (s.putIndex (s.index a) (s.index d))
  | .branchLT a b yes no => some { s with pc := if s.data a < s.data b then yes else no }
  | .branchAddrLT a b yes no => some { s with pc := if s.index a < s.index b then yes else no }
  | .jump target => some { s with pc := target }
  | .halt tag => some { s with output := some tag }

/-- One execution step: halted states, out-of-range `pc`, and zero divisions have no successor. -/
def step {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) : Option (State K) :=
  match s.output, p[s.pc]? with
  | none, some i => execInstr i s
  | _, _ => none

/-- A legal execution trace of length `k` from initial state `s`. -/
def Trace {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) (k : Nat) (t : Fin (k + 1) → State K) : Prop :=
  t 0 = s ∧ ∀ i : Fin k, step p (t i.castSucc) = some (t i.succ)

/-- Polynomial upper envelope `c * (n + 1)^e`. -/
def polyBound (c e n : Nat) : Nat := c * (n + 1) ^ e

/-- Bit size of a reduced rational scalar `q : ℚ` (sign + numerator + denominator bits). -/
def ratBits (q : ℚ) : Nat := 3 + q.num.natAbs.log2 + q.den.log2

/-- Total bit length of a list of rational scalars. -/
def totalBits (xs : List ℚ) : Nat := (xs.map ratBits).sum

/-- Uniform bit-length bound across all scalar registers of a rational machine state. -/
def scalarBound (B : Nat) (s : State ℚ) : Prop := ∀ j, ratBits (s.data j) ≤ B

/-! ## Ordered-Field Homomorphism Invariance and Trace Descent -/

section FieldTransfer

variable {K L : Type*} [Field K] [Field L]

/-- Map scalar registers along a field homomorphism while preserving `pc`, `index`, and `output`. -/
def mapState (f : K →+* L) (s : State K) : State L :=
  ⟨s.pc, f ∘ s.data, s.index, s.output⟩

@[simp] theorem mapState_readVector (f : K →+* L) (s : State K) (offset n : Nat) :
    readVector (mapState f s) offset n = f ∘ readVector s offset n :=
  rfl

@[simp] theorem mapState_start (f : K →+* L) (dims : List Nat) (xs : List K) :
    mapState f (start dims xs) = start dims (xs.map f) := by
  unfold mapState start
  congr 1
  funext i
  simp only [Function.comp_apply, List.getElem?_map]
  cases xs[i]? <;> simp

@[simp] theorem matrixEntries_map {m d : Nat} (f : K →+* L) (A : Matrix (Fin m) (Fin d) K) :
    (matrixEntries A).map f = matrixEntries (A.map f) := by
  unfold matrixEntries
  rw [List.map_flatten, List.map_ofFn]
  congr 2
  funext i
  rw [Function.comp_apply, List.map_ofFn]
  rfl

private theorem map_putData (f : K →+* L) (s : State K) (d : Nat) (a : K) :
    mapState f (s.putData d a) = (mapState f s).putData d (f a) := by
  simp [State.putData, mapState, Function.comp_update]

private theorem map_putIndex (f : K →+* L) (s : State K) (d n : Nat) :
    mapState f (s.putIndex d n) = (mapState f s).putIndex d n := rfl

variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]

/-- Strictly monotone field embeddings commute with every RAM instruction (including zero-division
failures and strict order branches). -/
theorem execInstr_map (f : K →+* L) (hf : StrictMono f) (inst : Instr) (s : State K) :
    execInstr inst (mapState f s) = (execInstr inst s).map (mapState f) := by
  have hz (k : Nat) : f (s.data k) = 0 ↔ s.data k = 0 := map_eq_zero f
  have hl (a b : Nat) : f (s.data a) < f (s.data b) ↔ s.data a < s.data b := hf.lt_iff_lt
  cases inst <;> simp only [execInstr, Option.map_some, map_putData, map_putIndex,
    Rat.cast_def, map_div₀, map_intCast, map_natCast, map_mul, map_add, map_sub]
  all_goals first | rfl | simp [mapState, hz, hl, apply_ite, Function.comp_update, State.putData]

theorem step_map (f : K →+* L) (hf : StrictMono f) (program : Program) (s : State K) :
    step program (mapState f s) = (step program s).map (mapState f) := by
  have ho : (mapState f s).output = s.output := rfl
  have hp : (mapState f s).pc = s.pc := rfl
  cases h : s.output <;> cases hj : program[s.pc]? <;>
    simp only [step, ho, hp, h, hj, Option.map_none]
  exact execInstr_map f hf _ _

/-- Execute exactly `n` steps of `program` starting from `s`. -/
def runExactly (program : Program) (s : State K) : Nat → Option (State K)
  | 0 => some s
  | n + 1 => (runExactly program s n).bind (step program)

theorem runExactly_map (f : K →+* L) (hf : StrictMono f) (p : Program) (s : State K)
    (n : Nat) : runExactly p (mapState f s) n = (runExactly p s n).map (mapState f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runExactly, ih]
    cases h : runExactly p s n with
    | none => rfl
    | some t => exact step_map f hf p t

theorem runExactly_of_trace {p : Program} {s : State K} {k : Nat}
    {t : Fin (k + 1) → State K} (h : Trace p s k t) (i : Fin (k + 1)) :
    runExactly p s i.val = some (t i) := by
  induction i using Fin.induction with
  | zero => exact congrArg some h.1.symm
  | succ i hi =>
    change (runExactly p s i.castSucc.val).bind (step p) = _
    rw [hi]
    exact h.2 i

/-- Every bounded legal execution over an ordered extension field `L` starting from an input in `K`
descends uniquely to a legal execution of identical length over `K`. -/
theorem descends_trace (f : K →+* L) (hf : StrictMono f) (p : Program) (s : State K)
    {k : Nat} {u : Fin (k + 1) → State L} (h : Trace p (mapState f s) k u) :
    ∃ t : Fin (k + 1) → State K, Trace p s k t ∧ ∀ i, mapState f (t i) = u i := by
  let t (i : Fin (k + 1)) : State K := (runExactly p s i.val).getD s
  have ht (i : Fin (k + 1)) :
      runExactly p s i.val = some (t i) ∧ mapState f (t i) = u i := by
    have hi := runExactly_of_trace h i
    rw [runExactly_map f hf] at hi
    cases e : runExactly p s i.val with
    | none => simp [e] at hi
    | some v => simpa [t, e] using hi
  refine ⟨t, ⟨rfl, ?_⟩, fun i => (ht i).2⟩
  intro i
  have hs := (ht i.succ).1
  change (runExactly p s i.castSucc.val).bind (step p) = _ at hs
  rw [(ht i.castSucc).1] at hs
  exact hs

/-- Push a legal `k`-step trace forward along a strictly monotone field homomorphism. -/
theorem map_trace (f : K →+* L) (hf : StrictMono f) {p : Program} {s : State K} {k : Nat}
    {t : Fin (k + 1) → State K} (h : Trace p s k t) :
    Trace p (mapState f s) k (mapState f ∘ t) := by
  refine ⟨congrArg (mapState f) h.1, fun i => ?_⟩
  change step p (mapState f (t i.castSucc)) = _
  rw [step_map f hf, h.2]
  rfl

private theorem prefix_succeeds {p : Program} {s z : State K} {k : Nat}
    (h : runExactly p s k = some z) (i : Nat) (hi : i ≤ k) :
    ∃ y, runExactly p s i = some y := by
  induction k generalizing z i with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    exact ⟨s, this ▸ rfl⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with he | hlt
    · exact ⟨z, he ▸ h⟩
    · change (runExactly p s k).bind (step p) = some z at h
      cases hk : runExactly p s k with
      | none => simp [hk] at h
      | some y => exact ih hk i (Nat.le_of_lt_succ hlt)

theorem runExactly_iff_trace {p : Program} {s z : State K} (k : Nat) :
    runExactly p s k = some z ↔
      ∃ t : Fin (k + 1) → State K, Trace p s k t ∧ t (Fin.last k) = z := by
  constructor
  · intro hz
    let t (i : Fin (k + 1)) := (runExactly p s i.val).getD s
    have ht (i : Fin (k + 1)) : runExactly p s i.val = some (t i) := by
      obtain ⟨y, hy⟩ := prefix_succeeds hz i (Nat.le_of_lt_succ i.isLt)
      simp [t, hy]
    refine ⟨t, ⟨rfl, fun i => ?_⟩, ?_⟩
    · have hs := ht i.succ
      change (runExactly p s i.castSucc.val).bind (step p) = _ at hs
      rw [ht i.castSucc] at hs
      exact hs
    · simp [t, hz]
  · rintro ⟨t, h, rfl⟩
    exact runExactly_of_trace h (Fin.last k)

end FieldTransfer

end TruthMines.Core.Optimization.OrderedFieldRAM
