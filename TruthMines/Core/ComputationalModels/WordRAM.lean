-- SPDX-License-Identifier: Apache-2.0
-- Adapted from anthropics/formal-math (commit 6bb031d7ec, 3sum-apsp/EndStatement.lean)
-- for TruthMines.Core.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Word-RAM Machine Models (`BitVec W` Memory, Minimal Arithmetic ISA, and Standard Shift/Bitwise ISA)

This module distills the `BitVec W` random-access machine specification from
`3sum-apsp/EndStatement.lean` (`anthropics/formal-math`, Apache-2.0) into `TruthMines.Core` and
equips it with the standard transdichotomous unit-cost bitwise/shift/division extension together
with straight-line compositional verification lemmas:

* `Instr`, `exec`, `loadWords`, `BigO`, `Problem`, `Problem.SolvedBy`, `Problem.SolvedInTime`, and
  `rowByRow` preserve the exact signed-address `Int → BitVec W` memory semantics of the minimal
  arithmetic `{1, +, -, *, load, store, bltz, accept, reject}` Word RAM.
* `StdInstr` and `execStd` extend `Instr` with the standard transdichotomous unit-cost `AC⁰ + mul`
  operations (`const`, `bitAnd`, `bitOr`, `bitXor`, `shl`, `shr`, `udiv`), connected by the exact
  step-preserving embedding `Instr.toStd` (`execStd_map_toStd`).
* `exec_mono`, `execStd_mono`, and straight-line block execution lemmas support modular machine-code
  verification.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Core.ComputationalModels.WordRAM

/-! ## Minimal arithmetic Word-RAM (`{1, +, -, *, load, store, bltz, accept, reject}`) -/

/-- Minimal arithmetic Word-RAM instructions on integer-addressed `W`-bit memory cells. -/
inductive Instr : Type
  | one (i : Int)             -- [i] := 1
  | add (i j k : Int)         -- [i] := [j] + [k]
  | sub (i j k : Int)         -- [i] := [j] - [k]
  | mul (i j k : Int)         -- [i] := [j] * [k]
  | load (i j : Int)          -- [i] := [[j]]
  | store (i j : Int)         -- [[i]] := [j]
  | bltz (i : Int) (l : Nat)  -- if [i].toInt < 0, jump to pc = l
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Bounded-step execution of a minimal arithmetic Word-RAM program `P` on `W`-bit memory `m`. -/
def exec {W : Nat} (P : List Instr) :
    (t pc : Nat) → (m : Int → BitVec W) → Option (Bool × (Int → BitVec W))
  | 0, _, _ => none
  | t + 1, pc, m =>
    let write (i : Int) (v : BitVec W) :=
      exec P t (pc + 1) (fun x => if x = i then v else m x)
    match P.getD pc .reject with
    | .one i => write i 1
    | .add i j k => write i (m j + m k)
    | .sub i j k => write i (m j - m k)
    | .mul i j k => write i (m j * m k)
    | .load i j => write i (m (m j).toInt)
    | .store i j => write (m i).toInt (m j)
    | .bltz i l => exec P t (if (m i).toInt < 0 then l else pc + 1) m
    | .accept => some (true, m)
    | .reject => some (false, m)

/-- Initial memory placing `ws` in cells `0, 1, 2, …` (encoded two's-complement modulo `2^W`)
and `0` in all other integer cells. -/
def loadWords (W : Nat) (ws : List Int) : Int → BitVec W :=
  fun a => if a < 0 then 0 else BitVec.ofInt W (ws.getD a.toNat 0)

/-- Rational polynomial growth `T(n) = O(n^r)` written as `T(n)^{r.den} ≤ K · n^{r.num}`. -/
def BigO (T : Nat → Nat) (r : Rat) : Prop :=
  ∃ K : Nat, ∀ n ≥ 2, T n ^ r.den ≤ K * n ^ r.num.toNat

/-- Word-RAM computational problem specification with serialized integer input list, decision
predicate `yes`, and post-input memory output relation `output`. -/
structure Problem where
  Instance : Nat → Type
  input {n : Nat} : Instance n → List Int
  yes {n : Nat} : Instance n → Prop := fun _ => True
  output {n : Nat} : Instance n → (Nat → Int) → Prop := fun _ _ => True

/-- `P` solves instance `x` of `Q` at word length `W` within `t` steps on the minimal arithmetic
Word RAM. -/
def Problem.SolvedBy (Q : Problem) {n : Nat} (x : Q.Instance n)
    (P : List Instr) (W t : Nat) : Prop :=
  ∃ verdict m, exec P t 0 (loadWords W ((n : Int) :: Q.input x)) = some (verdict, m) ∧
    (verdict = true ↔ Q.yes x) ∧
    Q.output x (fun a => (m ((1 + (Q.input x).length + a : Nat) : Int)).toInt)

/-- Uniform `O(log n)`-word minimal arithmetic Word-RAM solvability in time `O(n^r)`. -/
def Problem.SolvedInTime (Q : Problem) (r : Rat) : Prop :=
  ∀ κ : Nat, ∃ (P : List Instr) (b : Nat) (T : Nat → Nat), BigO T r ∧
    ∀ (n : Nat) (x : Q.Instance n),
      (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) →
      ∀ W ≥ b * (Nat.log2 n + 1), Q.SolvedBy x P W (T n)

/-- Row-major serialization of an `m × n` matrix. -/
def rowByRowRect {m n : Nat} (A : Fin m → Fin n → Int) : List Int :=
  (List.ofFn fun u => List.ofFn fun v => A u v).flatten

/-- Row-major serialization of an `n × n` square matrix. -/
def rowByRow {n : Nat} (A : Fin n → Fin n → Int) : List Int :=
  rowByRowRect A

/-! ## Standard transdichotomous Word-RAM (`AC⁰` bitwise/shifts + `{+, -, *, udiv}`) -/

/-- Standard transdichotomous unit-cost Word-RAM instruction set extending `Instr` with immediate
constants, bitwise Boolean operations, variable shifts, and unsigned integer division. -/
inductive StdInstr : Type
  | one (i : Int)
  | const (i : Int) (c : Nat)
  | add (i j k : Int)
  | sub (i j k : Int)
  | mul (i j k : Int)
  | udiv (i j k : Int)
  | bitAnd (i j k : Int)
  | bitOr (i j k : Int)
  | bitXor (i j k : Int)
  | shl (i j k : Int)
  | shr (i j k : Int)
  | load (i j : Int)
  | store (i j : Int)
  | bltz (i : Int) (l : Nat)
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Embed a minimal arithmetic instruction into the standard transdichotomous Word-RAM ISA. -/
def Instr.toStd : Instr → StdInstr
  | .one i => .one i
  | .add i j k => .add i j k
  | .sub i j k => .sub i j k
  | .mul i j k => .mul i j k
  | .load i j => .load i j
  | .store i j => .store i j
  | .bltz i l => .bltz i l
  | .accept => .accept
  | .reject => .reject

/-- Predicate characterizing the minimal arithmetic-only subset of `StdInstr`. -/
def StdInstr.isMinimalArith : StdInstr → Bool
  | .one _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _
  | .load _ _ | .store _ _ | .bltz _ _ | .accept | .reject => true
  | .const _ _ | .udiv _ _ _ | .bitAnd _ _ _ | .bitOr _ _ _
  | .bitXor _ _ _ | .shl _ _ _ | .shr _ _ _ => false

@[simp]
lemma isMinimalArith_toStd (ins : Instr) : ins.toStd.isMinimalArith = true := by
  cases ins <;> rfl

/-- Bounded-step execution of a standard transdichotomous Word-RAM program `P` on `W`-bit memory. -/
def execStd {W : Nat} (P : List StdInstr) :
    (t pc : Nat) → (m : Int → BitVec W) → Option (Bool × (Int → BitVec W))
  | 0, _, _ => none
  | t + 1, pc, m =>
    let write (i : Int) (v : BitVec W) :=
      execStd P t (pc + 1) (fun x => if x = i then v else m x)
    match P.getD pc .reject with
    | .one i => write i 1
    | .const i c => write i (BitVec.ofNat W c)
    | .add i j k => write i (m j + m k)
    | .sub i j k => write i (m j - m k)
    | .mul i j k => write i (m j * m k)
    | .udiv i j k => write i (BitVec.ofNat W ((m j).toNat / (m k).toNat))
    | .bitAnd i j k => write i (m j &&& m k)
    | .bitOr i j k => write i (m j ||| m k)
    | .bitXor i j k => write i (m j ^^^ m k)
    | .shl i j k => write i (m j <<< (m k).toNat)
    | .shr i j k => write i (m j >>> (m k).toNat)
    | .load i j => write i (m (m j).toInt)
    | .store i j => write (m i).toInt (m j)
    | .bltz i l => execStd P t (if (m i).toInt < 0 then l else pc + 1) m
    | .accept => some (true, m)
    | .reject => some (false, m)

/-- `P` solves instance `x` of `Q` at word length `W` within `t` steps on the standard
transdichotomous Word RAM. -/
def Problem.SolvedByStd (Q : Problem) {n : Nat} (x : Q.Instance n)
    (P : List StdInstr) (W t : Nat) : Prop :=
  ∃ verdict m, execStd P t 0 (loadWords W ((n : Int) :: Q.input x)) = some (verdict, m) ∧
    (verdict = true ↔ Q.yes x) ∧
    Q.output x (fun a => (m ((1 + (Q.input x).length + a : Nat) : Int)).toInt)

/-- Exact step-for-step equivalence between `exec` and `execStd` under `Instr.toStd`. -/
theorem execStd_map_toStd {W : Nat} (P : List Instr) :
    ∀ (t pc : Nat) (m : Int → BitVec W),
      execStd (P.map Instr.toStd) t pc m = exec P t pc m
  | 0, _, _ => rfl
  | t + 1, pc, m => by
    have hget : (P.map Instr.toStd).getD pc .reject = (P.getD pc .reject).toStd := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases P[pc]? <;> rfl
    simp only [execStd, exec, hget]
    cases P.getD pc .reject <;> simp [Instr.toStd, execStd_map_toStd P t]

theorem Problem.SolvedBy.toStd {Q : Problem} {n : Nat} {x : Q.Instance n}
    {P : List Instr} {W t : Nat} (h : Q.SolvedBy x P W t) :
    Q.SolvedByStd x (P.map Instr.toStd) W t := by
  rcases h with ⟨v, m, hex, hv, hout⟩
  exact ⟨v, m, (execStd_map_toStd P t 0 _).trans hex, hv, hout⟩

/-- Increasing the step budget preserves any halting Word-RAM execution. -/
theorem execStd_mono {W : Nat} (P : List StdInstr) :
    ∀ {t t' : Nat} (_hle : t ≤ t') (pc : Nat) (m : Int → BitVec W)
      {res : Bool × (Int → BitVec W)},
      execStd P t pc m = some res → execStd P t' pc m = some res
  | 0, _, _, _, _, _, h => by simp [execStd] at h
  | t + 1, 0, _, _, _, _, _ => by omega
  | t + 1, t' + 1, hle, pc, m, res, h => by
    have hle' : t ≤ t' := Nat.le_of_succ_le_succ hle
    simp only [execStd] at h ⊢
    cases hpc : P.getD pc .reject <;> simp only [hpc] at h ⊢
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact execStd_mono P hle' _ _ h
    · exact h
    · exact h

/-! ## Straight-line compositional execution and exact matrix multiplication problem -/

/-- Single-step effect of a non-branching, non-halting `StdInstr` on memory `m`. -/
def stepStraightLine {W : Nat} (ins : StdInstr) (m : Int → BitVec W) :
    Option (Int → BitVec W) :=
  let upd (i : Int) (v : BitVec W) : Option (Int → BitVec W) :=
    some (fun x => if x = i then v else m x)
  match ins with
  | .one i => upd i 1
  | .const i c => upd i (BitVec.ofNat W c)
  | .add i j k => upd i (m j + m k)
  | .sub i j k => upd i (m j - m k)
  | .mul i j k => upd i (m j * m k)
  | .udiv i j k => upd i (BitVec.ofNat W ((m j).toNat / (m k).toNat))
  | .bitAnd i j k => upd i (m j &&& m k)
  | .bitOr i j k => upd i (m j ||| m k)
  | .bitXor i j k => upd i (m j ^^^ m k)
  | .shl i j k => upd i (m j <<< (m k).toNat)
  | .shr i j k => upd i (m j >>> (m k).toNat)
  | .load i j => upd i (m (m j).toInt)
  | .store i j => upd (m i).toInt (m j)
  | .bltz _ _ | .accept | .reject => none

/-- Fold a straight-line block of instructions over memory `m`. -/
def runStraightLine {W : Nat} :
    List StdInstr → (Int → BitVec W) → Option (Int → BitVec W)
  | [], m => some m
  | ins :: rest, m =>
    match stepStraightLine ins m with
    | some m' => runStraightLine rest m'
    | none => none

theorem runStraightLine_append {W : Nat} (xs ys : List StdInstr) (m : Int → BitVec W) :
    runStraightLine (xs ++ ys) m = (runStraightLine xs m).bind (runStraightLine ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, runStraightLine]
    cases stepStraightLine ins m with
    | none => rfl
    | some m' => exact ih m'

/-- Executing a straight-line block `B` positioned right after `P₀` inside `P₀ ++ B ++ P₂`
advances `pc` from `P₀.length` to `P₀.length + B.length` in `B.length` steps. -/
theorem execStd_straightLine_block {W : Nat} (P₀ B P₂ : List StdInstr) :
    ∀ (t : Nat) (m m' : Int → BitVec W),
      runStraightLine B m = some m' →
      execStd (P₀ ++ B ++ P₂) (B.length + t) P₀.length m =
        execStd (P₀ ++ B ++ P₂) t (P₀.length + B.length) m' := by
  induction B generalizing P₀ with
  | nil =>
    intro t m m' h
    simp only [runStraightLine, Option.some.injEq] at h
    subst h
    simp
  | cons ins rest ih =>
    intro t m m' h
    simp only [runStraightLine] at h
    cases hstep : stepStraightLine ins m with
    | none => simp [hstep] at h
    | some m₁ =>
      simp only [hstep] at h
      have hget : (P₀ ++ (ins :: rest) ++ P₂).getD P₀.length .reject = ins := by
        rw [List.append_assoc]
        simp [List.getD_eq_getElem?_getD]
      have hlen : (ins :: rest).length + t = (rest.length + t) + 1 := by
        simp [Nat.add_assoc, Nat.add_comm]
      have ih' : execStd (P₀ ++ (ins :: rest) ++ P₂) (rest.length + t) (P₀.length + 1) m₁ =
          execStd (P₀ ++ (ins :: rest) ++ P₂) t (P₀.length + (ins :: rest).length) m' := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (P₀ ++ [ins]) t m₁ m' h
      rw [hlen, execStd, hget]
      cases ins <;> simp [stepStraightLine] at hstep <;> subst hstep <;> exact ih'

/-- Complete straight-line program followed by `.accept` halts with `(true, m')` in
`B.length + 1` steps. -/
theorem execStd_straightLine_accept {W : Nat} (B : List StdInstr) (m m' : Int → BitVec W)
    (h : runStraightLine B m = some m') :
    execStd (B ++ [StdInstr.accept]) (B.length + 1) 0 m = some (true, m') := by
  have hblk := execStd_straightLine_block [] B [StdInstr.accept] 1 m m' h
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hblk
  rw [hblk, execStd]
  have hget : (B ++ [StdInstr.accept]).getD B.length StdInstr.reject = StdInstr.accept := by
    simp [List.getD_eq_getElem?_getD]
  rw [hget]

/-- Exact integer matrix multiplication as a Word-RAM `Problem` (following the `MinPlusProduct`
memory convention of `3sum-apsp/EndStatement.lean`): input cells `1 .. 2 n^2` contain `A` and `B`
in row-major order, and output cells `1 + 2 n^2 .. 3 n^2` contain `A * B` in row-major order. -/
def IntMatMulProblem : Problem where
  Instance n := (Fin n → Fin n → Int) × (Fin n → Fin n → Int)
  input := fun (A, B) => rowByRow A ++ rowByRow B
  output := fun {n} (A, B) out =>
    ∀ i j : Fin n, out (i.val * n + j.val) = ∑ k : Fin n, A i k * B k j

end TruthMines.Core.ComputationalModels.WordRAM
