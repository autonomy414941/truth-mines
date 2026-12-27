module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterLanguage

/-! Quantitative simulation of finite-register programs with bounded
unary values and finite arrays by genuine finite-stack Turing machines.
The machine is fixed by the program alone, while the overhead bound
depends on the data size and the number of high-level instructions
actually executed. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Turing

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- All scalar magnitudes and each encoded array's symbol length are
bounded. This is a bound on real data storage, not word-bit complexity
for arbitrarily large integers. -/
def Registers.SizeBound (M : Registers S A) (B : ℕ) : Prop :=
  (∀ r, M.scalar r ≤ B) ∧ ∀ a, (encodeCells (M.array a)).length ≤ B

/-- A data operation uses only one logical instruction; sequence and
control flow are accounted for separately. -/
def RegCmd.Atomic : RegCmd S A → Prop
  | .seq _ _ | .ifNonzero _ _ _ | .whileNonzero _ _ => False
  | _ => True

theorem RegExec.atomic_cost_le {p : RegCmd S A} {M N : Registers S A} {t B : ℕ}
    (h : RegExec p M N t) (ha : p.Atomic) (hB : M.SizeBound B) :
    t ≤ 30*B+20 := by
  cases h with
  | skip => omega
  | inc => omega
  | dec => omega
  | clear M r =>
      have := hB.1 r
      omega
  | copy M src dst hne =>
      have := hB.1 src
      have := hB.1 dst
      omega
  | add M src dst =>
      have := hB.1 src
      omega
  | sub M src dst =>
      have := hB.1 src
      omega
  | get M a idx dst hne pre post v hA hI =>
      have := hB.1 idx
      have := hB.1 dst
      have := hB.2 a
      omega
  | put M a idx value hne pre post old hA hI =>
      have := hB.1 idx
      have := hB.1 value
      have := hB.2 a
      omega
  | cons M a v =>
      have := hB.1 v
      omega
  | tail M a v vs h =>
      have hh := hB.2 a
      rw [h, encodeCells_length, List.sum_cons, List.length_cons] at hh
      omega
  | clearArray M a =>
      have := hB.2 a
      omega
  | seq => exact False.elim ha
  | ifTrue => exact False.elim ha
  | ifFalse => exact False.elim ha
  | whileFalse => exact False.elim ha
  | whileTrue => exact False.elim ha

/-- Unit-cost executions of all the structured programs, with an
explicit bound on the data present at each atomic operation. Branch
tests and loop tests are each one instruction. -/
inductive BoundedUnitExec (B : ℕ) :
    RegCmd S A → Registers S A → Registers S A → ℕ → Prop
  | atom {p : RegCmd S A} {M N : Registers S A} {t : ℕ} :
      p.Atomic → RegExec p M N t → M.SizeBound B → BoundedUnitExec B p M N 1
  | seq {p q : RegCmd S A} {M N P : Registers S A} {n m : ℕ} :
      BoundedUnitExec B p M N n → BoundedUnitExec B q N P m →
      BoundedUnitExec B (.seq p q) M P (n+m)
  | ifTrue {r : S} {p q : RegCmd S A} {M N : Registers S A} {n : ℕ} :
      0 < M.scalar r → BoundedUnitExec B p M N n →
      BoundedUnitExec B (.ifNonzero r p q) M N (1+n)
  | ifFalse {r : S} {p q : RegCmd S A} {M N : Registers S A} {n : ℕ} :
      M.scalar r = 0 → BoundedUnitExec B q M N n →
      BoundedUnitExec B (.ifNonzero r p q) M N (1+n)
  | whileFalse {r : S} {p : RegCmd S A} {M : Registers S A} :
      M.scalar r = 0 → BoundedUnitExec B (.whileNonzero r p) M M 1
  | whileTrue {r : S} {p : RegCmd S A} {M N P : Registers S A} {n m : ℕ} :
      0 < M.scalar r → BoundedUnitExec B p M N n →
      BoundedUnitExec B (.whileNonzero r p) N P m →
      BoundedUnitExec B (.whileNonzero r p) M P (1+n+m)

/-- The implementation cost is at most linear in the maximum encoded
data bound per high-level instruction, independent of the program. -/
theorem BoundedUnitExec.toRegExec {B : ℕ} {p : RegCmd S A} {M N : Registers S A} {steps : ℕ}
    (h : BoundedUnitExec B p M N steps) :
    ∃ t ≤ (30*B+20)*steps, RegExec p M N t := by
  induction h with
  | atom ha hr hB =>
      exact ⟨_, by simpa using hr.atomic_cost_le ha hB, hr⟩
  | seq hp hq ihp ihq =>
      obtain ⟨n, hn, h₁⟩ := ihp
      obtain ⟨m, hm, h₂⟩ := ihq
      exact ⟨n+m, by rw [Nat.mul_add]; omega, RegExec.seq h₁ h₂⟩
  | ifTrue ht hp ih =>
      obtain ⟨n, hn, h₁⟩ := ih
      exact ⟨1+n, by rw [Nat.mul_add, Nat.mul_one]; omega, RegExec.ifTrue ht h₁⟩
  | ifFalse ht hq ih =>
      obtain ⟨n, hn, h₁⟩ := ih
      exact ⟨1+n, by rw [Nat.mul_add, Nat.mul_one]; omega, RegExec.ifFalse ht h₁⟩
  | whileFalse hz =>
      exact ⟨1, by rw [Nat.mul_one]; omega, RegExec.whileFalse hz⟩
  | whileTrue ht hp hl ihp ihl =>
      obtain ⟨n, hn, h₁⟩ := ihp
      obtain ⟨m, hm, h₂⟩ := ihl
      exact ⟨1+n+m, by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega,
        RegExec.whileTrue ht h₁ h₂⟩

omit [DecidableEq S] [DecidableEq A] in
theorem Registers.SizeBound.mono {M : Registers S A} {B C : ℕ}
    (h : M.SizeBound B) (hBC : B ≤ C) : M.SizeBound C :=
  ⟨fun r => (h.1 r).trans hBC, fun a => (h.2 a).trans hBC⟩

theorem BoundedUnitExec.mono {B C : ℕ} {p : RegCmd S A} {M N : Registers S A}
    {n : ℕ} (h : BoundedUnitExec B p M N n) (hBC : B ≤ C) : BoundedUnitExec C p M N n := by
  induction h with
  | atom ha hr hB => exact .atom ha hr (hB.mono hBC)
  | seq h₁ h₂ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifTrue ht hp ih => exact .ifTrue ht ih
  | ifFalse ht hq ih => exact .ifFalse ht ih
  | whileFalse hz => exact .whileFalse hz
  | whileTrue ht hp hl ihp ihl => exact .whileTrue ht ihp ihl

variable [Fintype S] [Fintype A]

/-- Every finite register state has a finite encoded-data bound. -/
def Registers.dataSize (M : Registers S A) : ℕ :=
  max (Finset.univ.sup M.scalar)
    (Finset.univ.sup (fun a => (encodeCells (M.array a)).length))

omit [DecidableEq S] [DecidableEq A] in
theorem Registers.sizeBound_dataSize (M : Registers S A) : M.SizeBound M.dataSize := by
  constructor
  · intro r
    exact (Finset.le_sup (f := M.scalar) (Finset.mem_univ r)).trans (le_max_left _ _)
  · intro a
    exact (Finset.le_sup (f := fun a => (encodeCells (M.array a)).length)
      (Finset.mem_univ a)).trans (le_max_right _ _)

private theorem atom_bounded {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : RegExec p M N t) (ha : p.Atomic) :
    ∃ B n, BoundedUnitExec B p M N n :=
  ⟨M.dataSize, 1, .atom ha h M.sizeBound_dataSize⟩

/-- Bounded unit executions are not a restriction on the possible
terminating computations: every terminating logical execution has a
finite data bound and a corresponding unit-instruction run. -/
theorem RegExec.exists_boundedUnitExec {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : RegExec p M N t) : ∃ B n, BoundedUnitExec B p M N n := by
  induction h with
  | skip M => exact atom_bounded (.skip M) trivial
  | inc M r => exact atom_bounded (.inc M r) trivial
  | dec M r => exact atom_bounded (.dec M r) trivial
  | clear M r => exact atom_bounded (.clear M r) trivial
  | copy M src dst hne => exact atom_bounded (.copy M src dst hne) trivial
  | add M src dst => exact atom_bounded (.add M src dst) trivial
  | sub M src dst => exact atom_bounded (.sub M src dst) trivial
  | get M a idx dst hne pre post v hA hI =>
      exact atom_bounded (.get M a idx dst hne pre post v hA hI) trivial
  | put M a idx value hne pre post old hA hI =>
      exact atom_bounded (.put M a idx value hne pre post old hA hI) trivial
  | cons M a v => exact atom_bounded (.cons M a v) trivial
  | tail M a v vs ha => exact atom_bounded (.tail M a v vs ha) trivial
  | clearArray M a => exact atom_bounded (.clearArray M a) trivial
  | seq hp hq ihp ihq =>
      obtain ⟨B,n,h₁⟩ := ihp
      obtain ⟨C,m,h₂⟩ := ihq
      exact ⟨max B C,n+m,.seq (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
  | ifTrue ht hp ih =>
      obtain ⟨B,n,h₁⟩ := ih
      exact ⟨B,1+n,.ifTrue ht h₁⟩
  | ifFalse ht hq ih =>
      obtain ⟨B,n,h₁⟩ := ih
      exact ⟨B,1+n,.ifFalse ht h₁⟩
  | whileFalse hz => exact ⟨0,1,.whileFalse hz⟩
  | whileTrue ht hp hlo ihp ihl =>
      obtain ⟨B,n,h₁⟩ := ihp
      obtain ⟨C,m,h₂⟩ := ihl
      exact ⟨max B C,1+n+m,.whileTrue ht (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

/-- Uniform bounded-data register-machine simulation. The actual
compiled finite-stack machine is chosen from the program only (not B,
the input or its execution); for any terminating run the overhead is
at most (30 B + 20) times the instruction count plus one halting step.
In particular polynomial-size data cause at most polynomial overhead. -/
theorem BoundedUnitExec.outputs {B : ℕ} {p : RegCmd S A} {M N : Registers S A} {steps : ℕ}
    (h : BoundedUnitExec B p M N steps)
    (input output : RegisterStack S A) (xs ys : List Bool)
    (hinit : M.encoded = fun k => if k = input then xs else [])
    (hfinal : N.encoded = fun k => if k = output then ys else []) :
    ∃ t ≤ (30*B+20)*steps+1,
      Nonempty (TM2OutputsInTime (p.lower.machine input output) xs (some ys) t) := by
  obtain ⟨n, hn, hr⟩ := h.toRegExec
  obtain ⟨t, ht, htm⟩ := hr.outputs input output xs ys hinit hfinal
  exact ⟨t, by omega, htm⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

