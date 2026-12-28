module

public import TruthMines.Core.Complexity.Sparsification.CNF
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exact native target: zero infimal exponential rate for every fixed
CNF width. The statement uses a genuine finite-alphabet Mathlib TM2,
arbitrary canonical binary variable names, and the number of distinct
variables of the native formula. It does not assert a single uniform
subexponential counting machine over all widths or exponents. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FixedWidthSubexponentialSAT

open Turing
open TruthMines.Core.Complexity.CookLevin
open TruthMines.Core.Complexity.Sparsification

/-- The finite-alphabet restriction and binary input/output of an
ordinary deterministic finite-stack Turing machine. -/
structure BinaryMachine where
  machine : FinTM2
  finiteAlphabets : ∀ k : machine.K, Fintype (machine.Γ k)
  inputAlphabet : Bool ≃ machine.Γ machine.k₀
  outputAlphabet : Bool ≃ machine.Γ machine.k₁

/-- The conventional width-at-most-k SAT language of canonical binary
CNF words; malformed or over-width words are outside the language. -/
def WidthSAT (k : ℕ) (xs : List Bool) : Prop :=
  ∃ φ : CNF, encodeCNFBits φ = xs ∧
    (∀ c ∈ φ, c.length ≤ k) ∧ φ.Satisfiable

/-- Number of distinct variables on well-formed words of the specified
width, and zero on input words to be rejected by syntax/width checks. -/
noncomputable def variableCount (k : ℕ) (xs : List Bool) : ℕ :=
  match decodeCNFBits xs with
  | none => 0
  | some φ =>
      if φ.all (fun c => decide (c.length ≤ k)) then (usedVariables φ).card else 0

/-- For each fixed width and each positive exponential rate, a single
deterministic bit machine decides the complete width-restricted SAT
language in polynomial(input length) times that exponential rate in
the number of distinct variables. The time is actual symbol-step
time, not an arithmetic-operation oracle. -/
def Claim.fixedWidthZeroExponentialRate : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ M : BinaryMachine, ∃ C d : ℕ, ∀ xs : List Bool,
      ∃ t : ℕ, ∃ b : Bool,
        (b = true ↔ WidthSAT k xs) ∧
        Nonempty (TM2OutputsInTime M.machine (xs.map M.inputAlphabet)
          (some [M.outputAlphabet b]) t) ∧
        (t : ℝ) ≤ (C : ℝ) * ((xs.length : ℝ)+1)^d *
          Real.exp (ε*(variableCount k xs : ℝ))

end TruthMines.Results.FixedWidthSubexponentialSAT
