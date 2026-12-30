module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Theorem
public import TruthMines.Core.Probability.ProbabilisticPolynomials
public import Mathlib.Data.ZMod.Basic
public import Init.Data.BitVec.Bitblast

/-!
# Forward parallel addition on two supplied binary words

The two primitive gates are ordinary XOR and AND, interpreted by the
existing shared arithmetic DAG over `ZMod 2`. Inputs are the individual
bits of two *given* words. Output labels are the sum bits and the final
carry. Sizes and depths refer only to this graph: no conversion to a
different logical gate basis is charged or asserted here.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Brent
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit)

abbrev B := ZMod 2
abbrev Inputs (n : ℕ) := Bool × Fin n

/-- False selects the left word and true the right word. -/
def inputs {n : ℕ} (x y : BitVec n) (v : Inputs n) : B :=
  bit B (if v.1 then y.getLsbD v.2.val else x.getLsbD v.2.val)

/-- The last carry is named separately from the n low bits of the native sum. -/
def output {n : ℕ} (x y : BitVec n) : Option (Fin n) → Bool
  | none => BitVec.carry n x y false
  | some i => (x+y).getLsbD i.val

theorem encode_xor (x y : Bool) :
    bit B (x ^^ y) = bit B x + bit B y := by cases x <;> cases y <;> decide

theorem encode_and (x y : Bool) :
    bit B (x && y) = bit B x * bit B y := by cases x <;> cases y <;> decide

/-- Main fixed-data forward arithmetic specification: the quantitative
binary-adder bound of Ladner--Fischer (1980), §4, with zero initial carry. -/
def SuppliedBinaryAdder : Prop :=
  ∀ n : ℕ, 0<n → ∃ c : MultiCircuit B (Inputs n) (Option (Fin n)),
    c.dag.AddMulOnly ∧ atomicGates c.dag ∧ (∀ i, atomOrGate (c.outs i)) ∧
    c.size ≤ 14*n ∧ horizon c.dag ≤ 2*Nat.clog 2 n+2 ∧
    ∀ (x y : BitVec n) i, MvPolynomial.eval (inputs x y) (c.eval i)=bit B (output x y i)

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
