module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Theorem
public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Timing

/-!
# Wallace's forward product of two supplied unsigned words

The same scalar-free XOR/AND circuit works for every pair of given
inputs of a fixed positive width. All output positions of the ordinary
unsigned product are present. No division, input recovery, or
translation to another gate basis is part of this statement.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct
open Brent BinaryAddition
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit)

/-- A wide native word reads out the full unsigned product, not its
truncation to either input width. -/
def fullProduct {n : ℕ} (x y : BitVec n) : BitVec (2*n) :=
  BitVec.ofNat (2*n) (x.toNat*y.toNat)

/-- Resource bounds for a physical implementation of Wallace's
published carry-save construction, followed by the existing parallel
adder. These constants are upper bounds for this implementation. -/
def SuppliedWallaceProduct : Prop :=
  ∀ n : ℕ, 0<n → ∃ c : MultiCircuit B (Inputs n) (Fin (2*n)),
    c.dag.AddMulOnly ∧ atomicGates c.dag ∧ (∀ i, atomOrGate (c.outs i)) ∧
    c.size≤12*n*n+28*n+1 ∧ horizon c.dag≤8*Nat.clog 2 (2*n)+3 ∧
    ∀ (x y : BitVec n) (i : Fin (2*n)),
      MvPolynomial.eval (inputs x y) (c.eval i)=bit B ((fullProduct x y).getLsbD i.val)

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
