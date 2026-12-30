module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Classification
public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Words
public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentProgram
public import TruthMines.Core.Probability.ProbabilisticPolynomials

/-!
# Many-output circuit statement for supplied signed digits

A supplied digit is represented by its usual one-hot coordinates:
one coordinate for each value in the finite digit alphabet. This
statement counts actual binary arithmetic gates over the integers
on that encoding. It does not count the input encoders, digit
conversion, or operations in a different gate basis.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
open Brent
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit)

abbrev Inputs (n : ℕ) (a b : ℤ) := Fin n × (Bool × Digit a b)

/-- The given words on their input coordinates: false is left and true
is right. One coordinate per input position and side equals 1. -/
noncomputable def inputValues {n : ℕ} {a b : ℤ} (x y : Fin n → Digit a b) :
    Inputs n a b → ℤ := fun (i,side,k) =>
  bit ℤ (decide ((if side then y i else x i)=k))

/-- The static transfer chosen for this representation. -/
abbrev canonical (r a b : ℤ) : ℤ → ℤ :=
  localTransfer r a (transferBound (r-1) a) (transferBound (r-1) b)

/-- Fixed representation, width-independent horizon, and linear
physical gate count. One circuit at each width computes all the
bounded output digits including the high one. -/
def CarryFreeCircuit : Prop :=
  ∀ r a b : ℤ, 2<r → 0≤a → 0≤b → 2≤redundancy r a b →
    (a=1 ∨ b=1 → 3≤redundancy r a b) →
    ∃ W T : ℕ, ∀ n : ℕ, ∃ c : MultiCircuit ℤ (Inputs n a b) (Fin (n+1)),
      c.size≤W*n+1 ∧ horizon c.dag≤T ∧
      ∀ (x y : Fin n → Digit a b) (i : Fin (n+1)),
        MvPolynomial.eval (inputValues x y) (c.eval i) =
          output r (canonical r a b) (fun j => (x j).val+(y j).val) i

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
