module

public import TruthMines.Results.MultiplicativeComplexity.Statement
public import TruthMines.Results.MultiplicativeComplexity.OutputProjections

/-!
# Separations with Few AND Gates or Few Outputs

Obuchi's map separates multiplicative complexity from quadratic multiplicative complexity with
six inputs, five outputs, and six AND gates. The propositions here ask how small a separation
can be. None of them is proved in this library; individual docstrings note external results where known.
-/

@[expose] public section

namespace TruthMines.Results.MultiplicativeComplexity

/-- On six inputs, a map that has a quadratic circuit and a circuit with at most five AND gates
has a quadratic circuit with the same number of AND gates.

Outside this library, checked on 2026-11-30: my-name-is-yu/math gives a written proof for every
number of inputs. -/
def NoSeparationUpToFiveGatesOnSixInputs : Prop :=
  ∀ (k : ℕ) (f : (Fin 6 → F) → Fin k → F), (∃ t, QMCLe f t) → ∀ t ≤ 5, MCLe f t → QMCLe f t

/-- Up to a multiple of a nonzero direction other than the three with bit masks 8, 16, and 24,
no circuit with five AND gates computes `Qmap`. -/
def OtherOutputProjectionsNeedSixGates : Prop :=
  ∀ m : Fin 32, m ≠ 0 → m ≠ 8 → m ≠ 16 → m ≠ 24 → ∀ e : (Fin 6 → F) → F,
    ¬ MCLe (fun x a => Qmap x a + OutputProjections.direction m a * e x) 5

/-- Some map with three outputs separates the two measures.

Outside this library, checked on 2026-11-30: my-name-is-yu/math and xennygrimmato/math find none
on seven or fewer inputs and leave more inputs open. -/
def SeparationWithThreeOutputs : Prop :=
  ∃ (n : ℕ) (f : (Fin n → F) → Fin 3 → F), Separates f

/-- Some map with four outputs separates the two measures.

Outside this library, checked on 2026-11-30: my-name-is-yu/math and xennygrimmato/math each
report such a map on six inputs, the first with Lean proofs. -/
def SeparationWithFourOutputs : Prop :=
  ∃ (n : ℕ) (f : (Fin n → F) → Fin 4 → F), Separates f

/-- Some map on five inputs separates the two measures.

Outside this library, checked on 2026-11-30: xennygrimmato/math reports by computation that no
such map exists. -/
def SeparationOnFiveInputs : Prop :=
  ∃ (k : ℕ) (f : (Fin 5 → F) → Fin k → F), Separates f

/-- Some map separates the two measures with at most five AND gates.

Outside this library, checked on 2026-11-30: my-name-is-yu/math gives a written proof that no
such map exists. -/
def SeparationWithFiveGates : Prop :=
  ∃ (n k : ℕ) (f : (Fin n → F) → Fin k → F), (∃ t, QMCLe f t) ∧ MCLe f 5 ∧ ¬ QMCLe f 5

end TruthMines.Results.MultiplicativeComplexity
