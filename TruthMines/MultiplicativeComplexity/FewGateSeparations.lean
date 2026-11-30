import TruthMines.Frontier
import TruthMines.MultiplicativeComplexity.OutputProjections

/-!
# Separations with few AND gates or few outputs

Obuchi's map separates multiplicative complexity from quadratic multiplicative complexity with
six inputs, five outputs, and six AND gates. The propositions here ask how small a separation
can be. None of them is proved in this library.

`experiments/few-gate-separations` holds an exhaustive search on six inputs. It supports the two
propositions about four and five gates and the proposition about output projections. The search
is a C program, and Lean has not checked its result.
-/

namespace TruthMines.MultiplicativeComplexity

open SixVsSeven

/-- No nonzero `𝔽₂`-combination of the outputs of `f` is an affine function of the inputs. -/
def IndependentOutputs {I O : Type} [Fintype I] [Fintype O] (f : (I → F) → O → F) : Prop :=
  ∀ c : O → F, (∃ (c₀ : F) (l : I → F), ∀ x, ∑ o, c o * f x o = c₀ + ∑ i, l i * x i) → c = 0

/-- On six inputs, three independent quadratic outputs that four AND gates compute also have a
quadratic circuit with four AND gates.

The exhaustive search finds no counterexample. -/
@[open_question]
def NoSeparationWithFourGatesOnSixInputs : Prop :=
  ∀ f : (Fin 6 → F) → Fin 3 → F, IndependentOutputs f → (∃ t, QMCLe f t) → MCLe f 4 → QMCLe f 4

/-- On six inputs, four independent quadratic outputs that five AND gates compute also have a
quadratic circuit with five AND gates.

The exhaustive search finds no counterexample. -/
@[open_question]
def NoSeparationWithFiveGatesOnSixInputs : Prop :=
  ∀ f : (Fin 6 → F) → Fin 4 → F, IndependentOutputs f → (∃ t, QMCLe f t) → MCLe f 5 → QMCLe f 5

/-- Up to a multiple of a nonzero direction other than the three with bit masks 8, 16, and 24,
no circuit with five AND gates computes `Qmap`.

The exhaustive search supports this, together with a search over quadratic circuits in
`experiments/output-projections`. -/
@[open_question]
def OtherOutputProjectionsNeedSixGates : Prop :=
  ∀ m : Fin 32, m ≠ 0 → m ≠ 8 → m ≠ 16 → m ≠ 24 → ∀ e : (Fin 6 → F) → F,
    ¬ MCLe (fun x a => Qmap x a + OutputProjections.direction m a * e x) 5

/-- Some map with three outputs separates the two measures. -/
@[open_question]
def SeparationWithThreeOutputs : Prop :=
  ∃ (n : ℕ) (f : (Fin n → F) → Fin 3 → F), Separates f

/-- Some map with four outputs separates the two measures. -/
@[open_question]
def SeparationWithFourOutputs : Prop :=
  ∃ (n : ℕ) (f : (Fin n → F) → Fin 4 → F), Separates f

/-- Some map on five inputs separates the two measures. -/
@[open_question]
def SeparationOnFiveInputs : Prop :=
  ∃ (k : ℕ) (f : (Fin 5 → F) → Fin k → F), Separates f

/-- Some map separates the two measures with at most five AND gates. -/
@[open_question]
def SeparationWithFiveGates : Prop :=
  ∃ (n k : ℕ) (f : (Fin n → F) → Fin k → F), (∃ t, QMCLe f t) ∧ MCLe f 5 ∧ ¬ QMCLe f 5

end TruthMines.MultiplicativeComplexity
