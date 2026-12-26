module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Statements for the zero-error sum capacity of the integer adder

Declares the integer adder alphabet `Letter`, unique decodability `Decodes`,
achievable finite rates `rates`, zero-error sum capacity `capacity`, and the
headline theorems `Claim.capacity_gap` and `Claim.ternary`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Real

abbrev Letter (m : ℕ) := Fin (m + 2)

variable {m : ℕ} {I A B : Type}

def Decodes (X : A → I → Letter m) (Y : B → I → Letter m) : Prop :=
  ∀ a b a' b', (∀ i, (X a i).val + (Y b i).val = (X a' i).val + (Y b' i).val) →
    a = a' ∧ b = b'

def rates (m : ℕ) : Set ℝ :=
  {R | ∃ n a b : ℕ, 0 < n ∧ 0 < a ∧ 0 < b ∧
    ∃ (X : Fin a → Fin n → Letter m) (Y : Fin b → Fin n → Letter m),
      Decodes X Y ∧ R = log ((a : ℝ) * b) / log 2 / n}

def capacity (m : ℕ) := sSup (rates m)

/-- For every q=m+2 the zero-error sum capacity is separated from
log₂(2(q−2+√2)) by at least 0.00221/(q−2+√2). -/
def Claim.capacity_gap : Prop :=
  ∀ (m : ℕ),
    log (2 * ((m : ℝ) + 1)) / log 2 ≤ capacity m ∧
    capacity m ≤ log (2 * ((m : ℝ) + √2)) / log 2 - 0.00221 / ((m : ℝ) + √2)

def Claim.ternary : Prop :=
  capacity 1 ≤ 2.27024

end TruthMines.Results.IntegerAdder
