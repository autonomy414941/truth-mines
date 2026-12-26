module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Statement: Recovering sets in the Boolean lattice

Specification for `log_bound` and `recovering_bound`, keeping Bidkhori and
Huang's literal four-distinct-member hypothesis in Definition 2.2.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset
open scoped Classical

variable {Ω Γ I : Type}

def unions (X : Ω → Finset I) (z : Ω × Ω) := X z.1 ∪ X z.2
def meets (X : Ω → Finset I) (z : Ω × Ω) := X z.1 ∩ X z.2

def Separates (f : Ω × Ω → Γ) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    f (a,b) ≠ f (c,d) ∧ f (a,b) ≠ f (a,c)

def Recovering (C : Finset (Finset I)) : Prop :=
  Separates (unions (Subtype.val : ↥C → Finset I)) ∧
  Separates (meets (Subtype.val : ↥C → Finset I))

end TruthMines.RecoveringSets

namespace TruthMines.Results.RecoveringSets

open Finset Real TruthMines.RecoveringSets

def Claim.log_bound : Prop :=
  ∀ {I : Type} [Fintype I] {C : Finset (Finset I)}, Recovering C →
    2 * log C.card ≤ log 3 + 0.8074 * Fintype.card I * log 2

/-- Every recovering set on the n-dimensional Boolean lattice has
at most √3 · 2^(0.4037 n) members, with powers cleared. -/
def Claim.recovering_bound : Prop :=
  ∀ {n : ℕ} {R : Finset (Finset (Fin n))}, Recovering R →
    R.card ^ 10000 ≤ 3 ^ 5000 * 2 ^ (4037 * n)

end TruthMines.Results.RecoveringSets
