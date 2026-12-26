module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Insert

/-!
# Statements for a uniform zero-error gap for the erasure MAC

Declares the agreement-or-erasure channel `channel`, block output `output`,
separable design predicate `Separates`, and the headline theorems
`Claim.uniform_erasure_gap`, `Claim.sum_rate_bits`, and `Claim.erasure_design_gap`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

/-- Report the common symbol, with a single erasure for all disagreements. -/
def channel {C : Type} (x y : C) : Option C := if x = y then some x else none

def output {A B C I : Type} (X : A → I → C) (Y : B → I → C) (z : A × B) (i : I) :=
  channel (X z.1 i) (Y z.2 i)

/-- Outputs distinguish all unordered pairs of distinct messages.
No restriction is imposed on the diagonal. -/
def Separates {A C I : Type} (X : A → I → C) : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → output X X (a, b) = output X X (c, d) →
    ({a, b} : Finset A) = {c, d}

/-- The two codebooks can be completely arbitrary. The sum-rate gap
holds at every length, even if the alphabet grows with the length. -/
def Claim.uniform_erasure_gap : Prop :=
  ∀ {A B C I : Type} [Fintype I] [Fintype C] [Nontrivial C] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {X : A → I → C} {Y : B → I → C},
    Injective (output X Y) →
    log (Fintype.card (A × B)) ≤ Fintype.card I * (1.49991 * log 2)

def Claim.sum_rate_bits : Prop :=
  ∀ {A B C I : Type} [Fintype I] [Fintype C] [Nontrivial C] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {X : A → I → C} {Y : B → I → C} [Nonempty I],
    Injective (output X Y) →
    (log (Fintype.card A) + log (Fintype.card B)) / log 2 / Fintype.card I ≤ 1.49991

/-- At every block length, twice the log size is below the improved
sum-rate bound up to the single additive constant log 6. -/
def Claim.erasure_design_gap : Prop :=
  ∀ {A C I : Type} {X : A → I → C} [Fintype I] [Fintype C] [Nontrivial C] [Fintype A],
    Separates X → 2 ≤ Fintype.card A →
    2 * log (Fintype.card A) ≤ log 6 + Fintype.card I * (1.49991 * log 2)

end TruthMines.Results.ErasureGap
