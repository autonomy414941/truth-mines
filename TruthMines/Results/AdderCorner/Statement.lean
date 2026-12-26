module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Statement: The unit-rate corner of the zero-error binary adder

Specification for `finite_bound`, `outer`, and `corner`, bounding the second
rate of a uniquely decodable binary adder code pair as the first rate approaches one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Real
open scoped Classical

abbrev Word (I : Type) := I → Bool

variable {I A B : Type} (X : A → Word I) (Y : B → Word I)

def Decodes : Prop :=
  ∀ a b a' b', (∀ i, (X a i).toNat + (Y b i).toNat = (X a' i).toNat + (Y b' i).toNat) →
    a = a' ∧ b = b'

/-- Downward closure of the finite zero-error rate pairs, then topological
closure, in bits per channel use. -/
def Achievable (r s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (_ : 0 < n) (A B : Finset (Word (Fin n))),
    A.Nonempty ∧ B.Nonempty ∧ Decodes (fun a : A ↦ a.val) (fun b : B ↦ b.val) ∧
      (r-ε) * n * log 2 ≤ log A.card ∧ (s-ε) * n * log 2 ≤ log B.card

end TruthMines.AdderCorner

namespace TruthMines.Results.AdderCorner

open Real TruthMines.AdderCorner

/-- A finite family of supporting inequalities, for any block length
and any finite nonempty message alphabets. -/
def Claim.finite_bound : Prop :=
  ∀ {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {X : A → Word I} {Y : B → Word I},
    Decodes X Y → ∀ {t : ℝ}, 0 < t →
    log (Fintype.card B) ≤ 0.37965 * Fintype.card I * log 2 +
      (1+t) * (Fintype.card I * log 2 - log (Fintype.card A)) +
      6 * Fintype.card I * log 2 / t

def Claim.outer : Prop :=
  ∀ {r s : ℝ}, Achievable r s → ∀ {t : ℝ}, 0 < t →
    s ≤ 0.37965 + (1+t)*(1-r) + 6/t

/-- Corner of the zero-error region of the two-user binary adder. -/
def Claim.corner : Prop :=
  ∀ {s : ℝ}, Achievable 1 s → s ≤ 0.37965

end TruthMines.Results.AdderCorner
