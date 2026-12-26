module

public import TruthMines.Results.BlackwellFeedback.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-!
# Statement: The one-way endpoints for cancellative pairs

Specification for `corner_bound`, `corner_bound_nat`, and `no_feedback_corner`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative

open Finset
open scoped Classical

variable {I : Type*} [DecidableEq I]

abbrev Family (I : Type*) := Finset (Finset I)

/-- Every b in G can be erased from members of F without ambiguity. -/
def Decodes (F G : Family I) : Prop :=
  ∀ a ∈ F, ∀ a' ∈ F, ∀ b ∈ G, a \ b = a' \ b → a = a'

end TruthMines.Cancellative

namespace TruthMines.Results.CancellativeRegion

open Finset Real TruthMines.Cancellative TruthMines.BMC.Feedback
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- A bound for the two rates on every finite ground set, in nats. -/
def Claim.corner_bound.{u} : Prop :=
  ∀ {I : Type u} [DecidableEq I] {F G : Family I} {s : Finset I},
    Decodes F G → Decodes G F →
    F ⊆ s.powerset → G ⊆ s.powerset →
    F.Nonempty → G.Nonempty →
    42 * log F.card ≤ 101 * (s.card * log 2 - log G.card)

/-- Cardinality form, including empty families. -/
def Claim.corner_bound_nat.{u} : Prop :=
  ∀ {I : Type u} [DecidableEq I] {F G : Family I} {s : Finset I},
    Decodes F G → Decodes G F →
    F ⊆ s.powerset → G ⊆ s.powerset →
    F.card^42 * G.card^101 ≤ 2^(101*s.card)

/-- If the second zero-error rate is 1−d, the first is at most
101d/42. The inequality is homogeneous in the block length. -/
def Claim.no_feedback_corner : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] {n : ℕ} [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n}, NoFeedback u v →
    42 * log (Fintype.card A) ≤ 101 * (n * log 2 - log (Fintype.card B))

end TruthMines.Results.CancellativeRegion
