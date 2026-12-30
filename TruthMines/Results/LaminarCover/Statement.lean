module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Find

/-! Minimum integral cover and a common certificate for a family of profiles.

The application is to the first Hodge index on a rooted forest. A
vertex contributes a signed deficit and can receive contributions
at every allowed vertex below it, including its leaves. The allowed
sets are laminar. A disjoint subcollection models a cut by mutually
incomparable vertices. We allow equal sets, so unary paths do not
require a separate convention. The last assertion applies to an
orbit of profiles admitting one simultaneous minimizing conjugate.

These are statements of discrete optimization only. They assume no
implication from a numerical bound to geometric coniveau. -/

@[expose] public section

namespace TruthMines.Results.LaminarCover

open Finset

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
  {S : ι → Finset α} {w : ι → ℤ} {x : α → ℕ} {D : Finset ι}

/-- The allowed sets form a laminar family of nonempty sets. -/
def Nested (S : ι → Finset α) : Prop :=
  (∀ i, (S i).Nonempty) ∧
    ∀ i j, Disjoint (S i) (S j) ∨ S i ⊆ S j ∨ S j ⊆ S i

/-- The signed demands are met by nonnegative integral supplies. -/
def Covers (S : ι → Finset α) (w : ι → ℤ) (x : α → ℕ) : Prop :=
  ∀ i, w i ≤ ((∑ a ∈ S i, x a : ℕ) : ℤ)

/-- A choice of disjoint demands, including the empty choice. -/
def Cut (S : ι → Finset α) (D : Finset ι) : Prop :=
  (D : Set ι).PairwiseDisjoint S

/-- Cover of minimum total cost. -/
def Optimal (S : ι → Finset α) (w : ι → ℤ) (x : α → ℕ) : Prop :=
  Covers S w x ∧ ∀ y, Covers S w y → (∑ a, x a) ≤ ∑ a, y a

/-- A certificate records tight disjoint demands covering the support. -/
def Certifies (S : ι → Finset α) (w : ι → ℤ) (x : α → ℕ) (D : Finset ι) : Prop :=
  Cut S D ∧ (∀ i ∈ D, w i = ((∑ a ∈ S i, x a : ℕ) : ℤ)) ∧
    ∀ a, 0 < x a → ∃ i ∈ D, a ∈ S i

/-- Every optimal assignment, without a uniqueness assumption,
has a certificate. The converse holds for any feasible assignment. -/
def Claim.certificate : Prop :=
  ∀ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (S : ι → Finset α) (w : ι → ℤ) (x : α → ℕ), Nested S →
    (Optimal S w x ↔ Covers S w x ∧ ∃ D, Certifies S w x D)

/-- Exact strong duality with integer witnesses. -/
def Claim.duality : Prop :=
  ∀ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (S : ι → Finset α) (w : ι → ℤ), Nested S →
    ∃ (x : α → ℕ) (D : Finset ι), Optimal S w x ∧ Cut S D ∧
      (∑ i ∈ D, w i) = ((∑ a, x a : ℕ) : ℤ) ∧
      ∀ E, Cut S E → (∑ i ∈ E, w i) ≤ ∑ i ∈ D, w i

/-- One minimizing profile suffices for a single cut to detect
all simultaneous lower bounds, even for an infinite parameter set. -/
def Claim.orbit : Prop :=
  ∀ {ι α U : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (S : ι → Finset α) (w : U → ι → ℤ), Nested S →
    (∃ u, ∀ v i, w u i ≤ w v i) →
    ∃ D, Cut S D ∧ ∀ c : ℤ,
      (∀ u x, Covers S (w u) x → c ≤ ((∑ a, x a : ℕ) : ℤ)) ↔
      (∀ u, c ≤ ∑ i ∈ D, w u i)

end TruthMines.Results.LaminarCover
