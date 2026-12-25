module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Statements for Weighted Binary Tuza Bound

Declares Fano-free binary point sets, weighted triangle packings and hitting sets
(`Point`, `FanoFree`, `Triangle`, `WeightedPacking`, `HittingSet`, `nu`, `tau`),
and the `8/3` bound `Claim.weighted_tuza`.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset

abbrev Point (n : ℕ) := Fin n → ZMod 2

/-- Exclude a restriction isomorphic to the Fano plane. In a set omitting zero,
membership of the seven nonempty sums already implies independence of the generators. -/
def FanoFree {n : ℕ} (E : Set (Point n)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a + b ∈ E → a + c ∈ E → b + c ∈ E → a + b + c ∉ E

/-- A triangle is a three-element zero-sum subset. -/
def Triangle {n : ℕ} (E : Finset (Point n)) (t : Finset (Point n)) : Prop :=
  t ⊆ E ∧ t.card = 3 ∧ ∑ x ∈ t, x = 0

/-- An integral packing. The multiplicity of each triangle is unrestricted
except for the capacity constraints at its three points. -/
def WeightedPacking {n : ℕ} (E : Finset (Point n)) (w : Point n → ℕ)
    (m : Finset (Point n) → ℕ) : Prop :=
  (∀ t, m t ≠ 0 → Triangle E t) ∧
  ∀ x ∈ E, (∑ t : Finset (Point n) with x ∈ t, m t) ≤ w x

def HittingSet {n : ℕ} (E : Finset (Point n)) (C : Finset (Point n)) : Prop :=
  C ⊆ E ∧ ∀ t, Triangle E t → ¬ Disjoint t C

/-- Maximum cardinality of a multiset of triangles with point capacities `w`. -/
noncomputable def nu {n : ℕ} (E : Finset (Point n)) (w : Point n → ℕ) : ℕ :=
  sSup {k | ∃ m, WeightedPacking E w m ∧ k = ∑ t, m t}

/-- Minimum total weight of a set meeting every triangle. -/
noncomputable def tau {n : ℕ} (E : Finset (Point n)) (w : Point n → ℕ) : ℕ :=
  sInf {k | ∃ C, HittingSet E C ∧ k = ∑ x ∈ C, w x}

/-- For every finite Fano-restriction-free binary geometry and every choice
of nonnegative integral weights, the integral triangle transversal number
is at most eight thirds of the integral triangle packing number. -/
def Claim.weighted_tuza : Prop :=
  ∀ {n : ℕ} (E : Finset (Point n)) (w : Point n → ℕ),
    0 ∉ E → FanoFree (E : Set (Point n)) → 3 * tau E w ≤ 8 * nu E w

end TruthMines.Results.BinaryTuza
