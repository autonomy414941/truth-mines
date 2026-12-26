module

public import TruthMines.Core.Combinatorics.StanleyDecomposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Statement: Unbounded failures of Stanley's depth inequality for ideals

Specification for `exists_ideal_obstruction`, certifying Koszul depth over `F₂`
and bounding Stanley depth across all finite Stanley decompositions.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset Core.Combinatorics

abbrev Cochain (W : Type) := Finset W → ZMod 2

/-- Koszul boundary over `ZMod 2`: sum over single-vertex deletions. -/
def delta {W : Type} [DecidableEq W] (f : Cochain W) (s : Finset W) : ZMod 2 :=
  ∑ i ∈ s, f (s.erase i)

def Vanishes {W : Type} [DecidableEq W] (D : Set (Finset W)) (t : Finset W) (k : ℕ) : Prop :=
  ∀ f : Cochain W, (∀ s ⊆ t, s.card = k → s ∉ D → f s = 0) →
    (∀ s ⊆ t, s.card = k + 1 → delta f s = 0) →
      ∃ g : Cochain W, (∀ s ⊆ t, s.card + 1 = k → s ∉ D → g s = 0) ∧
        ∀ s ⊆ t, s.card = k → delta g s = f s

/-- All Koszul strands of the squarefree monomial ideal over F₂ are
exact in homological degrees strictly greater than N - r. -/
def KoszulBound {W : Type} [DecidableEq W] [Fintype W] (D : Set (Finset W)) (r : ℕ) : Prop :=
  ∀ (t l : Finset W), l ⊆ t → ∀ k : ℕ, k + Fintype.card W < t.card + r →
    Vanishes {s | l ∪ s ∈ D} t k

/-- Every space lies in the module, and every exponent of the module
belongs to exactly one space. No squarefreeness is required of bases. -/
def Decomposes {W : Type} [Fintype W] (D : Set (Finset W)) (P : Finset (Space W)) : Prop :=
  (∀ p ∈ P, ∀ a, p.contains a → supp a ∈ D) ∧
  ∀ a, supp a ∈ D → ∃! p, p ∈ P ∧ p.contains a

/-- D is the upward family of squarefree supports in the ideal. We
certify vanishing over F₂ in all Koszul multidegrees and bound the
free variables in arbitrary finite decompositions of all exponents. -/
def Claim.exists_ideal_obstruction : Prop :=
  ∀ k : ℕ,
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Set (Finset W)) (r : ℕ),
      D.Nonempty ∧ ∅ ∉ D ∧ (∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) ∧ r ≤ Fintype.card W ∧
      KoszulBound D r ∧ (∃ P, Decomposes D P) ∧
      ∀ P : Finset (Space W), Decomposes D P → ∃ p ∈ P, p.free.card + k < r

end TruthMines.Results.StanleyIdeal
