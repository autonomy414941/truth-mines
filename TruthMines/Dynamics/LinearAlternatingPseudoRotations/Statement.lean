module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Definitions and Claims for Linear Alternating Label Counts in Ultra-Formal Pseudo-Rotations

Defines `partnerSet`, `IsMatchedPair`, `HasMatchedPairs`, `IsUltraFormalPseudoRotation`,
`IsNormalized`, `rationalRank`, and `maxAlternatingCount` following Çineli–Ginzburg–Gürel
(`arXiv:2611.17542v1`, Definition 5.1 & Theorem 5.2), and declares the five headline claims
settling Remark 6.4 and the two-sided linear growth law `Q(n) = Θ(n)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Dynamics.LinearAlternatingPseudoRotations

open scoped BigOperators

/-- The partner set `𝒲_z = ((X ∪ Y) \ {z}) ∪ {-y / 2 | y ∈ Y \ {z}}`. -/
noncomputable def partnerSet (X Y : Finset ℝ) (z : ℝ) : Finset ℝ :=
  ((X ∪ Y).erase z) ∪ ((Y.erase z).image (fun y => -y / 2))

/-- A `2`-element subset `P ⊆ W` is `z`-matched if the sum of its two elements lies in `ℤ · z`. -/
def IsMatchedPair (W : Finset ℝ) (z : ℝ) (P : Finset ℝ) : Prop :=
  P ⊆ W ∧ P.card = 2 ∧ ∃ m : ℤ, (∑ w ∈ P, w) = (m : ℝ) * z

/-- Condition `(P)` at target `z`: `𝒲_z` contains `q` pairwise disjoint `z`-matched pairs. -/
def HasMatchedPairs (X Y : Finset ℝ) (z : ℝ) (q : ℕ) : Prop :=
  ∃ M : Finset (Finset ℝ),
    (∀ P ∈ M, IsMatchedPair (partnerSet X Y z) z P) ∧
    (M : Set (Finset ℝ)).PairwiseDisjoint id ∧
    M.card = q

/-- **Definition 5.1 (Çineli–Ginzburg–Gürel, `arXiv:2611.17542v1`)**:
Ultra-formal pseudo-rotation. -/
def IsUltraFormalPseudoRotation (X Y : Finset ℝ) : Prop :=
  Disjoint X Y ∧
  (∀ u ∈ X ∪ Y, 0 < u) ∧
  (∀ u ∈ X ∪ Y, ∀ v ∈ X ∪ Y, u ≠ v → Irrational (u / v)) ∧
  (∀ z ∈ X ∪ Y, HasMatchedPairs X Y z Y.card)

/-- Normalization condition `(N)` of Çineli–Ginzburg–Gürel Theorem 5.2 (`arXiv:2611.17542v1`). -/
def IsNormalized (X Y : Finset ℝ) : Prop :=
  (∑ x ∈ X, x) + (1 / 2 : ℝ) * (∑ y ∈ Y, y) = 1 / 2

/-- The `ℚ`-linear rank (`dim_ℚ span_ℚ (X ∪ Y)`) of an ultra-formal pseudo-rotation. -/
noncomputable def rationalRank (X Y : Finset ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ ((X ∪ Y : Finset ℝ) : Set ℝ))

/-- `maxAlternatingCount n` (`Q(n)`): the largest number of alternating labels `|Y|` in an
ultra-formal pseudo-rotation `(X, Y)` with `|X| = n` non-alternating labels. -/
noncomputable def maxAlternatingCount (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ X Y : Finset ℝ,
    IsUltraFormalPseudoRotation X Y ∧ X.card = n ∧ Y.card = q}

/-- Çineli–Ginzburg–Gürel, Remark 6.4 (`arXiv:2611.17542v1`). -/
def LinearlyManyNonAlternatingLabelsSuffice : Prop :=
  ∃ C : ℕ, ∀ q : ℕ, ∃ X Y : Finset ℝ,
    IsUltraFormalPseudoRotation X Y ∧ IsNormalized X Y ∧ Y.card = q ∧ X.card ≤ C * (q + 1)

/-! ## Claims -/

def Claim.linearlyManyNonAlternatingLabelsSuffice : Prop :=
  LinearlyManyNonAlternatingLabelsSuffice

def Claim.ultraFormalPseudoRotation_add_three_le : Prop :=
  ∀ {X Y : Finset ℝ}, IsUltraFormalPseudoRotation X Y → 1 ≤ Y.card → Y.card + 3 ≤ X.card

def Claim.ultraFormalPseudoRotation_card_le : Prop :=
  ∀ {X Y : Finset ℝ}, IsUltraFormalPseudoRotation X Y → Y.card ≤ X.card - 3

def Claim.exists_normalized_rankTwo_ultraFormalPseudoRotation : Prop :=
  ∀ (n q : ℕ), 1 ≤ q → 11 * q + 4 ≤ n →
    ∃ X Y : Finset ℝ,
      IsUltraFormalPseudoRotation X Y ∧
      IsNormalized X Y ∧
      X.card = n ∧
      Y.card = q ∧
      rationalRank X Y = 2

def Claim.maxAlternatingCount_bounds : Prop :=
  ∀ {n : ℕ}, 4 ≤ n →
    (n - 4) / 11 ≤ maxAlternatingCount n ∧ maxAlternatingCount n ≤ n - 3

end TruthMines.Dynamics.LinearAlternatingPseudoRotations
