module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Sylow

/-!
# Statement: Degree-57 Moore Graph Automorphism, Spectral, and Geodetic Obstructions

Public specification of the three headline results on diameter-2 girth-5 Moore graphs of degree 57:
1. Exclusion of all abelian automorphism subgroups of order `135` and element order `135`.
2. Modular Brauer displacement laws, odd automorphism group order, and non-abelian odd-order
   subgroup exclusions across orders `21, 39, 49, 57, 75, 147, 171, 275, 375`.
3. Hoffman–Singleton degree classification `d ∈ {2, 3, 7, 57}`, PSD displacement bound
   `a_1(g) ≤ 500`, coprime-power invariance, and order-3 / order-5 fixed-point theorems.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MooreGraphDegree57

open SimpleGraph

/-- A finite simple graph `G` is a diameter-2 Moore graph of degree `d` (`d ≥ 2`, girth 5)
if its vertex type is nonempty, `G` is `d`-regular, triangle-free (`λ = 0`), and every pair
of distinct non-adjacent vertices has a unique common neighbor (`μ = 1`). -/
structure IsMooreGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : Prop where
  nonempty : Nonempty V
  two_le_deg : 2 ≤ d
  regular : G.IsRegularOfDegree d
  triangle_free : ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  unique_common : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    ∃! w : V, G.Adj u w ∧ G.Adj v w

/-- Fixed-point finset of a graph automorphism `g : G ≃g G`. -/
def fixSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G) : Finset V :=
  Finset.univ.filter fun v => g v = v

/-- Number of fixed vertices `a_0(g) = |Fix(g)|`. -/
def a0 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G) : ℕ :=
  (fixSet g).card

/-- Power-displacement finset `A_1(g^k) = { v ∈ V | G.Adj v ((g ^ k) v) }`. -/
def dispSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : G ≃g G) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v => G.Adj v ((g ^ k) v)

/-- Adjacent-displacement count `a_1(g) = |{ v ∈ V | G.Adj v (g v) }|`. -/
def a1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (g : G ≃g G) : ℕ :=
  (dispSet G g 1).card

/-- Internal degree of `u` inside a finset `F : Finset V`. -/
def internalDeg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (u : V) : ℕ :=
  (F.filter fun w => G.Adj u w).card

namespace Claim

/-- **Exclusion of All Abelian Automorphism Subgroups of Order 135 (`C_{135}`, `C_{45} × C_3`,
`C_{15} × C_3 × C_3`)**:
for every diameter-2 Moore graph `G` of degree `57`, no finite commutative group `A` of
cardinality `135` embeds into `G ≃g G`, and no automorphism of `G` has order `135`. -/
def mooreGraphDegree57NoAbelianOrder135 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 →
    (∀ (A : Type) [CommGroup A] [Fintype A] [DecidableEq A],
      Fintype.card A = 135 → ∀ (φ : A →* (G ≃g G)), ¬ Function.Injective φ) ∧
    (∀ g : G ≃g G, orderOf g ≠ 135)

/-- **Brauer Modular Displacement Laws, Odd Automorphism Group Order, and Non-Abelian Odd-Order
Subgroup Exclusions (`IsMooreGraph G 57`)**. -/
def mooreGraphDegree57BrauerAndNonabelianExclusions : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 →
    Odd (Nat.card (G ≃g G)) ∧
    (∀ g : G ≃g G, orderOf g = 7 →
      a1 G g = 7 * a0 g + 35 ∧ a0 g ∈ ({2, 9, 16, 23, 30, 37} : Finset ℕ)) ∧
    (∀ g : G ≃g G, orderOf g = 11 → a0 g = 5 ∧ a1 G g = 55) ∧
    (∀ g : G ≃g G, orderOf g = 13 → a0 g = 0 ∧ a1 G g = 65) ∧
    (∀ g : G ≃g G, orderOf g = 19 → a0 g = 1 ∧ a1 G g = 57) ∧
    (∀ g : G ≃g G, orderOf g = 55 → a0 g = 0 ∨ a0 g = 5) ∧
    (∀ g : G ≃g G,
      orderOf g ≠ 2 ∧ orderOf g ≠ 21 ∧ orderOf g ≠ 39 ∧ orderOf g ≠ 49 ∧
      orderOf g ≠ 57 ∧ orderOf g ≠ 75 ∧ orderOf g ≠ 147 ∧ orderOf g ≠ 171 ∧
      orderOf g ≠ 275 ∧ orderOf g ≠ 375) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 171 → (∀ h : H, h ^ 57 = 1) →
      ∀ (φ : H →* (G ≃g G)), ¬ Function.Injective φ) ∧
    (∀ (H : Type) [Group H],
      ∀ (φ : H →* (G ≃g G)), Function.Injective φ → ∀ x : H, orderOf x ≠ 49) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 75 → ∀ (φ : H →* (G ≃g G)), Function.Injective φ →
      Nat.card (Sylow 3 H) = 25) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 375 → ∀ (φ : H →* (G ≃g G)), Function.Injective φ →
      Nat.card (Sylow 3 H) = 25) ∧
    (∀ (A : Type) [CommGroup A] [Fintype A],
      Fintype.card A = 275 → ∀ (φ : A →* (G ≃g G)), ¬ Function.Injective φ) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H = 275 → (∃ y : H, orderOf y = 25) →
      ∀ (φ : H →* (G ≃g G)), ¬ Function.Injective φ)

/-- **Hoffman–Singleton Degree Classification, PSD Displacement Bound `a_1(g) ≤ 500`,
Cyclotomic Rational-Class Invariance, and Order-3 / Order-5 Fixed-Point Theorems**. -/
def mooreGraphDegree57SpectralAndGeodeticBounds : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    IsMooreGraph G d → d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMooreGraph G 57 →
    (∀ g : G ≃g G, a1 G g ≤ 500) ∧
    (∀ (g : G ≃g G) (m t : ℕ), 0 < m → g ^ m = 1 → Nat.Coprime t m →
      a0 (g ^ t) = a0 g ∧ a1 G (g ^ t) = a1 G g) ∧
    (∀ g : G ≃g G, orderOf g = 3 →
      a0 g = 10 ∧ ∀ u ∈ fixSet g, internalDeg G (fixSet g) u = 3) ∧
    (∀ g : G ≃g G, orderOf g = 5 → a0 g = 0 ∨ a0 g = 5 ∨ a0 g = 50))

end Claim

end TruthMines.Results.MooreGraphDegree57
