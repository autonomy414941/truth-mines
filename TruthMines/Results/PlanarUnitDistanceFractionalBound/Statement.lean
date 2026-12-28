module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
# Statements for Small-Order Planar Unit-Distance Fractional Coloring (`|V| ≤ 11`, `n* ≥ 12`)

Defines planar unit-distance embeddings, independent sets, rational fractional colorings, and
`(7 : 2)`-colorings, and states the three headline theorems (`|V| ≤ 11`).
-/

@[expose] public section

namespace TruthMines.Results.PlanarUnitDistanceFractionalBound

/-- Squared Euclidean distance between two points in `K × K`. -/
def sqDist {K : Type*} [CommRing K] (p q : K × K) : K :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- An injective unit-distance placement of a simple graph `G` in `K × K` (edges map to unit
distance; non-edges are unconstrained, so every subgraph of a unit-distance graph is covered). -/
def IsUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, G.Adj u v → sqDist (pts u) (pts v) = 1

/-- An induced injective unit-distance placement of `G` in `K × K`. -/
def IsInducedUnitDistanceEmbedding {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (pts : V → K × K) : Prop :=
  Function.Injective pts ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ sqDist (pts u) (pts v) = 1)

/-- `I` is an independent set of `G`. -/
def IsIndepSet {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ I → ∀ ⦃v : V⦄, v ∈ I → ¬ G.Adj u v

/-- A rational fractional coloring of `G` assigning nonnegative rational weights to independent
sets so that every vertex receives total weight at least `1`. -/
structure FractionalColoring {V : Type*} [DecidableEq V] (G : SimpleGraph V) where
  numSets : ℕ
  sets : Fin numSets → Finset V
  weight : Fin numSets → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  indep : ∀ i, IsIndepSet G (sets i)
  covers : ∀ v : V, 1 ≤ ∑ i : Fin numSets, if v ∈ sets i then weight i else 0

/-- Total rational weight of a `FractionalColoring`. -/
def FractionalColoring.totalWeight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (fc : FractionalColoring G) : ℚ :=
  ∑ i : Fin fc.numSets, fc.weight i

/-- A proper `(7 : 2)`-coloring (2-fold 7-coloring) of `G`, assigning each vertex a 2-element
subset of `Fin 7` such that adjacent vertices receive disjoint color pairs. -/
def HasSevenTwoColoring {V : Type*} (G : SimpleGraph V) (col : V → Finset (Fin 7)) : Prop :=
  (∀ v : V, (col v).card = 2) ∧ (∀ ⦃u v : V⦄, G.Adj u v → Disjoint (col u) (col v))

/-- **Main `(7 : 2)`-Colorability Theorem (`|V| ≤ 11`)**:
Every planar unit-distance graph in `ℝ × ℝ` on at most `11` vertices admits a `(7 : 2)`-coloring
(an assignment of `2`-element subsets of `Fin 7` with disjoint color pairs on adjacent vertices). -/
def Claim.planar_udg_hasSevenTwoColoring_of_card_le_11.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] (G : SimpleGraph V) (pts : V → ℝ × ℝ),
    IsUnitDistanceEmbedding G pts → Fintype.card V ≤ 11 →
    ∃ col : V → Finset (Fin 7), HasSevenTwoColoring G col

/-- **Main Fractional Chromatic Bound (`|V| ≤ 11`, `n* ≥ 12`)**:
Every planar unit-distance graph in `ℝ × ℝ` on at most `11` vertices admits a valid fractional
coloring of total weight `7 / 2`. Consequently, any planar unit-distance graph with fractional
chromatic number strictly exceeding `7 / 2` must have at least `12` vertices (`n* ≥ 12`). -/
def Claim.planar_udg_chi_f_le_seven_halves_of_card_le_11.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pts : V → ℝ × ℝ),
    IsUnitDistanceEmbedding G pts → Fintype.card V ≤ 11 →
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2

/-- Induced planar unit-distance graph specialization of
`planar_udg_chi_f_le_seven_halves_of_card_le_11`. -/
def Claim.induced_planar_udg_chi_f_le_seven_halves_of_card_le_11.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pts : V → ℝ × ℝ),
    IsInducedUnitDistanceEmbedding G pts → Fintype.card V ≤ 11 →
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2

end TruthMines.Results.PlanarUnitDistanceFractionalBound
