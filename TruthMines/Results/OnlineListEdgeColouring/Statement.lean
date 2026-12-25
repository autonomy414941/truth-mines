module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Definitions: list colouring, the paint game, and the graph `G8`

* `IsChoosable H k`: `H` can be coloured properly from any lists of at least `k` colours.
* `Paintable H W t`: Painter wins the paint game (on-line list colouring) on `H` from the position
  in which `W` is the set of uncoloured vertices and vertex `v` holds `t v` tokens.
* `IsPaintable H k`: Painter wins from the start, with `k` tokens on every vertex.
* `listChromaticNumber H`, `paintNumber H`: the least such `k`.
* For a graph `G`, the edge versions are the vertex versions on the line graph `G.lineGraph`:
  `chromaticIndex G` (`χ'`), `listChromaticIndex G` (`χ'_ℓ`), `paintChromaticIndex G` (`χ'_P`).
* `OnlineListEdgeColouringConjecture`: `χ'_P(G) = χ'(G)` for every finite simple graph `G`
  (U. Schauz, *Eur. J. Oper. Res.* 254 (2016), `arXiv:1509.00488`).
* `G8`: the graph `K_{3,3}` with one vertex truncated.
-/

@[expose] public section

namespace TruthMines.Results.OnlineListEdgeColouring

open SimpleGraph

variable {V : Type*}

/-- `H` is `k`-choosable: whenever every vertex `x` gets a list `L x` of at least `k` colours, there
is a proper colouring `c` of `H` with `c x ∈ L x` for every vertex `x`. -/
def IsChoosable (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (α : Type) (L : V → Finset α), (∀ x, k ≤ (L x).card) →
    ∃ c : V → α, (∀ x, c x ∈ L x) ∧ ∀ ⦃x y⦄, H.Adj x y → c x ≠ c y

/-- The list chromatic number (choice number) of `H`: the least `k` such that `H` is
`k`-choosable. A finite graph is `k`-choosable for `k` its number of vertices; if no `k` works,
which happens only for some infinite graphs, the value is `sInf ∅ = 0`. -/
noncomputable def listChromaticNumber (H : SimpleGraph V) : ℕ :=
  sInf {k | IsChoosable H k}

/-- The paint game on `H` (on-line list colouring; Schauz, *Electron. J. Combin.* 16 (2009) #R77;
Zhu, *Electron. J. Combin.* 16 (2009) #R127).

A position is the set `W` of uncoloured vertices together with the number `t v` of tokens left at
each vertex `v`. In a round, Lister marks a nonempty set `U ⊆ W`, every vertex of `U` gives up one
token, and Painter colours an independent set `answer U ⊆ U`; the new position is
`W \ answer U` with the new token counts. Lister wins as soon as an uncoloured vertex has no
token left; Painter wins when every vertex is coloured.

`Paintable H W t` says that Painter wins from `(W, t)`: every uncoloured vertex has a token, and
Painter has an answer to every move of Lister after which Painter again wins. Each round removes a
vertex from `W` or a token from a vertex of `W`, so the game is finite. -/
inductive Paintable [DecidableEq V] (H : SimpleGraph V) : Finset V → (V → ℕ) → Prop
  | intro (W : Finset V) (t : V → ℕ) (hpos : ∀ v ∈ W, 1 ≤ t v)
      (answer : Finset V → Finset V)
      (hsub : ∀ U ⊆ W, U.Nonempty → answer U ⊆ U)
      (hindep : ∀ U ⊆ W, U.Nonempty → H.IsIndepSet (answer U : Set V))
      (hwin : ∀ U ⊆ W, U.Nonempty →
        Paintable H (W \ answer U) (fun v => if v ∈ U then t v - 1 else t v)) :
      Paintable H W t

/-- `H` is `k`-paintable (on-line `k`-choosable): Painter wins the paint game when every vertex
starts uncoloured with `k` tokens. -/
def IsPaintable [Fintype V] [DecidableEq V] (H : SimpleGraph V) (k : ℕ) : Prop :=
  Paintable H Finset.univ (fun _ => k)

/-- The paint number (on-line choice number) of `H`: the least `k` such that `H` is
`k`-paintable. Every finite graph is `k`-paintable for `k` its number of vertices, so the set is
never empty. -/
noncomputable def paintNumber [Fintype V] [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  sInf {k | IsPaintable H k}

/-- The chromatic index `χ'(G)`: the chromatic number of the line graph. -/
noncomputable def chromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  G.lineGraph.chromaticNumber

/-- `G` is `k`-edge-choosable: its line graph is `k`-choosable. -/
def IsEdgeChoosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsChoosable G.lineGraph k

/-- The list chromatic index `χ'_ℓ(G)`: the least `k` such that `G` is `k`-edge-choosable. -/
noncomputable def listChromaticIndex (G : SimpleGraph V) : ℕ :=
  listChromaticNumber G.lineGraph

/-- `G` is edge `k`-paintable: its line graph is `k`-paintable. -/
def IsEdgePaintable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  IsPaintable G.lineGraph k

/-- The edge-paintability index (on-line list chromatic index) `χ'_P(G)`: the least `k` such that
`G` is edge `k`-paintable. -/
noncomputable def paintChromaticIndex [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  paintNumber G.lineGraph

/-- Schauz's On-line List Edge Coloring Conjecture (*Eur. J. Oper. Res.* 254 (2016) 746–754,
`arXiv:1509.00488`), for finite simple graphs: the edge-paintability index equals the chromatic
index. -/
def OnlineListEdgeColouringConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (paintChromaticIndex G : ℕ∞) = chromaticIndex G

/-- The edges of `G8`. With `u₁ u₂ w₁ w₂ w₃ t₁ t₂ t₃ = 0 … 7`, they are
`u₁w₁ u₁w₂ u₁w₃ u₂w₁ u₂w₂ u₂w₃ w₁t₁ w₂t₂ w₃t₃ t₁t₂ t₂t₃ t₁t₃`. -/
def g8Edges : List (Fin 8 × Fin 8) :=
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]

/-- `G8`: `K_{3,3}` with one vertex truncated. The parts of `K_{3,3}` are `{u₀, u₁, u₂}` and
`{w₁, w₂, w₃}`; the vertex `u₀` is replaced by a triangle `t₁ t₂ t₃` with `t_j` joined to `w_j`. -/
def G8 : SimpleGraph (Fin 8) where
  Adj v w := (v, w) ∈ g8Edges ∨ (w, v) ∈ g8Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G8.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))


/-- **On-line list edge colouring differs from list edge colouring**: some cubic graph is
3-edge-choosable but not edge 3-paintable. -/
def EdgeChoosableNotEdgePaintable : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 3 ∧ IsEdgeChoosable G 3 ∧ ¬IsEdgePaintable G 3

/-- `G8` is 3-regular (cubic). -/
def Claim.G8_isRegularOfDegree : Prop :=
  G8.IsRegularOfDegree 3

/-- `χ'(G8) = 3`. -/
def Claim.chromaticIndex_G8 : Prop :=
  chromaticIndex G8 = 3

/-- `G8` is 3-edge-choosable. -/
def Claim.isEdgeChoosable_G8_three : Prop :=
  IsEdgeChoosable G8 3

/-- `χ'_ℓ(G8) = 3`. -/
def Claim.listChromaticIndex_G8 : Prop :=
  listChromaticIndex G8 = 3

/-- `G8` is not edge 3-paintable. -/
def Claim.not_isEdgePaintable_G8_three : Prop :=
  ¬IsEdgePaintable G8 3

/-- `G8` is edge 4-paintable. -/
def Claim.isEdgePaintable_G8_four : Prop :=
  IsEdgePaintable G8 4

/-- `χ'_P(G8) = 4`. -/
def Claim.paintChromaticIndex_G8 : Prop :=
  paintChromaticIndex G8 = 4

/-- Schauz's On-line List Edge Coloring Conjecture is false: `χ'_P(G8) = 4 ≠ 3 = χ'(G8)`. -/
def Claim.not_onlineListEdgeColouringConjecture : Prop :=
  ¬OnlineListEdgeColouringConjecture

/-- The separation on `G8`: a cubic graph with `χ'(G8) = χ'_ℓ(G8) = 3 < 4 = χ'_P(G8)`. -/
def Claim.G8_separation : Prop :=
  G8.IsRegularOfDegree 3 ∧ chromaticIndex G8 = 3 ∧ listChromaticIndex G8 = 3 ∧
    paintChromaticIndex G8 = 4

/-- There exists a cubic graph that is 3-edge-choosable but not edge 3-paintable. -/
def Claim.edgeChoosableNotEdgePaintable : Prop :=
  EdgeChoosableNotEdgePaintable

end TruthMines.Results.OnlineListEdgeColouring
