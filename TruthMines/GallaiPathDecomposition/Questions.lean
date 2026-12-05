import TruthMines.Frontier
import TruthMines.GallaiPathDecomposition.Main

/-!
# Named Questions and Frontier for Gallai's Path Decomposition Conjecture

This module registers our formally proved sub-`2n/3` path decomposition bounds:

- `GallaiUniformRegularSlopeBound`: every `d`-regular finite simple graph with `d ≥ 4` satisfies
  `3456 * pathNumber G ≤ 2303 * Fintype.card V` (uniform slope `2/3 - 1/3456`, independent of `d`).
- `GallaiConnectedBoundedRatioSlopeBound`: every connected finite simple graph on `n ≥ 4` vertices
  with `Δ(G) ≤ ratio * avgDeg(G)` (`ratio ≥ 1`) satisfies
  `(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`.

Alongside these settled results, it registers the open next questions in the same research line:
Gallai's Path Decomposition Conjecture (`2 * pathNumber G ≤ n + 1` for every connected graph) and
the universal sub-`2/3` connected slope problem without any degree-ratio hypothesis.
-/

set_option autoImplicit false

namespace TruthMines.GallaiPathDecomposition

open SimpleGraph

/-! ## Settled questions -/

/-- **Uniform Sub-Two-Thirds Path Decomposition Bound for Regular Graphs (`d ≥ 4`):**
Every `d`-regular finite simple graph with `4 ≤ d` satisfies
`3456 * pathNumber G ≤ 2303 * Fintype.card V`, improving the Dean–Kouider `2n/3` barrier
by the degree-independent margin `1/3456`. -/
@[open_question, search_keys "Gallai path decomposition" "regular graphs" "2n/3" "Dean Kouider" "path number" "Erdos 583"]
def GallaiUniformRegularSlopeBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    4 ≤ d → G.IsRegularOfDegree d → 3456 * pathNumber G ≤ 2303 * Fintype.card V

/-- Unconditional formal proof of `GallaiUniformRegularSlopeBound`. -/
theorem gallaiUniformRegularSlopeBound_proved : GallaiUniformRegularSlopeBound :=
  fun _ _ _ G _ _ hGe hReg => gallai_regular_path_bound G hGe hReg

/-- **Sub-Two-Thirds Path Decomposition Bound for Connected Bounded-Ratio Graphs:**
For every `ratio ≥ 1` and every connected finite simple graph `G` on `n ≥ 4` vertices with
`Δ(G) ≤ ratio * avgDeg(G)`, `(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`. -/
@[open_question, search_keys "Gallai path decomposition" "bounded maximum degree" "average degree ratio" "2n/3" "path number" "Erdos 583"]
def GallaiConnectedBoundedRatioSlopeBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ratio : ℚ),
    1 ≤ ratio → G.Connected → 4 ≤ Fintype.card V →
    (G.maxDegree : ℚ) * (Fintype.card V : ℚ) ≤ ratio * (2 * (G.edgeFinset.card : ℚ)) →
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) + 1

/-- Unconditional formal proof of `GallaiConnectedBoundedRatioSlopeBound`. -/
theorem gallaiConnectedBoundedRatioSlopeBound_proved : GallaiConnectedBoundedRatioSlopeBound :=
  fun _ _ _ G _ _ hRatio hConn hCard hDegRatio =>
    gallai_connected_bounded_ratio_path_bound G hRatio hConn hCard hDegRatio

/-! ## Open next questions in the vein -/

/-- **Gallai's Path Decomposition Conjecture (Erdős #583):**
Every connected finite simple graph on `n ≥ 1` vertices can be edge-partitioned into at most
`⌈n / 2⌉` simple paths (`2 * pathNumber G ≤ Fintype.card V + 1`). -/
@[open_question, search_keys "Gallai conjecture" "path decomposition" "Erdos 583" "n+1/2" "connected graph"]
def GallaiConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 1 ≤ Fintype.card V → 2 * pathNumber G ≤ Fintype.card V + 1

/-- **Universal Sub-Two-Thirds Connected Slope Problem:**
Does there exist a universal constant `eps > 0` and an additive constant `offset` such that every
connected finite simple graph on `n ≥ 4` vertices (with no degree-ratio restriction) satisfies
`(pathNumber G : ℚ) ≤ (2 / 3 - eps) * Fintype.card V + offset`? -/
@[open_question, search_keys "Gallai conjecture" "2n/3" "Dean Kouider" "universal slope" "connected graph" "path decomposition"]
def GallaiUniversalConnectedSlope : Prop :=
  ∃ (eps offset : ℚ), 0 < eps ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 4 ≤ Fintype.card V →
      (pathNumber G : ℚ) ≤ (2 / 3 - eps) * (Fintype.card V : ℚ) + offset

end TruthMines.GallaiPathDecomposition
