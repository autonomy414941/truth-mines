module

public import TruthMines.Results.GallaiPathDecomposition.SubsetDeletion
public import TruthMines.Results.GallaiPathDecomposition.BoundedRatio

/-!
# Sub-Two-Thirds Path Decomposition Bounds for Regular and Bounded-Ratio Graphs

This module exposes the main theorems of `TruthMines.Results.GallaiPathDecomposition`:

1. **Dean–Kouider (2000) Theorem 1 (`gallai_dean_kouider_path_bound`):** every finite simple
   graph `G` satisfies `pathNumber G ≤ u(G) / 2 + ⌊2 g(G) / 3⌋`.
2. **Uniform-in-`d` Regular Bound (`gallai_regular_path_bound`, `gallai_regular_path_bound_rat`):**
   every `d`-regular finite simple graph with `d ≥ 4` satisfies
   `3456 * pathNumber G ≤ 2303 * Fintype.card V`, equivalently
   `(pathNumber G : ℚ) ≤ (2 / 3 - 1 / 3456) * Fintype.card V`, with no dependence on `d`
   and no connectivity assumption. The connected version (`gallai_connected_regular_path_bound`)
   covers all degrees `d` whenever `4 ≤ Fintype.card V`. Explicit small-degree bounds are also
   provided for `d = 6` (`24 / 37`) and `d = 8` (`127 / 195`).
3. **Connected Bounded-Ratio Bound (`gallai_connected_bounded_ratio_path_bound`):** for every
   `ratio ≥ 1` and every connected finite simple graph `G` on `n ≥ 4` vertices with
   `Δ(G) ≤ ratio * avgDeg(G)`,
   `(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`,
   together with the bounded maximum-degree corollary
   (`gallai_connected_bounded_maxDegree_path_bound`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GallaiPathDecomposition

open SimpleGraph

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Dean–Kouider (2000) Theorem 1:** every finite simple graph `G` satisfies
`pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3`. -/
theorem gallai_dean_kouider_path_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3 :=
  dean_kouider_path_bound G

/-- **Uniform Sub-Two-Thirds Bound for Regular Graphs (`d ≥ 4`, integer form):**
Every `d`-regular finite simple graph with `4 ≤ d` satisfies
`3456 * pathNumber G ≤ 2303 * Fintype.card V`. -/
theorem gallai_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hGe : 4 ≤ d) (hReg : G.IsRegularOfDegree d) :
    3456 * pathNumber G ≤ 2303 * Fintype.card V :=
  regular_path_bound_uniform G hGe hReg

/-- **Uniform Sub-Two-Thirds Bound for Regular Graphs (`d ≥ 4`, rational form):**
Every `d`-regular finite simple graph with `4 ≤ d` satisfies
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / 3456) * Fintype.card V`. -/
theorem gallai_regular_path_bound_rat (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hGe : 4 ≤ d) (hReg : G.IsRegularOfDegree d) :
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / 3456) * (Fintype.card V : ℚ) := by
  have hNat := regular_path_bound_uniform G hGe hReg
  have hQ : (3456 : ℚ) * (pathNumber G : ℚ) ≤ 2303 * (Fintype.card V : ℚ) := by
    exact_mod_cast hNat
  linarith

/-- **Uniform Sub-Two-Thirds Bound for Connected Regular Graphs (`n ≥ 4`, all degrees `d`):**
Every connected `d`-regular finite simple graph on at least four vertices satisfies
`3456 * pathNumber G ≤ 2303 * Fintype.card V`. -/
theorem gallai_connected_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V)
    (hReg : G.IsRegularOfDegree d) :
    3456 * pathNumber G ≤ 2303 * Fintype.card V :=
  connected_regular_path_bound G hConn hCard hReg

/-- **Explicit Bound for Six-Regular Graphs:**
Every 6-regular finite simple graph satisfies `37 * pathNumber G ≤ 24 * Fintype.card V`. -/
theorem gallai_six_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : G.IsRegularOfDegree 6) :
    37 * pathNumber G ≤ 24 * Fintype.card V :=
  six_regular_path_bound G hReg

/-- **Explicit Bound for Eight-Regular Graphs:**
Every 8-regular finite simple graph satisfies `195 * pathNumber G ≤ 127 * Fintype.card V`. -/
theorem gallai_eight_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : G.IsRegularOfDegree 8) :
    195 * pathNumber G ≤ 127 * Fintype.card V :=
  eight_regular_path_bound G hReg

/-- **Connected Bounded-Ratio Sub-Two-Thirds Bound:**
For every `ratio ≥ 1` and every connected finite simple graph `G` on `n ≥ 4` vertices with
`(G.maxDegree : ℚ) * n ≤ ratio * (2 * G.edgeFinset.card)`,
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`. -/
theorem gallai_connected_bounded_ratio_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {ratio : ℚ} (hRatio : 1 ≤ ratio)
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V)
    (hDegRatio : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) ≤
      ratio * (2 * (G.edgeFinset.card : ℚ))) :
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) + 1 :=
  connected_bounded_ratio_path_bound G hRatio hConn hCard hDegRatio

/-- **Connected Bounded Maximum-Degree Sub-Two-Thirds Bound:**
For every `maxBound ≥ 1` and every connected finite simple graph `G` on `n ≥ 4` vertices with
`G.maxDegree ≤ maxBound`,
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * maxBound ^ 2)) * n + 1`. -/
theorem gallai_connected_bounded_maxDegree_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {maxBound : ℕ} (hBoundPos : 1 ≤ maxBound)
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V)
    (hMaxDeg : G.maxDegree ≤ maxBound) :
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * (maxBound : ℚ) ^ 2)) * (Fintype.card V : ℚ) + 1 :=
  connected_bounded_maxDegree_path_bound G hBoundPos hConn hCard hMaxDeg

end MainTheorems

end TruthMines.Results.GallaiPathDecomposition
