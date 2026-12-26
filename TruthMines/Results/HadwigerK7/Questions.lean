module

public import TruthMines.Results.HadwigerK7.Statement

/-!
# Open Frontier Questions for `K_7`-Minor-Free Coloring and Hadwiger's Conjecture (`t = 7`)

Records the open global exclusion, `7`-colorability (`k = 8`), `6`-colorability
(Hadwiger's conjecture at `t = 7`, `k = 7`), and Linear Hadwiger frontier questions.
Settled neighborhood classification claims and proofs live in `Statement.lean` and
`Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadwigerK7

/-- **Global Exclusion of `planarTripartiteNineGraph` at Degree-9 Vertices**:
Does every degree-`9` vertex `u` of a finite `8`-minor-critical `K_7`-minor-free simple graph `G`
without a `5`-clique in `G[N_G[u]]` satisfy `δ(G[N_G(u)]) ≤ 3` (equivalently, is the unique local
`δ = 4` survivor `planarTripartiteNineGraph` globally impossible in `8`-minor-critical
`K_7`-minor-free graphs)? -/
def DegreeNinePlanarTripartiteGlobalExclusionQuestion : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsMinorCritical G 8 → ¬ HasCliqueMinor G 7 →
    ∀ u : Fin n, G.degree u = 9 →
      (∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W) →
      ∃ v ∈ G.neighborFinset u,
        ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 3

/-- **`7`-Colorability of `K_7`-Minor-Free Graphs (Relaxed `t = 7` Chromatic Threshold)**:
Every finite `K_7`-minor-free simple graph is `7`-colorable—one color relaxed from Hadwiger's
`6`-colorability conjecture at `t = 7`, improving the Albar–Gonçalves `8`-colorability bound
(*J. Graph Theory* **88** (2018), 154–173) and studied by Rolek, Song, and Thomas
(`arXiv:2208.07335`). Equivalent by `colorable_of_no_cliqueMinor_iff_minorCritical 8 7` to the
nonexistence of `8`-minor-critical `K_7`-minor-free graphs. -/
def K7MinorFreeSevenColorableQuestion : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasCliqueMinor G 7 → G.Colorable 7

/-- **Hadwiger's Conjecture at `t = 7` (`6`-Colorability of `K_7`-Minor-Free Graphs)**:
Every finite `K_7`-minor-free simple graph is `6`-colorable (the `t = 7` case of Hadwiger's
conjecture that every `K_t`-minor-free graph is `(t - 1)`-colorable). Equivalent by
`colorable_of_no_cliqueMinor_iff_minorCritical 7 7` to the nonexistence of `7`-minor-critical
`K_7`-minor-free graphs. -/
def HadwigerConjectureK7 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasCliqueMinor G 7 → G.Colorable 6

/-- **Sub-`200t` Linear Hadwiger Constant Question**:
Does there exist an explicit integer constant `C < 200` (improving the Postle–Wood `200t` theorem,
`arXiv:2612.07294`) such that every finite `K_{t+1}`-minor-free simple graph (`t ≥ 1`) is
`(C * t)`-colorable? -/
def LinearHadwigerSub200Question : Prop :=
  ∃ C < 200, ∀ (t : ℕ), 1 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ HasCliqueMinor G (t + 1) → G.Colorable (C * t)

end TruthMines.Results.HadwigerK7
