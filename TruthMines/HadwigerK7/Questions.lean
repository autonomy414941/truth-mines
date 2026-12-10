import TruthMines.Frontier
import TruthMines.HadwigerK7.CliqueMinors
import TruthMines.HadwigerK7.CriticalObstructions
import TruthMines.HadwigerK7.NeighborhoodStructure
import TruthMines.HadwigerK7.UnconditionalNeighborhoods
import TruthMines.HadwigerK7.DeltaFourCertificates
import TruthMines.HadwigerK7.DegreeNineDeltaFourClassification

/-!
# Settled Neighborhood Classifications and Open Questions for `K_7`-Minor-Free Coloring and Hadwiger's Conjecture (`t = 7`)

Registers our machine-verified sharpening of Rolek, Song, and Thomas (*European J. Combin.* **110**
(2023), 103711, Theorem 1.2(iii), `arXiv:2208.07335`) for `8`-minor-critical `K_7`-minor-free
graphs—proved completely without Mader's `7`-connectivity theorem and without `native_decide`—together
with the standalone `9`-vertex `δ = 4` (`916` types) and `4`-regular `K_4`-free `α = 3` (`12` types)
classifications, alongside the open `7`-colorability (`k = 8`), `6`-colorability (Hadwiger's
conjecture at `t = 7`, `k = 7`), and Linear Hadwiger frontier questions.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerK7

/-! ## Settled questions -/

/-- Every nine-vertex graph with no four-clique, independence number at most three
and exact minimum degree four either admits an independent-triple Kempe star-forest
`K_6` minor or is isomorphic to `planarTripartiteNineGraph`. -/
@[open_question, search_keys "9-vertex K_4-free minimum degree 4" "Rolek Song Thomas 2208.07335" "planar tripartite 19 edges" "Kempe star-forest K_6 minor"]
def NineVertexExactMinDegreeFourClassification : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W = 9 →
    (∀ K : Finset W, ¬ H.IsNClique 4 K) →
    (∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3) →
    (∀ v : W, 4 ≤ H.degree v) →
    (∃ v₀ : W, H.degree v₀ = 4) →
      HasIndepTripleKempeSixMinor H ∨ Nonempty (planarTripartiteNineGraph ≃g H)

/-- Pure-kernel formal proof of `NineVertexExactMinDegreeFourClassification`. -/
theorem nineVertexExactMinDegreeFourClassification_proved :
    NineVertexExactMinDegreeFourClassification :=
  fun _ _ _ H _ hCard hNo4 hAlphaLe3 hMinGe4 hMinAttained =>
    nine_vertex_exact_minDegree_four_kempe_or_iso_planarTripartiteNineGraph
      H hCard hNo4 hAlphaLe3 hMinGe4 hMinAttained

/-- **Kempe Star-Forest `K_6`-Minor Obstruction for the `12` Types of `9`-Vertex `4`-Regular
`K_4`-Free Graphs with Independence Number `3`**:
On `9` vertices there are `14` isomorphism types of `4`-regular `K_4`-free simple graphs: `12` have
independence number `3` and `2` have independence number `4`. Restricting to independence number at
most `3` (hence exact independence number `3` by `R(4, 3) = 9`), all `12` types satisfy
`HasIndepTripleKempeSixMinor H`. -/
@[open_question, search_keys "4-regular K_4-free 9 vertices" "independence number 3" "Rolek Song Thomas 2208.07335" "Kempe star-forest minor"]
def FourRegularNineVertexIndepThreeKempeObstruction : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W = 9 →
    (∀ v : W, H.degree v = 4) →
    (∀ K : Finset W, ¬ H.IsNClique 4 K) →
    (∀ J : Finset W, H.IsIndepSet (J : Set W) → J.card ≤ 3) →
      (∃ I : Finset W, I.card = 3 ∧ H.IsIndepSet (I : Set W)) ∧
      HasIndepTripleKempeSixMinor H

/-- Pure-kernel formal proof of `FourRegularNineVertexIndepThreeKempeObstruction`. -/
theorem fourRegularNineVertexIndepThreeKempeObstruction_proved :
    FourRegularNineVertexIndepThreeKempeObstruction :=
  fun _ _ _ H _ hCard hReg4 hNo4 hAlphaLe3 =>
    four_regular_nine_vertex_no_four_clique_indep_three_kempe_minor
      H hCard hReg4 hNo4 hAlphaLe3

/-- **Sharp Mader-Free Degree-9 Neighborhood Classification**:
In every finite `8`-minor-critical `K_7`-minor-free simple graph `G`, every degree-`9` vertex `u`
lies in a `4`-clique in `G[N_G[u]]`, and either `G[N_G[u]]` contains a `5`-clique through `u`, or
`α(G[N_G(u)]) = 3` with `1 ≤ δ(G[N_G(u)]) ≤ 3`, or `G[N_G(u)]` is isomorphic to the unique
`19`-edge planar `3`-partite graph `planarTripartiteNineGraph` (`H_{9,19}`). Across all `929`
isomorphism types of `9`-vertex `K_4`-free graphs with `α ≤ 3` and `δ ≥ 4`, the computer-free bound
`δ(G[N_G(u)]) ≤ 4` rules out the `12` types with `δ = 5` and `1` type with `δ = 6`, while Kempe
star-forest lifting rules out `915` of the `916` exact `δ = 4` types left open by
Rolek–Song–Thomas (2023, Theorem 1.2(iii), `arXiv:2208.07335`). -/
@[open_question, search_keys "8-contraction-critical K_7 minor" "Rolek Song Thomas 2208.07335" "degree 9 neighborhood minimum degree 4" "planar tripartite 19 edges"]
def DegreeNineSharpNeighborhoodClassification : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinorCritical G 8 → ¬ HasCliqueMinor G 7 →
    ∀ u : V, G.degree u = 9 →
      (∃ K ⊆ insert u (G.neighborFinset u), u ∈ K ∧ G.IsNClique 4 K) ∧
      ((∃ L ⊆ insert u (G.neighborFinset u), u ∈ L ∧ G.IsNClique 5 L) ∨
        ((∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3) ∧
          (∃ I ⊆ G.neighborFinset u, I.card = 3 ∧ G.IsIndepSet (I : Set V)) ∧
          (∀ v ∈ G.neighborFinset u,
            1 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card) ∧
          ((∃ v ∈ G.neighborFinset u,
              ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 3) ∨
            Nonempty (planarTripartiteNineGraph ≃g G.induce (G.neighborFinset u : Set V)))))

/-- Unconditional Mader-free formal proof of `DegreeNineSharpNeighborhoodClassification`. -/
theorem degreeNineSharpNeighborhoodClassification_proved :
    DegreeNineSharpNeighborhoodClassification :=
  fun _ _ _ _ _ hCrit hNo7 _ hdeg =>
    degree_nine_sharp_neighborhood_classification hCrit hNo7 hdeg

/-- **Exclusion of All `4`-Regular `K_4`-Free Degree-9 Open Neighborhoods**:
No finite `8`-minor-critical `K_7`-minor-free simple graph has a degree-`9` vertex whose open
neighborhood is `K_4`-free and `4`-regular: of the `14` `4`-regular `K_4`-free isomorphism types on
`9` vertices, the `2` types with `α = 4` are excluded by Dirac's contraction-critical bound
`α(G[N_G(u)]) ≤ 3`, and the `12` types with `α = 3` are excluded by
`FourRegularNineVertexIndepThreeKempeObstruction`. -/
@[open_question, search_keys "8-contraction-critical K_7 minor" "Rolek Song Thomas" "4-regular neighborhood" "degree 9 vertex K_7-minor-free"]
def DegreeNineNoFourRegularNeighborhood : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinorCritical G 8 → ¬ HasCliqueMinor G 7 →
    ∀ u : V, G.degree u = 9 →
      (∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W) →
      ¬ ∀ v ∈ G.neighborFinset u,
        ((G.neighborFinset u).filter (fun w => G.Adj v w)).card = 4

/-- Unconditional Mader-free formal proof of `DegreeNineNoFourRegularNeighborhood`. -/
theorem degreeNineNoFourRegularNeighborhood_proved :
    DegreeNineNoFourRegularNeighborhood :=
  fun _ _ _ _ _ hCrit hNo7 _ hdeg hNo4 =>
    not_four_regular_neighborhood_of_degree_nine_no_four_clique hCrit hNo7 hdeg hNo4

/-- **Local Exterior-Contraction Sharpness of `planarTripartiteNineGraph` (`K_2 + H_{9,19}`)**:
The two-apex join `apexJoin 2 planarTripartiteNineGraph` (`K_2 + H_{9,19}`) has no `K_7` minor,
so adjoining one contracted exterior component to the closed neighborhood cannot by itself
produce a `K_7` minor. -/
@[open_question, search_keys "K_2 join planar graph K_7 minor" "8-contraction-critical K_7 minor" "planar tripartite 9-vertex 19-edge" "2208.07335"]
def PlanarTripartiteTwoApexJoinNoK7Minor : Prop :=
  ¬ HasCliqueMinor (apexJoin 2 planarTripartiteNineGraph) 7

/-- Kernel-verified formal proof of `PlanarTripartiteTwoApexJoinNoK7Minor`. -/
theorem planarTripartiteTwoApexJoinNoK7Minor_proved :
    PlanarTripartiteTwoApexJoinNoK7Minor :=
  apexJoin_two_planarTripartiteNineGraph_not_hasCliqueMinor_seven

/-! ## Open next questions in the vein -/

/-- **Global Exclusion of `planarTripartiteNineGraph` at Degree-9 Vertices**:
Does every degree-`9` vertex `u` of a finite `8`-minor-critical `K_7`-minor-free simple graph `G`
without a `5`-clique in `G[N_G[u]]` satisfy `δ(G[N_G(u)]) ≤ 3` (equivalently, is the unique local
`δ = 4` survivor `planarTripartiteNineGraph` globally impossible in `8`-minor-critical
`K_7`-minor-free graphs)? -/
@[open_question, search_keys "8-contraction-critical K_7 minor" "Rolek Song Thomas 2208.07335" "minimum degree 3 neighborhood" "degree 9 vertex K_7 minor"]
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
@[open_question, search_keys "no K_7 minor 7-colorable" "8-contraction-critical K_7 minor" "2208.07335" "Rolek Song Thomas"]
def K7MinorFreeSevenColorableQuestion : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasCliqueMinor G 7 → G.Colorable 7

/-- **Hadwiger's Conjecture at `t = 7` (`6`-Colorability of `K_7`-Minor-Free Graphs)**:
Every finite `K_7`-minor-free simple graph is `6`-colorable (the `t = 7` case of Hadwiger's
conjecture that every `K_t`-minor-free graph is `(t - 1)`-colorable). Equivalent by
`colorable_of_no_cliqueMinor_iff_minorCritical 7 7` to the nonexistence of `7`-minor-critical
`K_7`-minor-free graphs. -/
@[open_question, search_keys "Hadwiger conjecture K_7" "no K_7 minor 6-colorable" "Albar Goncalves 1304.5468" "Rolek Song Thomas 2208.07335"]
def HadwigerConjectureK7 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasCliqueMinor G 7 → G.Colorable 6

/-- **Sub-`200t` Linear Hadwiger Constant Question**:
Does there exist an explicit integer constant `C < 200` (improving the Postle–Wood `200t` theorem,
`arXiv:2612.07294`) such that every finite `K_{t+1}`-minor-free simple graph (`t ≥ 1`) is
`(C * t)`-colorable? -/
@[open_question, search_keys "2612.07294" "Postle Wood 200t-colourable" "Linear Hadwiger constant" "Norin Steiner 2610.05291"]
def LinearHadwigerSub200Question : Prop :=
  ∃ C < 200, ∀ (t : ℕ), 1 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ HasCliqueMinor G (t + 1) → G.Colorable (C * t)

/-- **Consolidated Mader-Free `8`-Minor-Critical `K_7`-Minor-Free Obstruction Package**:
Combines `δ(G) ≥ 8`, `ω(G) ≤ 5`, absence of open-neighborhood `5`-cliques, the unconditional
Mader-free `K_4 ⊔ K_4` neighborhood partition at degree `8`, the `≤ 4` common-neighbor bound on
independent triples at degree `9`, and the sharp `δ ≤ 3 ∨ G[N_G(u)] ≃g H_{9,19}` classification at
degree `9`. -/
theorem minorCritical_eight_obstruction_summary {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7) :
    (∀ u : V, 8 ≤ G.degree u) ∧
    (∀ Q : Finset V, ¬ G.IsNClique 6 Q) ∧
    (∀ u : V, ∀ K : Finset V, K ⊆ G.neighborFinset u → ¬ G.IsNClique 5 K) ∧
    (∀ u : V, G.degree u = 8 →
      ∃ K₁ K₂ : Finset V, Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = G.neighborFinset u ∧
        G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂) ∧
    (∀ u : V, G.degree u = 9 → ∀ I ⊆ G.neighborFinset u,
      I.card = 3 → G.IsIndepSet (I : Set V) →
      ((G.neighborFinset u).filter (fun z => ∀ a ∈ I, G.Adj a z)).card ≤ 4) ∧
    (∀ u : V, G.degree u = 9 →
      (∃ K ⊆ insert u (G.neighborFinset u), u ∈ K ∧ G.IsNClique 4 K) ∧
      ((∃ L ⊆ insert u (G.neighborFinset u), u ∈ L ∧ G.IsNClique 5 L) ∨
        ((∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3) ∧
          (∃ I ⊆ G.neighborFinset u, I.card = 3 ∧ G.IsIndepSet (I : Set V)) ∧
          (∀ v ∈ G.neighborFinset u,
            1 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card) ∧
          ((∃ v ∈ G.neighborFinset u,
              ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 3) ∨
            Nonempty (planarTripartiteNineGraph ≃g G.induce (G.neighborFinset u : Set V)))))) :=
  ⟨fun u => eight_le_degree_of_minorCritical_eight_no_k7 hCrit hNo7 u,
   fun _ hQ => not_isNClique_of_minorCritical_no_cliqueMinor hCrit hNo7 (by decide : 6 < 8) hQ,
   fun u _ hK_sub hK => no_five_clique_in_neighborhood hCrit hNo7 u hK_sub hK,
   fun _ hdeg => exists_two_disjoint_four_cliques_of_degree_eight hCrit hNo7 hdeg,
   fun _ hdeg _ hI_sub hI_card hI_ind =>
     four_ge_common_neighbors_of_three_indep_of_degree_nine hCrit hNo7 hdeg hI_sub hI_card hI_ind,
   fun _ hdeg => degree_nine_sharp_neighborhood_classification hCrit hNo7 hdeg⟩

end TruthMines.HadwigerK7
