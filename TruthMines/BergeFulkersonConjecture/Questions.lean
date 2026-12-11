import TruthMines.Frontier
import TruthMines.BergeFulkersonConjecture.DefsAndCoreEquivalences
import TruthMines.BergeFulkersonConjecture.CutReductionsAndNonWeakening
import TruthMines.BergeFulkersonConjecture.PetersenAndSnarkCovers

/-!
# Named Questions and Frontier for the Berge–Fulkerson Conjecture

This module registers for `#frontier` our pure-kernel structural equivalences, non-weakening cut
and triangle reductions, and complete Petersen snark obstructions and uniqueness theorems on the
**Berge–Fulkerson Conjecture** (D. R. Fulkerson, *Math. Programming* **1**, 1971, 168–194;
C. Berge), **Berge's 5-Perfect-Matching Cover Conjecture**, and the **Fan–Raspaud Conjecture**
(G. Fan and A. Raspaud, *J. Combin. Theory Ser. B* **61**, 1994, 133–138):

* `BergeFulkersonHierarchyAndTwoFactorDuality` (**settled**): for every finite cubic graph `G`,
  `|V(G)|` is even, 3-edge-colorability or Jaeger Petersen colorability (`HasPetersenColoring`)
  implies `HasFulkersonCover G`, `HasFulkersonCover G` is dual (`↔`) to a 6-spanning-two-factor
  4-cover (`HasSixTwoFactorFourCover G`, cf. Ulyanov `arXiv:2501.05348v3`, Mar 2026), and
  `HasFulkersonCover G` implies both `HasBergeCover G` and `HasFanRaspaudTriple G`.
* `PetersenSnarkExcessiveIndexFiveAndUniqueFulkersonCover` (**settled**): the 10-vertex Petersen
  graph `petersenGraph` is bridgeless cubic, is a snark (`¬ IsThreeEdgeColorable petersenGraph`),
  cannot be covered by four perfect matchings (`¬ HasFourMatchingCover petersenGraph`, proving
  sharpness `χ'_e(Petersen) = 5` of Berge's constant `5`), has exactly six perfect matchings
  (`petersenFulkerson`), and admits a Fulkerson 6-perfect-matching double cover that is **unique up
  to `S_6` permutation**.
* `IndependentThreeEdgeCutAndTriangleContractionReductions` (**settled**): Fulkerson covers glue
  across any independent 3-edge cut (`hasFulkersonCover_of_independentThreeEdgeCut`) and lift
  across any triangle contraction (`hasFulkersonCover_of_triangleContraction`), reducing the
  Berge–Fulkerson Conjecture without weakening to cyclically 4-edge-connected triangle-free snarks.
* `BergeFulkersonDoubleCoverConjecture` (**open**): every finite bridgeless cubic graph admits six
  perfect matchings covering every edge with multiplicity `2` (open on snarks of order `≥ 40` for
  girth `≥ 5` and `≥ 42` for girth `4`; Brinkmann–Van Overberghe `arXiv:2603.17789`, Mar 2026).
* `BergeFivePerfectMatchingCoverConjecture` (**open**): every finite bridgeless cubic graph can be
  covered by five perfect matchings (equivalent globally to `BergeFulkersonDoubleCoverConjecture`
  by Mazzuoccolo, *J. Graph Theory* **68**, 2011, 125–128; proved for claw-free cubic graphs in
  `arXiv:2610.01137v2`, Oct 2026).
* `FanRaspaudEmptyTripleIntersectionConjecture` (**open**): every finite bridgeless cubic graph
  admits three perfect matchings with empty triple intersection (Fan–Raspaud 1994).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open SimpleGraph

/-! ## Settled questions -/

/-- **Structural Implication Hierarchy, Petersen-Coloring Functoriality, and Two-Factor Four-Cover
Duality on Cubic Graphs**:
For every finite cubic graph `G`:
1. `Fintype.card V` is even;
2. `IsThreeEdgeColorable G` or `HasPetersenColoring G` implies `HasFulkersonCover G`;
3. `HasFulkersonCover G ↔ HasSixTwoFactorFourCover G`;
4. `HasFulkersonCover G` implies both `HasBergeCover G` and `HasFanRaspaudTriple G`. -/
@[open_question, search_keys "Berge-Fulkerson conjecture"
  "6-cycle 4-cover" "arXiv:2501.05348" "Petersen coloring Jaeger 1988"
  "Fan-Raspaud conjecture"]
def BergeFulkersonHierarchyAndTwoFactorDuality : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G →
      Even (Fintype.card V) ∧
      ((IsThreeEdgeColorable G ∨ HasPetersenColoring G) → HasFulkersonCover G) ∧
      (HasFulkersonCover G ↔ HasSixTwoFactorFourCover G) ∧
      (HasFulkersonCover G → HasBergeCover G ∧ HasFanRaspaudTriple G)

/-- Proof of `BergeFulkersonHierarchyAndTwoFactorDuality`. -/
theorem bergeFulkersonHierarchyAndTwoFactorDuality_proved :
    BergeFulkersonHierarchyAndTwoFactorDuality := by
  intro V _ _ G _ hG
  refine ⟨even_card_of_isCubic hG, ?_, hasFulkersonCover_iff_hasSixTwoFactorFourCover hG,
    fun hF => ⟨hasBergeCover_of_hasFulkersonCover hF, hasFanRaspaudTriple_of_hasFulkersonCover hF⟩⟩
  rintro (hcol | hpet)
  · exact hasFulkersonCover_of_isThreeEdgeColorable hG hcol
  · exact hasFulkersonCover_of_hasPetersenColoring hpet

/-- **Complete 1-Factor Classification, Excessive Index `5`, and `S_6`-Unique Fulkerson Cover of
the Petersen Snark**:
The 10-vertex Petersen graph `petersenGraph` is bridgeless cubic, is not 3-edge-colorable, cannot
be covered by four perfect matchings (`¬ HasFourMatchingCover petersenGraph`), has exactly the six
perfect matchings `petersenFulkerson i` (`i : Fin 6`), and admits a Fulkerson cover that is unique
up to permutation of the six matchings. -/
@[open_question, search_keys "Petersen graph excessive index 5"
  "Petersen snark Fulkerson cover unique" "Berge five perfect matchings sharpness"
  "1-factors of the Petersen graph"]
def PetersenSnarkExcessiveIndexFiveAndUniqueFulkersonCover : Prop :=
  IsBridgelessCubic petersenGraph ∧
  ¬ IsThreeEdgeColorable petersenGraph ∧
  ¬ HasFourMatchingCover petersenGraph ∧
  HasFulkersonCover petersenGraph ∧
  (∀ M : Finset (Sym2 (Fin 10)),
    IsPerfectMatching petersenGraph M ↔ ∃ i : Fin 6, M = petersenFulkerson i) ∧
  (∀ M : Fin 6 → Finset (Sym2 (Fin 10)),
    (∀ i : Fin 6, IsPerfectMatching petersenGraph (M i)) →
    (∀ e ∈ petersenGraph.edgeFinset,
      (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2) →
    ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin 6, M i = petersenFulkerson (σ i))

/-- Proof of `PetersenSnarkExcessiveIndexFiveAndUniqueFulkersonCover`. -/
theorem petersenSnarkExcessiveIndexFiveAndUniqueFulkersonCover_proved :
    PetersenSnarkExcessiveIndexFiveAndUniqueFulkersonCover :=
  ⟨petersenGraph_isBridgelessCubic,
   petersenGraph_not_isThreeEdgeColorable,
   petersenGraph_not_hasFourMatchingCover,
   petersenGraph_hasFulkersonCover,
   petersenGraph_perfectMatching_iff,
   petersenGraph_fulkersonCover_unique_up_to_perm⟩

/-- **Non-Weakening Independent 3-Edge-Cut Gluing and Triangle-Contraction Lifting**:
Fulkerson 6-perfect-matching double covers glue across any independent 3-edge cut separating `A`
from `Aᶜ` and lift across any triangle contraction `G / {a, b, c}`. -/
@[open_question, search_keys "Berge-Fulkerson 3-edge-cut reduction"
  "snark cyclic 4-edge-connectivity Fulkerson cover"
  "triangle contraction cubic graph Fulkerson cover"]
def IndependentThreeEdgeCutAndTriangleContractionReductions : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A : Finset V) (u w : Fin 3 → V),
      (∀ j : Fin 3, u j ∈ A) →
      (∀ j : Fin 3, w j ∉ A) →
      Function.Injective u →
      Function.Injective w →
      (∀ j : Fin 3, G.Adj (u j) (w j)) →
      (∀ x y : V, x ∈ A → y ∉ A → G.Adj x y → ∃ j : Fin 3, x = u j ∧ y = w j) →
      HasFulkersonCover (leftCutGraph G A u) →
      HasFulkersonCover (rightCutGraph G A w) →
      HasFulkersonCover G) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (a b c a' b' c' : V),
      a ≠ b → b ≠ c → c ≠ a →
      G.Adj a b → G.Adj b c → G.Adj c a →
      a' ∉ ({a, b, c} : Finset V) →
      b' ∉ ({a, b, c} : Finset V) →
      c' ∉ ({a, b, c} : Finset V) →
      a' ≠ b' → b' ≠ c' → c' ≠ a' →
      G.Adj a a' → G.Adj b b' → G.Adj c c' →
      (∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∉ ({a, b, c} : Finset V) →
        G.Adj x y → (x = a ∧ y = a') ∨ (x = b ∧ y = b') ∨ (x = c ∧ y = c')) →
      HasFulkersonCover (triangleContractedGraph G a b c a' b' c') →
      HasFulkersonCover G)

/-- Proof of `IndependentThreeEdgeCutAndTriangleContractionReductions`. -/
theorem independentThreeEdgeCutAndTriangleContractionReductions_proved :
    IndependentThreeEdgeCutAndTriangleContractionReductions :=
  ⟨fun _ _ _ _ _ A u w hu hw hui hwi hadj honly hL hR =>
     hasFulkersonCover_of_independentThreeEdgeCut A u w hu hw hui hwi hadj honly hL hR,
   fun _ _ _ _ _ a b c a' b' c' hab hbc hca h1 h2 h3 ha' hb' hc' hab' hbc' hca'
       haa' hbb' hcc' honly hR =>
     hasFulkersonCover_of_triangleContraction a b c a' b' c' hab hbc hca h1 h2 h3
       ha' hb' hc' hab' hbc' hca' haa' hbb' hcc' honly hR⟩

/-! ## Open questions -/

/-- **Berge–Fulkerson Conjecture (Fulkerson 1971; Berge)**:
Does every finite bridgeless cubic graph admit six perfect matchings covering every edge with
multiplicity `2`? -/
@[open_question, search_keys "Berge-Fulkerson conjecture"
  "six perfect matchings cover every edge twice" "Fulkerson 1971 blocking polyhedra"
  "arXiv:2603.17789"]
def BergeFulkersonDoubleCoverConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBridgelessCubic G → HasFulkersonCover G

/-- **Berge's 5-Perfect-Matching Cover Conjecture (Berge)**:
Can the edge set of every finite bridgeless cubic graph be covered by five perfect matchings? -/
@[open_question, search_keys "Berge conjecture five perfect matchings"
  "excessive index bridgeless cubic graph" "Mazzuoccolo 2011 equivalence Berge Fulkerson"
  "arXiv:2610.01137"]
def BergeFivePerfectMatchingCoverConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBridgelessCubic G → HasBergeCover G

/-- **Fan–Raspaud Conjecture (Fan and Raspaud 1994)**:
Does every finite bridgeless cubic graph admit three perfect matchings whose triple intersection
is empty? -/
@[open_question, search_keys "Fan-Raspaud conjecture"
  "three perfect matchings empty intersection cubic graph"
  "Fan Raspaud 1994"]
def FanRaspaudEmptyTripleIntersectionConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBridgelessCubic G → HasFanRaspaudTriple G

end TruthMines.BergeFulkersonConjecture
