import TruthMines.Frontier
import TruthMines.OnlineListEdgeColouring.Main

/-!
# Named Questions for On-line List Edge Colouring

This module registers the refutation of Schauz's On-line List Edge Coloring Conjecture
(U. Schauz, *The tournament scheduling problem with absences*, *Eur. J. Oper. Res.* 254 (2016)
746–754, `arXiv:1509.00488`) and the separation of list edge colouring from on-line list edge
colouring, both witnessed by the cubic graph `G8` (`K_{3,3}` with one vertex truncated), with
`χ'(G8) = χ'_ℓ(G8) = 3 < 4 = χ'_P(G8)`. See
`experiments/online-list-edge-colouring-counterexample/README.md`.

## Settled
* `SchauzOnlineListEdgeColouringConjecture` (**refuted**): `χ'_P(G) = χ'(G)` fails for `G8`.
* `EdgeChoosableNotEdgePaintable` (**proved**): a cubic graph is 3-edge-choosable but not edge
  3-paintable.
-/

namespace TruthMines.OnlineListEdgeColouring

/-! ## Settled questions -/

/-- **Schauz's On-line List Edge Coloring Conjecture** (`arXiv:1509.00488`): every finite simple
graph `G` has edge-paintability index (on-line list chromatic index) `χ'_P(G)` equal to its
chromatic index `χ'(G)`. -/
@[open_question, search_keys "1509.00488" "Schauz" "on-line list edge coloring"
  "edge paintability" "list edge coloring conjecture"]
def SchauzOnlineListEdgeColouringConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (paintChromaticIndex G : ℕ∞) = chromaticIndex G

/-- Refutation of `SchauzOnlineListEdgeColouringConjecture`: `χ'_P(G8) = 4 ≠ 3 = χ'(G8)`. -/
theorem schauzOnlineListEdgeColouringConjecture_disproved :
    ¬SchauzOnlineListEdgeColouringConjecture :=
  not_onlineListEdgeColouringConjecture

/-- **On-line list edge colouring differs from list edge colouring**: some cubic graph is
3-edge-choosable but not edge 3-paintable. -/
@[open_question, search_keys "1509.00488" "Schauz" "on-line list edge coloring"
  "edge paintability" "edge choosability"]
def EdgeChoosableNotEdgePaintable : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 3 ∧ IsEdgeChoosable G 3 ∧ ¬IsEdgePaintable G 3

/-- Proof of `EdgeChoosableNotEdgePaintable`, witnessed by `G8`. -/
theorem edgeChoosableNotEdgePaintable_proved : EdgeChoosableNotEdgePaintable :=
  ⟨8, G8, inferInstance, G8_isRegularOfDegree, isEdgeChoosable_G8_three,
    not_isEdgePaintable_G8_three⟩

end TruthMines.OnlineListEdgeColouring
