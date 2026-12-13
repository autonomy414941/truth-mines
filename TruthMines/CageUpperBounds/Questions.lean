import TruthMines.Frontier
import TruthMines.CageUpperBounds.GirthBridge
import TruthMines.CageUpperBounds.Witness8_9

/-!
# Named Questions and Frontier for the `(8, 9)`-Cage Problem `n(8, 9)`

Exports a machine-checked upper bound improving the best-known upper bound on the order
`n(8, 9)` of an `(8, 9)`-cage (minimum order of an `8`-regular simple graph of exact girth `9`),
together with the sharpness frontier proposition for the remaining open interval
`3,203 ≤ n(8, 9) ≤ 34,453`:

* `n(8, 9) ≤ 34,453` (`cageOrderBound8_9_proved`, via an explicit connected `8`-regular Cayley
  graph on the Frobenius group `C_263 ⋊ C_131` of order `263 * 131 = 34,453`), improving the
  prior best bound `n(8, 9) ≤ 38,645` (from Quantavane's `38,646`-vertex `(8, 10)`-graph via
  Sauer's strict girth monotonicity) by `4,192` vertices and S. Taghiyev's dedicated
  `38,871`-vertex `(8, 9)`-graph (Leaps in Bounds) by `4,418` vertices (as well as the classical
  split Cayley generalized hexagon `H(7)` benchmark `n(8, 12) = 39,216` / Sauer bound `39,213`).
-/

namespace TruthMines.CageUpperBounds

/-- Proposition asserting the improved upper bound `n(8, 9) ≤ 34,453`: there exists a finite
connected `8`-regular simple graph of exact girth `9` on at most `34,453` vertices. -/
def CageOrderBound8_9 : Prop :=
  CageOrderUpperBound 8 9 34453

/-- Machine-checked proof of `n(8, 9) ≤ 34,453`. -/
theorem cageOrderBound8_9_proved : CageOrderBound8_9 :=
  cageOrder_8_9_le_34453

/-- **Sharpness Frontier Proposition for `n(8, 9) ≤ 34,453`**:
Combined with the Moore bound `M(8, 9) = 3,201` and the non-existence of `(8, 9)`-graphs of
excess `0` (Bannai–Ito 1973; Damerell 1973) or excess `1` (Bannai–Ito 1981, giving
`n(8, 9) ≥ 3,203`), `cageOrderBound8_9_proved` brackets the exact cage order within
`3,203 ≤ n(8, 9) ≤ 34,453`. This `@[open_question]` proposition records whether the current
upper bound `34,453` is tight (`n(8, 9) ≥ 34,453`); any `(8, 9)`-graph on at most `34,452`
vertices settles it in the negative (`¬ CageOrderOptimality8_9`). -/
@[open_question, search_keys "cage problem n(8,9) regular graphs of girth 9 cages"]
def CageOrderOptimality8_9 : Prop :=
  CageOrderLowerBound 8 9 34453

#frontier

end TruthMines.CageUpperBounds
