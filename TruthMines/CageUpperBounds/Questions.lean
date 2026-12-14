import TruthMines.Frontier
import TruthMines.CageUpperBounds.GirthBridge
import TruthMines.CageUpperBounds.Witness8_9
import TruthMines.CageUpperBounds.Witness7_10

/-!
# Named Questions and Frontiers for Cage Order Upper Bounds (`n(7, 10)` and `n(8, 9)`)

Exports machine-checked upper bounds improving the best-known upper bounds on classical `(k, g)`
cage orders (minimum order `n(k, g)` of a `k`-regular simple graph of exact girth `g`), together
with sharpness frontier propositions for the remaining open intervals:

* `n(7, 10) ≤ 15,062` (`cageOrderBound7_10_proved`, via an explicit connected bipartite
  `7`-regular Cayley graph on `C_443 ⋊_218 C_34` of order `443 * 34 = 15,062`), reducing the
  prior best bound `n(7, 10) ≤ 24,360` (K. Hashimoto, December 2026, bipartite Cayley graph on
  `PGL(2, 29)`, Leaps in Bounds `cage-7-10-upper-24360`) by `9,298` vertices (`38.2%`),
  Quantavane's November 2026 bound `n(7, 10) ≤ 30,940` by `15,878` vertices, and
  Lazebnik–Ustimenko–Woldar's 1997 bound `n(7, 10) ≤ 33,614` by `18,552` vertices.
* `n(8, 9) ≤ 34,453` (`cageOrderBound8_9_proved`, via an explicit connected `8`-regular Cayley
  graph on `C_263 ⋊ C_131` of order `263 * 131 = 34,453`), improving `38,645` (Sauer monotonicity
  from `n(8, 10) ≤ 38,646`) by `4,192` vertices and `38,871` (Taghiyev) by `4,418` vertices.
-/

namespace TruthMines.CageUpperBounds

/-- Proposition asserting the improved upper bound `n(7, 10) ≤ 15,062`: there exists a finite
connected `7`-regular simple graph of exact girth `10` on at most `15,062` vertices. -/
def CageOrderBound7_10 : Prop :=
  CageOrderUpperBound 7 10 15062

/-- Machine-checked proof of `n(7, 10) ≤ 15,062`. -/
theorem cageOrderBound7_10_proved : CageOrderBound7_10 :=
  cageOrder_7_10_le_15062

/-- **Sharpness Frontier Proposition for `n(7, 10) ≤ 15,062`**:
Combined with the even-girth Moore/Biggs–Ito lower bound `n(7, 10) ≥ 3,114` (Moore bound
`M(7, 10) = 2(1 + 6 + 6² + 6³ + 6⁴) = 3,110` strengthened by Feit–Higman 1964 and Biggs–Ito
1980), `cageOrderBound7_10_proved` brackets `3,114 ≤ n(7, 10) ≤ 15,062`. Any `(7, 10)`-graph on
at most `15,061` vertices settles `CageOrderOptimality7_10` in the negative. -/
@[open_question, search_keys "cage problem n(7,10) regular graphs of girth 10 bipartite cages"]
def CageOrderOptimality7_10 : Prop :=
  CageOrderLowerBound 7 10 15062

/-- Proposition asserting the improved upper bound `n(8, 9) ≤ 34,453`: there exists a finite
connected `8`-regular simple graph of exact girth `9` on at most `34,453` vertices. -/
def CageOrderBound8_9 : Prop :=
  CageOrderUpperBound 8 9 34453

/-- Machine-checked proof of `n(8, 9) ≤ 34,453`. -/
theorem cageOrderBound8_9_proved : CageOrderBound8_9 :=
  cageOrder_8_9_le_34453

/-- **Sharpness Frontier Proposition for `n(8, 9) ≤ 34,453`**:
Combined with the Moore bound `M(8, 9) = 3,201` and Bannai–Ito (1973, 1981) non-existence of
excess `0` and `1` (`n(8, 9) ≥ 3,203`), brackets `3,203 ≤ n(8, 9) ≤ 34,453`; any `(8, 9)`-graph
on at most `34,452` vertices settles `CageOrderOptimality8_9` in the negative. -/
@[open_question, search_keys "cage problem n(8,9) regular graphs of girth 9 cages"]
def CageOrderOptimality8_9 : Prop :=
  CageOrderLowerBound 8 9 34453

#frontier

end TruthMines.CageUpperBounds
