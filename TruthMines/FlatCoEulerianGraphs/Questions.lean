import TruthMines.Frontier
import TruthMines.FlatCoEulerianGraphs.MainTheorems

/-!
# Named Questions and Frontier for Flat Co-Eulerian Graphs over `𝔽₂`

This module registers the settled theorems and remaining open frontier questions surrounding
Conjecture 4.7 of Shahn Majid, *Quantum Riemannian geometries on graphs over `𝔽₂`*
(`arXiv:2611.39915v1`), which conjectures that no connected flat co-Eulerian graph of odd order
`n ≥ 3` exists (previously verified for `n < 17`).

## Settled
* `NoOddOrderFlatCoEulerianLtTwentyNine` (**proved**): no connected flat co-Eulerian graph of odd
  order `3 ≤ n < 29` exists (advancing the verified threshold from `17` to `29`).
* `OddOrderFlatCoEulerianRankBound` (**proved**): every connected odd-order `r`-regular flat
  co-Eulerian graph on `n ≥ 3` vertices satisfies `r + 2 ≤ finrank (colSpace G)` and
  `2 * r + 5 ≤ n`.
* `TwoBlockFlatCoEulerianEvenOrder` (**proved**): every connected Eulerian flat co-Eulerian graph
  with a vertex having exactly two canonical local blocks has even order.
* `TriangleFreeOddOrderFlatCoEulerianBound` (**proved**): every connected odd-order `r`-regular
  flat co-Eulerian graph on `n ≥ 3` vertices that is locally triangle-free at some vertex satisfies
  `4 * r - 3 ≤ n` and `29 ≤ n`.

## Open next questions
* `OddOrderFlatCoEulerianConjecture`: full Conjecture 4.7 of `arXiv:2611.39915v1`, open for odd
  `n ≥ 29`.
* `OddOrderEightRegularFlatCoEulerian`: the smallest remaining open degree (`r = 8`), open for odd
  `n ≥ 29`.
-/

set_option autoImplicit false

namespace TruthMines.FlatCoEulerianGraphs

open SimpleGraph
open _root_.FlatCoEulerianGraphs

/-! ## Settled questions -/

/-- No connected flat co-Eulerian graph on `Fin n` with odd `3 ≤ n < 29` exists (advancing
Conjecture 4.7 of Majid `arXiv:2611.39915v1` from `n < 17` to `n < 29`). -/
@[open_question, search_keys "2611.39915" "Quantum Riemannian geometries on graphs over"
  "flat co-Eulerian graph odd order"]
def NoOddOrderFlatCoEulerianLtTwentyNine : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → 3 ≤ n → n < 29 → G.Connected → ¬ IsFlatCoEulerian G

/-- Proof of `NoOddOrderFlatCoEulerianLtTwentyNine`. -/
theorem noOddOrderFlatCoEulerianLtTwentyNine_proved : NoOddOrderFlatCoEulerianLtTwentyNine := by
  intro n G _ hodd hge hlt hconn hflat
  have hge29 : 29 ≤ Fintype.card (Fin n) :=
    no_odd_order_flat_coeulerian_lt_twenty_nine hconn hflat
      (by simpa [Fintype.card_fin] using hodd) (by simpa [Fintype.card_fin] using hge)
  rw [Fintype.card_fin] at hge29
  omega

/-- Every connected odd-order `r`-regular flat co-Eulerian graph on `Fin n` (`n ≥ 3`) satisfies
`r + 2 ≤ rank(A)` and `2 * r + 5 ≤ n`. -/
@[open_question, search_keys "2611.39915" "Quantum Riemannian geometries on graphs over"
  "flat co-Eulerian graph odd order"]
def OddOrderFlatCoEulerianRankBound : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → 3 ≤ n → G.Connected → IsFlatCoEulerian G → G.IsRegularOfDegree r →
      r + 2 ≤ Module.finrank (ZMod 2) (colSpace G) ∧ 2 * r + 5 ≤ n

/-- Proof of `OddOrderFlatCoEulerianRankBound`. -/
theorem oddOrderFlatCoEulerianRankBound_proved : OddOrderFlatCoEulerianRankBound := by
  intro n r G _ hodd hge hconn hflat hreg
  have hbounds := odd_order_flat_coeulerian_rank_and_order_bound hconn hflat
    (by simpa [Fintype.card_fin] using hodd) (by simpa [Fintype.card_fin] using hge)
    hreg hconn.nonempty.some
  simpa [Fintype.card_fin] using hbounds.2.2.2

/-- Universal Two-Block Even-Order Theorem: if a connected Eulerian flat co-Eulerian graph on
`Fin n` has a vertex with exactly two canonical local blocks, then `n` is even. -/
@[open_question, search_keys "2611.39915" "Quantum Riemannian geometries on graphs over"
  "flat co-Eulerian graph odd order"]
def TwoBlockFlatCoEulerianEvenOrder : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n),
    G.Connected → IsFlatCoEulerian G → IsEulerian G → localBlockCount G x = 2 → Even n

/-- Proof of `TwoBlockFlatCoEulerianEvenOrder`. -/
theorem twoBlockFlatCoEulerianEvenOrder_proved : TwoBlockFlatCoEulerianEvenOrder := by
  intro n G _ x hconn hflat heul htwo
  have heven := two_block_flat_coeulerian_even_order hconn hflat heul htwo
  simpa [Fintype.card_fin] using heven

/-- Every connected odd-order `r`-regular flat co-Eulerian graph on `Fin n` (`n ≥ 3`) that is
locally triangle-free at some vertex satisfies `4 * r - 3 ≤ n` and `29 ≤ n`. -/
@[open_question, search_keys "2611.39915" "Quantum Riemannian geometries on graphs over"
  "flat co-Eulerian graph odd order"]
def TriangleFreeOddOrderFlatCoEulerianBound : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n),
    Odd n → 3 ≤ n → G.Connected → IsFlatCoEulerian G → G.IsRegularOfDegree r →
    (∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) →
      4 * r - 3 ≤ n ∧ 29 ≤ n

/-- Proof of `TriangleFreeOddOrderFlatCoEulerianBound`. -/
theorem triangleFreeOddOrderFlatCoEulerianBound_proved :
    TriangleFreeOddOrderFlatCoEulerianBound := by
  intro n r G _ x hodd hge hconn hflat hreg htf
  have hbounds := odd_order_triangle_free_flat_coeulerian_bound hconn hflat
    (by simpa [Fintype.card_fin] using hodd) (by simpa [Fintype.card_fin] using hge)
    hreg htf
  simpa [Fintype.card_fin] using hbounds

/-! ## Open next questions -/

/-- Conjecture 4.7 of Shahn Majid (*Quantum Riemannian geometries on graphs over `𝔽₂`*,
`arXiv:2611.39915v1`): no connected flat co-Eulerian graph of odd order `n ≥ 3` exists.
Open for odd `n ≥ 29`. -/
@[open_question, search_keys "2611.39915" "Quantum Riemannian geometries on graphs over"
  "flat co-Eulerian graph odd order"]
def OddOrderFlatCoEulerianConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → 3 ≤ n → G.Connected → ¬ IsFlatCoEulerian G

/-- Smallest remaining open degree (`r = 8`) for Conjecture 4.7 of `arXiv:2611.39915v1`:
no connected `8`-regular flat co-Eulerian graph of odd order `n ≥ 3` exists.
Open for odd `n ≥ 29`. -/
@[open_question, search_keys "2611.39915" "Quantum Riemannian geometries on graphs over"
  "flat co-Eulerian graph odd order"]
def OddOrderEightRegularFlatCoEulerian : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → 3 ≤ n → G.Connected → G.IsRegularOfDegree 8 → ¬ IsFlatCoEulerian G

end TruthMines.FlatCoEulerianGraphs
