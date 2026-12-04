import TruthMines.Frontier
import TruthMines.PermanentalStars.EdgeClassification
import TruthMines.PermanentalStars.TopologicalIsolation

/-!
# Named Questions and Frontier for Permanental Stars

This module bundles and registers our end-to-end formal resolution of all four main theorems from
`experiments/permanental-stars/README.md` over Mathlib's `Matrix.permanent` and `doublyStochastic`:

* `PermanentalStarsDirectSumClassificationAndIsolation`:
  1. Disproves direct-sum closure of permanental stars in every order `n ≥ 3`
     (`S(19/20) ⊕ I_{n-2}` vs `cycleEdge (1/25) ⊕ I_{n-3}` at `t = 1/2`, excess `1/200000`),
     establishes minimality at orders `1` and `2`, proves `I_m` is a star in every order, and
     refutes Karuppan Chetty–Maria Arulraj (1998) Theorem 2.1, Conjecture 4.1, and the sufficiency
     direction of Cheon–Wanless (2005) Conjecture 29′.
  2. Independently recovers the disproof of Wang's (1979) conjecture via a self-contained proof
     that `J_2 ⊕ [1]` is a non-permutation star in `Ω_3`.
  3. Establishes the sharp classification of the `Ω_3` transposition edge:
     `S(x) ⊕ [1]` is a star if and only if `x ∈ {0, 1} ∪ [1/16, 15/16]` (via a kernel-verified
     172-leaf, 10,320-coefficient integer Bernstein certificate with no `native_decide`), implying
     nonconvexity of `starSet 3`.
  4. Proves that in every order `n ≥ 3`, every permutation matrix is an isolated point of
     `starSet n`, so `starSet n` is neither connected (nor preconnected) nor star-shaped about any
     of its points.

Scope note (matching `experiments/permanental-stars/sources.md`): this refutes direct-sum closure
(Karuppan Chetty–Maria Arulraj 1998 Conjecture 4.1), their order-3 Theorem 2.1, and the sufficiency
direction of Cheon–Wanless (2005) Conjecture 29′, and independently recovers the disproof of Wang's
(1979) conjecture (originally refuted in 1998); it does not test the necessity direction of the
block-form conjecture (Conjecture 4.2 / necessity of Conjecture 29′).
-/

namespace TruthMines.PermanentalStars

/-- Complete bundled proof of all four main theorems for `experiments/permanental-stars/`. -/
theorem permanental_stars_full : PermanentalStarsFullStatement :=
  ⟨directSum_disproof,
   centralBlock_isPermanentalStar,
   transpositionEdge_classification,
   topological_isolation⟩

/-! ## Settled questions -/

/-- **Direct-Sum Closure Disproof, Transposition-Edge Classification, and Permutation Isolation for
Permanental Stars** (disproving Karuppan Chetty–Maria Arulraj 1998 Theorem 2.1 & Conjecture 4.1
and Cheon–Wanless 2005 Conjecture 29′ sufficiency; independently recovering the disproof of Wang
1979): for every `n ≥ 3`, direct-sum closure of permanental stars fails (minimally at `n = 3`),
`J_2 ⊕ [1]` is a non-permutation star in `Ω_3`, the transposition edge `S(x) ⊕ [1]` consists of
stars iff `x ∈ {0, 1} ∪ [1/16, 15/16]`, and all `n!` permutation matrices are isolated stars so
`starSet n` is disconnected and non-star-shaped. Settled by `permanental_stars_full` (necessity
of the block form in Conjecture 4.2 / Conjecture 29′ is not tested here). -/
@[open_question, search_keys "permanental stars" "doubly stochastic" "permanent" "Birkhoff" "direct sum" "Wang conjecture" "Cheon-Wanless"]
def PermanentalStarsDirectSumClassificationAndIsolation : Prop :=
  PermanentalStarsFullStatement

/-- Proof of `PermanentalStarsDirectSumClassificationAndIsolation` from
`permanental_stars_full`. -/
theorem permanentalStarsDirectSumClassificationAndIsolation_proved :
    PermanentalStarsDirectSumClassificationAndIsolation :=
  permanental_stars_full

end TruthMines.PermanentalStars
