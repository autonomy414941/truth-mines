import TruthMines.Frontier
import TruthMines.PlanarHappyEndingProblem.ResidualLowerBoundsAndDecomposabilityBarriers

/-!
# Named Questions and Frontier for the Planar Happy Ending Problem

This module registers the open frontier questions for the planar Erdős–Szekeres convex polygon
problem ("Happy Ending Problem") together with our two unconditional advances over the published
literature:

* **Open frontier questions**:
  - `PlanarHappyEndingHeptagonConjecture`: the exact `7`-gon conjecture `ES(7) = 33`
    (`ErdosSzekeresForcing 7 33`).
  - `ErdosSzekeresConvexPolygonConjecture`: the general Erdős–Szekeres conjecture
    `ES(k) = 2^(k - 2) + 1` for all `k ≥ 3`.
  - `ExactOctagonResidualCapacity57Question`: whether the octagon residual junction capacity `D_8`
    equals `57` unconditionally (`∀ cfg : OrderedPlanarConfig 58, ¬ AvoidsResidualJunction 8 cfg`,
    matching our unconditional lower bound `D_8 ≥ 57` and closing `[57, 124]`).
* **Settled advances**:
  - `UnconditionalResidualLowerBoundAndOctagon57`: for all `n ≥ 6`,
    `∃ cfg : OrderedPlanarConfig (2 ^ (n - 2) - n + 1), AvoidsResidualJunction n cfg`
    (yielding `D_8 ≥ 57` and `C_8 + D_8 + 2 ≥ 121`, strictly improving Schroeder 2026 Section 9's
    `D_8 ≥ 50` and `C_8 + D_8 + 2 ≥ 114` and collapsing Schroeder's conditional ETV interval
    `[114, 121]` to `121`).
  - `BlockCompressedGeneralErdosSzekeresUpperBound`: for all `n ≥ 7`,
    `ErdosSzekeresForcing n ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 - ((n - 4) / 3) * (n - 2))`
    (strictly improving the explicit closed-form binomial upper bound of Nassajian Mojarrad &
    Vlachos 2016 Theorem 1.1 and Schroeder 2026 Proposition 7.4 by `⌊(n - 4) / 3⌋ (n - 2) ≥ 5`
    points for every `n ≥ 7` via pairwise-disjoint horizontal `4`-cap block compression and
    Baek's unrestricted `4`-cap theorem).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PlanarHappyEndingProblem

/-! ## Open frontier questions -/

/-- **Planar Happy Ending Heptagon Conjecture (`ES(7) = 33`)**:
every general-position set of `33` points in `ℝ²` contains `7` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(7)" "33" "convex heptagon" "planar"]
def PlanarHappyEndingHeptagonConjecture : Prop :=
  ErdosSzekeresForcing 7 33

/-- **Full Erdős–Szekeres Convex Polygon Conjecture (`ES(k) = 2^(k - 2) + 1`)**:
for every `k ≥ 3`, every general-position set of `2^(k - 2) + 1` points in `ℝ²` contains
`k` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "2^(k-2)+1" "convex polygon" "planar"]
def ErdosSzekeresConvexPolygonConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ErdosSzekeresForcing k (2 ^ (k - 2) + 1)

/-- **Unconditional Exact Octagon Residual Capacity Question (`D_8 = 57`)**:
does every `58`-point abscissa-ordered planar configuration contain a `6`-cap, a convex octagon,
or a vertex simultaneously ending a `6`-cup and starting a `5`-cap (matching our unconditional
lower bound `D_8 ≥ 57` and closing the remaining `[57, 124]` gap)? -/
@[open_question, search_keys "Erdos-Szekeres" "octagon residual capacity" "D_8 = 57" "Schroeder Section 9"]
def ExactOctagonResidualCapacity57Question : Prop :=
  ∀ cfg : OrderedPlanarConfig 58, ¬ AvoidsResidualJunction 8 cfg

/-! ## Settled advances -/

/-- **Unconditional Residual Lower Bound (`D_n ≥ 2^(n - 2) - n + 1` for all `n ≥ 6`, `D_8 ≥ 57`)**:
strictly improves Schroeder (2026, Section 9, p. 20)'s unconditional `D_8 ≥ 50` and
`C_8 + D_8 + 2 ≥ 114` to `D_8 ≥ 57` and `C_8 + D_8 + 2 ≥ 121`, collapsing Schroeder's
conditional Erdős–Tuza–Valtr interval `[114, 121]` to the exact value `121`. -/
def UnconditionalResidualLowerBoundAndOctagon57 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ∃ cfg : OrderedPlanarConfig (2 ^ (n - 2) - n + 1), AvoidsResidualJunction n cfg

theorem unconditionalResidualLowerBoundAndOctagon57_proved :
    UnconditionalResidualLowerBoundAndOctagon57 :=
  residual_lower_bound_all_n

/-- **Block-Compressed Closed-Form General Erdős–Szekeres Upper Bound (`n ≥ 7`)**:
for every `n ≥ 7`, `ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - ⌊(n - 4) / 3⌋ (n - 2)`,
strictly improving the explicit closed-form binomial upper bound of Nassajian Mojarrad & Vlachos
(2016, Theorem 1.1) and Schroeder (2026, Proposition 7.4) by `⌊(n - 4) / 3⌋ (n - 2) ≥ 5` points
for every `n ≥ 7`. -/
def BlockCompressedGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 4) / 3) * (n - 2))

theorem blockCompressedGeneralErdosSzekeresUpperBound_proved :
    BlockCompressedGeneralErdosSzekeresUpperBound :=
  fun _ hn => erdos_szekeres_block_compressed_upper_bound hn

end TruthMines.PlanarHappyEndingProblem
