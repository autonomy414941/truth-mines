module

public import TruthMines.RyserLatinSquareTransversal.Defs
public import TruthMines.RyserLatinSquareTransversal.UniversalAbelianQuotient
public import TruthMines.RyserLatinSquareTransversal.NearAndOddWeights
public import TruthMines.RyserLatinSquareTransversal.SubsquareAndAutotopisms

/-!
# Signed Weights, Universal Abelian Quotients, and Transversals of Latin Squares

This module collects the machine-checked structural theorems on signed integer weights
(approximate transversals over `ℤ`) and unsigned transversals of Latin squares:

* **Universal Abelian Quotient & Exact Integer Margin Criterion**
  (`UniversalAbelianQuotient.lean`):
  Every reduced Latin square `L` of order `n ≥ 1` generates a finite additive commutative quotient
  group `UnivGroup L` of order dividing `n` with uniform coordinate-fiber multiplicity
  `mult L = n / |UnivGroup L| ≥ 1`, and a triple `(r, c, s)` of integer margin vectors is
  attainable by an integer cell-weight function `w : Fin n → Fin n → ℤ` if and only if
  `∑ i, r i = ∑ j, c j`, `∑ k, s k = ∑ j, c j`, and `∑ i, (r i + c i - s i) • gen L i = 0`.
* **Resolution of Kyle Pula's Near `1`-Weight Question (2011, §5 Question (ii))**
  (`NearAndOddWeights.lean`, `every_latin_square_has_near_one_weight`,
  `card_nearOneWeight_missing_symbols_reduced`):
  Every Latin square `L` of order `n` admits an integer near `1`-weight for every prescribed
  missing row `i₀` and prescribed missing column `j₀` (with exactly `mult L ≥ 1` attainable missing
  symbols on reduced squares).
* **Resolution of Kyle Pula's Odd-Weight Characterization Question (2011, §5 Question (i))**
  (`NearAndOddWeights.lean`, `no_odd_weight_iff_odd_cyclic_block_pattern`):
  A Latin square `L` of order `n` admits no odd integer weight if and only if it admits no integer
  `1`-weight, if and only if it has an odd-sized cyclic block pattern over `(ℤ_{2m}, +)` for some
  `m ≥ 1`, and if and only if `n = 2 ^ a * q` with `a ≥ 1`, `Odd q`, and `L` has the `q`-block
  pattern of `(ℤ_{2^a}, +)`.
* **Maximal-Subsquare and Prime-Order Autotopism Transversal Extensions**
  (`SubsquareAndAutotopisms.lean`):
  - `transversal_of_maximal_subsquare`: Heinrich's `n = 2 * f + 1` subsquare transversal extension.
  - `transversal_of_odd_prime_self_autotopism`: every odd-prime-order Latin square with a nontrivial
    order-`p` autotopism possesses a full transversal.
  - `transversal_of_prime_autotopism_one_moving_cycle`: for prime `p` and `1 ≤ f < p`, every order
    `n = p + f` Latin square with a nontrivial order-`p` autotopism whose fixed subsquare has a
    transversal possesses a full transversal.
  - `transversal_of_prime_autotopism_two_moving_cycles`: for prime `p` and odd `f < p`, every order
    `n = 2 * p + f` Latin square with a nontrivial order-`p` autotopism whose fixed subsquare has a
    transversal possesses a full transversal.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.RyserLatinSquareTransversal

/-- Summary theorem packaging Pula's universal `2`-weight, odd-order `1`-weight, universal near
`1`-weight, and `2`-adic cyclic block characterization of odd-weight-free Latin squares. -/
theorem signed_weights_complete_characterization {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) :
    HasKWeight L 2 ∧
    (Odd n → HasKWeight L 1) ∧
    (∀ i₀ j₀ : Fin n, HasNearOneWeight L i₀ j₀) ∧
    ((¬ HasOddWeight L ↔ ¬ HasKWeight L 1) ∧
     (¬ HasOddWeight L ↔ ∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q) ∧
     (¬ HasOddWeight L ↔
       ∃ a q : ℕ, 1 ≤ a ∧ Odd q ∧ n = 2 ^ a * q ∧ HasCyclicBlockPattern L (2 ^ a) q)) :=
  ⟨every_latin_square_has_two_weight hL,
   odd_order_latin_square_has_one_weight hL,
   every_latin_square_has_near_one_weight hL,
   no_odd_weight_iff_odd_cyclic_block_pattern hL⟩

end TruthMines.RyserLatinSquareTransversal
