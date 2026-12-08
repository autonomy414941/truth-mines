import TruthMines.Frontier
import TruthMines.RyserLatinSquareTransversal.Main

/-!
# Named Questions and Frontier for Latin Square Weights and Transversals

This module registers the formally settled questions on signed integer weights and symmetry-driven
transversals of Latin squares, together with the open unsigned transversal conjectures in the same
research line:

* **Settled questions**:
  - `PulaNearOneWeightQuestion`: resolves Question (ii) of Kyle Pula (*Discrete Math.* 311, 2011,
    §5) affirmatively for all Latin squares and
    all prescribed missing row/column pairs.
  - `PulaOddWeightBlockCharacterization`: resolves Question (i) of Pula (2011, §5) by proving that
    every Latin square without an odd integer weight has the odd-sized cyclic block pattern over
    `(ℤ_{2^a}, +)` where `2^a` (`a ≥ 1`) is the largest power of `2` dividing `n`.
  - `HeinrichMaximalSubsquareTransversalExtension`: maximal `n = 2f + 1` Latin subsquare
    transversal extension theorem.
  - `OddPrimeAutotopismTransversalTheorem`: full transversal existence under any nontrivial
    order-`p` autotopism of an odd-prime-order Latin square.
  - `PrimeAutotopismTwoMovingCyclesTransversalExtension`: full transversal extension from the fixed
    order-`f` subsquare under any nontrivial order-`p` autotopism on `n = 2p + f` (`p` prime,
    `Odd f`, `f < p`).
* **Open next questions**:
  - `RyserOddOrderTransversalConjecture` (Ryser, 1967): every odd-order Latin square has a
    transversal.
  - `BrualdiSteinNearTransversalConjecture` (Brualdi–Stein): every Latin square of order `n ≥ 1`
    has a near-transversal (`{0, 1}`-valued near `1`-weight).
  - `PulaOddPlexBlockCharacterizationQuestion`: unsigned counterpart of Pula's Question (i) for
    `{0, 1}`-valued odd plexes.
-/

set_option autoImplicit false

namespace TruthMines.RyserLatinSquareTransversal

/-! ## Settled questions -/

/-- **Pula's Near `1`-Weight Question (2011, §5 Question (ii)):**
Every Latin square `L` of order `n` admits an integer near `1`-weight (`k - 1 = 0` on one row, one
column, and one symbol, and `1` on the remaining `n - 1` rows, columns, and symbols), and moreover
every prescribed missing row `i₀` and prescribed missing column `j₀` is attainable. -/
@[open_question, search_keys "Kyle Pula" "A Generalization of Plexes of Latin Squares" "near 1-weight" "1008.0176" "Approximate Transversals of Latin Squares"]
def PulaNearOneWeightQuestion : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n),
    IsLatinSquare L → ∀ i₀ j₀ : Fin n, HasNearOneWeight L i₀ j₀

/-- Unconditional formal proof of `PulaNearOneWeightQuestion`. -/
theorem pulaNearOneWeightQuestion_proved : PulaNearOneWeightQuestion :=
  fun _ _ hL i₀ j₀ => every_latin_square_has_near_one_weight hL i₀ j₀

/-- **Pula's Odd-Weight Block-Pattern Characterization (2011, §5 Question (i)):**
For every Latin square `L` of order `n`, lack of an odd integer weight is equivalent to lack of an
integer `1`-weight, equivalent to having an odd-sized cyclic block pattern over `(ℤ_{2m}, +)` for
some `m ≥ 1`, and equivalent to having an odd-sized cyclic block pattern over `(ℤ_{2^a}, +)` where
`n = 2 ^ a * q` with `a ≥ 1` and `Odd q`. -/
@[open_question, search_keys "Kyle Pula" "A Generalization of Plexes of Latin Squares" "odd weight" "q-block pattern" "1008.0176" "k-weights"]
def PulaOddWeightBlockCharacterization : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n),
    IsLatinSquare L →
      (¬ HasOddWeight L ↔ ¬ HasKWeight L 1) ∧
      (¬ HasOddWeight L ↔ ∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q) ∧
      (¬ HasOddWeight L ↔
        ∃ a q : ℕ, 1 ≤ a ∧ Odd q ∧ n = 2 ^ a * q ∧ HasCyclicBlockPattern L (2 ^ a) q)

/-- Unconditional formal proof of `PulaOddWeightBlockCharacterization`. -/
theorem pulaOddWeightBlockCharacterization_proved : PulaOddWeightBlockCharacterization :=
  fun _ _ hL => no_odd_weight_iff_odd_cyclic_block_pattern hL

/-- **Heinrich's Maximal-Subsquare Transversal Extension (`n = 2f + 1`):**
Every Latin square `L` of order `n = 2 * f + 1` containing a Latin subsquare `(R, C, S)` of order
`f` that admits a transversal itself admits a full transversal. -/
@[open_question, search_keys "Katherine Heinrich" "A covering problem for idempotent Latin squares" "2f+1" "transversal" "Latin subsquare"]
def HeinrichMaximalSubsquareTransversalExtension : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n) (R C S : Finset (Fin n)),
    IsLatinSquare L → IsLatinSubsquare L R C S → n = 2 * R.card + 1 →
      SubsquareHasTransversal L R C S → HasTransversal L

/-- Unconditional formal proof of `HeinrichMaximalSubsquareTransversalExtension`. -/
theorem heinrichMaximalSubsquareTransversalExtension_proved :
    HeinrichMaximalSubsquareTransversalExtension :=
  fun _ _ _ _ _ hL hSub hn hSubT => transversal_of_maximal_subsquare hL hSub hn hSubT

/-- **Odd-Prime Self-Autotopism Transversal Theorem:**
Every Latin square `L` of odd prime order `p` admitting a nontrivial autotopism `(α, β, γ)` of
exponent dividing `p` possesses a full transversal. -/
@[open_question, search_keys "Latin square transversal" "autotopism" "prime order" "Ryser conjecture" "Wanless"]
def OddPrimeAutotopismTransversalTheorem : Prop :=
  ∀ (p : ℕ) (L : Fin p → Fin p → Fin p) (α β γ : Equiv.Perm (Fin p)),
    IsLatinSquare L → Nat.Prime p → Odd p → IsAutotopism L α β γ →
      α ^ p = 1 → β ^ p = 1 → γ ^ p = 1 → (α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1) →
      HasTransversal L

/-- Unconditional formal proof of `OddPrimeAutotopismTransversalTheorem`. -/
theorem oddPrimeAutotopismTransversalTheorem_proved : OddPrimeAutotopismTransversalTheorem :=
  fun _ _ _ _ _ hL hp hOdd hAuto hα hβ hγ hNontriv =>
    transversal_of_odd_prime_self_autotopism hL hp hOdd hAuto hα hβ hγ hNontriv

/-- **Two-Moving-Cycles Prime-Order Autotopism Transversal Extension (`n = 2p + f`):**
For every prime `p` and odd integer `f < p`, every Latin square `L` of order `n = 2 * p + f`
admitting a nontrivial autotopism `(α, β, γ)` of exponent dividing `p` whose fixed subsquare
`(fixSet α, fixSet β, fixSet γ)` admits a transversal itself admits a full transversal. -/
@[open_question, search_keys "Latin square transversal" "prime-order autotopism" "two moving cycles" "Ryser conjecture" "2p+f"]
def PrimeAutotopismTwoMovingCyclesTransversalExtension : Prop :=
  ∀ (n p f : ℕ) (L : Fin n → Fin n → Fin n) (α β γ : Equiv.Perm (Fin n)),
    IsLatinSquare L → Nat.Prime p → Odd f → f < p → n = 2 * p + f →
      IsAutotopism L α β γ → α ^ p = 1 → β ^ p = 1 → γ ^ p = 1 →
      (α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1) →
      SubsquareHasTransversal L (fixSet α) (fixSet β) (fixSet γ) →
      HasTransversal L

/-- Unconditional formal proof of `PrimeAutotopismTwoMovingCyclesTransversalExtension`. -/
theorem primeAutotopismTwoMovingCyclesTransversalExtension_proved :
    PrimeAutotopismTwoMovingCyclesTransversalExtension :=
  fun _ _ _ _ _ _ _ hL hp hOddF hf_lt hn hAuto hα hβ hγ hNontriv hSubT =>
    transversal_of_prime_autotopism_two_moving_cycles hL hp hOddF hf_lt hn hAuto hα hβ hγ hNontriv
      hSubT

/-! ## Open next questions in the vein -/

/-- **Ryser's Odd-Order Latin Square Transversal Conjecture (1967):**
Every Latin square of odd order possesses a full transversal. -/
@[open_question, search_keys "Ryser conjecture" "Latin square transversal" "odd order" "Ian Wanless" "1-plex"]
def RyserOddOrderTransversalConjecture : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n),
    IsLatinSquare L → Odd n → HasTransversal L

/-- **Brualdi–Stein Near-Transversal Conjecture:**
Every Latin square of order `n ≥ 1` possesses a `{0, 1}`-valued near-transversal (`n - 1` cells
with distinct rows, distinct columns, and distinct symbols). -/
@[open_question, search_keys "Brualdi conjecture" "Stein conjecture" "near-transversal" "Latin square" "partial transversal"]
def BrualdiSteinNearTransversalConjecture : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n),
    1 ≤ n → IsLatinSquare L →
      ∃ (i₀ j₀ k₀ : Fin n) (w : Fin n → Fin n → ℤ),
        (∀ i j : Fin n, w i j = 0 ∨ w i j = 1) ∧ IsNearOneWeightAt L w i₀ j₀ k₀

/-- **Pula's Unsigned Odd-Plex Block-Pattern Question:**
Does every Latin square `L` admitting no odd `{0, 1}`-valued plex (`k`-plex with `Odd k`) have an
odd-sized cyclic block pattern over `(ℤ_{2m}, +)` for some `m ≥ 1`? -/
@[open_question, search_keys "Kyle Pula" "k-plex" "odd plex" "q-block pattern" "Ryser conjecture" "1008.0176"]
def PulaOddPlexBlockCharacterizationQuestion : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n),
    IsLatinSquare L →
      (¬ ∃ (k : ℕ) (w : Fin n → Fin n → ℤ),
        Odd k ∧ (∀ i j : Fin n, w i j = 0 ∨ w i j = 1) ∧
          HasMargins L w (fun _ => (k : ℤ)) (fun _ => (k : ℤ)) (fun _ => (k : ℤ))) →
      ∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q

end TruthMines.RyserLatinSquareTransversal
