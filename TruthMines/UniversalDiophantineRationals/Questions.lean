import TruthMines.Frontier
import TruthMines.UniversalDiophantineRationals.FiveUnknownRationalsComplement

/-!
# Named Questions and Frontier for Universal and Existential Diophantine Definitions of `ℤ` in `ℚ`

Registers our pure-kernel settled results and the surviving open frontier surrounding Nicolas
Daans's **Question 5.7** (*J. London Math. Soc.* **109**(2) (2024), e12864; `arXiv:2301.02107v2`)
and Zhi-Wei Sun's July–November 2026 quantifier-complexity records (`arXiv:2607.28606`,
`arXiv:2611.14605v2`):

- **Settled**:
  1. `RationalsComplementDiophantine5Unknowns`: `ℚ \ ℤ` is Diophantine over `ℚ` with `5` unknowns
     via the explicit six-variable integer polynomial `fiveUnknownComplementPoly`, improving Sun's
     `7`-unknown record (`arXiv:2607.28606`) and Daans's `10`-unknown record (`arXiv:2301.02107v2`).
  2. `IntegersUniversallyDefinable5Quantifiers`: `ℤ` is `∀₅`-definable in `ℚ`, narrowing Daans's
     Question 5.7 from `2 ≤ m ≤ 7` to `2 ≤ m ≤ 5`.
  3. `Forall9Exists5DiophantineCompilation`: explicit `∀₉∃₅` polynomial compilation over `ℚ` of
     universal non-vanishing predicates over `ℤ^9` and `ℤ^5 × ℕ` via Lagrange's four-square theorem.
  4. `DyadicSplitDiscriminant1Mod8Obstruction`: sharp `2`-adic split-discriminant parity obstruction
     for `D_L ∈ 1 + 8 ℤ_{(2)}` and global odd-place split collapse at `(5, 2 · dehomogB 9 0)_ℚ`.
- **Open**:
  1. `IntegersUniversallyDefinable4Quantifiers`: whether `ℤ` is `∀₄`-definable in `ℚ` (`ℚ \ ℤ`
     Diophantine over `ℚ` with `4` unknowns; Daans Question 5.7 at `m = 4`).
  2. `IntegersUniversallyDefinable2Quantifiers`: whether `ℤ` is `∀₂`-definable in `ℚ`, matching
     Daans's `m ≥ 2` lower bound (Theorem 2.6 of `arXiv:2301.02107v2`).
  3. `IntegersExistentiallyDefinableFewerThan26Unknowns`: whether `ℤ` admits a positive-existential
     Diophantine definition over `ℚ` with fewer than `26` unknowns (`arXiv:2611.14605v2`).
-/

set_option autoImplicit false

namespace TruthMines.UniversalDiophantineRationals

/-! ## Settled Questions -/

/-- **Five-Unknown Diophantine Definition of `ℚ \ ℤ` over `ℚ`**:
There exists an explicit six-variable integer polynomial `F ∈ ℤ[X, Y_1, Y_2, Y_3, Y_4, Y_5]` such
that for every `x ∈ ℚ`, `x ∉ ℤ ↔ ∃ y_1, y_2, y_3, y_4, y_5 ∈ ℚ, F(x, y_1, y_2, y_3, y_4, y_5) = 0`
(improving Zhi-Wei Sun's 2026 record of `7` unknowns, `arXiv:2607.28606`). -/
@[open_question, search_keys "Q \\ Z diophantine over Q" "five unknowns Q minus Z" "arXiv:2607.28606" "Zhi-Wei Sun 7 unknowns" "Nicolas Daans Question 5.7"]
def RationalsComplementDiophantine5Unknowns : Prop :=
  ∃ F : MvPolynomial (Fin 6) ℤ,
    ∀ x : ℚ,
      x ∉ Set.range (Int.cast : ℤ → ℚ) ↔
        ∃ y1 y2 y3 y4 y5 : ℚ,
          MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F = 0

/-- Proof of `RationalsComplementDiophantine5Unknowns`. -/
theorem rationalsComplementDiophantine5Unknowns_proved :
    RationalsComplementDiophantine5Unknowns :=
  ⟨fiveUnknownComplementPoly, rationals_complement_diophantine_5_unknowns⟩

/-- **Universal `∀₅`-Definability of `ℤ` in `ℚ` (Daans Question 5.7 at `m = 5`)**:
There exists a six-variable integer polynomial `F ∈ ℤ[X, Y_1, ..., Y_5]` such that for every
`x ∈ ℚ`, `x ∈ ℤ ↔ ∀ y_1, y_2, y_3, y_4, y_5 ∈ ℚ, F(x, y_1, y_2, y_3, y_4, y_5) ≠ 0`. -/
@[open_question, search_keys "universally defining Z in Q" "Daans Question 5.7" "arXiv:2301.02107" "five universal quantifiers Z in Q"]
def IntegersUniversallyDefinable5Quantifiers : Prop :=
  ∃ F : MvPolynomial (Fin 6) ℤ,
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∀ y1 y2 y3 y4 y5 : ℚ,
          MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F ≠ 0

/-- Proof of `IntegersUniversallyDefinable5Quantifiers`. -/
theorem integersUniversallyDefinable5Quantifiers_proved :
    IntegersUniversallyDefinable5Quantifiers :=
  ⟨fiveUnknownComplementPoly, integers_universally_definable_5_quantifiers⟩

/-- **`∀₉∃₅` Polynomial Compilation over `ℚ` via Lagrange's Four-Square Theorem**:
Every universal non-vanishing polynomial predicate over `ℤ^9` or `ℤ^5 × ℕ` compiles explicitly into
a single `∀₉∃₅` polynomial equation over `ℚ` (upgrading Daans Proposition 6.1 from `∀₉∃₁₀` to
`∀₉∃₅`). -/
@[open_question, search_keys "forall 9 exists 5 over Q" "Daans Proposition 6.1" "Pi_2 Diophantine predicates over Q" "Lagrange four squares universal definition"]
def Forall9Exists5DiophantineCompilation : Prop :=
  (∀ (P : MvPolynomial (Fin 10) ℤ), ∃ G : MvPolynomial (Fin 15) ℤ,
    ∀ t : ℚ,
      (∀ z : Fin 9 → ℤ,
        MvPolynomial.aeval (Fin.cons t (fun i => (z i : ℚ))) P ≠ 0) ↔
      (∀ z : Fin 9 → ℚ, ∃ y : Fin 5 → ℚ,
        MvPolynomial.aeval
          (fun idx : Fin 15 =>
            if h0 : idx.val = 0 then t
            else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
            else y ⟨idx.val - 10, by omega⟩) G = 0)) ∧
  (∀ (Q : MvPolynomial (Fin 7) ℤ), ∃ G : MvPolynomial (Fin 15) ℤ,
    ∀ t : ℚ,
      (∀ (z : Fin 5 → ℤ) (n : ℕ),
        MvPolynomial.aeval
          ![t, (z 0 : ℚ), (z 1 : ℚ), (z 2 : ℚ), (z 3 : ℚ), (z 4 : ℚ), (n : ℚ)] Q ≠ 0) ↔
      (∀ z : Fin 9 → ℚ, ∃ y : Fin 5 → ℚ,
        MvPolynomial.aeval
          (fun idx : Fin 15 =>
            if h0 : idx.val = 0 then t
            else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
            else y ⟨idx.val - 10, by omega⟩) G = 0))

/-- Proof of `Forall9Exists5DiophantineCompilation`. -/
theorem forall9Exists5DiophantineCompilation_proved :
    Forall9Exists5DiophantineCompilation :=
  ⟨fun P => ⟨compileForall9Exists5 P, forall9_exists5_integer_compilation P⟩,
   fun Q => ⟨compileLagrangeForall9Exists5 Q, forall9_exists5_lagrange_compilation Q⟩⟩

/-- **Sharp `2`-Adic Split-Discriminant Parity Obstruction (`D_L ≡ 1 (mod 8)`)**:
Every `D_L ∈ 1 + 8 ℤ_{(2)}` produces odd `2`-adic valuation on `dehomogB D_L s` at `s = 0` or
`s = 2`, and `D_L = 9` with `A = 5`, `s = 0` yields a quaternion algebra `(5, 2 · dehomogB 9 0)_ℚ`
unramified at every odd prime `w`. -/
@[open_question, search_keys "dyadic split discriminant quaternion obstruction" "1 mod 8 Hilbert symbol Q_2" "Koenigsmann Daans quaternion ramification parity"]
def DyadicSplitDiscriminant1Mod8Obstruction : Prop :=
  (∀ DL : ℚ, IsDyadicOneModEight DL →
    ∃ s : ℚ, (s = 0 ∨ s = 2) ∧ ¬ HasEvenDyadicVal (dehomogB DL s)) ∧
  (IsDyadicFiveModEight 5 ∧ IsDyadicOneModEight 9 ∧ dehomogB 9 0 ≠ 0 ∧
    ∀ w : ℕ, ¬ IsLocallyRamifiedOdd w 5 (2 * dehomogB 9 0))

/-- Proof of `DyadicSplitDiscriminant1Mod8Obstruction`. -/
theorem dyadicSplitDiscriminant1Mod8Obstruction_proved :
    DyadicSplitDiscriminant1Mod8Obstruction :=
  dyadic_split_discriminant_odd_valuation_obstruction

/-! ## Open Frontier Questions -/

/-- **Open Question (Daans Question 5.7 at `m = 4`)**:
Is `ℤ` universally definable in `ℚ` with `4` universal quantifiers (equivalently, is `ℚ \ ℤ`
Diophantine over `ℚ` with `4` unknowns)? -/
@[open_question, search_keys "Daans Question 5.7" "universally defining Z in Q with 4 quantifiers" "Q \\ Z diophantine over Q 4 unknowns"]
def IntegersUniversallyDefinable4Quantifiers : Prop :=
  ∃ F : MvPolynomial (Fin 5) ℤ,
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∀ y1 y2 y3 y4 : ℚ,
          MvPolynomial.aeval ![x, y1, y2, y3, y4] F ≠ 0

/-- **Open Question (Daans Question 5.7 at the `m = 2` Lower Bound)**:
Is `ℤ` universally definable in `ℚ` with `2` universal quantifiers, matching Daans's unconditional
`m ≥ 2` lower bound (Theorem 2.6 of `arXiv:2301.02107v2`)? -/
@[open_question, search_keys "Daans Question 5.7 2 quantifiers" "Daans Theorem 2.6 universal definition Z in Q" "Q \\ Z diophantine over Q 2 unknowns"]
def IntegersUniversallyDefinable2Quantifiers : Prop :=
  ∃ F : MvPolynomial (Fin 3) ℤ,
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∀ y1 y2 : ℚ,
          MvPolynomial.aeval ![x, y1, y2] F ≠ 0

/-- **Open Question (Existential Diophantine Definition of `ℤ` in `ℚ` with Fewer Than `26` Unknowns)**:
Does `ℤ` admit a positive-existential Diophantine definition over `ℚ` with strictly fewer than `26`
unknowns (improving Zhi-Wei Sun's November 2026 bound of `26` unknowns, `arXiv:2611.14605v2`)? -/
@[open_question, search_keys "Z is diophantine over Q unknowns" "arXiv:2611.14605" "arXiv:2611.16130" "Bhargava Burungale Diophantine definition of Z in Q"]
def IntegersExistentiallyDefinableFewerThan26Unknowns : Prop :=
  ∃ (m : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ),
    m < 26 ∧
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∃ y : Fin m → ℚ, MvPolynomial.aeval (Fin.cons x y) F = 0

end TruthMines.UniversalDiophantineRationals
