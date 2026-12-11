import TruthMines.Frontier
import TruthMines.ErdosStrausEgyptianFractions.QuadraticResidueAndCoveringBarriers

/-!
# Named Questions and Frontier for the Erdős–Straus and Sierpiński–Schinzel Egyptian Conjectures

Registers the 1948 Erdős–Straus conjecture (`4 / n = 1 / x + 1 / y + 1 / z` for all `n ≥ 2`) and
the Sierpiński–Schinzel generalized `m / n` three-unit-fraction conjectures (`1956`), together with
machine-checked bilinear completion and prime/Mordell-`840` non-weakening reductions, unconditional
resolution across all `834 / 840` non-square residue classes modulo `840`, and Jacobi-reciprocity
impossibility theorems ruling out any finite Type-I / Type-II modular covering system on every one
of Mordell's six surviving square classes `{1, 121, 169, 289, 361, 529} (mod 840)`.
-/

set_option autoImplicit false

namespace TruthMines.ErdosStrausEgyptianFractions

/-! ## Open Frontier Questions -/

/-- **The Erdős–Straus Conjecture (1948)**:
For every integer `n ≥ 2`, `4 / n = 1 / x + 1 / y + 1 / z` is solvable in positive integers
`x, y, z ≥ 1` (equivalently `4 x y z = n (x y + x z + y z)`). -/
@[open_question, search_keys "Erdos-Straus conjecture" "4/n = 1/x + 1/y + 1/z" "three Egyptian fractions" "Elsholtz Tao 2013"]
def ErdosStrausConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsErdosStraus n

/-- **Sierpiński's Five-Numerator Egyptian Fraction Conjecture (1956)**:
For every integer `n ≥ 2`, `5 / n = 1 / x + 1 / y + 1 / z` is solvable in positive integers
`x, y, z ≥ 1`. -/
@[open_question, search_keys "Sierpinski Egyptian fraction conjecture" "5/n = 1/x + 1/y + 1/z" "Sierpinski 1956"]
def SierpinskiFiveEgyptianConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 5 * x * y * z = n * (x * y + x * z + y * z)

/-- **Schinzel's Generalized `m / n` Three-Unit-Fraction Conjecture (1956)**:
For every integer `m ≥ 4`, there exists a threshold `N₀` such that for all `n ≥ N₀`,
`m / n = 1 / x + 1 / y + 1 / z` is solvable in positive integers `x, y, z ≥ 1`. -/
@[open_question, search_keys "Schinzel Egyptian fraction conjecture" "m/n = 1/x + 1/y + 1/z" "generalized Erdos-Straus conjecture"]
def SchinzelGeneralizedEgyptianConjecture : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ m * x * y * z = n * (x * y + x * z + y * z)

/-! ## Settled Frontier Reductions and Obstructions -/

/-- **Bilinear Divisor Completion, Non-Weakening Mordell-`840` Prime Reduction, and `834 / 840`
Unconditional Resolution**:
Combines the exact bilinear completion equivalence
`4 x y z = n(x y + x z + y z) ↔ ((4x - n)y - nx)((4x - n)z - nx) = (nx)^2`, the unconditional
resolution of `IsErdosStraus n` across all `n ≥ 2` with
`n % 840 ∉ {1, 121, 169, 289, 361, 529}`, and the non-weakening equivalence reducing
`ErdosStrausConjecture` to primes in Mordell's six square classes modulo `840`. -/
@[open_question, search_keys "Erdos-Straus Mordell 840 six classes" "1 121 169 289 361 529 mod 840" "Erdos-Straus prime reduction" "Egyptian fraction bilinear completion"]
def ErdosStrausBilinearAndMordellEightHundredFortyReduction : Prop :=
  (∀ n x y z : ℕ, 1 ≤ n → 1 ≤ x → 1 ≤ y → 1 ≤ z →
    (4 * x * y * z = n * (x * y + x * z + y * z) ↔
      n < 4 * x ∧
        n * x < (4 * x - n) * y ∧
        n * x < (4 * x - n) * z ∧
        ((4 * x - n) * y - n * x) * ((4 * x - n) * z - n * x) = (n * x) ^ 2)) ∧
  (∀ n : ℕ, 2 ≤ n → n % 840 ∉ mordellSixResidues → IsErdosStraus n) ∧
  (ErdosStrausConjecture ↔
    ∀ p : ℕ, p.Prime → p % 840 ∈ mordellSixResidues → IsErdosStraus p)

theorem erdosStrausBilinearAndMordellEightHundredFortyReduction_proved :
    ErdosStrausBilinearAndMordellEightHundredFortyReduction :=
  ⟨fun _ _ _ _ hn hx hy hz => four_mul_xyz_iff_bilinear_completion hn hx hy hz,
   fun _ hn hnot => isErdosStraus_of_not_mordell_six_mod_eightHundredForty hn hnot,
   erdosStraus_all_iff_mordell_six_primes⟩

/-- **Schinzel–Mordell–Elsholtz–Tao Jacobi Reciprocity Square Barrier and Finite Covering-System
Impossibility Across All Six Mordell Mod-`840` Classes**:
Proves via Jacobi-symbol quadratic reciprocity (`D s^2 + 1 = 4 M K ⟹ jacobiSym (-K) D = -1`) that
no Type-I identity ever covers any square `s^2`, no Type-II identity ever covers any coprime square
`s^2`, and for every one of Mordell's six classes `r ∈ {1, 121, 169, 289, 361, 529}` modulo `840`
and any finite lists `L₁, L₂` of Type-I and Type-II identities of arbitrary moduli, infinitely many
integers `n ≡ r (mod 840)` escape every identity in `L₁` and `L₂` simultaneously. -/
@[open_question, search_keys "Erdos-Straus quadratic residue barrier" "Elsholtz Tao Type I Type II covering impossibility" "Mordell Schinzel Egyptian fraction obstruction"]
def ErdosStrausQuadraticResidueCoveringImpossibility : Prop :=
  (∀ A B s : ℕ, 1 ≤ A → 1 ≤ B → ¬ (4 * A * B ∣ s ^ 2 + A + B)) ∧
  (∀ A B C s : ℕ, 1 ≤ A → 1 ≤ B → 1 ≤ C → Nat.Coprime s A →
    ¬ (4 * A * B * C ∣ (B + C) * s ^ 2 + A)) ∧
  (∀ r : ℕ, r ∈ mordellSixResidues →
    ∀ (L₁ : List (ℕ × ℕ)) (L₂ : List (ℕ × ℕ × ℕ)) (k : ℕ),
      ∃ n : ℕ, 2 ≤ n ∧ n > k ∧ n % 840 = r ∧
        (∀ p ∈ L₁, ¬ CoversByTypeOne p n) ∧
        (∀ q ∈ L₂, ¬ CoversByTypeTwo q n))

theorem erdosStrausQuadraticResidueCoveringImpossibility_proved :
    ErdosStrausQuadraticResidueCoveringImpossibility :=
  ⟨fun _ _ s hA hB => not_typeOne_dvd_of_sq s hA hB,
   fun _ _ _ s hA hB hC hcop => not_typeTwo_dvd_of_coprime_sq s hA hB hC hcop,
   fun _ hr L₁ L₂ k => infinite_uncovered_squares_in_each_mordell_class hr L₁ L₂ k⟩

end TruthMines.ErdosStrausEgyptianFractions
