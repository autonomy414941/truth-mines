import TruthMines.Frontier
import TruthMines.QuadraticClassGroupGenusTorsion.QuadraticGaloisAndAmbiguousIdeals
import TruthMines.QuadraticClassGroupGenusTorsion.ChevalleyAmbiguousAndUnitIndex
import TruthMines.QuadraticClassGroupGenusTorsion.GaussGenusAndTwoPowerTorsion

/-!
# Named Questions and Frontier for `QuadraticClassGroupGenusTorsion`

Registers the four unconditional theorems proved in this package — quadratic Galois/ambiguous-ideal
structure, Chevalley's exact ambiguous class formula with Dirichlet–Legendre's negative Pell unit
theorem, Gauss's exact quadratic `2`-torsion and odd class number theorem, and the unconditional
resolution of all `2`-power torsion exponents `l = 2 ^ k` of Alpöge's `ClassGroupsAndFields.lean`
at degree `d = 2` together with the odd-prime Brumer–Silverman reduction — alongside the strictly
narrowed odd-prime open conjecture (`l = p ≥ 3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.QuadraticClassGroupGenusTorsion

open NumberField Module
open scoped Classical

/-! ## Settled questions -/

/-- Quadratic Galois involution, explicit Hilbert 90, odd-prime squarefreeness of quadratic
discriminants, local `p ≡ 3 (mod 4)` obstruction to norm `-1`, conjugate-inverse action on
`ClassGroup (𝓞 K)`, and exact `2 ^ ω(|discr K|)` cardinality of ambiguous fractional ideals modulo
rational principals. -/
@[open_question, search_keys "GaussGenusTheory" "AmbiguousIdeals"]
def QuadraticGaloisAndAmbiguousIdealsStructure : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2),
    (∀ α : K, Algebra.norm ℚ α = 1 ↔ ∃ γ : Kˣ, α = (γ : K) / quadAut K hdeg (γ : K)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ((p : ℤ) ^ 2 ∣ discr K)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ (discr K).natAbs → ∀ α : K, Algebra.norm ℚ α ≠ -1) ∧
    (∀ c : ClassGroup (𝓞 K), quadClassEquiv K hdeg c = c⁻¹) ∧
    Nat.card (ambiguousIdeals K hdeg ⧸
      (ratPrincipalIdeals K).subgroupOf (ambiguousIdeals K hdeg)) =
      2 ^ (discr K).natAbs.primeFactors.card)

theorem quadraticGaloisAndAmbiguousIdealsStructure_proved :
    QuadraticGaloisAndAmbiguousIdealsStructure := by
  intro K _ _ hdeg
  exact ⟨quadratic_hilbert90 hdeg,
    fun p hp hp2 => odd_prime_sq_not_dvd_discr hdeg hp hp2,
    fun p hp hmod hdvd => no_norm_neg_one_of_prime_mod_four_eq_three hdeg hp hmod hdvd,
    quadClassEquiv_eq_inv hdeg,
    card_ambiguousIdeals_quotient_ratPrincipal K hdeg⟩

/-- Chevalley's exact ambiguous ideal class number formula (`2 ^ (ω(|discr K|) - 1)` vs.
`2 ^ (ω(|discr K|) - 2)`) and Dirichlet–Legendre's negative Pell unit theorem for real quadratic
fields with single-prime-power discriminants (`ω(|discr K|) = 1`). -/
@[open_question, search_keys "ChevalleyAmbiguousFormula" "NegativePellUnit"]
def ChevalleyAmbiguousClassAndNegativePellTheorem : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2),
    ((discr K < 0 ∨ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) →
      Nat.card (ambiguousClasses K hdeg) =
        2 ^ ((discr K).natAbs.primeFactors.card - 1)) ∧
    ((0 < discr K ∧ ¬ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) →
      2 ≤ (discr K).natAbs.primeFactors.card ∧
        Nat.card (ambiguousClasses K hdeg) =
          2 ^ ((discr K).natAbs.primeFactors.card - 2)) ∧
    (0 < discr K → (discr K).natAbs.primeFactors.card = 1 →
      ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1))

theorem chevalleyAmbiguousClassAndNegativePellTheorem_proved :
    ChevalleyAmbiguousClassAndNegativePellTheorem := by
  intro K _ _ hdeg
  obtain ⟨h1, h2⟩ := card_ambiguousClasses_exact K hdeg
  exact ⟨h1, h2, fun hpos homega =>
    exists_unit_norm_neg_one_of_discr_pos_omega_eq_one hdeg hpos homega⟩

/-- **Gauss's Exact Quadratic `2`-Torsion Formula and Gauss–Legendre Odd Class Number Theorem**:
exact formula for `#Cl(𝓞_K)[2]` across all real and imaginary quadratic number fields (`finrank ℚ K = 2`),
sharp universal upper bound `≤ 2 ^ (ω(|discr K|) - 1)`, exact `p ≡ 3 (mod 4)` real-quadratic formula
`2 ^ (ω(|discr K|) - 2)`, and complete parity characterization of `NumberField.classNumber K`. -/
@[open_question, search_keys "GaussGenusTheory" "QuadraticClassGroupTorsion"]
def GaussExactQuadraticTwoTorsionAndOddClassNumber : Prop :=
  (∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} =
      if discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1 then
        2 ^ ((discr K).natAbs.primeFactors.card - 1)
      else
        2 ^ ((discr K).natAbs.primeFactors.card - 2)) ∧
  (∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    (Odd (NumberField.classNumber K) ↔
      ((discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1) ∧
        (discr K).natAbs.primeFactors.card = 1) ∨
      (0 < discr K ∧ (∀ α : K, Algebra.norm ℚ α ≠ -1) ∧
        (discr K).natAbs.primeFactors.card = 2)))

theorem gaussExactQuadraticTwoTorsionAndOddClassNumber_proved :
    GaussExactQuadraticTwoTorsionAndOddClassNumber :=
  ⟨fun K _ _ hdeg => quadratic_classGroup_two_torsion_exact K hdeg,
   fun K _ _ hdeg => quadratic_odd_classNumber_iff K hdeg⟩

/-- **Unconditional Resolution of All `2`-Power Exponents `l = 2 ^ k` of Alpöge's Quadratic Class
Group Torsion Conjecture and Exact Reduction to Odd Primes `p ≥ 3`**:
proves `#Cl(𝓞_K)[2 ^ k] ≤ 2 ^ (k * (ω(|discr K|) - 1)) ≤ fiveExponentialsConstant (3 * 2 ^ k) g * |discr K| ^ (1 / (g + 1))`
for all `k, g : ℕ`, and establishes the exact `↔` equivalence between Brumer–Silverman `l`-torsion
bounds across all `l ≥ 1` and across odd primes `p ≥ 3`. -/
@[open_question, search_keys "ClassGroupsAndFields" "BrumerSilverman"]
def QuadraticTwoPowerClassGroupTorsionAndOddPrimeReduction : Prop :=
  (∀ (k : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1} ≤
      2 ^ (k * ((discr K).natAbs.primeFactors.card - 1))) ∧
  (∀ (k g : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1} : ℝ) ≤
      fiveExponentialsConstant (3 * 2 ^ k) g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))) ∧
  ((∀ l g : ℕ, 0 < l → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        C * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))) ↔
   (∀ p g : ℕ, p.Prime → p ≠ 2 → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = 2 →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) ≤
        C * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))))

theorem quadraticTwoPowerClassGroupTorsionAndOddPrimeReduction_proved :
    QuadraticTwoPowerClassGroupTorsionAndOddPrimeReduction :=
  ⟨fun k K _ _ hdeg => quadratic_classGroup_two_pow_torsion_le k K hdeg,
   fun k g K _ _ hdeg => quadratic_two_power_torsion_fiveExponentials k g K hdeg,
   quadratic_brumer_silverman_iff_odd_primes⟩

/-! ## Open next question in the vein -/

/-- Strictly narrowed odd-prime Brumer–Silverman / Alpöge `l`-torsion conjecture for quadratic
number fields (`d = 2`, `p ≥ 3` odd prime, first open case `p = 3` corresponding via Scholz's
reflection theorem to Davenport–Heilbronn cubic field discriminant multiplicity):
`#Cl(𝓞_K)[p] ≤ fiveExponentialsConstant (3 * p) g * |discr K| ^ (1 / (g + 1))`. -/
@[open_question, search_keys "ClassGroupsAndFields" "OddPrimeClassGroupTorsion"]
def QuadraticOddPrimeClassGroupTorsionConjecture : Prop :=
  ∀ p g : ℕ, p.Prime → p ≠ 2 →
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) ≤
        fiveExponentialsConstant (3 * p) g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

end TruthMines.QuadraticClassGroupGenusTorsion
