import TruthMines.Frontier
import TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat.FueterPolyaParabolicPairingUnique
import TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat.AbcGeneralizedFermatAndHallBounds

/-!
# Named Questions and Frontier for Parabolic Fueter–Pólya, Quadratic `NoRatPairing`, and Effective `abc` Consequences

This module registers settled and open frontier propositions advancing two open arithmetic problems
from Levent Alpöge's December 7, 2026 Lean statement collection (`FueterPolyaConjecture.lean` and
`AbcInequalityRationals.lean`):

## Settled in this package
* `FueterPolyaNoRatPairingTotalDegreeLeTwo` (**proved**): unconditional resolution of Alpöge's
  `NoRatPairing` conjecture for all binary rational polynomials `f : BinaryPolynomial` with
  `f.totalDegree ≤ 2`, collapsing full `NoRatPairing` equivalently to `3 ≤ f.totalDegree`
  (`noRatPairing_iff_totalDegree_ge_three`).
* `FueterPolyaParabolicAndDegenerateQuadraticPairingUnique` (**proved**): unconditional resolution
  of the Fueter–Pólya `PairingUnique` conjecture for all real polynomials `f ∈ ℝ[X₀, X₁]` of
  `totalDegree ≤ 2` whose quadratic part is parabolic (`4 * f_{2,0} * f_{0,2} = f_{1,1}^2`) or
  axis-degenerate (`f_{2,0} = 0 ∨ f_{0,2} = 0`), collapsing quadratic `PairingUnique` equivalently
  to the strict non-parabolic, non-degenerate regime
  `f_{2,0} ≠ 0 ∧ f_{0,2} ≠ 0 ∧ 4 * f_{2,0} * f_{0,2} ≠ f_{1,1}^2`
  (`pairingUnique_totalDegree_le_two_iff_nonparabolic`).
* `AbcImpliesUniformHyperbolicBealAndFermatBounds` (**proved**): Alpöge's explicit effective `abc`
  conjecture (`AbcInequality`) implies the exponent-independent uniform height bound
  `z ^ r ≤ (tower 3 366) ^ 23` across all positive coprime solutions to `x ^ p + y ^ q = z ^ r`
  with `3 ≤ p, q, r` and `10 ≤ p + q + r`, finiteness of all nontrivial 6-tuples
  `(x, y, z, p, q, r)` with `x, y, z ≥ 2`, and the explicit Asymptotic Fermat bound
  `z ^ n ≤ (tower 3 126) ^ 16 ∧ n ≤ 16 * tower 2 126` for all `n ≥ 4`.
* `AbcImpliesEffectiveSharpHallFamily` (**proved**): Alpöge's `AbcInequality` implies the sharp
  `6 + 36 / (m + 1)` effective Hall's conjecture family for all `m : ℕ` on both branches
  `x ^ 3 + k = y ^ 2` and `y ^ 2 + k = x ^ 3` (`k > 0` coprime to the summands).

## Open frontier propositions
* `AlpogeNoRatPairingDegreeGeThree`: Alpöge's `NoRatPairing` conjecture in its exact remaining
  regime `3 ≤ f.totalDegree`.
* `AlpogeFueterPolyaPairingUnique`: Alpöge's full `PairingUnique` conjecture across all degrees
  and non-parabolic quadratic discriminants.
* `AlpogeEffectiveAbcInequality`: Alpöge's explicit effective `abc` conjecture over `ℚ` / `ℕ`
  (`∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat

/-! ## Settled questions -/

/-- **Unconditional `NoRatPairing` for All Binary Rational Polynomials of `totalDegree ≤ 2`**:
No `f : BinaryPolynomial` (`ℚ[X₀, X₁]`) of total degree at most `2` defines a bijection
`ℚ × ℚ → ℚ`. -/
@[open_question, search_keys "Fueter-Polya conjecture" "rational polynomial bijection Q x Q to Q" "Zagier rational pairing polynomial" "NoRatPairing"]
def FueterPolyaNoRatPairingTotalDegreeLeTwo : Prop :=
  ∀ f : BinaryPolynomial, f.totalDegree ≤ 2 →
    ¬ Function.Bijective (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f)

/-- Proof of `FueterPolyaNoRatPairingTotalDegreeLeTwo`. -/
theorem fueterPolyaNoRatPairingTotalDegreeLeTwo_proved :
    FueterPolyaNoRatPairingTotalDegreeLeTwo :=
  noRatPairing_of_totalDegree_le_two

/-- **Unconditional Parabolic and Degenerate Quadratic Fueter–Pólya Uniqueness**:
Every `f : MvPolynomial (Fin 2) ℝ` of `totalDegree ≤ 2` with parabolic or axis-degenerate quadratic
part (`4 * f_{2,0} * f_{0,2} = f_{1,1}^2 ∨ f_{2,0} = 0 ∨ f_{0,2} = 0`) that induces a bijection
`ℕ × ℕ ≃ ℕ` equals one of the two Cantor pairing polynomials. -/
@[open_question, search_keys "Fueter-Polya theorem" "Cantor pairing polynomial uniqueness" "quadratic bijection N x N to N" "PairingUnique"]
def FueterPolyaParabolicAndDegenerateQuadraticPairingUnique : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℝ), f.totalDegree ≤ 2 →
    (4 * f.coeff m20 * f.coeff m02 = f.coeff m11 ^ 2 ∨
      f.coeff m20 = 0 ∨ f.coeff m02 = 0) →
    ∀ (e : ℕ × ℕ ≃ ℕ),
      (∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
      2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
          3 * MvPolynomial.X 0 + MvPolynomial.X 1 ∨
        2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
          MvPolynomial.X 0 + 3 * MvPolynomial.X 1

/-- Proof of `FueterPolyaParabolicAndDegenerateQuadraticPairingUnique`. -/
theorem fueterPolyaParabolicAndDegenerateQuadraticPairingUnique_proved :
    FueterPolyaParabolicAndDegenerateQuadraticPairingUnique :=
  pairingUnique_of_parabolic_totalDegree_le_two

/-- **Explicit Uniform Hyperbolic Beal / Generalized Fermat and Fermat Bounds from `AbcInequality`**:
Alpöge's explicit effective `abc` conjecture (`AbcInequality`) implies the exponent-independent
uniform bound `z ^ r ≤ (tower 3 366) ^ 23` across all positive coprime solutions to
`x ^ p + y ^ q = z ^ r` (`3 ≤ p, q, r`, `10 ≤ p + q + r`), finiteness of all nontrivial 6-tuples
`(x, y, z, p, q, r)` (`x, y, z ≥ 2`), and the explicit Fermat bound
`z ^ n ≤ (tower 3 126) ^ 16 ∧ n ≤ 16 * tower 2 126` for all `n ≥ 4`. -/
@[open_question, search_keys "effective abc conjecture" "Generalized Fermat equation" "Beal conjecture abc bound" "Darmon-Granville theorem"]
def AbcImpliesUniformHyperbolicBealAndFermatBounds : Prop :=
  AbcInequality →
    (∀ x y z p q r : ℕ,
      0 < x → 0 < y → 0 < z → 3 ≤ p → 3 ≤ q → 3 ≤ r → 10 ≤ p + q + r →
      (x ^ p).Coprime (y ^ q) → x ^ p + y ^ q = z ^ r →
      z ^ r ≤ (tower 3 366) ^ 23) ∧
    Set.Finite {s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
      ∃ x y z p q r : ℕ,
        s = (x, y, z, p, q, r) ∧
        2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 10 ≤ p + q + r ∧
        (x ^ p).Coprime (y ^ q) ∧ x ^ p + y ^ q = z ^ r} ∧
    (∀ x y z n : ℕ,
      0 < x → 0 < y → 0 < z → x.Coprime y → 4 ≤ n → x ^ n + y ^ n = z ^ n →
      z ^ n ≤ (tower 3 126) ^ 16 ∧ n ≤ 16 * tower 2 126)

/-- Proof of `AbcImpliesUniformHyperbolicBealAndFermatBounds`. -/
theorem abcImpliesUniformHyperbolicBealAndFermatBounds_proved :
    AbcImpliesUniformHyperbolicBealAndFermatBounds :=
  fun habc =>
    ⟨fun _ _ _ _ _ _ hx hy hz hp hq hr hsum hcop hf =>
      abcInequality_implies_hyperbolic_beal_uniform_bound habc hx hy hz hp hq hr hsum hcop hf,
     abcInequality_implies_nontrivial_hyperbolic_beal_solutions_finite habc,
     fun _ _ _ _ hx hy hz hcop hn hf =>
      abcInequality_implies_explicit_flt_bound habc hx hy hz hcop hn hf⟩

/-- **Effective Sharp `6 + ε` Hall's Conjecture Family from `AbcInequality`**:
Alpöge's `AbcInequality` implies that for every precision parameter `m : ℕ` and every positive
coprime Hall triple `x ^ 3 + k = y ^ 2` or `y ^ 2 + k = x ^ 3`, both branches satisfy the sharp
`6 + 36 / (m + 1)` asymptotic exponent bound with explicit tower constant
`tower 3 (12 * m + 150)`. -/
@[open_question, search_keys "Hall conjecture" "effective Hall conjecture abc" "Marshall Hall difference x^3 - y^2" "Mordell curve height bound"]
def AbcImpliesEffectiveSharpHallFamily : Prop :=
  AbcInequality →
    (∀ (m x y k : ℕ), 0 < x → 0 < y → 0 < k → (x ^ 3).Coprime k → x ^ 3 + k = y ^ 2 →
      (y ^ 2) ^ (m + 1) ≤
        (tower 3 (12 * m + 150)) ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36)) ∧
    (∀ (m x y k : ℕ), 0 < x → 0 < y → 0 < k → (y ^ 2).Coprime k → y ^ 2 + k = x ^ 3 →
      (x ^ 3) ^ (m + 1) ≤
        (tower 3 (12 * m + 150)) ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36))

/-- Proof of `AbcImpliesEffectiveSharpHallFamily`. -/
theorem abcImpliesEffectiveSharpHallFamily_proved :
    AbcImpliesEffectiveSharpHallFamily :=
  fun habc =>
    ⟨fun m _ _ _ hx hy hk hcop hh =>
      abcInequality_implies_hall_family_add_left habc m hx hy hk hcop hh,
     fun m _ _ _ hx hy hk hcop hh =>
      abcInequality_implies_hall_family_add_right habc m hx hy hk hcop hh⟩

/-! ## Open next questions in the vein -/

/-- **Rational Polynomial Non-Bijectivity in Degree at Least `3` (`NoRatPairing` for `deg ≥ 3`)**:
Does every `f : BinaryPolynomial` with `3 ≤ f.totalDegree` fail to biject `ℚ × ℚ` onto `ℚ`?
By `noRatPairing_iff_totalDegree_ge_three`, this is equivalent to Alpöge's full `NoRatPairing`
conjecture. -/
@[open_question, search_keys "rational polynomial bijection Q x Q to Q" "Poonen rational polynomial injection" "Cornelissen Zahidi rational pairing" "NoRatPairing"]
def AlpogeNoRatPairingDegreeGeThree : Prop :=
  ∀ f : BinaryPolynomial, 3 ≤ f.totalDegree →
    ¬ Function.Bijective (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f)

/-- **Full Fueter–Pólya Conjecture (`PairingUnique` across All Degrees)**:
Are the two Cantor pairing polynomials the unique binary real polynomials inducing a bijection
`ℕ × ℕ ≃ ℕ` across arbitrary total degree? -/
@[open_question, search_keys "Fueter-Polya conjecture" "Lew Rosenberg polynomial packing functions" "Cantor pairing uniqueness higher degree" "PairingUnique"]
def AlpogeFueterPolyaPairingUnique : Prop :=
  PairingUnique

/-- **Alpöge's Explicit Effective `abc` Conjecture over `ℚ` / `ℕ`**:
Does `NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)` hold for every `n : ℕ`? -/
@[open_question, search_keys "effective abc conjecture" "Masser-Oesterle abc conjecture" "Stewart-Yu effective abc bound" "AbcInequalityRationals"]
def AlpogeEffectiveAbcInequality : Prop :=
  AbcInequality

end TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat
