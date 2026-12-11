import TruthMines.Frontier
import TruthMines.RothThueAndSkolemPositivity.EffectiveRothThueAndBoundaries
import TruthMines.RothThueAndSkolemPositivity.SkolemPositivityReductionsAndCriticalSix
import TruthMines.RothThueAndSkolemPositivity.PolynomialValuesSectorsAndLandau

/-!
# Named Questions and Frontier for Effective Roth–Thue, Skolem Positivity, and Polynomial Values

Registers the conditional Thue denominator bound, dichotomy-supplied bounded-window Skolem
reduction, Dirichlet / indefinite-form / critical-class boundaries, and constructive rational
sector bijections proved in `TruthMines.RothThueAndSkolemPositivity`, alongside the three
underlying open frontier statements from Levent Alpöge's 2026 41-statement release
(`EffectiveRoth.lean`, `SkolemPositivity.lean`, and `PolynomialValues.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.RothThueAndSkolemPositivity

/-! ## Settled reductions, sharpness obstructions, and constructive realizations -/

/-- **Conditional Single-Exponential Thue Denominator (`y`) Bound from `EffectiveRoth` Given
Supplied Real Factorization, Residual Coercivity `c_g`, and Root Separation `δ`**:
Assuming `EffectiveRothStatement`
(`rothExplicitThreshold d n = 2 ^ (2 ^ 64 * (n + 1) ^ 6 * (⌊log₂(d(n+1))⌋ + 2) ^ 5)`), for any
`ℚ`-irreducible `f : Polynomial ℤ` of degree `d ≥ 3` equipped with a supplied real factorization
`f.map (Int.castRingHom ℝ) = g * ∏ j : Fin r, (X - C (α j))`, a supplied positive residual-factor
lower bound `c_g > 0` (`∀ t : ℝ, c_g * (max |t| 1) ^ g.natDegree ≤ |g.eval t|`), and a supplied
positive pairwise real-root separation `δ > 0` (`∀ i ≠ j, δ ≤ |α i - α j|`), the positive
coordinate `y` of every integer solution `(x, y)` (`0 < y`) to `|thueBinaryForm f x y| ≤ m` is
bounded above by an explicit expression in `rothExplicitThreshold d 1`, `‖f‖₁`, `m`, `c_g`, and `δ`
(bounding `y` only). -/
@[open_question, search_keys "EffectiveRoth" "rothExplicitThreshold" "conditional Thue denominator bound" "single-exponential Thue bound"]
def EffectiveRothImpliesSingleExponentialThueBound : Prop :=
  ∀ (_ : EffectiveRothStatement)
    (f : Polynomial ℤ), 3 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ (r : ℕ) (g : Polynomial ℝ) (α : Fin r → ℝ),
      f.map (Int.castRingHom ℝ) = g * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) →
      ∀ (c_g δ : ℝ), 0 < c_g → 0 < δ →
        (∀ t : ℝ, c_g * (max |t| 1) ^ g.natDegree ≤ |g.eval t|) →
        (∀ i j : Fin r, i ≠ j → δ ≤ |α i - α j|) →
        ∀ (m : ℕ) (x y : ℤ), 0 < y → |thueBinaryForm f x y| ≤ (m : ℤ) →
          (y : ℝ) ≤
            max
              (Real.exp ((rothExplicitThreshold f.natDegree 1 : ℝ) *
                (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))))
              ((2 ^ r * (m : ℝ) / (c_g * (min δ 1) ^ r)) ^ 2 + 1)

theorem effectiveRothImpliesSingleExponentialThueBound_proved :
    EffectiveRothImpliesSingleExponentialThueBound :=
  fun hRoth _ hd3 hirr _ _ _ hfac _ _ hcg hδ hg_lb hsep m _ _ hy hthue =>
    effectiveRoth_implies_effective_thue_bound hRoth hd3 hirr hfac hcg hδ hg_lb hsep m hy hthue

/-- **Dirichlet Pigeonhole Boundary at Exponent `-2` for `EffectiveRoth`**:
For every `n : ℕ`, the irreducible quadratic `f = X² - 2` (`α = √2`) admits integer approximations
`(x, y)` with `y > 0` exceeding `exp(rothExplicitThreshold 2 n * (1 + log ‖f‖₁))` and
`|√2 - x / y| < y⁻²`, proving that the exponent `-2 - 1 / (n + 1)` in `EffectiveRoth` cannot be
tightened to `-2`. -/
@[open_question, search_keys "Dirichlet approximation theorem" "EffectiveRoth exponent -2 barrier" "rothExplicitThreshold" "sqrt 2 rational approximation"]
def EffectiveRothFailsAtExponentTwo : Prop :=
  ∀ n : ℕ,
    let f : Polynomial ℤ := Polynomial.X ^ 2 - 2
    2 ≤ f.natDegree ∧
    Irreducible (f.map (Int.castRingHom ℚ)) ∧
    Polynomial.aeval (Real.sqrt 2) f = 0 ∧
    ∃ x y : ℤ, 0 < y ∧
      (rothExplicitThreshold f.natDegree n : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) ∧
      |(Real.sqrt 2) - (x : ℝ) / (y : ℝ)| < (y : ℝ) ^ (-2 : ℝ)

theorem effectiveRothFailsAtExponentTwo_proved :
    EffectiveRothFailsAtExponentTwo :=
  not_effectiveRoth_at_exponent_two_sqrt_two

/-- **Exact Non-Weakening Equivalence for `SkolemPositivityStatement` Eliminating Dichotomy-Supplied
Decisions**:
Via primitive-recursive bounded-window elimination (`ClassFormExists → ClassDichotomyEffective P →
PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P`) and the `IsRecList → IsRecurrence` bridge,
`SkolemPositivityStatement` is logically equivalent without weakening to 6 retained clauses
(`ClassFormExists`, `ClassFormCount`, `SignThresholdEffective`,
`ClassDichotomyEffective IsTameClass`, `PositivitySimpleDominant`, and `simpleListDominant`):
decision obligations for predicates supplied with an effective class dichotomy (`PositivityTame`,
`PositivityStableOrOscillating`, and hence `PositivityOrderFive`) as well as `positivitySimple` and
`ultimatePositivitySimple` are derived, while the dominant-degree-zero decisions in
`PositivitySimpleDominant` remain assumed in the reduced statement. -/
@[open_question, search_keys "SkolemPositivity" "Positivity Problem linear recurrence" "Ultimate Positivity" "ClassDichotomyEffective" "PositivityOrderFive"]
def SkolemPositivityExactTenToFiveEquivalence : Prop :=
  SkolemPositivityStatement ↔
    ClassFormExists ∧
    ClassFormCount ∧
    SignThresholdEffective ∧
    ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    (PositivitySimpleDominant ∧ simpleListDominant)

theorem skolemPositivityExactTenToFiveEquivalence_proved :
    SkolemPositivityExactTenToFiveEquivalence :=
  skolemPositivityStatement_iff_five_core_clauses

/-- **Unit-Circle Chord Characterization of the Order-6 Critical Dominant Class (`IsCriticalClass`)**:
A dominant part `ρ^m ((A x + C)(1 - Re(l^m / z)) + B Im(l^m / z))` with `‖l‖ = ‖z‖ = 1`, `ρ > 0`,
and `A x + C > 0` takes a negative value if and only if `B Im(l^m / z) < 0` and
`‖l^m - z‖² < 4 B² / ((A x + C)² + B²)`. -/
@[open_question, search_keys "SkolemPositivity" "IsCriticalClass" "order-6 Positivity Problem" "Baker linear forms in logarithms" "unit circle chord"]
def OrderSixCriticalClassUnitCircleChordCharacterization : Prop :=
  ∀ (l z : ℂ), ‖l‖ = 1 → ‖z‖ = 1 →
    ∀ (ρ A B C x : ℝ), 0 < ρ → 0 < A * x + C → ∀ m : ℕ,
      (ρ ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im) < 0 ↔
        B * (l ^ m / z).im < 0 ∧
          ‖l ^ m - z‖ ^ 2 < 4 * B ^ 2 / ((A * x + C) ^ 2 + B ^ 2))

theorem orderSixCriticalClassUnitCircleChordCharacterization_proved :
    OrderSixCriticalClassUnitCircleChordCharacterization :=
  fun _ _ hl hz _ _ _ _ _ hρ hP m => criticalClass_negative_iff_unitCircle_chord hl hz hρ hP m

/-- **Exact Non-Weakening Superlinear and Upper-Degree Reduction of `PolynomialValuesStatement`**:
Combining unconditional `FewIfBelow` for `f.totalDegree ≤ 1` with unconditional `2 ≤ f.totalDegree`
under both `SectorPacking` and `DegreeTwo` reduces `PolynomialValuesStatement` without weakening
to degree-`≥ 2` `FewIfBelow` and upper degree bounds `f.totalDegree ≤ 2` (plus rationality of `α`). -/
@[open_question, search_keys "PolynomialValues" "Fueter-Polya sector packing" "LandauFew" "FewIfBelow" "DegreeTwo"]
def PolynomialValuesExactReducedCoreEquivalence : Prop :=
  PolynomialValuesStatement ↔
    (∀ f : BinaryPolynomial, 2 ≤ f.totalDegree →
      BddBelow (Set.range (integerEvaluation f)) → LandauFew f) ∧
    (∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
      Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
        {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
        (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree ≤ 2) ∧
    (∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
      Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
        {z | (z.2 : ℝ) ≤ α * z.1}
        (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree ≤ 2 ∧ ¬ Irrational α)

theorem polynomialValuesExactReducedCoreEquivalence_proved :
    PolynomialValuesExactReducedCoreEquivalence :=
  polynomialValuesStatement_iff_reduced_core

/-- **Constructive Degree-2 Realizations of `SectorPacking` on All Integer and Reciprocal Slopes**:
For every integer `p ≥ 1` (slope `α = p`) and every integer `m ≥ 1` (reciprocal slope `α = 1 / m`),
explicit degree-2 polynomials (`sectorPolyNat p` and `sectorPolyInvNat m`) biject
`{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` onto `Set.range (Nat.cast : ℕ → ℝ)`. -/
@[open_question, search_keys "Fueter-Polya sector conjecture" "SectorPacking" "rational slope polynomial bijection" "sectorPolyNat"]
def SectorPackingRealizedForAllNatAndInvNatSlopes : Prop :=
  (∀ p : ℕ, 1 ≤ p →
    0 < (p : ℝ) ∧
    Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] (sectorPolyNat p))
      {z | (z.2 : ℝ) ≤ (p : ℝ) * z.1} (Set.range (Nat.cast : ℕ → ℝ)) ∧
    (sectorPolyNat p).totalDegree = 2 ∧
    ¬ Irrational (p : ℝ)) ∧
  (∀ m : ℕ, 1 ≤ m →
    0 < (1 / (m : ℝ)) ∧
    Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] (sectorPolyInvNat m))
      {z | (z.2 : ℝ) ≤ (1 / (m : ℝ)) * z.1} (Set.range (Nat.cast : ℕ → ℝ)) ∧
    (sectorPolyInvNat m).totalDegree = 2 ∧
    ¬ Irrational (1 / (m : ℝ)))

theorem sectorPackingRealizedForAllNatAndInvNatSlopes_proved :
    SectorPackingRealizedForAllNatAndInvNatSlopes :=
  ⟨sectorPacking_realized_at_nat_slope, sectorPacking_realized_at_inv_nat_slope⟩

/-! ## Open frontier conjectures (Alpöge 2026 Front B statements) -/

/-- **Alpöge's Explicit Single-Exponential Effective Roth Conjecture (`EffectiveRoth.lean`)**:
Does `rpow_lt_abs_sub_of_rothExplicitThreshold` hold unconditionally with
`rothExplicitThreshold e n = 2 ^ (2 ^ 64 * (n + 1) ^ 6 * (⌊log₂(e(n+1))⌋ + 2) ^ 5)`? -/
@[open_question, search_keys "EffectiveRoth" "rpow_lt_abs_sub_of_rothExplicitThreshold" "rothExplicitThreshold" "Alpoge 41 statements"]
def AlpogeEffectiveRothConjecture : Prop :=
  EffectiveRothStatement

/-- **Alpöge's Skolem Positivity & Tame/Order-5 Decidability Conjecture (`SkolemPositivity.lean`)**:
Does the full 10-conjunct `SkolemPositivityStatement` (equivalently the 6 retained clauses
`ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ ClassDichotomyEffective IsTameClass ∧
PositivitySimpleDominant ∧ simpleListDominant`, where `PositivitySimpleDominant` carries the two
dominant-degree-zero decision procedures) hold unconditionally? -/
@[open_question, search_keys "SkolemPositivity" "PositivityOrderFive" "PositivityTame" "Alpoge 41 statements"]
def AlpogeSkolemPositivityConjecture : Prop :=
  SkolemPositivityStatement

/-- **Alpöge's Binary Polynomial Value Density & Sector-Packing Conjecture (`PolynomialValues.lean`)**:
Does `PolynomialValuesStatement` (`FewIfBelow ∧ DegreeTwo ∧ SectorPacking`) hold unconditionally? -/
@[open_question, search_keys "PolynomialValues" "FewIfBelow" "SectorPacking" "DegreeTwo" "Alpoge 41 statements"]
def AlpogePolynomialValuesConjecture : Prop :=
  PolynomialValuesStatement

end TruthMines.RothThueAndSkolemPositivity
