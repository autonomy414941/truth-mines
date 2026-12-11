import TruthMines.Frontier
import TruthMines.RelativeAbcTorsionAndSerre.AbcRelativeFieldsAndRationalsChain
import TruthMines.RelativeAbcTorsionAndSerre.TorsionCMFieldAndSerreUniformity

/-!
# Named Questions and Frontier for Relative/Field/Rational `abc`, `TorsionConjecture`, and `SerreUniformityQuestion`

This module registers the unconditionally proved structural reductions, sharpness barriers, and
exact clause collapses across five of Levent Alpöge's forty-one public Lean statement files
(released December 7, 2026) — `AbcInequalityRationals.lean`, `AbcInequalityFields.lean`,
`AbcInequalityRelative.lean`, `TorsionConjecture.lean`, and `SerreUniformityQuestion.lean` —
together with the isolated open frontier remainders:

## Settled reductions, equivalences, and sharpness barriers

* `AbcRelativeToFieldsAndRationalsReductionChain`:
  Unconditional 3-to-2 equivalence
  `AbcInequalityFields.Statement ↔ SharpInequalityFixedDegree ∧ InequalityFixedDegree`,
  cross-file deduction `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`, and
  rational height–radical specialization
  `∀ ε C : ℝ, SharpInequalityAt 1 ε C → NaturalInequalityAt ε (Real.exp C)`.
* `AbcZeroEpsilonSharpnessBarrier`:
  Unconditional refutation `∀ K : ℝ, ¬ NaturalInequalityAt 0 K` and
  `∀ C : ℝ, ¬ SharpInequalityAt 1 0 C` via the 2-adic lifting-the-exponent family
  `1 + (3 ^ (2 ^ (k + 1)) - 1) = 3 ^ (2 ^ (k + 1))`.
* `TorsionConjectureCMFieldPropertiesSettlement`:
  Unconditional proof of `TorsionConjecture.TorsionPoints.CMFieldProperties` (roots of unity and
  elements of totally real or CM number fields satisfy `IsCM`) and exact non-weakening collapse
  `TorsionConjecture.Statement ↔ TorsionConjecture.Torsion`.
* `SerreUniformityFourToThreeCollapse`:
  Unconditional symbolic tower deduction
  `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity` and exact 4-to-3 equivalence
  `SerreUniformityQuestion.Statement ↔ LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧ SerreUniformity ∧
    SerreUniformityRatAbove (2 ^ 2 ^ 161)`.

## Open frontier questions

* `AbcInequalityRelativeFrontierQuestion`:
  `AbcInequalityRelative.Statement` (which by `abcInequalityRelativeStatement_implies_fieldsStatement`
  unconditionally implies `AbcInequalityFields.Statement`).
* `TorsionConjectureCoreQuestion`:
  `TorsionConjecture.Torsion` (equivalent to `TorsionConjecture.Statement` by
  `torsionConjectureStatement_iff_torsion`).
* `SerreUniformityReducedThreeClauseQuestion`:
  `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧ SerreUniformity ∧ SerreUniformityRatAbove (2 ^ 2 ^ 161)`
  (equivalent to `SerreUniformityQuestion.Statement` by `serreUniformityStatement_iff_three_clauses`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.RelativeAbcTorsionAndSerre

/-! ## Settled reductions, equivalences, and sharpness barriers -/

/-- **Relative-to-Fields-to-Rationals `abc` Non-Weakening Reduction Chain**:
`AbcInequalityFields.Statement` is equivalent to its last two clauses
`SharpInequalityFixedDegree ∧ InequalityFixedDegree`, follows unconditionally from
`AbcInequalityRelative.Statement`, and at degree `d = 1` implies
`NaturalInequalityAt ε (Real.exp C)` for every `ε C : ℝ`. -/
@[open_question, search_keys "abc inequality" "relative abc" "number fields" "Alpoge 41 statements"]
def AbcRelativeToFieldsAndRationalsReductionChain : Prop :=
  (AbcInequalityFields.Statement ↔
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
    AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree) ∧
  (AbcInequalityRelative.Statement → AbcInequalityFields.Statement) ∧
  (∀ ε C : ℝ,
    AbcInequalityFields.AbcStatement.SharpInequalityAt 1 ε C →
      AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε (Real.exp C))

theorem abcRelativeToFieldsAndRationalsReductionChain_proved :
    AbcRelativeToFieldsAndRationalsReductionChain :=
  ⟨abcInequalityFieldsStatement_iff_two_clauses,
   abcInequalityRelativeStatement_implies_fieldsStatement,
   sharpInequalityAt_one_implies_naturalInequalityAt⟩

/-- **Unconditional `ε = 0` Sharpness Barrier for Rational and Degree-1 Number-Field `abc`**:
Neither `NaturalInequalityAt 0 K` nor `SharpInequalityAt 1 0 C` holds for any constant. -/
@[open_question, search_keys "abc conjecture" "epsilon zero counterexample" "lifting the exponent" "sharpness barrier"]
def AbcZeroEpsilonSharpnessBarrier : Prop :=
  (∀ K : ℝ, ¬ AbcInequalityRationals.AbcStatement.NaturalInequalityAt 0 K) ∧
  (∀ C : ℝ, ¬ AbcInequalityFields.AbcStatement.SharpInequalityAt 1 0 C)

theorem abcZeroEpsilonSharpnessBarrier_proved :
    AbcZeroEpsilonSharpnessBarrier :=
  ⟨not_naturalInequalityAt_zero, not_sharpInequalityAt_one_zero⟩

/-- **Unconditional Settlement of `TorsionConjecture.TorsionPoints.CMFieldProperties`**:
`CMFieldProperties` holds unconditionally, collapsing `TorsionConjecture.Statement` to
`TorsionConjecture.Torsion`. -/
@[open_question, search_keys "torsion conjecture" "abelian varieties" "CM fields" "roots of unity" "Alpoge 41 statements"]
def TorsionConjectureCMFieldPropertiesSettlement : Prop :=
  TorsionConjecture.TorsionPoints.CMFieldProperties ∧
    (TorsionConjecture.Statement ↔ TorsionConjecture.Torsion)

theorem torsionConjectureCMFieldPropertiesSettlement_proved :
    TorsionConjectureCMFieldPropertiesSettlement :=
  ⟨cmFieldProperties_holds, torsionConjectureStatement_iff_torsion⟩

/-- **Exact 4-to-3 Clause Collapse of `SerreUniformityQuestion.Statement`**:
`LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` unconditionally implies `StrongUniformity`, collapsing
`SerreUniformityQuestion.Statement` to three clauses. -/
@[open_question, search_keys "Serre uniformity" "elliptic curves" "Galois representations" "Alpoge 41 statements"]
def SerreUniformityFourToThreeCollapse : Prop :=
  (SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) →
    SerreUniformityQuestion.StrongUniformity) ∧
  (SerreUniformityQuestion.Statement ↔
    SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
    SerreUniformityQuestion.SerreUniformity ∧
    SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161))

theorem serreUniformityFourToThreeCollapse_proved :
    SerreUniformityFourToThreeCollapse :=
  ⟨largeImageAbove_implies_strongUniformity, serreUniformityStatement_iff_three_clauses⟩

/-! ## Open frontier questions -/

/-- **Relative and Uniform-Slope Number-Field `abc` Frontier Question**:
Does `AbcInequalityRelative.Statement` (`AbcRelativeFixedDegree ∧ SlopeTwoExplicit ∧ SlopeOneExplicit`)
hold? By `abcInequalityRelativeStatement_implies_fieldsStatement`, an affirmative answer
unconditionally settles `AbcInequalityFields.Statement`. -/
@[open_question, search_keys "relative abc inequality" "uniform slope abc" "number fields" "Alpoge 41 statements"]
def AbcInequalityRelativeFrontierQuestion : Prop :=
  AbcInequalityRelative.Statement

/-- **Effective Uniform Torsion Conjecture for Abelian Varieties over Number Fields**:
Does `TorsionConjecture.Torsion` hold with the explicit Ackermann bound
`((ack 6 (g + 9)) * d) ^ (ack 6 (g + 9))` on both CM-field-rational and `K`-rational torsion points?
By `torsionConjectureStatement_iff_torsion`, this single clause is strictly equivalent to the full
`TorsionConjecture.Statement`. -/
@[open_question, search_keys "torsion conjecture" "abelian varieties" "Ackermann bound" "Merel theorem"]
def TorsionConjectureCoreQuestion : Prop :=
  TorsionConjecture.Torsion

/-- **Reduced Three-Clause Serre Uniformity Frontier Question**:
Do `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)`, `SerreUniformity`, and
`SerreUniformityRatAbove (2 ^ 2 ^ 161)` simultaneously hold for non-CM elliptic curves?
By `serreUniformityStatement_iff_three_clauses`, this 3-clause conjunction is strictly equivalent
to the 4-clause `SerreUniformityQuestion.Statement`. -/
@[open_question, search_keys "Serre uniformity question" "GL2 ZMod p" "non-CM elliptic curves" "Galois image"]
def SerreUniformityReducedThreeClauseQuestion : Prop :=
  SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  SerreUniformityQuestion.SerreUniformity ∧
  SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161)

end TruthMines.RelativeAbcTorsionAndSerre
