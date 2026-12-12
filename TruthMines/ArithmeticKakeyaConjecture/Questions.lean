import TruthMines.Frontier
import TruthMines.ArithmeticKakeyaConjecture.Defs
import TruthMines.ArithmeticKakeyaConjecture.ThreeAndFourSlopeBounds
import TruthMines.ArithmeticKakeyaConjecture.RationalComplexityBarriers
import TruthMines.ArithmeticKakeyaConjecture.HighDimKakeyaReduction

/-!
# Named Questions and Frontier for the Katz–Tao Arithmetic Kakeya Conjecture

Registers the settled unconditional bounds (`κ({0, 1, 2}) ≤ 11/6`, `κ({0, 3, 4, 6}) ≤ 7/4`),
the finite-slope digit-splitting lower bound (`κ(T) ≥ |T| / (|T| - 1)` and `¬ AdmitsSlopeExponent T 1`),
and the non-weakening reduction to full `(d + 1)`-dimensional discrete Kakeya volume bounds,
alongside the open frontier questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.ArithmeticKakeyaConjecture

/-! ## Settled questions -/

/-- **Katz–Tao Three-Slope Exponent `11 / 6`**:
The three-slope set `{0, 1, 2}` admits sum-difference projection exponent `11 / 6`. -/
@[open_question, search_keys "Katz-Tao arithmetic Kakeya" "three slopes 11/6" "sum-difference exponent"]
def ThreeSlopeExponentElevenSixths : Prop :=
  AdmitsSlopeExponent {0, 1, 2} (11 / 6)

theorem threeSlopeExponentElevenSixths_proved :
    ThreeSlopeExponentElevenSixths :=
  admitsSlopeExponent_three_slopes

/-- **Katz–Tao Four-Slope Exponent `7 / 4`**:
The four-slope set `{0, 3, 4, 6}` admits sum-difference projection exponent `7 / 4`. -/
@[open_question, search_keys "Katz-Tao arithmetic Kakeya" "four slopes 7/4" "sum-difference exponent"]
def FourSlopeExponentSevenFourths : Prop :=
  AdmitsSlopeExponent {0, 3, 4, 6} (7 / 4)

theorem fourSlopeExponentSevenFourths_proved :
    FourSlopeExponentSevenFourths :=
  admitsSlopeExponent_four_slopes

/-- **Finite-Slope Impossibility at Exponent `1`**:
No finite slope set `T ⊂ ℚ` admits projection exponent `1`. -/
@[open_question, search_keys "arithmetic Kakeya finite slope barrier" "no finite slope exponent 1"]
def NoFiniteSlopeExponentOne : Prop :=
  ∀ T : Finset ℚ, ¬ AdmitsSlopeExponent T 1

theorem noFiniteSlopeExponentOne_proved :
    NoFiniteSlopeExponentOne :=
  no_finite_slope_exponent_one

/-- **Finite-Slope Digit-Splitting Lower Bound**:
Every finite slope set `T ⊂ ℚ` with `|T| ≥ 2` satisfies `α ≥ |T| / (|T| - 1)`. -/
@[open_question, search_keys "arithmetic projection digit splitting" "kappa(T) >= |T|/(|T|-1)" "2609.05652"]
def FiniteSlopeDigitSplittingLowerBound : Prop :=
  ∀ T : Finset ℚ, ∀ α : ℝ, 2 ≤ T.card → AdmitsSlopeExponent T α →
    (T.card : ℝ) / ((T.card : ℝ) - 1) ≤ α

theorem finiteSlopeDigitSplittingLowerBound_proved :
    FiniteSlopeDigitSplittingLowerBound :=
  fun _ _ hT h => finite_slope_digit_splitting_barrier hT h

/-- **Non-Weakening Reduction to Full Discrete Kakeya Dimension**:
The 2D Katz–Tao Arithmetic Kakeya Conjecture implies full `(d + 1)`-dimensional discrete
Kakeya volume lower bounds `|E| ≥ c · N^{d + 1 - δ}` for every `d ≥ 1` and `δ > 0`. -/
@[open_question, search_keys "Katz-Tao arithmetic Kakeya reduction" "discrete Kakeya dimension" "Bourgain Katz-Tao"]
def KatzTaoImpliesFullDiscreteKakeyaDimension : Prop :=
  KatzTaoArithmeticKakeyaConjecture →
    ∀ d : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ (T : Finset ℚ) (c : ℝ), T.Nonempty ∧ 0 < c ∧
        ∀ (N : ℕ), 1 ≤ N →
          ∀ (V : Finset (Fin d → ℚ)), V.card = N ^ d →
            ∀ (x : (Fin d → ℚ) → (Fin d → ℚ)) (s : Fin N → ℚ),
              (∀ i₁ i₂ : Fin N, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s i₁ + t₁ = s i₂ + t₂ → i₁ = i₂) →
              ∀ (E : Finset ((Fin d → ℚ) × ℚ)),
                (∀ i : Fin N, ∀ t ∈ T, ∀ v ∈ V,
                  ((fun k => x v k + (s i + t) * v k), s i + t) ∈ E) →
                c * (N : ℝ) ^ ((d + 1 : ℝ) - δ) ≤ (E.card : ℝ)

theorem katzTaoImpliesFullDiscreteKakeyaDimension_proved :
    KatzTaoImpliesFullDiscreteKakeyaDimension :=
  fun hKT d _ hδ => katz_tao_implies_full_discrete_kakeya_dim hKT d hδ

/-! ## Open next questions in the vein -/

/-- **Katz–Tao Arithmetic Kakeya Conjecture**:
For every `ε > 0`, does there exist a finite slope set `T ⊂ ℚ` admitting projection exponent
`1 + ε`? -/
@[open_question, search_keys "Katz-Tao arithmetic Kakeya conjecture" "sum-difference exponent" "inf kappa(T) = 1"]
def KatzTaoArithmeticKakeyaOpen : Prop :=
  KatzTaoArithmeticKakeyaConjecture

/-- **Breaking the `3 / 2` Sum-Difference Threshold**:
Does there exist a finite slope set `T ⊂ ℚ` admitting projection exponent `3 / 2`? -/
@[open_question, search_keys "arithmetic Kakeya 3/2" "sum-difference exponent <= 3/2" "2511.15135"]
def ThreeHalvesSlopeExponent : Prop :=
  ∃ T : Finset ℚ, AdmitsSlopeExponent T (3 / 2)

end TruthMines.ArithmeticKakeyaConjecture
