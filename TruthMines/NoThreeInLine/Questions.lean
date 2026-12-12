import TruthMines.Frontier
import TruthMines.NoThreeInLine.ReflectionExtrema
import TruthMines.NoThreeInLine.WitnessTwentySeven
import TruthMines.NoThreeInLine.WitnessTwentyNine
import TruthMines.NoThreeInLine.WitnessThirtyOne
import TruthMines.NoThreeInLine.WitnessThirtyThree
import TruthMines.NoThreeInLine.WitnessThirtyFive

/-!
# Named Questions and Frontier for Dudeney's No-Three-In-Line Problem

The strict doubly orthogonal reflection class `ort2` (`+`) attains defect two
at every odd order from 27 through 41. Full symmetry attains it at order 47.
See `ReflectionExtrema` for the sharp bounds and the witnesses beyond order 35.
The unrestricted order 75 questions and Guy–Kelly Conjecture II remain separate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NoThreeInLine

/-! ## Settled questions -/

/-- **Exact Strict `ort2` Minimal Defect at `n = 27` (`D_ort2(27) = 52`, defect `2`)**:
there exists a `52`-point no-three-in-line configuration on `Fin 27 × Fin 27` in Flammenkamp's
strict `ort2` (`+`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 27 × Fin 27` has cardinality at most `52`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=27" "52"]
def StrictDoubleOrthoOrderTwentySevenDefectTwo : Prop :=
  (∃ S : Finset (Fin 27 × Fin 27),
    S.card = 52 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 27 × Fin 27),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 52)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrderTwentySevenDefectTwo`. -/
theorem strictDoubleOrthoOrderTwentySevenDefectTwo_proved :
    StrictDoubleOrthoOrderTwentySevenDefectTwo :=
  strictDoubleOrtho_orderTwentySeven_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 29` (`D_ort2(29) = 56`, defect `2`)**:
there exists a `56`-point no-three-in-line configuration on `Fin 29 × Fin 29` in Flammenkamp's
strict `ort2` (`+`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 29 × Fin 29` has cardinality at most `56`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=29" "56"]
def StrictDoubleOrthoOrderTwentyNineDefectTwo : Prop :=
  (∃ S : Finset (Fin 29 × Fin 29),
    S.card = 56 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 29 × Fin 29),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 56)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrderTwentyNineDefectTwo`. -/
theorem strictDoubleOrthoOrderTwentyNineDefectTwo_proved :
    StrictDoubleOrthoOrderTwentyNineDefectTwo :=
  strictDoubleOrtho_orderTwentyNine_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 31` (`D_ort2(31) = 60`, defect `2`)**:
there exists a `60`-point no-three-in-line configuration on `Fin 31 × Fin 31` in Flammenkamp's
strict `ort2` (`+`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 31 × Fin 31` has cardinality at most `60`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=31" "60"]
def StrictDoubleOrthoOrderThirtyOneDefectTwo : Prop :=
  (∃ S : Finset (Fin 31 × Fin 31),
    S.card = 60 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 31 × Fin 31),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 60)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrderThirtyOneDefectTwo`. -/
theorem strictDoubleOrthoOrderThirtyOneDefectTwo_proved :
    StrictDoubleOrthoOrderThirtyOneDefectTwo :=
  strictDoubleOrtho_orderThirtyOne_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 33` (`D_ort2(33) = 64`, defect `2`)**:
there exists a `64`-point no-three-in-line configuration on `Fin 33 × Fin 33` in Flammenkamp's
strict `ort2` (`+`, non-`full`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 33 × Fin 33` has cardinality at most `64`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=33" "64"]
def StrictDoubleOrthoOrderThirtyThreeDefectTwo : Prop :=
  (∃ S : Finset (Fin 33 × Fin 33),
    S.card = 64 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 33 × Fin 33),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 64)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrderThirtyThreeDefectTwo`. -/
theorem strictDoubleOrthoOrderThirtyThreeDefectTwo_proved :
    StrictDoubleOrthoOrderThirtyThreeDefectTwo :=
  strictDoubleOrtho_orderThirtyThree_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 35` (`D_ort2(35) = 68`, defect `2`)**:
there exists a `68`-point no-three-in-line configuration on `Fin 35 × Fin 35` in Flammenkamp's
strict `ort2` (`+`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 35 × Fin 35` has cardinality at most `68`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=35" "68"]
def StrictDoubleOrthoOrderThirtyFiveDefectTwo : Prop :=
  (∃ S : Finset (Fin 35 × Fin 35),
    S.card = 68 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 35 × Fin 35),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 68)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrderThirtyFiveDefectTwo`. -/
theorem strictDoubleOrthoOrderThirtyFiveDefectTwo_proved :
    StrictDoubleOrthoOrderThirtyFiveDefectTwo :=
  strictDoubleOrtho_orderThirtyFive_exact

/-- **Odd Strict `ort2` Minimal-Defect Order (`n = 37`, `72` points)**:
Does there exist a `72`-point (`2 * 37 - 2`) no-three-in-line configuration on `Fin 37 × Fin 37`
in Flammenkamp's strict `ort2` (`+`) symmetry class? -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=37" "72"]
def StrictDoubleOrthoOrderThirtySevenDefectTwo : Prop :=
  ∃ S : Finset (Fin 37 × Fin 37),
    S.card = 72 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S

/-- The strict witness at order 37 settles the registered existence question. -/
theorem strictDoubleOrthoOrderThirtySevenDefectTwo_proved :
    StrictDoubleOrthoOrderThirtySevenDefectTwo :=
  strictReflectionMaximum_thirtySeven.1

/-! ## Open questions in the vein -/

/-- **Smallest Open `2n` No-Three-In-Line Order (`n = 75`, `150` points)**:
Does there exist a `150`-point no-three-in-line configuration on `Fin 75 × Fin 75`? -/
@[open_question, search_keys "no-three-in-line" "Dudeney" "n=75" "150" "A000769"]
def OrderSeventyFiveExactTwoNConfiguration : Prop :=
  ∃ S : Finset (Fin 75 × Fin 75), S.card = 150 ∧ IsNoThreeInLine S

/-- **Defect-One Threshold at `n = 75` (`D(75) ≥ 149`)**:
Does there exist a `149`-point no-three-in-line configuration on `Fin 75 × Fin 75`
(improving the current `148`-point lower bound inherited from `n = 74`)? -/
@[open_question, search_keys "no-three-in-line" "no-three-in-line-75" "D(75)" "149"]
def OrderSeventyFiveDefectOneConfiguration : Prop :=
  ∃ S : Finset (Fin 75 × Fin 75), S.card = 149 ∧ IsNoThreeInLine S

/-- **Next Unresolved Odd Strict `ort2` Minimal-Defect Order (`n = 43`, `84` points)**:
Does there exist an `84`-point (`2 * 43 - 2`) no-three-in-line configuration on `Fin 43 × Fin 43`
in Flammenkamp's strict `ort2` (`+`) symmetry class? -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=43" "84"]
def StrictDoubleOrthoOrderFortyThreeDefectTwo : Prop :=
  ∃ S : Finset (Fin 43 × Fin 43),
    S.card = 84 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S

/-- **Guy–Kelly Conjecture II (`ort2` implies `full` for `2n`-point solutions)**:
Does every `2 * n`-point no-three-in-line configuration on `Fin n × Fin n` (`n ≥ 1`) invariant
under both orthogonal reflections also admit main-diagonal reflection symmetry (and hence full
`D₄` symmetry)? Verified computationally up to `n = 60`; open for even `n ≥ 62`. -/
@[open_question, search_keys "no-three-in-line" "Guy" "Kelly" "Conjecture II" "ort2" "full symmetry"]
def GuyKellyDoubleOrthoImpliesFullConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ S : Finset (Fin n × Fin n),
    IsNoThreeInLine S → S.card = 2 * n → IsDoubleOrthoInvariant S → IsDiagSwapInvariant S

end TruthMines.NoThreeInLine
