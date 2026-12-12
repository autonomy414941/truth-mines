import TruthMines.Frontier
import TruthMines.NoThreeInLine.ReflectionExtrema
import TruthMines.NoThreeInLine.Witness27
import TruthMines.NoThreeInLine.Witness29
import TruthMines.NoThreeInLine.Witness31
import TruthMines.NoThreeInLine.Witness33
import TruthMines.NoThreeInLine.Witness35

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
def StrictDoubleOrthoOrder27DefectTwo : Prop :=
  (∃ S : Finset (Fin 27 × Fin 27),
    S.card = 52 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 27 × Fin 27),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 52)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrder27DefectTwo`. -/
theorem strictDoubleOrthoOrder27DefectTwo_proved :
    StrictDoubleOrthoOrder27DefectTwo :=
  strictDoubleOrtho_order27_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 29` (`D_ort2(29) = 56`, defect `2`)**:
there exists a `56`-point no-three-in-line configuration on `Fin 29 × Fin 29` in Flammenkamp's
strict `ort2` (`+`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 29 × Fin 29` has cardinality at most `56`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=29" "56"]
def StrictDoubleOrthoOrder29DefectTwo : Prop :=
  (∃ S : Finset (Fin 29 × Fin 29),
    S.card = 56 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 29 × Fin 29),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 56)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrder29DefectTwo`. -/
theorem strictDoubleOrthoOrder29DefectTwo_proved :
    StrictDoubleOrthoOrder29DefectTwo :=
  strictDoubleOrtho_order29_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 31` (`D_ort2(31) = 60`, defect `2`)**:
there exists a `60`-point no-three-in-line configuration on `Fin 31 × Fin 31` in Flammenkamp's
strict `ort2` (`+`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 31 × Fin 31` has cardinality at most `60`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=31" "60"]
def StrictDoubleOrthoOrder31DefectTwo : Prop :=
  (∃ S : Finset (Fin 31 × Fin 31),
    S.card = 60 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 31 × Fin 31),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 60)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrder31DefectTwo`. -/
theorem strictDoubleOrthoOrder31DefectTwo_proved :
    StrictDoubleOrthoOrder31DefectTwo :=
  strictDoubleOrtho_order31_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 33` (`D_ort2(33) = 64`, defect `2`)**:
there exists a `64`-point no-three-in-line configuration on `Fin 33 × Fin 33` in Flammenkamp's
strict `ort2` (`+`, non-`full`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 33 × Fin 33` has cardinality at most `64`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=33" "64"]
def StrictDoubleOrthoOrder33DefectTwo : Prop :=
  (∃ S : Finset (Fin 33 × Fin 33),
    S.card = 64 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 33 × Fin 33),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 64)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrder33DefectTwo`. -/
theorem strictDoubleOrthoOrder33DefectTwo_proved :
    StrictDoubleOrthoOrder33DefectTwo :=
  strictDoubleOrtho_order33_exact

/-- **Exact Strict `ort2` Minimal Defect at `n = 35` (`D_ort2(35) = 68`, defect `2`)**:
there exists a `68`-point no-three-in-line configuration on `Fin 35 × Fin 35` in Flammenkamp's
strict `ort2` (`+`) symmetry class, and every doubly-orthogonally reflection-invariant
no-three-in-line configuration on `Fin 35 × Fin 35` has cardinality at most `68`. -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=35" "68"]
def StrictDoubleOrthoOrder35DefectTwo : Prop :=
  (∃ S : Finset (Fin 35 × Fin 35),
    S.card = 68 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 35 × Fin 35),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 68)

/-- Unconditional pure-kernel proof of `StrictDoubleOrthoOrder35DefectTwo`. -/
theorem strictDoubleOrthoOrder35DefectTwo_proved :
    StrictDoubleOrthoOrder35DefectTwo :=
  strictDoubleOrtho_order35_exact

/-- **Odd Strict `ort2` Minimal-Defect Order (`n = 37`, `72` points)**:
Does there exist a `72`-point (`2 * 37 - 2`) no-three-in-line configuration on `Fin 37 × Fin 37`
in Flammenkamp's strict `ort2` (`+`) symmetry class? -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=37" "72"]
def StrictDoubleOrthoOrder37DefectTwo : Prop :=
  ∃ S : Finset (Fin 37 × Fin 37),
    S.card = 72 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S

/-- The strict witness at order 37 settles the registered existence question. -/
theorem strictDoubleOrthoOrder37DefectTwo_proved :
    StrictDoubleOrthoOrder37DefectTwo :=
  strictReflectionMaximum_37.1

/-! ## Open questions in the vein -/

/-- **Smallest Open `2n` No-Three-In-Line Order (`n = 75`, `150` points)**:
Does there exist a `150`-point no-three-in-line configuration on `Fin 75 × Fin 75`? -/
@[open_question, search_keys "no-three-in-line" "Dudeney" "n=75" "150" "A000769"]
def Order75ExactTwoNConfiguration : Prop :=
  ∃ S : Finset (Fin 75 × Fin 75), S.card = 150 ∧ IsNoThreeInLine S

/-- **Defect-One Threshold at `n = 75` (`D(75) ≥ 149`)**:
Does there exist a `149`-point no-three-in-line configuration on `Fin 75 × Fin 75`
(improving the current `148`-point lower bound inherited from `n = 74`)? -/
@[open_question, search_keys "no-three-in-line" "no-three-in-line-75" "D(75)" "149"]
def Order75DefectOneConfiguration : Prop :=
  ∃ S : Finset (Fin 75 × Fin 75), S.card = 149 ∧ IsNoThreeInLine S

/-- **Next Unresolved Odd Strict `ort2` Minimal-Defect Order (`n = 43`, `84` points)**:
Does there exist an `84`-point (`2 * 43 - 2`) no-three-in-line configuration on `Fin 43 × Fin 43`
in Flammenkamp's strict `ort2` (`+`) symmetry class? -/
@[open_question, search_keys "no-three-in-line" "Flammenkamp" "minimal defect" "ort2" "n=43" "84"]
def StrictDoubleOrthoOrder43DefectTwo : Prop :=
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
