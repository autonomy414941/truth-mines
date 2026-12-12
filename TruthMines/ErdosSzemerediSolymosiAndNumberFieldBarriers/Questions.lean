import TruthMines.Frontier
import TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers.SolymosiMultiplicativeEnergyAndRealFields
import TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers.TotallyRealUnitLatticeAndBalogWooleyBoxes
import TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers.DegreeUniformBarriersAndBalogWooleyEnergy

/-!
# Named Questions and Frontier for Erdős–Szemerédi Sum-Product and Number-Field Barriers

This module registers the settled Solymosi `4 / 3` bounds (over linearly ordered fields,
totally real number fields, and odd-degree number fields), the degree-free rational unit
separation lemma, the high-dimensional Balog–Wooley field-set bounds, the `k`-fold unit-box
barriers, and the open frontier questions on the sharp real sum-product exponent and
non-real even-degree number fields.
-/

set_option autoImplicit false

open scoped Pointwise
open NumberField

namespace TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers

/-! ## Settled questions -/

/-- Over any linearly ordered field `F`, every nonempty `0`-free finite subset `A, C ⊆ F`
satisfies Solymosi's asymmetric `4 / 3` sum-product bound. -/
@[open_question, search_keys "Erdos-Szemeredi" "Solymosi" "sum-product"]
def OrderedFieldSolymosiThreeSets : Prop :=
  ∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F}, A.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        (max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))) ^ 3

theorem orderedFieldSolymosiThreeSets_proved : OrderedFieldSolymosiThreeSets :=
  fun hAne hCne hA0 hC0 => orderedField_solymosi_asymmetric_max_cube hAne hCne hA0 hC0

/-- Over any totally real number field `K`, Solymosi's `4 / 3` asymmetric bound holds
unconditionally for all nonempty `0`-free finite subsets `A, C ⊆ K`. -/
@[open_question, search_keys "Erdos-Szemeredi" "totally-real" "Solymosi"]
def TotallyRealFieldSolymosiThreeSets : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {A C : Finset K}, A.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
    ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        (max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))) ^ 3

theorem totallyRealFieldSolymosiThreeSets_proved : TotallyRealFieldSolymosiThreeSets :=
  fun hAne hCne hA0 hC0 => totallyReal_solymosi_asymmetric_max_cube hAne hCne hA0 hC0

/-- Over any number field `K` of odd degree `[K : ℚ]`, Solymosi's `4 / 3` asymmetric bound holds
unconditionally for all nonempty `0`-free finite subsets `A, C ⊆ K`. -/
@[open_question, search_keys "Erdos-Szemeredi" "odd-degree" "Solymosi"]
def OddDegreeFieldSolymosiThreeSets : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [DecidableEq K],
    Odd (Module.finrank ℚ K) →
    ∀ {A C : Finset K}, A.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
    ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        (max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))) ^ 3

theorem oddDegreeFieldSolymosiThreeSets_proved : OddDegreeFieldSolymosiThreeSets := by
  intro K _ _ _ hodd A C hAne hCne hA0 hC0
  exact odd_finrank_solymosi_asymmetric_max_cube hodd hAne hCne hA0 hC0

/-- Degree-free rational `[2/3, 3/2]` unit separation in every totally real number field `K`:
if `u ∈ (𝓞 K)ˣ` satisfies `2 / 3 ≤ w (u : K) ≤ 3 / 2` at every infinite place `w`, then
`u = 1 ∨ u = -1`. -/
@[open_question, search_keys "unit-separation" "totally-real" "2605.28781"]
def TotallyRealRationalUnitSeparation : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsTotallyReal K] (u : (𝓞 K)ˣ),
    (∀ w : InfinitePlace K, (2 / 3 : ℝ) ≤ w (u : K) ∧ w (u : K) ≤ 3 / 2) →
    u = 1 ∨ u = -1

theorem totallyRealRationalUnitSeparation_proved : TotallyRealRationalUnitSeparation :=
  fun u hu => totallyReal_unit_eq_one_or_neg_one_of_two_thirds_three_halves u hu

/-- Real-embedded Balog–Wooley field-set bounds (`arXiv:2605.28781` Lemma 4.1) over every
totally real number field `K` and real embedding `σ : K →+* ℝ`. -/
@[open_question, search_keys "Balog-Wooley" "sum-product" "2605.28781"]
def RealBalogWooleyFieldSetBounds : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (σ : K →+* ℝ) (M : ℕ), 1 ≤ M → ∀ (Y : ℝ), 0 ≤ Y →
    let A : Finset ℝ := (balogWooleyFieldSet K M Y).image σ
    let d : ℕ := Module.finrank ℚ K
    2 * (M : ℝ) ^ d * (Y / 2) ^ (d - 1) ≤
        (A.card : ℝ) * (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) ∧
      (A.card : ℝ) ≤ 2 * ((6 * Y + 3) * (2 * (M : ℝ) + 3)) ^ d ∧
      ((A + A).card : ℝ) ≤ (44 * (M : ℝ) * Real.exp Y + 3) ^ d ∧
      ((A * A).card : ℝ) ≤ 2 * (12 * Y + 3) ^ d * (2 * (M : ℝ) + 3) ^ (2 * d)

theorem realBalogWooleyFieldSetBounds_proved : RealBalogWooleyFieldSetBounds :=
  fun σ _ hM _ hY => realBalogWooleyImage_bounds _ σ hM hY

/-- Real-embedded `k`-fold unit-box bounds (`arXiv:2605.28781` Lemma 4.2) over every totally
real number field `K` and real embedding `σ : K →+* ℝ`. -/
@[open_question, search_keys "ManyFoldWith" "unit-box" "2605.28781"]
def RealUnitBoxManyFoldBounds : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (σ : K →+* ℝ) (h : ℕ) (Y : ℝ), 0 ≤ Y →
    let U : Finset ℝ := (unitFieldBox K Y).image σ
    2 * (Y / 2) ^ (Module.finrank ℚ K - 1) ≤ (U.card : ℝ) * NumberField.Units.regulator K ∧
      ((manySums h U).card : ℝ) ≤ (2 * (h : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K ∧
      ((manyProds h U).card : ℝ) ≤ 2 * (6 * (h : ℝ) * Y + 3) ^ Module.finrank ℚ K

theorem realUnitBoxManyFoldBounds_proved : RealUnitBoxManyFoldBounds :=
  fun σ h _ hY => realUnitImage_manyFold_bounds _ σ h hY

/-- High-multiplicity `k`-fold sum representation lower bound inside `unitFieldBox K Y`. -/
@[open_question, search_keys "unit-equations" "pigeonhole" "2605.28781"]
def RealUnitBoxManySumsHighMultiplicity : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (k : ℕ) (Y : ℝ), 0 ≤ Y →
    ∃ s ∈ manySums k (unitFieldBox K Y),
      (2 * (Y / 2) ^ (Module.finrank ℚ K - 1)) ^ k ≤
        (NumberField.Units.regulator K) ^ k *
          (2 * (k : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K *
          (((Fintype.piFinset (fun _ : Fin k => unitFieldBox K Y)).filter
            (fun x : Fin k → K => ∑ i : Fin k, x i = s)).card : ℝ)

theorem realUnitBoxManySumsHighMultiplicity_proved : RealUnitBoxManySumsHighMultiplicity :=
  fun k _ hY => unitFieldBox_manySums_high_multiplicity _ k hY

/-! ## Open next questions in the vein -/

/-- Over `ℂ` (and general even-degree non-real number fields), does Solymosi's `4 / 3`
sum-product bound hold unconditionally (`|A|^4 ≤ C * |A + A| * |A * A|^2`)? -/
@[open_question, search_keys "Erdos-Szemeredi" "Solymosi" "complex-number-field"]
def ComplexNumberFieldSolymosiFourThirds : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (A : Finset ℂ),
      (A.card : ℝ) ^ 4 ≤ C * ((A + A).card : ℝ) * ((A * A).card : ℝ) ^ 2

/-- Sharp real sum-product exponent threshold between Solymosi's `4 / 3` lower bound and the
Bloom–Sawin–Schildkraut–Zhelezov (`2 - c`) counterexample ceiling. -/
@[open_question, search_keys "Erdos-Szemeredi" "sum-product" "sharp-exponent"]
def RealSumProductSharpThreshold : Prop :=
  ∃ cStar : ℝ, 4 / 3 ≤ cStar ∧ cStar < 2 ∧
    (∀ c < cStar, ∃ N : ℕ, SumProductWith ℝ c N) ∧
    (∀ c > cStar, ∀ N : ℕ, ¬ SumProductWith ℝ c N)

end TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers
