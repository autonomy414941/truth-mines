import TruthMines.Frontier
import TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts.ImaginaryQuadraticPrimeCollisionAndTorsion

/-!
# Named Questions and Open Frontier for Alpöge's `ClassGroupsAndFields`

Registers settled low-degree field-counting bounds, the exact prescribed-constant composite-to-prime
class-group torsion equivalence (together with the unconditional `d ≤ 1` and `g = 0` slices),
unconditional imaginary-quadratic split-prime zero-collision and Ellenberg–Venkatesh amplification,
and Alpöge's full open `ClassGroupsAndFieldsStatement`.
-/

set_option autoImplicit false

namespace TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts

open scoped NumberField nonZeroDivisors

/-! ## Settled questions -/

/-- **Unconditional Low-Degree (`d ≤ 2`) Field-Counting Slices of `ClassGroupsAndFields`**:
All four field-counting clauses (`UnramifiedOutsideWith`, `DiscriminantMultiplicityWith`,
`NearlyLinearWith`, and `MalleUpperWith`) hold unconditionally for all degrees `d ≤ 2` and all
`g : ℕ` with Alpöge's exact `fiveExponentialsConstant` and `towerConst`. -/
@[open_question, search_keys "Alpoge ClassGroupsAndFields" "quadratic subfield counting" "Malle conjecture degree two" "fiveExponentialsConstant"]
def AlpogeLowDegreeFieldCounts : Prop :=
  (∀ d : ℕ, d ≤ 2 → ∀ g m : ℕ, 0 < m →
    CountingFields.AtMost
      {K | Module.finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K.1 → p ∣ m}
      ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
        (m : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
  (∀ d : ℕ, d ≤ 2 → ∀ g D : ℕ, 0 < D →
    CountingFields.AtMost
      {K | Module.finrank ℚ K.1 = d ∧ (NumberField.discr K.1).natAbs = D}
      ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
        (D : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
  (∀ d : ℕ, d ≤ 2 → ∀ (g : ℕ) (X : ℝ), 1 ≤ X →
    CountingFields.AtMost
      {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X}
      ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
        X ^ (1 + 1 / (g + 1 : ℝ)))) ∧
  (∀ d : ℕ, d ≤ 2 → ∀ a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
    CountingFields.AtMost
      {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X ∧
        ∀ σ, CountingFields.index K σ = 0 ∨ a ≤ CountingFields.index K σ}
      ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
        X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ))))

/-- Proof of `AlpogeLowDegreeFieldCounts`. -/
theorem alpogeLowDegreeFieldCounts_proved : AlpogeLowDegreeFieldCounts :=
  ⟨alpoge_low_degree_field_counts_proved.1,
   alpoge_low_degree_field_counts_proved.2.1,
   alpoge_low_degree_field_counts_proved.2.2.1,
   alpoge_low_degree_field_counts_proved.2.2.2.1⟩

/-- **Exact Prescribed-Constant Composite-to-Prime Torsion Equivalence and Unconditional `g = 0` Slice**:
Settles the all-degree `g = 0` slice of `ClassGroupTorsionWith` unconditionally via Minkowski–Dedekind
ideal counting and proves that restricting to prime exponents `p.Prime` with `2 ≤ d` and `1 ≤ g` is
equivalent (`↔`, preserving Alpöge's exact `fiveExponentialsConstant` and `towerConst`) to both full
torsion clauses of `ClassGroupsAndFieldsStatement`. -/
@[open_question, search_keys "ClassGroupTorsionWith" "prescribed constant composite torsion reduction" "Minkowski class number bound" "Alpoge CountsFiveExponentials"]
def AlpogePrescribedConstantPrimeTorsionEquivalence : Prop :=
  (∀ d l : ℕ, 0 < l →
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
          ((d + 1) * l) 0 : ℝ) * |(NumberField.discr K : ℝ)| ^ (1 / ((0 : ℝ) + 1))) ∧
  (PrimeExponentHighDegreeClassGroupTorsion ↔
    (Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
      (fun d l g =>
        ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
          ((d + 1) * l) g) ∧
     CountingFields.ClassGroupTorsionWith
       ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst))

/-- Proof of `AlpogePrescribedConstantPrimeTorsionEquivalence`. -/
theorem alpogePrescribedConstantPrimeTorsionEquivalence_proved :
    AlpogePrescribedConstantPrimeTorsionEquivalence :=
  ⟨alpoge_classGroup_torsion_at_zero_proved,
   alpoge_prescribed_constant_prime_torsion_equivalence⟩

/-- **Unconditional Imaginary-Quadratic Split-Prime Zero-Collision and Ellenberg–Venkatesh Amplification**:
In every imaginary quadratic field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`), every
non-rational `γ ∈ 𝓞 K \ ℤ` satisfies `|discr K| + (trace γ)² ≤ 4 * norm γ`, the `l`-th power class
map is injective on `splitPrimeIdealsLe K B` whenever `4 * B ^ (2 * l) < |discr K|`, and
`#Cl(𝓞 K)[l] * #splitPrimeIdealsLe K B ≤ NumberField.classNumber K`. -/
@[open_question, search_keys "Ellenberg Venkatesh class group torsion" "imaginary quadratic prime class collision" "Soundararajan class group torsion" "split prime ideal amplification"]
def ImaginaryQuadraticSplitPrimeAmplification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
      (∀ γ : 𝓞 K, γ ∉ Set.range (algebraMap ℤ (𝓞 K)) →
        |NumberField.discr K| + (Algebra.trace ℤ (𝓞 K) γ) ^ 2 ≤ 4 * Algebra.norm ℤ γ) ∧
      (∀ l B : ℕ, 0 < l → 4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K| →
        Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} * Nat.card ↥(splitPrimeIdealsLe K B) ≤
          NumberField.classNumber K)

/-- Proof of `ImaginaryQuadraticSplitPrimeAmplification`. -/
theorem imaginaryQuadraticSplitPrimeAmplification_proved :
    ImaginaryQuadraticSplitPrimeAmplification := by
  intro K _ _ hd hneg
  exact ⟨fun _ hγ => abs_discr_add_trace_sq_le_four_mul_norm hd hneg hγ,
    fun _ _ hl hB => (ellenberg_venkatesh_torsion_mul_splitPrimes_le_classNumber hd hneg hl hB).2⟩

/-! ## Open frontier question -/

/-- **Alpöge's Full `ClassGroupsAndFields` Conjecture (`CountsFiveExponentials ∧ countsSixExponentials`)**:
Do all five subfield-counting and class-group `l`-torsion bounds hold unconditionally across all
degrees `d`, torsion exponents `l ≥ 1`, and parameters `g` with Alpöge's explicit `tower 5` and
`tower 6` constants? -/
@[open_question, search_keys "Alpoge ClassGroupsAndFieldsStatement" "CountsFiveExponentials" "countsSixExponentials" "Brumer Silverman l-torsion conjecture" "Malle upper bound"]
def AlpogeClassGroupsAndFieldsQuestion : Prop :=
  ClassGroupsAndFieldsStatement

end TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts
