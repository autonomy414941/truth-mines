import TruthMines.Frontier
import TruthMines.ClassGroupsMalleFieldCounting.HierarchyAndTowerReductions
import TruthMines.ClassGroupsMalleFieldCounting.MalleIndexAndQuadraticClassification
import TruthMines.ClassGroupsMalleFieldCounting.ClassGroupTorsionAndMalleBarriers

/-!
# Named Questions and Frontier for `ClassGroupsMalleFieldCounting`

Registers the four settled reductions, unconditional small-degree classifications (`d = 1, 2`),
and quantitative reflection/Malle barriers proved in this package for Levent Alpöge's
`ClassGroupsAndFields.lean` (7 December 2026 release), together with the remaining open conjectures
in `ClassGroupsAndFields.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ClassGroupsMalleFieldCounting

open NumberField Module
open scoped Classical

/-! ## Settled questions -/

/-- Zero-loss deductive chain (`(a) → (b) → (c)` with squarefree radical strengthening and
`(d) → (c)`), iterated-exponential tower dominance (`CountsFiveExponentials → countsSixExponentials`),
and the exact `10`-to-`3` logical equivalence for `ClassGroupsAndFieldsStatement`. -/
@[open_question, search_keys "ClassGroupsAndFields" "MalleConjecture"]
def ClassGroupsAndFieldsHierarchyAndTowerEquivalence : Prop :=
  (∀ {C : ℕ → ℕ → ℕ}, Torsion2Param.UnramifiedOutsideWith C →
    Torsion2Param.DiscriminantMultiplicityWith C) ∧
  (∀ {C : ℕ → ℕ → ℕ}, Torsion2Param.DiscriminantMultiplicityWith C →
    Torsion2Param.NearlyLinearWith C) ∧
  (∀ {C : ℕ → ℕ → ℕ}, Torsion2Param.MalleUpperWith C →
    Torsion2Param.NearlyLinearWith C) ∧
  (CountsFiveExponentials → countsSixExponentials) ∧
  (ClassGroupsAndFieldsStatement ↔
    (Torsion2Param.UnramifiedOutsideWith fiveExponentialsConstant ∧
     Torsion2Param.MalleUpperWith fiveExponentialsConstant ∧
     Torsion2Param.ClassGroupTorsionWith
       (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)))

theorem classGroupsAndFieldsHierarchyAndTowerEquivalence_proved :
    ClassGroupsAndFieldsHierarchyAndTowerEquivalence :=
  ⟨fun h => torsion_unramifiedOutside_implies_discriminantMultiplicity h,
   fun h => torsion_discriminantMultiplicity_implies_nearlyLinear h,
   fun h => torsion_malleUpper_implies_nearlyLinear h,
   countsFiveExponentials_implies_countsSixExponentials,
   classGroupsAndFieldsStatement_iff_threeCoreBounds⟩

/-- Galois cycle-index bounds (`index K σ ≤ d - 1`, transposition characterization of `index = 1`),
the unconditional high-index Malle empty-locus theorem for all `2 ≤ d ≤ a`, Minkowski's exponential
empty-locus theorem, and the unconditional sharp `C = 1` proof of all five bounds `(a)–(e)` at
degree `d = 1`. -/
@[open_question, search_keys "ClassGroupsAndFields" "MalleIndex"]
def MalleHighIndexEmptyLocusAndDegreeOneClassification : Prop :=
  (∀ (K : Subfields) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    index K σ ≤ finrank ℚ K.1 - 1) ∧
  (∀ {d a : ℕ}, 2 ≤ d → d ≤ a → ∀ X : ℝ,
    {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ} = ∅) ∧
  (∀ {d : ℕ}, 2 ≤ d → ∀ {X : ℝ}, X < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d →
    {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} = ∅) ∧
  (∀ (l g : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 1 →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
      |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ)))

theorem malleHighIndexEmptyLocusAndDegreeOneClassification_proved :
    MalleHighIndexEmptyLocusAndDegreeOneClassification := by
  refine ⟨index_le_finrank_sub_one, ?_, ?_, degree_one_all_five_bounds_sharp.2.2.2.2⟩
  · intro d a hd hda X
    exact malle_set_empty_of_two_le_finrank_le_a hd hda X
  · intro d hd X hX
    exact minkowski_exponential_empty_locus hd hX

/-- Unconditional quadratic (`d = 2`) number-field classification: signed discriminant uniqueness,
sharp unsigned discriminant multiplicity `≤ 2`, unramified-outside bound `≤ 2 ^ (ω(m) + 1)`, and
unconditional proof of all four field-counting bounds `(a)–(d)` of `CountsFiveExponentials` at
`d = 2` across all `g : ℕ`. -/
@[open_question, search_keys "ClassGroupsAndFields" "QuadraticDiscriminant"]
def QuadraticFieldCountingUnconditionalClassification : Prop :=
  (∀ D : ℕ, AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = D} 2) ∧
  (∀ {m : ℕ}, 0 < m →
    AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
      ((2 ^ (m.primeFactors.card + 1) : ℕ) : ℝ)) ∧
  ((∀ g m : ℕ, 0 < m →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
        (fiveExponentialsConstant 2 g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
   (∀ g D : ℕ, 0 < D →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = D}
        (fiveExponentialsConstant 2 g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
   (∀ (g : ℕ) (X : ℝ), 1 ≤ X →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X}
        (fiveExponentialsConstant 2 g * X ^ (1 + 1 / (g + 1 : ℝ)))) ∧
   (∀ a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X ∧
        ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
        (fiveExponentialsConstant 2 g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))))

theorem quadraticFieldCountingUnconditionalClassification_proved :
    QuadraticFieldCountingUnconditionalClassification :=
  ⟨quadratic_discriminant_multiplicity_le_two,
   fun hm => quadratic_unramified_outside_le_two_pow hm,
   quadratic_all_four_counts_fiveExponentials⟩

/-- Abelian class-group torsion CRT/prime-power filtration, Ellenberg–Venkatesh coset-packing
reflection inequality with its `1 / (2 * l)` single-prime exponent barrier under
`1 / (g + 1) < 1 / 2 - 1 / (2 * l)`, and Klüners' `C₃ ≀ C₂ ≤ S₆` minimum nonidentity cycle
index `2` across the generated wreath subgroup with its logarithmic slack dichotomy. -/
@[open_question, search_keys "ClassGroupTorsion" "EllenbergVenkatesh"]
def ClassGroupTorsionReflectionAndKlunersSlackBarriers : Prop :=
  (∀ (K : Type) [Field K] [NumberField K],
    (∀ l : ℕ, Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ∣ NumberField.classNumber K) ∧
    (∀ l₁ l₂ : ℕ, Nat.Coprime l₁ l₂ →
      Nat.card {c : ClassGroup (𝓞 K) // c ^ (l₁ * l₂) = 1} =
        Nat.card {c : ClassGroup (𝓞 K) // c ^ l₁ = 1} *
          Nat.card {c : ClassGroup (𝓞 K) // c ^ l₂ = 1}) ∧
    (∀ p k : ℕ,
      Nat.card {c : ClassGroup (𝓞 K) // c ^ (p ^ k) = 1} ≤
        (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1}) ^ k)) ∧
  (∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (ClassGroup (𝓞 K))) (l r : ℕ),
    (∀ s₀ ∈ S, (S.filter (fun s => (s * s₀⁻¹) ^ l = 1)).card ≤ r) →
    S.card * Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ r * NumberField.classNumber K) ∧
  (∀ {c₀ C : ℝ} {l g : ℕ}, 1 ≤ l → 0 < c₀ → 0 < C →
    1 / ((g : ℝ) + 1) < (1 / 2 : ℝ) - 1 / (2 * (l : ℝ)) →
    ∃ Δ₀ : ℝ, 1 ≤ Δ₀ ∧ ∀ ⦃Δ h M Y : ℝ⦄, Δ₀ ≤ Δ →
      0 < h → 0 < M → M ≤ Y → Y ^ (2 * l) ≤ Δ → c₀ * Δ ^ (1 / 2 : ℝ) ≤ h →
        C * Δ ^ (1 / ((g : ℝ) + 1)) < h / M) ∧
  (klunersThreeCycle ∈ klunersWreathSubgroup ∧
    klunersThreeCycle ≠ 1 ∧ permCycleIndex klunersThreeCycle = 2 ∧
    klunersBlockSwap ≠ 1 ∧ permCycleIndex klunersBlockSwap = 3 ∧
    (∀ π ∈ klunersWreathSubgroup, π ≠ 1 → 2 ≤ permCycleIndex π)) ∧
  (∀ {a : ℕ}, 0 < a → ∀ g : ℕ,
    (∀ C : ℝ, 0 < C →
      ∃ X : ℝ, 1 ≤ X ∧ C * X ^ (1 / (a : ℝ)) < X ^ (1 / (a : ℝ)) * Real.log X) ∧
    (∀ X : ℝ, 1 ≤ X →
      X ^ (1 / (a : ℝ)) * Real.log X ≤
        ((g : ℝ) + 1) * X ^ (1 / (a : ℝ) + 1 / ((g : ℝ) + 1))))

theorem classGroupTorsionReflectionAndKlunersSlackBarriers_proved :
    ClassGroupTorsionReflectionAndKlunersSlackBarriers := by
  refine ⟨?_, ?_, fun hl hc₀ hC hexp => single_prime_reflection_asymptotic_obstruction hl hc₀ hC hexp,
    ?_, fun ha g => strong_vs_weak_malle_log_dichotomy ha g⟩
  · intro K _ _
    obtain ⟨hdvd, _, hcrt, hpow⟩ := classGroup_torsion_structure K
    exact ⟨hdvd, hcrt, hpow⟩
  · intro K _ _ S l r hcoset
    exact classGroup_coset_reflection_bound S l r hcoset
  · obtain ⟨h3, hmin, _⟩ := kluners_wreath_subgroup_min_cycle_index
    obtain ⟨_, _, hbs_ne, hbs_idx⟩ := kluners_wreath_generators_cycle_indices
    exact ⟨h3.1, h3.2.1, h3.2.2, hbs_ne, hbs_idx, hmin⟩

/-! ## Open next questions in the vein -/

/-- Exact top-level conjecture of Alpöge's `ClassGroupsAndFields.lean` (7 December 2026):
five-exponential and six-exponential degree- and exponent-uniform upper bounds for unramified
number fields, discriminant multiplicities, bounded-discriminant field counts, weak Malle counts,
and Brumer–Silverman `l`-torsion of ideal class groups. -/
@[open_question, search_keys "ClassGroupsAndFields" "BrumerSilverman"]
def ClassGroupsAndFieldsConjecture : Prop :=
  ClassGroupsAndFieldsStatement

/-- Brumer–Silverman / Ellenberg–Venkatesh `l`-torsion class group conjecture for quadratic
fields (`d = 2`, first open case `l = 3`): for every `l ≥ 1` and `g ≥ 0`,
`#Cl(𝓞_K)[l] ≤ fiveExponentialsConstant (3 * l) g * |discr K| ^ (1 / (g + 1))`. -/
@[open_question, search_keys "ClassGroupTorsion" "BrumerSilverman"]
def QuadraticClassGroupTorsionConjecture : Prop :=
  ∀ l g : ℕ, 0 < l →
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        fiveExponentialsConstant (3 * l) g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

end TruthMines.ClassGroupsMalleFieldCounting
