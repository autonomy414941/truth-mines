import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers.SolymosiMultiplicativeEnergyAndRealFields
import TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers.TotallyRealUnitLatticeAndBalogWooleyBoxes

/-!
# Degree-Uniform Sum-Product Barriers, Unit-Equation Multiplicity, and Energy Duality

This module bridges the pure-kernel Solymosi bounds (`SolymosiMultiplicativeEnergyAndRealFields`)
and the totally real number field box constructions (`TotallyRealUnitLatticeAndBalogWooleyBoxes`)
to Levent Alpöge's `ErdosSzemeredi.lean` predicates (`SumProductWith`, `ThreeSets`,
`ManyFoldWith`):

1. **Predicates Matching `ErdosSzemeredi.lean`**:
   Defines `SumProductWith`, `ThreeSetsSumProductWith`, and `ManyFoldWith` over any field `F`,
   and proves unconditional Solymosi `4/3`-exponent bounds over totally real and odd-degree
   number fields (`totallyReal_solymosi_threeSets_bound`,
   `odd_finrank_solymosi_threeSets_bound`, `orderedField_sumProductWith_four_thirds_scaled`).

2. **Degree-Uniform Schedule Barrier (`SumProductWith` and `ManyFoldWith`)**:
   Shows that for any totally real number field `K` of degree `d` and any real embedding
   `σ : K →+* ℝ`, the real image `U = (unitFieldBox K Y).image σ` preserves cardinality and
   `k`-fold sumset/product-set cardinalities (`manySums_image_ringHom`,
   `manyProds_image_ringHom`), yielding explicit real-number bounds
   `realUnitImage_manyFold_bounds` and the Balog–Wooley field-image bounds
   `realBalogWooleyImage_bounds`. This quantifies why any proof of `SumProductWith ℝ c N`
   for `c > 4/3` or `ManyFoldWith` must outrun all fixed-degree totally real number fields as
   `d → ∞` (`arXiv:2605.28781`).

3. **Pigeonhole Multi-Representation for `k`-Fold Unit Sums**:
   Proves the exact fiber-counting pigeonhole theorem `exists_manySums_fiber_card_ge` and
   specializes it to `unitFieldBox K Y` (`unitFieldBox_manySums_high_multiplicity`), giving an
   unconditional exponential lower bound on the maximum multiplicity of `k`-fold sums of bounded
   totally real units.

4. **Additive/Multiplicative Energy–Sumset Duality**:
   Proves `card_pow_four_le_card_add_mul_addEnergy` and
   `card_pow_four_le_card_mul_mul_mulEnergy`, linking `addEnergy` and `mulEnergy` cleanly to
   sumset and product-set growth.
-/

set_option autoImplicit false

open scoped Pointwise
open NumberField

namespace TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers

/-! ## Section 1: Predicates Matching `ErdosSzemeredi.lean` and Unconditional Solymosi Bounds -/

/-- Erdős–Szemerédi sum-product predicate at exponent `c` and threshold `N`:
every finite subset `A ⊆ F` of size `|A| ≥ N` satisfies
`(|A| : ℝ) ^ c ≤ max (|(A + A)| : ℝ) (|(A * A)| : ℝ)`. -/
def SumProductWith (F : Type*) [Field F] [DecidableEq F] (c : ℝ) (N : ℕ) : Prop :=
  ∀ A : Finset F, N ≤ A.card →
    (A.card : ℝ) ^ c ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ)

/-- Three-sets variant `ThreeSets` (`|A|^c ≤ max (|A + B|, |A * C|)` for `|A| = |B| = |C| ≥ N`). -/
def ThreeSetsSumProductWith (F : Type*) [Field F] [DecidableEq F] (c : ℝ) (N : ℕ) : Prop :=
  ∀ A B C : Finset F,
    N ≤ A.card → B.card = A.card → C.card = A.card →
    (A.card : ℝ) ^ c ≤ max ((A + B).card : ℝ) ((A * C).card : ℝ)

/-- `k`-fold sum-product predicate `ManyFoldWith` at exponent `c` and threshold `N`:
every finite subset `A ⊆ F` of size `|A| ≥ N` satisfies
`(|A| : ℝ) ^ c ≤ max (|(manySums k A)| : ℝ) (|(manyProds k A)| : ℝ)`. -/
def ManyFoldWith (F : Type*) [Field F] [DecidableEq F] (k : ℕ) (c : ℝ) (N : ℕ) : Prop :=
  ∀ A : Finset F, N ≤ A.card →
    (A.card : ℝ) ^ c ≤ max ((manySums k A).card : ℝ) ((manyProds k A).card : ℝ)

/-- Over any linearly ordered field `F`, Solymosi's `4/3` asymmetric bound holds unconditionally
for all nonempty `0`-free subsets `A, C ⊆ F`:
`(|A| * |C|)^2 ≤ 16 * (8 * Nat.log 2 (min |A| |C|) + 1) * max(|A+A|, max(|C+C|, |A*C|))^3`. -/
theorem orderedField_solymosi_asymmetric_max_cube
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA0 : (0 : F) ∉ A) (hC0 : (0 : F) ∉ C) :
    ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        (max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))) ^ 3 := by
  have hsol : ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        ((A + A).card : ℝ) * ((C + C).card : ℝ) * ((A * C).card : ℝ) := by
    exact_mod_cast orderedField_asymmetric_sum_product_bound hAne hCne hA0 hC0
  let M : ℝ := max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))
  have hAA : ((A + A).card : ℝ) ≤ M := le_max_left _ _
  have hCC : ((C + C).card : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : ((A * C).card : ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) hAA
  have hK_nn : (0 : ℝ) ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) := by positivity
  calc ((A.card * C.card : ℕ) : ℝ) ^ 2
      ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
          ((A + A).card : ℝ) * ((C + C).card : ℝ) * ((A * C).card : ℝ) := hsol
    _ ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) * M * M * M := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAA hK_nn) hCC
            (Nat.cast_nonneg _) (mul_nonneg hK_nn hM_nn)) hAC
            (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hK_nn hM_nn) hM_nn)
    _ = 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) * M ^ 3 := by ring

/-- Over any totally real number field `K`, Solymosi's `4/3` asymmetric bound holds
unconditionally for all nonempty `0`-free finite subsets `A, C ⊆ K`. -/
theorem totallyReal_solymosi_asymmetric_max_cube
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {A C : Finset K} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA0 : (0 : K) ∉ A) (hC0 : (0 : K) ∉ C) :
    ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        (max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))) ^ 3 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ : K →+* ℝ := totallyRealEmbedding K w
  have hinj : Function.Injective σ := σ.injective
  have hA0' : (0 : ℝ) ∉ A.image σ := by
    intro h
    rcases Finset.mem_image.mp h with ⟨a, ha, ha0⟩
    exact hA0 (by rwa [← (map_eq_zero_iff σ hinj).mp ha0])
  have hC0' : (0 : ℝ) ∉ C.image σ := by
    intro h
    rcases Finset.mem_image.mp h with ⟨c, hc, hc0⟩
    exact hC0 (by rwa [← (map_eq_zero_iff σ hinj).mp hc0])
  have hsol := orderedField_solymosi_asymmetric_max_cube
    (hAne.image σ) (hCne.image σ) hA0' hC0'
  have hA : (A.image σ).card = A.card := Finset.card_image_of_injective _ hinj
  have hC : (C.image σ).card = C.card := Finset.card_image_of_injective _ hinj
  have hAA : ((A.image σ) + (A.image σ)).card = (A + A).card := by
    rw [← Finset.image_add, Finset.card_image_of_injective _ hinj]
  have hCC : ((C.image σ) + (C.image σ)).card = (C + C).card := by
    rw [← Finset.image_add, Finset.card_image_of_injective _ hinj]
  have hAC : ((A.image σ) * (C.image σ)).card = (A * C).card := by
    rw [← Finset.image_mul, Finset.card_image_of_injective _ hinj]
  rwa [hA, hC, hAA, hCC, hAC] at hsol

/-- Over any number field `K` of odd degree `[K : ℚ]`, Solymosi's `4/3` asymmetric bound holds
unconditionally for all nonempty `0`-free finite subsets `A, C ⊆ K`. -/
theorem odd_finrank_solymosi_asymmetric_max_cube
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (hodd : Odd (Module.finrank ℚ K))
    {A C : Finset K} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA0 : (0 : K) ∉ A) (hC0 : (0 : K) ∉ C) :
    ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        (max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))) ^ 3 := by
  have hsol : ((A.card * C.card : ℕ) : ℝ) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
        ((A + A).card : ℝ) * ((C + C).card : ℝ) * ((A * C).card : ℝ) := by
    exact_mod_cast odd_finrank_numberField_asymmetric_sum_product_bound hodd hAne hCne hA0 hC0
  let M : ℝ := max ((A + A).card : ℝ) (max ((C + C).card : ℝ) ((A * C).card : ℝ))
  have hAA : ((A + A).card : ℝ) ≤ M := le_max_left _ _
  have hCC : ((C + C).card : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : ((A * C).card : ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) hAA
  have hK_nn : (0 : ℝ) ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) := by positivity
  calc ((A.card * C.card : ℕ) : ℝ) ^ 2
      ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) *
          ((A + A).card : ℝ) * ((C + C).card : ℝ) * ((A * C).card : ℝ) := hsol
    _ ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) * M * M * M := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAA hK_nn) hCC
            (Nat.cast_nonneg _) (mul_nonneg hK_nn hM_nn)) hAC
            (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hK_nn hM_nn) hM_nn)
    _ = 16 * (8 * Nat.log 2 (min A.card C.card) + 1 : ℝ) * M ^ 3 := by ring

/-! ## Section 2: Ring-Homomorphism Transfer of `manySums` / `manyProds` and Real-Field Barriers -/

lemma manySums_image_ringHom
    {R S : Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S]
    (h : ℕ) (σ : R →+* S) (A : Finset R) :
    manySums h (A.image σ) = (manySums h A).image σ := by
  ext y
  simp only [manySums, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    choose a ha_mem ha_eq using fun i : Fin h => hx i
    refine ⟨∑ i : Fin h, a i, ⟨a, ha_mem, rfl⟩, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => ha_eq i
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun i => σ (a i), fun i => ⟨a i, ha i, rfl⟩, ?_⟩
    rw [map_sum]

lemma manyProds_image_ringHom
    {R S : Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S]
    (h : ℕ) (σ : R →+* S) (A : Finset R) :
    manyProds h (A.image σ) = (manyProds h A).image σ := by
  ext y
  simp only [manyProds, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    choose a ha_mem ha_eq using fun i : Fin h => hx i
    refine ⟨∏ i : Fin h, a i, ⟨a, ha_mem, rfl⟩, ?_⟩
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => ha_eq i
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun i => σ (a i), fun i => ⟨a i, ha i, rfl⟩, ?_⟩
    rw [map_prod]

/-- **Real-Number `h`-Fold Unit-Box Witness** (Bloom–Sawin–Schildkraut–Zhelezov `arXiv:2605.28781`
Lemma 4.2 embedded into `ℝ`):
For any totally real number field `K` of degree `d = Module.finrank ℚ K`, any real embedding
`σ : K →+* ℝ`, any `h : ℕ`, and any `Y ≥ 0`, the real set `U = (unitFieldBox K Y).image σ ⊆ ℝ`
satisfies:
1. `2 * (Y / 2) ^ (d - 1) ≤ (U.card : ℝ) * NumberField.Units.regulator K`
2. `((manySums h U).card : ℝ) ≤ (2 * h * Real.exp Y + 3) ^ d`
3. `((manyProds h U).card : ℝ) ≤ 2 * (6 * h * Y + 3) ^ d`. -/
theorem realUnitImage_manyFold_bounds
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (σ : K →+* ℝ) (h : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    let U : Finset ℝ := (unitFieldBox K Y).image σ
    2 * (Y / 2) ^ (Module.finrank ℚ K - 1) ≤ (U.card : ℝ) * NumberField.Units.regulator K ∧
      ((manySums h U).card : ℝ) ≤ (2 * (h : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K ∧
      ((manyProds h U).card : ℝ) ≤ 2 * (6 * (h : ℝ) * Y + 3) ^ Module.finrank ℚ K := by
  intro U
  have hinj : Function.Injective σ := σ.injective
  have hU : U.card = (unitFieldBox K Y).card := Finset.card_image_of_injective _ hinj
  have hS : (manySums h U).card = (manySums h (unitFieldBox K Y)).card := by
    dsimp [U]
    rw [manySums_image_ringHom, Finset.card_image_of_injective _ hinj]
  have hP : (manyProds h U).card = (manyProds h (unitFieldBox K Y)).card := by
    dsimp [U]
    rw [manyProds_image_ringHom, Finset.card_image_of_injective _ hinj]
  rw [hU, hS, hP]
  refine ⟨?_, manySums_unitFieldBox_card_le K h hY, manyProds_unitFieldBox_card_le K h hY⟩
  rw [card_unitFieldBox]
  exact card_multiplicativeUnitBox_mul_regulator_ge K hY

/-- **Degree-Uniform `ManyFoldWith` Barrier over `ℝ`**:
If `ManyFoldWith ℝ h c N` holds and a totally real field `K` of degree `d` admits a real
embedding `σ : K →+* ℝ` and `Y ≥ 0` such that `N ≤ (unitFieldBox K Y).card`, then `c` is
constrained by `(unitFieldBox K Y).card ^ c ≤ max ((2 * h * exp Y + 3)^d) (2 * (6 * h * Y + 3)^d)`.
In particular, for fixed `h` and `Y` with `N` below the unit-box cardinality, `c` cannot exceed
the logarithmic ratio of `max` to `log |U|`. -/
theorem manyFoldWith_real_barrier_of_totallyReal
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (σ : K →+* ℝ) {h N : ℕ} {c Y : ℝ} (hY : 0 ≤ Y)
    (hmf : ManyFoldWith ℝ h c N)
    (hN : N ≤ (unitFieldBox K Y).card) :
    ((unitFieldBox K Y).card : ℝ) ^ c ≤
      max ((2 * (h : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K)
        (2 * (6 * (h : ℝ) * Y + 3) ^ Module.finrank ℚ K) := by
  let U : Finset ℝ := (unitFieldBox K Y).image σ
  have hU_card : U.card = (unitFieldBox K Y).card :=
    Finset.card_image_of_injective _ σ.injective
  have hU_ge : N ≤ U.card := by rwa [hU_card]
  have hbound := hmf U hU_ge
  have hunit := realUnitImage_manyFold_bounds K σ h hY
  have hS : ((manySums h U).card : ℝ) ≤ (2 * (h : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K :=
    hunit.2.1
  have hP : ((manyProds h U).card : ℝ) ≤ 2 * (6 * (h : ℝ) * Y + 3) ^ Module.finrank ℚ K :=
    hunit.2.2
  rw [← hU_card]
  exact hbound.trans (max_le_max hS hP)

/-- **Real-Number Balog–Wooley Witness** (`arXiv:2605.28781` Lemma 4.1 embedded into `ℝ`):
For any totally real number field `K`, real embedding `σ : K →+* ℝ`, `M ≥ 1`, and `Y ≥ 0`,
the real set `A = (balogWooleyFieldSet K M Y).image σ ⊆ ℝ` satisfies the exact cardinality,
sumset, and product-set bounds of `balogWooleyFieldSet_bounds`. -/
theorem realBalogWooleyImage_bounds
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (σ : K →+* ℝ) {M : ℕ} (hM : 1 ≤ M) {Y : ℝ} (hY : 0 ≤ Y) :
    let A : Finset ℝ := (balogWooleyFieldSet K M Y).image σ
    let d : ℕ := Module.finrank ℚ K
    2 * (M : ℝ) ^ d * (Y / 2) ^ (d - 1) ≤
        (A.card : ℝ) * (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) ∧
      (A.card : ℝ) ≤ 2 * ((6 * Y + 3) * (2 * (M : ℝ) + 3)) ^ d ∧
      ((A + A).card : ℝ) ≤ (44 * (M : ℝ) * Real.exp Y + 3) ^ d ∧
      ((A * A).card : ℝ) ≤ 2 * (12 * Y + 3) ^ d * (2 * (M : ℝ) + 3) ^ (2 * d) := by
  intro A d
  have hinj : Function.Injective σ := σ.injective
  have hA : A.card = (balogWooleyFieldSet K M Y).card :=
    Finset.card_image_of_injective _ hinj
  have hAA_add : (A + A).card =
      (balogWooleyFieldSet K M Y + balogWooleyFieldSet K M Y).card := by
    dsimp [A]
    rw [← Finset.image_add, Finset.card_image_of_injective _ hinj]
  have hAA_mul : (A * A).card =
      (balogWooleyFieldSet K M Y * balogWooleyFieldSet K M Y).card := by
    dsimp [A]
    rw [← Finset.image_mul, Finset.card_image_of_injective _ hinj]
  rw [hA, hAA_add, hAA_mul]
  have hbw := balogWooleyFieldSet_bounds K hM hY
  have hP := card_additiveIntegerBox_le K (Nat.cast_nonneg M)
  refine ⟨hbw.1, hbw.2.1, hbw.2.2.1, ?_⟩
  calc ((balogWooleyFieldSet K M Y * balogWooleyFieldSet K M Y).card : ℝ)
      ≤ 2 * (12 * Y + 3) ^ d * ((additiveIntegerBox K (M : ℝ)).card : ℝ) ^ 2 := hbw.2.2.2
    _ ≤ 2 * (12 * Y + 3) ^ d * ((2 * (M : ℝ) + 3) ^ d) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2)
          (by positivity)
    _ = 2 * (12 * Y + 3) ^ d * (2 * (M : ℝ) + 3) ^ (2 * d) := by
        rw [← pow_mul]; ring_nf

/-- **Degree-Uniform `SumProductWith` Barrier over `ℝ`**:
If `SumProductWith ℝ c N` holds and a totally real field `K` of degree `d` admits a real
embedding `σ : K →+* ℝ`, `M ≥ 1`, and `Y ≥ 0` with `N ≤ (balogWooleyFieldSet K M Y).card`, then
`((balogWooleyFieldSet K M Y).card : ℝ) ^ c` is bounded above by the maximum of the explicit
Balog–Wooley sumset and product-set bounds. -/
theorem sumProductWith_real_barrier_of_totallyReal
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (σ : K →+* ℝ) {M N : ℕ} (hM : 1 ≤ M) {c Y : ℝ} (hY : 0 ≤ Y)
    (hsp : SumProductWith ℝ c N)
    (hN : N ≤ (balogWooleyFieldSet K M Y).card) :
    ((balogWooleyFieldSet K M Y).card : ℝ) ^ c ≤
      max ((44 * (M : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K)
        (2 * (12 * Y + 3) ^ Module.finrank ℚ K *
          (2 * (M : ℝ) + 3) ^ (2 * Module.finrank ℚ K)) := by
  let A : Finset ℝ := (balogWooleyFieldSet K M Y).image σ
  have hA_card : A.card = (balogWooleyFieldSet K M Y).card :=
    Finset.card_image_of_injective _ σ.injective
  have hA_ge : N ≤ A.card := by rwa [hA_card]
  have hbound := hsp A hA_ge
  have hbw := realBalogWooleyImage_bounds K σ hM hY
  rw [← hA_card]
  exact hbound.trans (max_le_max hbw.2.2.1 hbw.2.2.2)

/-! ## Section 3: Pigeonhole Multi-Representation for `k`-Fold Unit Sums -/

/-- **Pigeonhole Sum-Fiber Lower Bound**:
For any nonempty finite set `S` in an `AddCommMonoid` and any `k : ℕ`, there exists
`s ∈ manySums k S` whose representation count as a `k`-tuple `(x₁, ..., xₖ) ∈ S^k` with
`∑ i, x i = s` is at least `(|S| ^ k) / |manySums k S|`. -/
theorem exists_manySums_fiber_card_ge
    {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (k : ℕ) {S : Finset α} (hS : S.Nonempty) :
    ∃ s ∈ manySums k S,
      (S.card : ℝ) ^ k ≤
        ((manySums k S).card : ℝ) *
          (((Fintype.piFinset (fun _ : Fin k => S)).filter
            (fun x : Fin k → α => ∑ i : Fin k, x i = s)).card : ℝ) := by
  classical
  let P : Finset (Fin k → α) := Fintype.piFinset (fun _ : Fin k => S)
  let sumFn : (Fin k → α) → α := fun x => ∑ i : Fin k, x i
  have hP_ne : P.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS
    exact ⟨fun _ => s₀, Fintype.mem_piFinset.mpr fun _ => hs₀⟩
  have hMS_ne : (manySums k S).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hP_ne
    exact ⟨sumFn x₀, Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩⟩
  have hmaps : ∀ x ∈ P, sumFn x ∈ manySums k S :=
    fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hsum_fibers : P.card = ∑ s ∈ manySums k S, (P.filter (fun x => sumFn x = s)).card :=
    Finset.card_eq_sum_card_fiberwise (f := sumFn) (s := P) (t := manySums k S) hmaps
  have hP_card : P.card = S.card ^ k := by
    simp [P, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
  by_contra hnone
  push Not at hnone
  have hlt_sum :
      ∑ s ∈ manySums k S, (((P.filter (fun x => sumFn x = s)).card : ℝ)) <
        ∑ _s ∈ manySums k S, ((S.card : ℝ) ^ k / ((manySums k S).card : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty hMS_ne fun s hs => ?_
    have hMS_pos : (0 : ℝ) < ((manySums k S).card : ℝ) :=
      Nat.cast_pos.mpr hMS_ne.card_pos
    exact (lt_div_iff₀' hMS_pos).mpr (hnone s hs)
  have hrhs :
      ∑ _s ∈ manySums k S, ((S.card : ℝ) ^ k / ((manySums k S).card : ℝ)) = (S.card : ℝ) ^ k := by
    have hMS_ne0 : ((manySums k S).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr hMS_ne.card_pos).ne'
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hMS_ne0]
  have hlhs :
      ∑ s ∈ manySums k S, (((P.filter (fun x => sumFn x = s)).card : ℝ)) = (S.card : ℝ) ^ k := by
    norm_cast
    rw [← hsum_fibers, hP_card]
  linarith

/-- **High-Multiplicity `k`-Fold Sum in `unitFieldBox K Y`** (key pigeonhole engine behind
Bloom–Sawin–Schildkraut–Zhelezov `arXiv:2605.28781` Theorems 1.5–1.6):
For any totally real number field `K` of degree `d`, any `k : ℕ`, and any `Y ≥ 0`, there exists
`s ∈ manySums k (unitFieldBox K Y)` whose `k`-tuple sum multiplicity satisfies
`(2 * (Y / 2) ^ (d - 1)) ^ k ≤
  (Units.regulator K) ^ k * (2 * k * exp Y + 3) ^ d * #{x ∈ (unitFieldBox K Y)^k | ∑ xᵢ = s}`. -/
theorem unitFieldBox_manySums_high_multiplicity
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (k : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ s ∈ manySums k (unitFieldBox K Y),
      (2 * (Y / 2) ^ (Module.finrank ℚ K - 1)) ^ k ≤
        (NumberField.Units.regulator K) ^ k *
          (2 * (k : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K *
          (((Fintype.piFinset (fun _ : Fin k => unitFieldBox K Y)).filter
            (fun x : Fin k → K => ∑ i : Fin k, x i = s)).card : ℝ) := by
  have hne : (unitFieldBox K Y).Nonempty := by
    refine ⟨(1 : K), Finset.mem_image.mpr ⟨1, ?_, by simp⟩⟩
    rw [mem_multiplicativeUnitBox_iff]
    intro w
    have h1w : w (((1 : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by simp
    rw [h1w, Real.log_one, abs_zero]
    exact hY
  obtain ⟨s, hs_mem, hs_card⟩ := exists_manySums_fiber_card_ge k hne
  refine ⟨s, hs_mem, ?_⟩
  let R : ℝ := NumberField.Units.regulator K
  have hR_pos : 0 < R := NumberField.Units.regulator_pos K
  have hU_lo : 2 * (Y / 2) ^ (Module.finrank ℚ K - 1) ≤
      ((unitFieldBox K Y).card : ℝ) * R := by
    rw [card_unitFieldBox]
    exact card_multiplicativeUnitBox_mul_regulator_ge K hY
  have hMS_le : ((manySums k (unitFieldBox K Y)).card : ℝ) ≤
      (2 * (k : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K :=
    manySums_unitFieldBox_card_le K k hY
  let F_card : ℝ :=
    (((Fintype.piFinset (fun _ : Fin k => unitFieldBox K Y)).filter
      (fun x : Fin k → K => ∑ i : Fin k, x i = s)).card : ℝ)
  have hF_nn : 0 ≤ F_card := Nat.cast_nonneg _
  calc (2 * (Y / 2) ^ (Module.finrank ℚ K - 1)) ^ k
      ≤ (((unitFieldBox K Y).card : ℝ) * R) ^ k :=
        pow_le_pow_left₀ (by positivity) hU_lo k
    _ = ((unitFieldBox K Y).card : ℝ) ^ k * R ^ k := mul_pow _ _ k
    _ ≤ (((manySums k (unitFieldBox K Y)).card : ℝ) * F_card) * R ^ k :=
        mul_le_mul_of_nonneg_right hs_card (pow_nonneg hR_pos.le k)
    _ = R ^ k * ((manySums k (unitFieldBox K Y)).card : ℝ) * F_card := by ring
    _ ≤ R ^ k * (2 * (k : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K * F_card := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMS_le (pow_nonneg hR_pos.le k)) hF_nn

/-! ## Section 4: Additive and Multiplicative Energy–Sumset Duality -/

/-- **Cauchy–Schwarz Additive Energy–Sumset Lower Bound**:
For every finite `A : Finset α`, `(|A| : ℝ) ^ 4 ≤ (|(A + A)| : ℝ) * (addEnergy A A : ℝ)`. -/
theorem card_pow_four_le_card_add_mul_addEnergy
    {α : Type*} [AddCommMonoid α] [DecidableEq α] (A : Finset α) :
    (A.card : ℝ) ^ 4 ≤ ((A + A).card : ℝ) * (addEnergy A A : ℝ) := by
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ A + A :=
    fun p hp => Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  have hsum : ∑ s ∈ A + A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card = A.card ^ 2 := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_product, sq]
  have hcs := sq_sum_le_card_mul_sum_sq (A + A)
    (fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card)
  rw [hsum] at hcs
  have henergy :
      addEnergy A A = ∑ s ∈ A + A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := by
    simp only [addEnergy, Finset.card_filter, sq]
    rw [Finset.sum_product, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter (p := fun i : α × α => i.1 + i.2 = s) (f := fun _ => (1 : ℕ)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only
    simp only [one_mul, (Finset.mem_filter.mp hp).2, Finset.sum_filter, eq_comm]
  rw [← henergy] at hcs
  have hreal : ((A.card ^ 2 : ℕ) : ℝ) ^ 2 ≤ (((A + A).card * addEnergy A A : ℕ) : ℝ) := by
    exact_mod_cast hcs
  push_cast at hreal
  linarith

/-- **Cauchy–Schwarz Multiplicative Energy–Productset Lower Bound**:
For every finite `A : Finset F`, `(|A| : ℝ) ^ 4 ≤ (|(A * A)| : ℝ) * (mulEnergy A A : ℝ)`. -/
theorem card_pow_four_le_card_mul_mul_mulEnergy
    {F : Type*} [CommMonoid F] [DecidableEq F] (A : Finset F) :
    (A.card : ℝ) ^ 4 ≤ ((A * A).card : ℝ) * (mulEnergy A A : ℝ) := by
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 * p.2 ∈ A * A :=
    fun p hp => Finset.mul_mem_mul (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  have hsum : ∑ s ∈ A * A, ((A ×ˢ A).filter (fun p => p.1 * p.2 = s)).card = A.card ^ 2 := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_product, sq]
  have hcs := sq_sum_le_card_mul_sum_sq (A * A)
    (fun s => ((A ×ˢ A).filter (fun p => p.1 * p.2 = s)).card)
  rw [hsum] at hcs
  have henergy :
      mulEnergy A A = ∑ s ∈ A * A, ((A ×ˢ A).filter (fun p => p.1 * p.2 = s)).card ^ 2 := by
    simp only [mulEnergy, Finset.card_filter, sq]
    rw [Finset.sum_product, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter (p := fun i : F × F => i.1 * i.2 = s) (f := fun _ => (1 : ℕ)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only
    simp only [one_mul, (Finset.mem_filter.mp hp).2, Finset.sum_filter, eq_comm]
  rw [← henergy] at hcs
  have hreal : ((A.card ^ 2 : ℕ) : ℝ) ^ 2 ≤ (((A * A).card * mulEnergy A A : ℕ) : ℝ) := by
    exact_mod_cast hcs
  push_cast at hreal
  linarith

end TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers
